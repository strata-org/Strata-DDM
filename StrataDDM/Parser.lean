/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataDDM.Elab.Env
public import StrataDDM.Format
import StrataDDM.Util.String
import all StrataDDM.Util.DecideProp

open Lean
open Parser (
    LeadingIdentBehavior
    ParserContext
    ParserFn
    ParserModuleContext
    ParserState
    PrattParsingTables
    SyntaxStack
    Token
    TokenMap
    TokenTable
    TrailingParser
    andthenFn
    checkLhsPrec
    checkPrec
    getNext
    runLongestMatchParser
    longestMatchStep
    noFirstTokenInfo
    manyFn
    manyNoAntiquot
    mkAtomicInfo
    mkIdent
    nodeInfo
    optionalInfo
    quotedCharFn
    quotedStringFn
    sepByInfo
    sepByFn
    setLhsPrec
    symbolInfo
    takeUntilFn
    takeWhileFn
    trailingLoop
    trailingNodeAux
    trailingNodeFn
    )

public section
namespace Lean.Parser.SyntaxStack

private def ofArray (a:Array Syntax) : SyntaxStack :=
  a.foldl SyntaxStack.push .empty

private def toArray (s : SyntaxStack) : Array Syntax :=
  s.toSubarray.toArray

private instance : Repr SyntaxStack where
  reprPrec s  _ := "SyntaxStack.ofArray " ++ repr s.toArray

end Lean.Parser.SyntaxStack


namespace StrataDDM.Parser

export Lean.Parser (
    InputContext
    Parser
    maxPrec
    minPrec
    skip
    )

/--
Decode one string literal at `startPos`, returning its value and the position immediately
after it.
-/
abbrev StringLiteralDecoder :=
  String → String.Pos.Raw → Except String (String × String.Pos.Raw)

initialize stringLiteralDecoderExt :
    EnvExtension (Option StringLiteralDecoder) ← registerEnvExtension (pure none)

/-- Lexer settings that are fixed for a whole parse. -/
structure LexOptions where
  /-- Whether a `.` that `isProjectionDot` accepts ends an identifier. A token beginning with
  `.`, such as `.field`, still wins when it matches whole, so such a field is written `r.|field|`.
  A keyword spelling a whole dotted name, such as `str.len`, is still its token, so a projection
  from `str` is written `(str).len` or `|str|.len`. -/
  dotProjection : Bool := false
deriving Inhabited

initialize lexOptionsExt : EnvExtension LexOptions ← registerEnvExtension (pure {})

def TokenTable.addParser (tt : TokenTable) (p : Parser) : TokenTable :=
  let tkns := p.info.collectTokens []
  tkns.foldl (λtt t => tt.insert t t) tt

private def emptySourceInfo (c : ParserContext) (pos : String.Pos.Raw) : SourceInfo :=
  let empty := c.mkEmptySubstringAt pos
  .original empty pos empty pos

/-- Gives the op node on top of the stack, which `node` or `trailingNode` has just built
without info, its source range and the whitespace around it (`rangeInfo?`), so that the
elaborator's range requests stop at the node instead of walking down its children, which
were stamped when they were built. The stamp keeps the trailing whitespace of the node's
last token, from which `mkErrorMessage` places a parse error (`lastTrailing`). -/
private def stampFn : ParserFn := fun _ s =>
  if s.hasError then s else
  match s.stxStack.back with
  | n@(.node .none k args) =>
    match StrataDDM.rangeInfo? n with
    | some info => s.popSyntax.pushSyntax (.node info k args)
    | none => s
  | _ => s

/-- Parses `p` and wraps what it pushed in a node of kind `n`, stamped (`stampFn`). -/
private def nodeFn (n : SyntaxNodeKind) (p : ParserFn) : ParserFn := fun c s =>
  let iniSz := s.stackSize
  let s     := p c s
  stampFn c (s.mkNode n iniSz)

private def optionalFn (p : ParserFn) : ParserFn := fun c s =>
  let iniSz  := s.stackSize
  let iniPos := s.pos
  let s      := p c s
  let s      := if s.hasError && s.pos == iniPos then s.restore iniSz iniPos else s
  if s.stackSize == iniSz then
    if s.pos != iniPos then
      @panic _ ⟨s⟩ "Unexpected position"
    else
      s.pushSyntax <| .node (emptySourceInfo c s.pos) nullKind #[]
  else
    s.mkNode nullKind iniSz

private def optionalNoAntiquot (p : Parser) : Parser := {
  info := optionalInfo p.info
  fn   := optionalFn p.fn
}

private def node (n : SyntaxNodeKind) (p : Parser) : Parser := {
  info := nodeInfo n p.info,
  fn   := nodeFn n p.fn
}

/--
Create an input context from a string.
-/
def stringInputContext (fileName : System.FilePath) (contents : String) : InputContext where
  inputString := contents
  fileName := fileName.toString
  fileMap  := FileMap.ofString contents

-- When updating this, you will want to consider updating Strata.isIdBegin in Strata/DDM/Format.lean as well.

/-- The characters an identifier may begin with. With `strataIsIdRest`, this is the
    alphabet the lexer accepts unquoted. -/
@[expose] def strataIsIdFirst (c : Char) : Bool :=
  c.isAlpha || c == '_' || c == '$'

/-- The characters an identifier may continue with. Wider than `strataIsIdFirst`,
    and note it admits `'`, so a primed name such as `x'` lexes bare. -/
@[expose] def strataIsIdRest (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '?' || c == '!' || c == '$' || c == '@'

private def isIdFirstOrBeginEscape (c : Char) : Bool :=
  strataIsIdFirst c || isIdBeginEscape c

/-- Whether a field name after `.` can begin with `c`. -/
def canBeginFieldName (c : Char) : Bool :=
  isIdFirstOrBeginEscape c || c == '|'

private def isToken (idStartPos idStopPos : String.Pos.Raw) (tk : Option Token) : Bool :=
  match tk with
  | none    => false
  | some tk =>
     -- if a token is both a symbol and a valid identifier (i.e. a keyword),
     -- we want it to be recognized as a symbol
    tk.rawEndPos.byteIdx ≥ idStopPos.byteIdx - idStartPos.byteIdx

/--
Create a trailing node

Note.  The parser maintains the invariant that an argument with minimum precedence p
is filled by a term with precedence q, then q >= p.

Parenthesis can be used to boost precedence in some contexts.

s.lhsPrec is used in trailing nodes to indicate the precedence of the leading node.
To respect the invariant, we need to check that the lhsPrec is at least the minimum
first argument precedence.
-/
private def trailingNode (n : SyntaxNodeKind) (prec minLhsPrec : Nat) (p : Parser)
    (needsDotProjection : Bool := false) : TrailingParser :=
  { info := nodeInfo n p.info
    fn :=
      fun c s =>
        if needsDotProjection && !(lexOptionsExt.getState c.env).dotProjection then
          s.mkUnexpectedError "field projection is not enabled for this dialect"
        -- A projection is written `e.f`, with nothing between `e`, `.` and `f`; otherwise the
        -- rule backs off, so a dialect rule with `.` after an expression still parses.
        else if needsDotProjection && c.get s.pos == '.' && (s.stxStack.back.getTrailingSize > 0
            || c.atEnd (c.next s.pos) || !canBeginFieldName (c.get (c.next s.pos))) then
          s.mkUnexpectedError "expected a field name directly after an expression and '.'"
        else if c.prec ≥ prec then
          s.mkUnexpectedError "unexpected token at this precedence level; consider parenthesizing the term"
        else if s.lhsPrec < minLhsPrec then
          s.mkUnexpectedError "unexpected token at this precedence level; consider parenthesizing the term"
        else
          let s := trailingNodeFn n p.fn c s
          if s.hasError then
            s
          else
            { stampFn c s with lhsPrec := prec }
  }

variable (pushMissingOnError : Bool) in
private partial def finishCommentBlock : ParserFn := fun c s =>
  let i     := s.pos
  if h : c.atEnd i then
    eoi s
  else
    let curr := c.get' i h
    let i    := c.next' i h
    if curr == '*' then
      if h : c.atEnd i then eoi s
      else
        let curr := c.get' i h
        if curr == '/' then -- "*/" end of comment
          s.next' c i h
        else
          finishCommentBlock c (s.setPos i)
    else
      finishCommentBlock c (s.setPos i)
where
  eoi s := s.mkUnexpectedError (pushMissing := pushMissingOnError) "unterminated comment"

/--
Parses a sequence of the form `many (many '_' >> many1 digit)`, but if `needDigit` is true the parsed result must be nonempty.

Note: this does not report that it is expecting `_` if we reach EOI or an unexpected character.
Rationale: this error happens if there is already a `_`, and while sequences of `_` are allowed, it's a bit perverse to suggest extending the sequence.
-/
private partial def takeDigitsFn (isDigit : Char → Bool) (expecting : String) (needDigit : Bool) : ParserFn := fun c s =>
  let i     := s.pos
  if h : c.atEnd i then
    if needDigit then
      s.mkEOIError [expecting]
    else
      s
  else
    let curr := c.get' i h
    if curr == '_' then takeDigitsFn isDigit expecting true c (s.next' c i h)
    else if isDigit curr then takeDigitsFn isDigit expecting false c (s.next' c i h)
    else if needDigit then s.mkUnexpectedError "unexpected character" (expected := [expecting])
    else s

/-- Consume whitespace and comments -/
private partial def whitespace : ParserFn := fun c s =>
  let i     := s.pos
  if h : c.atEnd i then s
  else
    let curr := c.get' i h
    if curr == '\t' then
      s.mkUnexpectedError (pushMissing := false) "tabs are not allowed; please configure your editor to expand them"
    else if curr == '\r' then
      -- Allow \r\n (Windows line endings) but reject isolated \r
      let j := c.next' i h
      if c.atEnd j then
        s.mkUnexpectedError (pushMissing := false) "isolated carriage returns are not allowed"
      else
        let next := c.get j
        if next == '\n' then
          whitespace c (s.next c j)
        else
          s.mkUnexpectedError (pushMissing := false) "isolated carriage returns are not allowed"
    else if curr.isWhitespace then whitespace c (s.next' c i h)
    else if curr == '/' then
      let j    := c.next' i h
      let curr := c.get j
      match curr with
      | '/' => Id.run do
        -- Treat // as comment unless a token covering both chars exists (e.g., //@pre)
        if let some tk := c.tokens.matchPrefix c.inputString i then
          if tk.utf8ByteSize >= 2 then
            return s
        andthenFn (takeUntilFn (fun c => c = '\n')) whitespace c (s.next c j)
      | '*' => Id.run do
        -- Treat /* as comment unless a token covering both chars exists
        if let some tk := c.tokens.matchPrefix c.inputString i then
          if tk.utf8ByteSize >= 2 then
            return s
        andthenFn (finishCommentBlock (pushMissingOnError := false))
          whitespace c (s.next c (c.next j))
      | _ =>
        s
    else s

private def mkTokenAndFixPos (startPos : String.Pos.Raw) (tk : Option Token) : ParserFn := fun c s =>
  match tk with
  | none    => s.mkErrorAt "token" startPos
  | some tk =>
    if c.forbiddenTks.contains tk then
      s.mkErrorAt "forbidden token" startPos
    else
      let leading   := c.mkEmptySubstringAt startPos
      let stopPos   := startPos + tk
      let s         := s.setPos stopPos
      let s         := whitespace c s
      let wsStopPos := s.pos
      let trailing  := c.substring (startPos := stopPos) (stopPos := wsStopPos)
      let atom      := Parser.mkAtom (SourceInfo.original leading startPos trailing stopPos) tk
      s.pushSyntax atom

private def mkIdAtom (startPos startPart stopPart : String.Pos.Raw) : ParserFn := fun c s =>
  let val := c.extract startPart stopPart
  let stopPos         := s.pos
  let rawVal          := c.substring startPos stopPos
  let s               := whitespace c s
  let trailingStopPos := s.pos
  let leading         := c.mkEmptySubstringAt startPos
  let trailing        := c.substring (startPos := stopPos) (stopPos := trailingStopPos)
  let info            := SourceInfo.original leading startPos trailing stopPos
  let atom            := mkIdent info rawVal (.str .anonymous val)
  s.pushSyntax atom

private def mkIdResult (startPos : String.Pos.Raw) (tk : Option Token) (startPart stopPart : String.Pos.Raw) : ParserFn := fun c s =>
  if isToken startPos s.pos tk then
    mkTokenAndFixPos startPos tk c s
  else
    mkIdAtom startPos startPart stopPart c s

/--
The position of the first `.` in `[start, stop)` that `isProjectionDot` splits
at, or that is a single `.` ending the range directly before `|` or `«`, or
`stop`.
-/
private def projectionDotPos (c : ParserContext) (start stop : String.Pos.Raw) : String.Pos.Raw :=
  Id.run do
    let mut prev := c.get start
    let mut i := c.next start
    while i < stop do
      let curr := c.get i
      let j := c.next i
      if curr == '.' && j < stop && isProjectionDot prev (c.get j) then
        return i
      if curr == '.' && j == stop && prev != '.' && !c.atEnd j
          && (c.get j == '|' || isIdBeginEscape (c.get j)) then
        return i
      prev := curr
      i := j
    return stop

/-- Push `(Syntax.node tk <new-atom>)` onto syntax stack if parse was successful. -/
private def mkNodeToken (n : SyntaxNodeKind) (startPos : String.Pos.Raw) : ParserFn := fun c s => Id.run do
  if s.hasError then
    return s
  let stopPos   := s.pos
  let leading   := c.mkEmptySubstringAt startPos
  let val       := c.extract startPos stopPos
  let s         := whitespace c s
  let wsStopPos := s.pos
  let trailing  := c.substring (startPos := stopPos) (stopPos := wsStopPos)
  let info      := SourceInfo.original leading startPos trailing stopPos
  s.pushSyntax (Syntax.mkLit n val info)

def charLitFnAux (startPos : String.Pos.Raw) : ParserFn := fun c s =>
  let i     := s.pos
  if h : c.atEnd i then s.mkEOIError
  else
    let curr := c.get' i h
    let s    := s.setPos (c.next' i h)
    let s    := if curr == '\\' then quotedCharFn c s else s
    if s.hasError then s
    else
      let i    := s.pos
      let curr := c.get i
      let s    := s.setPos (c.next i)
      if curr == '\'' then mkNodeToken charLitKind startPos c s
      else s.mkUnexpectedError "missing end of character literal"

/--
Parse and unescape a pipe-delimited identifier.
Returns (closing pipe position, unescaped string).
-/
private def parsePipeDelimitedIdent (c : ParserContext) (startPos : String.Pos.Raw) : String.Pos.Raw × String :=
  Id.run do
    let mut pos := startPos
    let mut result := ""
    while !c.atEnd pos do
      let ch := c.get pos
      if ch == '|' then
        return (pos, result)
      else if ch == '\\' then
        pos := c.next pos
        if !c.atEnd pos then
          let nextCh := c.get pos
          if nextCh == '|' || nextCh == '\\' then
            result := result.push nextCh  -- Unescape: \| -> | or \\ -> \
            pos := c.next pos
          else
            result := result.push '\\'  -- Invalid escape, keep backslash
        else
          result := result.push '\\'
      else
        result := result.push ch
        pos := c.next pos
    return (pos, result)

/--
Create an identifier atom from an unescaped pipe-delimited identifier string.
-/
private def mkPipeIdentResult (startPos : String.Pos.Raw) (closingPipePos : String.Pos.Raw) (unescaped : String) (tk : Option Token) : ParserFn := fun c s =>
  let s := s.setPos (c.next closingPipePos)  -- Skip closing |
  if isToken startPos s.pos tk then
    mkTokenAndFixPos startPos tk c s
  else
    let stopPos := s.pos
    let rawVal := c.substring startPos stopPos
    let s := whitespace c s
    let trailingStopPos := s.pos
    let leading := c.mkEmptySubstringAt startPos
    let trailing := c.substring (startPos := stopPos) (stopPos := trailingStopPos)
    let info := SourceInfo.original leading startPos trailing stopPos
    let atom := mkIdent info rawVal (.str .anonymous unescaped)
    s.pushSyntax atom

def identFnAux (startPos : String.Pos.Raw) (tk : Option Token) : ParserFn := fun c s =>
  let i     := s.pos
  if h : c.atEnd i then
    s.mkEOIError
  else
    let curr := c.get' i h
    if curr == '|' then
      -- Pipe-delimited identifiers (SMT-LIB 2.6): |identifier|
      -- Disambiguate from | operator by checking context
      let nextPos := c.next' i h
      if c.atEnd nextPos then
        -- Single | at EOF - treat as token if matched
        match tk with
        | some _ => mkTokenAndFixPos startPos tk c s
        | none => s.mkError "identifier"
      else
        let nextChar := c.get nextPos
        -- Check if this is an operator token or pipe-delimited identifier
        let isOperator := match tk with
          | some token => token.rawEndPos.byteIdx > 1 || nextChar == '|' || nextChar.isWhitespace
          | none => false
        if isOperator then
          mkTokenAndFixPos startPos tk c s
        else
          -- Parse pipe-delimited identifier with escape sequences
          let (closingPipePos, unescaped) := parsePipeDelimitedIdent c nextPos
          if c.atEnd closingPipePos then
            s.mkUnexpectedErrorAt "unterminated pipe-delimited identifier" nextPos
          else
            mkPipeIdentResult startPos closingPipePos unescaped tk c s
    else if isIdBeginEscape curr then
      let startPart := c.next' i h
      let s         := takeUntilFn isIdEndEscape c (s.setPos startPart)
      if h : c.atEnd s.pos then
        s.mkUnexpectedErrorAt "unterminated identifier escape" startPart
      else
        let stopPart  := s.pos
        let s         := s.next' c s.pos h
        mkIdResult startPos tk startPart stopPart c s
    else if strataIsIdFirst curr then
      let startPart := i
      let s         := takeWhileFn strataIsIdRest c (s.next c i)
      let stopPart  := s.pos
      if (lexOptionsExt.getState c.env).dotProjection then
        -- Tokens are matched against the whole run of name characters, as without the option.
        if isToken startPos stopPart tk then
          mkTokenAndFixPos startPos tk c s
        else
          let stopPart := projectionDotPos c startPart stopPart
          -- A keyword before the dot, as in `this.f`, is still its token.
          match tk, c.tokens.find? (c.extract startPart stopPart) with
          | some _, some ptk => mkTokenAndFixPos startPos (some ptk) c s
          | _, _ => mkIdAtom startPos startPart stopPart c (s.setPos stopPart)
      else
        mkIdResult startPos tk startPart stopPart c s
    else
      mkTokenAndFixPos startPos tk c s

def decimalNumberFn (startPos : String.Pos.Raw) (c : ParserContext) : ParserState → ParserState := fun s =>
  let s     := takeDigitsFn (fun c => c.isDigit) "decimal number" false c s
  let i     := s.pos
  if h : c.atEnd i then
    mkNodeToken numLitKind startPos c s
  else
    let curr := c.get' i h
    if curr == '.' || curr == 'e' || curr == 'E' then
      parseScientific s
    else
      mkNodeToken numLitKind startPos c s
where
  parseScientific s :=
    let s := parseOptDot s
    let s := parseOptExp s
    mkNodeToken scientificLitKind startPos c s

  parseOptDot s :=
    let i     := s.pos
    let curr  := c.get i
    if curr == '.' then
      let i    := c.next i
      let curr := c.get i
      if curr.isDigit then
        takeDigitsFn (fun c => c.isDigit) "decimal number" false c (s.setPos i)
      else
        s.setPos i
    else
      s

  parseOptExp s :=
    let i     := s.pos
    let curr  := c.get i
    if curr == 'e' || curr == 'E' then
      let i    := c.next i
      let i    := if c.get i == '-' || c.get i == '+' then c.next i else i
      let curr := c.get i
      if curr.isDigit then
        takeDigitsFn (fun c => c.isDigit) "decimal number" false c (s.setPos i)
      else
        s.mkUnexpectedError "missing exponent digits in scientific literal"
    else
      s

def binNumberFn (startPos : String.Pos.Raw) : ParserFn := fun c s =>
  let s := takeDigitsFn (fun c => c == '0' || c == '1') "binary number" true c s
  mkNodeToken numLitKind startPos c s

def octalNumberFn (startPos : String.Pos.Raw) : ParserFn := fun c s =>
  let s := takeDigitsFn (fun c => '0' ≤ c && c ≤ '7') "octal number" true c s
  mkNodeToken numLitKind startPos c s

def isHexDigit (c : Char) := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def hexNumberFn (startPos : String.Pos.Raw) : ParserFn := fun c s =>
  let s := takeDigitsFn isHexDigit "hexadecimal number" true c s
  mkNodeToken numLitKind startPos c s

def numberFnAux : ParserFn := fun c s =>
  let startPos := s.pos
  if h : c.atEnd startPos then s.mkEOIError
  else
    let curr := c.get' startPos h
    if curr == '0' then
      let i    := c.next' startPos h
      let curr := c.get i
      if curr == 'b' || curr == 'B' then
        binNumberFn startPos c (s.next c i)
      else if curr == 'o' || curr == 'O' then
        octalNumberFn startPos c (s.next c i)
      else if curr == 'x' || curr == 'X' then
        hexNumberFn startPos c (s.next c i)
      else
        decimalNumberFn startPos c (s.setPos i)
    else if curr.isDigit then
      decimalNumberFn startPos c (s.next c startPos)
    else
      s.mkError "numeral"

abbrev bytesLitKind : SyntaxNodeKind := `bytes

partial def parseByteContent (startPos : String.Pos.Raw) : ParserFn := fun c s =>
  if s.hasError then
    s
  else
    match ByteArray.unescapeBytesRawAux c.inputString s.pos .empty with
    | .error (_, e, msg) =>
      s.setPos e |>.mkError msg
    | .ok (_, e) =>
      mkNodeToken bytesLitKind startPos c (s.setPos e)

/--
Scan a string literal token from just after its opening quote through its closing quote, where
`startPos` is the start of the token (its prefix, if any). Escapes are not interpreted here: a
backslash only keeps the next character from closing the literal. The two string-literal
categories read different escape grammars from the same token, `Init.Str` Lean's and
`Init.UStr` the one of `UStrLit.decode`, so each category's parser (`strLit`, `ustrLit`) checks
its own.
-/
partial def strLitFnAux (startPos : String.Pos.Raw) : ParserFn := fun c s =>
  let i     := s.pos
  if h : c.atEnd i then s.mkUnexpectedErrorAt "unterminated string literal" startPos
  else
    let curr := c.get' i h
    let s    := s.setPos (c.next' i h)
    if curr == '\"' then
      mkNodeToken strLitKind startPos c s
    else if curr == '\\' then
      let j := s.pos
      if h : c.atEnd j then s.mkUnexpectedErrorAt "unterminated string literal" startPos
      else strLitFnAux startPos c (s.setPos (c.next' j h))
    else strLitFnAux startPos c s

/--
The length of the string-literal prefix (`cp`, `u8`, `u16` or `u32`, written immediately before
the opening quote) at `i`, if there is one.
-/
private def strLitPrefixLength? (c : ParserContext) (i : String.Pos.Raw) : Option Nat :=
  let i1 := c.next i
  let i2 := c.next i1
  let i3 := c.next i2
  let (c1, c2, c3, c4) := (c.get i, c.get i1, c.get i2, c.get i3)
  if ((c1 == 'c' && c2 == 'p') || (c1 == 'u' && c2 == '8')) && c3 == '"' then some 2
  else if c1 == 'u' && ((c2 == '1' && c3 == '6') || (c2 == '3' && c3 == '2')) && c4 == '"' then
    some 3
  else none

private def decodedStrLitFn (decode : StringLiteralDecoder) : ParserFn := fun c s =>
  let startPos := s.pos
  match decode c.inputString startPos with
  | .error msg => s.mkError msg
  | .ok (value, stopPos) =>
    let leading := c.mkEmptySubstringAt startPos
    let s := whitespace c (s.setPos stopPos)
    let trailing := c.substring (startPos := stopPos) (stopPos := s.pos)
    let info := SourceInfo.original leading startPos trailing stopPos
    s.pushSyntax (Syntax.mkLit strLitKind (StrataDDM.escapeStringLit value) info)

private def tokenFnAux : ParserFn := fun c s =>
  let i     := s.pos
  let curr  := c.get i
  if curr == '\"' then
    match stringLiteralDecoderExt.getState c.env with
    | some decode => decodedStrLitFn decode c s
    | none => strLitFnAux i c (s.next c i)
  else if let some n := (if (curr == 'c' || curr == 'u') &&
      (stringLiteralDecoderExt.getState c.env).isNone then strLitPrefixLength? c i else none) then
    -- A prefixed literal such as `u8"…"`: the prefix and the quote start one token.
    strLitFnAux i c (s.setPos ⟨i.byteIdx + n + 1⟩)
  else if curr == '\'' && c.getNext i != '\'' then
    charLitFnAux i c (s.next c i)
  else if curr = 'b' ∧ c.getNext i = '\"' then
    parseByteContent i c (s.setPos (c.next <| c.next i))
  else if curr.isDigit then
    numberFnAux c s
  else
    let tk := c.tokens.matchPrefix c.inputString i
    -- A token that ends inside a name, as `.field` in `r.fields`, gives way to a projection `.`.
    let prev := c.get (i.prev c.inputString)
    let tk := match tk with
      | some t =>
        if curr == '.' && (lexOptionsExt.getState c.env).dotProjection && t.length > 1
            && strataIsIdRest t.back && !c.atEnd (i + t) && strataIsIdRest (c.get (i + t))
            && i.byteIdx > 0
            && (strataIsIdRest prev && prev != '.' || isIdEndEscape prev || ")]}|".contains prev)
            && canBeginFieldName (c.getNext i) then
          c.tokens.find? "."
        else tk
      | none => tk
    identFnAux i tk c s

private def updateTokenCache (startPos : String.Pos.Raw) (s : ParserState) : ParserState :=
  -- do not cache token parsing errors, which are rare and usually fatal and thus not worth an extra field in `TokenCache`
  match s with
  | ⟨stack, lhsPrec, pos, ⟨_, catCache⟩, none, errs⟩ =>
    if stack.size == 0 then s
    else
      let tk := stack.back
      ⟨stack, lhsPrec, pos, ⟨{ startPos := startPos, stopPos := pos, token := tk }, catCache⟩, none, errs⟩
  | other => other

def tokenFn (expected : List String := []) : ParserFn := fun c s =>
  let i     := s.pos
  if c.atEnd i then
    s.mkEOIError expected
  else
    let tkc := s.cache.tokenCache
    if tkc.startPos == i then
      let s := s.pushSyntax tkc.token
      s.setPos tkc.stopPos
    else
      let s := tokenFnAux c s
      updateTokenCache i s

/--
  Parses a token and asserts the result is of the given kind.
  `desc` is used in error messages as the token kind. -/
def expectTokenFn (k : SyntaxNodeKind) (desc : String) : ParserFn := fun c s =>
  let s := tokenFn [desc] c s
  if !s.hasError && !(s.stxStack.back.isOfKind k) then s.mkUnexpectedTokenError desc else s

def satisfySymbolFn (p : String → Bool) (expected : List String) : ParserFn := fun c s => Id.run do
  let iniPos := s.pos
  let s := tokenFn expected c s
  if s.hasError then
    return s
  if let .atom _ sym := s.stxStack.back then
    if p sym then
      return s
  -- this is a very hot `mkUnexpectedTokenErrors` call, so explicitly pass `iniPos`
  s.mkUnexpectedTokenErrors expected iniPos

def symbolFnAux (sym : String) (errorMsg : String) : ParserFn :=
  satisfySymbolFn (fun s => s == sym) [errorMsg]

def symbolFn (sym : String) : ParserFn :=
  symbolFnAux sym ("'" ++ sym ++ "'")

def symbolNoAntiquot (sym : String) : Parser :=
  { info := symbolInfo sym
    fn   := symbolFn sym }

def identifier : Parser := {
  fn   := fun ctx s =>
    let s := tokenFn ["identifier"] ctx s
    if s.hasError then
      s
    else if let .ident _ _ (.str .anonymous _) _ := s.stxStack.back then
      s
    else
      s.mkUnexpectedTokenError "identifier"
  info := mkAtomicInfo "ident"
}

/--
A field name after `.`: an identifier, read without matching keyword tokens so
that a field may be spelled like a keyword.
-/
def fieldName : Parser := {
  fn   := fun c s =>
    let i := s.pos
    if !c.atEnd i && canBeginFieldName (c.get i) then
      identFnAux i none c s
    else
      let s := tokenFn ["field name"] c s
      if s.hasError then s else s.mkUnexpectedTokenError "field name"
  info := mkAtomicInfo "fieldName"
}

def numLit : Parser := {
  fn   := expectTokenFn numLitKind "numeral"
  info := mkAtomicInfo "num"
}

def byteArray : Parser := {
  fn := fun ctx s => expectTokenFn bytesLitKind "byte sequence" ctx s
  info := mkAtomicInfo "byte array"
}

def decimalLit : Parser := {
  fn   := expectTokenFn scientificLitKind "scientific number"
  info := mkAtomicInfo "scientific"
}

/-- The text of the string literal token on top of the stack, and the position it starts at. -/
private def strLitToken? (s : ParserState) : Option (String × String.Pos.Raw) :=
  match s.stxStack.back with
  | .node _ _ #[.atom info raw] => some (raw, info.getPos?.getD 0)
  | _ => none

/-- Replace the token on top of the stack with an error at `pos`. -/
private def strLitError (s : ParserState) (msg : String) (pos : String.Pos.Raw) : ParserState :=
  (s.shrinkStack (s.stackSize - 1)).mkUnexpectedErrorAt msg pos

/--
A string literal of category `Init.Str`: an unprefixed literal with Lean's escapes, whose value is
a Lean `String`.
-/
def strLit : Parser := {
  fn   := fun c s =>
    let s := expectTokenFn strLitKind "string literal" c s
    if s.hasError then s else
    match strLitToken? s with
    | some (raw, pos) =>
      if !raw.startsWith "\"" then
        strLitError s "a string literal with a prefix is not allowed here" pos
      else if (Lean.Syntax.decodeStrLit raw).isNone then
        strLitError s "invalid escape sequence in string literal" pos
      else s
    | none => s
  info := mkAtomicInfo "str"
}

/--
A string literal of category `Init.UStr`: an optional carrier prefix and the escapes of
`UStrLit.decode`, whose value is a `UStrLit`. Errors point at the offending piece.
-/
def ustrLit : Parser := {
  fn   := fun c s =>
    let s := expectTokenFn strLitKind "string literal" c s
    if s.hasError then s else
    match strLitToken? s with
    | some (raw, pos) =>
      match UStrLit.decode raw with
      | .ok _ => s
      | .error (off, msg) => strLitError s msg ⟨pos.byteIdx + off⟩
    | none => s
  info := mkAtomicInfo "str"
}

def identName (nm : QualifiedIdent) : Lean.Name :=
  Name.anonymous |>.str nm.dialect |>.str nm.name

def peekTokenAux (c : ParserContext) (s : ParserState) : ParserState × Except ParserState Syntax :=
  let iniSz  := s.stackSize
  let iniPos := s.pos
  let s      := tokenFn [] c s
  if let some _ := s.errorMsg then (s.restore iniSz iniPos, .error s)
  else
    let stx := s.stxStack.back
    (s.restore iniSz iniPos, .ok stx)

def peekToken (c : ParserContext) (s : ParserState) : ParserState × Except ParserState Syntax :=
  let tkc := s.cache.tokenCache
  if tkc.startPos == s.pos then
    (s, .ok tkc.token)
  else
    peekTokenAux c s

def indexed {α : Type} (map : TokenMap α) (c : ParserContext) (s : ParserState) (behavior : LeadingIdentBehavior) : ParserState × List α :=
  let (s, stx) := peekToken c s
  let find (n : Name) : ParserState × List α := (s,  map.getD n [])
  match stx with
  | .ok (.atom _ sym)      => find (.mkSimple sym)
  | .ok (.ident _ _ val _) =>
    match behavior with
    | .default => find identKind
    | .symbol =>
      match map.get? val with
      | some as => (s, as)
      | none    => find identKind
    | .both =>
      match map.get? val with
      | some as =>
        if val == identKind then
          (s, as)  -- avoid running the same parsers twice
        else
          match map.get? identKind with
          | some as' => (s, as ++ as')
          | _        => (s, as)
      | none    => find identKind
  | .ok (.node _ k _) => find k
  | .ok _             => (s, [])
  | .error s'         => (s', [])

def longestMatchMkResult (startSize : Nat) (s : ParserState) : ParserState :=
  if s.stackSize > startSize + 1 then s.mkNode choiceKind startSize else s

def longestMatchFnAux (left? : Option Syntax) (startSize startLhsPrec : Nat) (startPos : String.Pos.Raw) (prevPrio : Nat) (ps : List (Parser × Nat)) : ParserFn :=
  let rec parse (prevPrio : Nat) (ps : List (Parser × Nat)) :=
    match ps with
    | []    => fun _ s => longestMatchMkResult startSize s
    | p::ps => fun c s =>
      let (s, prevPrio) := longestMatchStep left? startSize startLhsPrec startPos prevPrio p.2 p.1.fn c s
      parse prevPrio ps c s
  parse prevPrio ps

def longestMatchFn (left? : Option Syntax) : List (Parser × Nat) → ParserFn
  | []    => fun _ s => s.mkError "longestMatch: empty list"
  | [p]   => fun c s => runLongestMatchParser left? s.lhsPrec p.1.fn c s
  | p::ps => fun c s =>
    let startSize := s.stackSize
    let startLhsPrec := s.lhsPrec
    let startPos  := s.pos
    let s         := runLongestMatchParser left? s.lhsPrec p.1.fn c s
    longestMatchFnAux left? startSize startLhsPrec startPos p.2 ps c s

def leadingParserAux (cat : QualifiedIdent) (tables : PrattParsingTables) (behavior : LeadingIdentBehavior) : ParserFn := fun c s => Id.run do
  let iniSz   := s.stackSize
  let (s, ps) := indexed tables.leadingTable c s behavior
  if s.hasError then
    return s
  let ps      := tables.leadingParsers ++ ps
  if ps.isEmpty then
    -- if there are no applicable parsers, consume the leading token and flag it as unexpected at this position
    let s := tokenFn [cat.fullName] c s
    if s.hasError then
      return s
    return s.mkUnexpectedTokenError cat.fullName
  let s := longestMatchFn none ps c s
  if s.stackSize == iniSz + 1 then
    s
  else
    s.setError (panic! "Unexpected stack size")

partial def trailingLoop (cat : QualifiedIdent) (tables : PrattParsingTables) (c : ParserContext) (s : ParserState) : ParserState := Id.run do
  let iniSz  := s.stackSize
  let iniPos := s.pos
  let (s, ps)       := indexed tables.trailingTable c s LeadingIdentBehavior.default
  if s.hasError then
    -- Discard token parse errors and break the trailing loop instead.
    -- The error will be flagged when the next leading position is parsed, unless the token
    -- is in fact valid there (e.g. EOI at command level, no-longer forbidden token)
    return s.restore iniSz iniPos
  if ps.isEmpty && tables.trailingParsers.isEmpty then
    return s -- no available trailing parser
  let left   := s.stxStack.back
  let s      := s.popSyntax
  let ps     := ps ++ tables.trailingParsers
  let s      := longestMatchFn left ps c s
  if s.hasError then
    -- Discard non-consuming parse errors and break the trailing loop instead, restoring `left`.
    -- This is necessary for fallback parsers like `app` that pretend to be always applicable.
    return if s.pos == iniPos then s.restore (iniSz - 1) iniPos |>.pushSyntax left else s
  trailingLoop cat tables c s

/--

  Implements a variant of Pratt's algorithm. In Pratt's algorithms tokens have a right and left binding power.
  In our implementation, parsers have precedence instead. This method selects a parser (or more, via
  `longestMatchFn`) from `leadingTable` based on the current token. Note that the unindexed `leadingParsers` parsers
  are also tried. We have the unidexed `leadingParsers` because some parsers do not have a "first token". Example:
  ```
  syntax term:51 "≤" ident "<" term "|" term : index
  ```
  Example, in principle, the set of first tokens for this parser is any token that can start a term, but this set
  is always changing. Thus, this parsing rule is stored as an unindexed leading parser at `leadingParsers`.
  After processing the leading parser, we chain with parsers from `trailingTable`/`trailingParsers` that have precedence
  at least `c.prec` where `c` is the `ParsingContext`. Recall that `c.prec` is set by `categoryParser`.

  Note that in the original Pratt's algorithm, precedences are only checked before calling trailing parsers. In our
  implementation, leading *and* trailing parsers check the precedence. We claim our algorithm is more flexible,
  modular and easier to understand.

  `antiquotParser` should be a `mkAntiquot` parser (or always fail) and is tried before all other parsers.
  It should not be added to the regular leading parsers because it would heavily
  overlap with antiquotation parsers nested inside them. -/
def prattParser (cat : QualifiedIdent) (tables : PrattParsingTables) (behavior : LeadingIdentBehavior) : ParserFn := fun c s =>
  let s := leadingParserAux cat tables behavior c s
  if s.hasError then
    s
  else
    trailingLoop cat tables c s

/-- The name under which Lean's memo table (`withCacheFn`) stores the parses of `cat`
(`Dialect.Category`); `memoCategoriesExt` holds the same names. -/
def memoName (cat : QualifiedIdent) : Name :=
  (Name.mkSimple cat.dialect).str cat.name

/--
The parser of category `cat`, from the tables in `parserExt`.

It goes through Lean's memo table (`withCacheFn`) only when `cat` is in
`memoCategoriesExt` (or the extension is `none`).

**Which categories skip the memo table.** The table pays when two parse paths reach a
category at the same position, as the alternatives of an ambiguous op do: the second path
reuses the first one's parse. A category gains nothing from it when every path that reaches
it passes through one enclosing parse that is memoized itself: the enclosing parse runs once
per position, so the inner one does too, and its entries would be written but never read.
The elaborator finds such categories from the grammar alone (`DeclState.memoCategories`):
over the open dialects, at most one argument slot reads the category, and that slot is
fixed (`DeclParser.slotCategories`): its op is leading, only literal tokens come before
it, and it is not a list. Then the category starts only right after those tokens, so it is
parsed at a position again only when its op is parsed again at the same start; that op
builds a category that is memoized or, in turn, has one fixed slot, and so on up to a
memoized category, or to a category that no slot reads (such as `Init.Command`), which is
parsed once per start. Every other category is memoized.

**An example**, an excerpt of the dialect `ParseGrowth` of
`StrataDDMTest/ParseGrowth.lean`, whose checks pin the three decisions below:
```
category E;
op atom () : E => "a";
op h1 (x : E) : E => "h " x;
op h2 (x : E) : E => "h " x;
category W;
op wrap (x : E) : W => "(" x ")";
op w (x : W) : E => "w " x;
category Suf;
op suf (x : E) : Suf => "::" x;
op g (x : E, s : Option Suf) : E => "g " x s;
```
- `W` skips the table. One slot reads it, the `x` of `w`, right after the literal `"w "`;
  so a `W` starts only right after a `w`. In `h w (h w (a))`, the ops `h1` and `h2` both
  parse the `E` that starts at the first `w`: the first of them reaches `W` at the first
  `(`, and the second finds that `E` in the memo table and never reaches `W`. So a memo
  entry for that `W` would never be read.
- `E` is memoized: many slots read it. This is what lets the second parse above stop at
  the `E`.
- `Suf` is memoized, though one slot reads it: the slot comes after the argument `x` of
  `g`, so where a `Suf` starts depends on where that `x` ends, and `g`s that start at
  different positions can reach a `Suf` at the same one (the dialect `ParseGrowthReach`, in
  the same file, has a slot of this shape: `C`, after `xs` in `dop`).

The argument holds per memo key, which includes the precedence: a memoized category parsed
at one position at two precedences parses its skipped categories once per precedence.
Skipping the table changes how often a category is parsed, not what it returns.
How many categories skip it depends on the dialect (in Core, mostly the categories of
operator names, such as `UnaryArithInt`).
`memoCategoriesExt` holds the names that `withCacheFn` uses (`memoName`), whose hashes are
stored, so a lookup does not hash the category's strings.
-/
def dynamicParser (cat : QualifiedIdent) : Parser :=
  let cacheName := memoName cat
  let body : ParserFn := fun c s =>
    let parserState := parserExt.getState c.env
    match parserState[cat]? with
    | some tables =>
      prattParser cat tables .both c s
    | none =>
      s.mkUnexpectedError s!"Unknown category {cat.fullName}"
  { fn := fun c s =>
      let memo :=
        match memoCategoriesExt.getState c.env with
        | none => true
        | some cats => cats.contains cacheName
      if memo then Lean.Parser.withCacheFn cacheName body c s
      -- Without the memo table, keep what `withCacheFn` resets before it parses. Its
      -- other step, cutting the stack below the start, is left out on purpose: no parser
      -- below reads the stack under the size it captured.
      else body c { s with lhsPrec := 0, errorMsg := none }
  }

/--
Describes the atoms in a pattern to identify left-recusive
syntax.
-/
inductive LhsRec where
/-- This atom is not left-recursive and uses the `seq` atoms. -/
| isLeading (atoms : List SyntaxDefAtom)
/--
This atom is left-recursive  The initial argument must have
precedence ≥ prec.  The remaining syntax is given.
-/
| isTrailing (minArgPrec : Nat) (remaining : List SyntaxDefAtom)
/-- Classification failed with message -/
| invalid (message : StrataFormat)
deriving Inhabited

private partial
def checkLeftRec (thisCatName : QualifiedIdent) (argDecls : ArgDecls) (as : List SyntaxDefAtom) : LhsRec :=
  match as with
  | [] =>
    .isLeading []
  | .indent _ as :: bs =>
    checkLeftRec thisCatName argDecls (as.toList ++ bs)
  | .str _ :: _ =>
    .isLeading as
  | .ident v argPrec :: rest => Id.run do
    let .isTrue lt := decideProp (v < argDecls.size)
      | return panic! "Invalid index"
    let cat := argDecls[v].kind.categoryOf
    let isListCategory := SepFormat.isParametricCategory cat.name
    if isListCategory then
      assert! cat.args.size = 1
      let c := cat.args[0]!
      if c.name == thisCatName then
        .invalid mf!"Leading symbol cannot be recursive call to {c}"
      else
        .isLeading as
    else
      let qid := cat.name
      if cat.args.size > 0 then
        panic! s!"Unknown parametric category '{eformat cat}' is not supported."
      if qid == thisCatName then
        .isTrailing (min (argPrec+1) maxPrec) rest
      else
        .isLeading as

/--
Information about a parser.
-/
structure DeclParser where
  category : QualifiedIdent
  outerPrec : Nat
  isLeading : Bool
  parser : Parser
  /-- The category of each argument slot `parser` reads, with list and `Option` wrappers
  removed, once per slot, and whether the slot is *fixed*: the op is leading, only literal
  atoms come before the slot, and the slot is not a list. -/
  slotCategories : Array (QualifiedIdent × Bool)

class ParsingContext where
  fixedParsers : Std.HashMap QualifiedIdent Parser := {}
  stringLiteralDecoder : Option StringLiteralDecoder := none

instance : Inhabited ParsingContext where
  default := {}

namespace ParsingContext

@[reducible]
def add (ctx : ParsingContext) (cat : QualifiedIdent) (p : Parser) : ParsingContext :=
  assert! cat ∉ ctx.fixedParsers
  { ctx with fixedParsers := ctx.fixedParsers.insert cat p }

/-- Parser function for given syntax category -/
def atomCatParser (ctx : ParsingContext) (cat : QualifiedIdent) : Parser :=
  if let some p := ctx.fixedParsers[cat]? then
    p
  else
    dynamicParser cat

private def sepByParser (p sep : Parser) (allowTrailingSep : Bool := false) : Parser := {
  info := sepByInfo p.info sep.info
  fn   := fun c s =>
    let s := sepByFn allowTrailingSep p.fn sep.fn c s
    if s.hasError then
      s
    else
      match s.stxStack.back with
      | .node .none k args =>
        if args.isEmpty then
          s.popSyntax.pushSyntax (.node (emptySourceInfo c s.pos) k args)
        else
          s
      | _ =>
        s
}

private def sepBy1Parser (p sep : Parser) (allowTrailingSep : Bool := false) : Parser := {
  info := sepByInfo p.info sep.info
  fn   := fun c s =>
    let s := sepByFn allowTrailingSep p.fn sep.fn c s
    if s.hasError then
      s
    else
      match s.stxStack.back with
      | .node .none _ args =>
        if args.isEmpty then
          -- Require at least one element
          s.mkError "expected at least one element"
        else
          s
      | _ =>
        s
}

def manyParser (p : Parser) : Parser := {
  info := noFirstTokenInfo p.info
  fn   := fun c s =>
    let s := manyFn p.fn c s
    if s.hasError then
      s
    else
      match s.stxStack.back with
      | .node .none k args =>
        if args.isEmpty then
          s.popSyntax.pushSyntax (.node (emptySourceInfo c s.pos) k args)
        else
          s
      | _ =>
        s
}

def many1Parser (p : Parser) : Parser := {
  info := p.info
  fn   := fun c s =>
    let s := manyFn p.fn c s
    if s.hasError then
      s
    else
      match s.stxStack.back with
      | .node .none _k args =>
        if args.isEmpty then
          s.mkError "expected at least one element"
        else
          s
      | _ =>
        s
}

/-- Helper to choose between sepByParser and sepBy1Parser based on nonempty flag -/
private def commaSepByParserHelper (nonempty : Bool) (p : Parser) : Parser :=
  if nonempty then
    sepBy1Parser p (symbolNoAntiquot ",")
  else
    sepByParser p (symbolNoAntiquot ",")

/-- Helper to choose between sepByParser and sepBy1Parser for semicolon-separated lists -/
private def semicolonSepByParserHelper (nonempty : Bool) (p : Parser) : Parser :=
  if nonempty then
    sepBy1Parser p (symbolNoAntiquot ";")
  else
    sepByParser p (symbolNoAntiquot ";")

/-- Parser function for given syntax category -/
partial def catParser (ctx : ParsingContext) (cat : SyntaxCat) (metadata : Metadata := {}) : Except SyntaxCat Parser :=
  match cat.name with
  | q`Init.CommaSepBy =>
    assert! cat.args.size = 1
    let isNonempty := q`StrataDDL.nonempty ∈ metadata
    commaSepByParserHelper isNonempty <$> catParser ctx cat.args[0]!
  | q`Init.SemicolonSepBy =>
    assert! cat.args.size = 1
    let isNonempty := q`StrataDDL.nonempty ∈ metadata
    semicolonSepByParserHelper isNonempty <$> catParser ctx cat.args[0]!
  | q`Init.SpaceSepBy | q`Init.SpacePrefixSepBy | q`Init.NewlineSepBy | q`Init.Seq =>
    assert! cat.args.size = 1
    let isNonempty := q`StrataDDL.nonempty ∈ metadata
    (if isNonempty then many1Parser else manyParser) <$> catParser ctx cat.args[0]!
  | q`Init.Option =>
    assert! cat.args.size = 1
    optionalNoAntiquot <$> catParser ctx cat.args[0]!
  | qid =>
    if cat.args.isEmpty then
      .ok (atomCatParser ctx qid)
    else
      .error cat
/--
This walks the SyntaxDefAtomParser and prepends extracted parser to state.

This is essentially a right-to-left fold and is implemented so that the parser starts with
the first symbol.
-/
private def prependSyntaxDefAtomParser (ctx : ParsingContext) (argDecls : ArgDecls) (o : SyntaxDefAtom) (r : Parser) : Parser :=
  match o with
  | .ident v prec => Id.run do
    let .isTrue lt := decideProp (v < argDecls.size)
      | return panic! s!"Invalid ident index {v} in bindings {eformat argDecls}"
    let addParser (p : Parser) :=
      let q : Parser := Lean.Parser.adaptCacheableContext ({ · with prec }) p
      q >> r
    match catParser ctx argDecls[v].kind.categoryOf argDecls[v].metadata with
    | .ok p =>
      addParser p
    | .error c =>
      panic! s!"Category '{eformat c}' is not supported."
  | .str l =>
    match SyntaxDefAtom.tokenOf? l with
    | none => r
    | some t => symbolNoAntiquot t >> r
  | .indent _ p =>
    p.attach.foldr (init := r) fun ⟨e, _⟩ r => prependSyntaxDefAtomParser ctx argDecls e r

private def liftToKind (ctx : ParsingContext) (o : List SyntaxDefAtom) (argDecls : ArgDecls) : Parser :=
  o.foldr (init := skip) (prependSyntaxDefAtomParser ctx argDecls)

/-- The category on which `catParser` calls `atomCatParser`: `cat` without its list and
`Option` wrappers. -/
private partial def baseCategory (cat : SyntaxCat) : QualifiedIdent :=
  if SepFormat.isParametricCategory cat.name then
    if h : 0 < cat.args.size then baseCategory cat.args[0] else cat.name
  else cat.name

/-- Whether `cat` is a list, possibly under `Option`. -/
private partial def isList (cat : SyntaxCat) : Bool :=
  (SepFormat.fromCategoryName? cat.name).isSome ||
    (cat.name == q`Init.Option && if h : 0 < cat.args.size then isList cat.args[0] else false)

/-- The base category of each argument slot in `atoms` of a leading op, in order, once per
slot, and whether the slot is fixed (only literal atoms before it, and not a list). -/
private partial def slotCategoriesOf (argDecls : ArgDecls) (atoms : List SyntaxDefAtom) :
    Array (QualifiedIdent × Bool) :=
  (go atoms (#[], true)).1
where
  go (atoms : List SyntaxDefAtom) (acc : Array (QualifiedIdent × Bool) × Bool) :
      Array (QualifiedIdent × Bool) × Bool :=
    atoms.foldl (init := acc) fun (slots, fixed) o =>
      match o with
      | .ident v _ =>
        if h : v < argDecls.size then
          let cat := argDecls[v].kind.categoryOf
          (slots.push (baseCategory cat, fixed && !isList cat), false)
        else (slots, false)
      | .str _ => (slots, fixed)
      | .indent _ args => go args.toList (slots, fixed)

def opSyntaxParser (ctx : ParsingContext)
                   (category : QualifiedIdent)
                   (ident : QualifiedIdent)
                   (argDecls : ArgDecls)
                   (opStx : SyntaxDef) : Except StrataFormat DeclParser := do
  let n := identName ident
  match opStx with
  | .passthrough =>
    -- Passthrough has a single `.ident 0 0` atom. Inline the
    -- `checkLeftRec` logic: if the argument's category matches the
    -- op's own category it would be trailing (left-recursive), but a
    -- single-argument trailing op is degenerate, so we reject it.
    let .isTrue lt := decideProp (0 < argDecls.size)
      | throw mf!"Passthrough syntax requires at least one argument"
    let cat := argDecls[0].kind.categoryOf
    if cat.name == category then
      throw mf!"Passthrough syntax cannot be left-recursive"
    if SepFormat.isParametricCategory cat.name then
      if h : cat.args.size = 1 then
        let c := cat.args[0]
        if c.name == category then
          throw mf!"Leading symbol cannot be recursive call to {c}"
    let p := liftToKind ctx [.ident 0 0] argDecls
    pure {
      category,
      outerPrec := maxPrec,
      isLeading := true,
      parser := node n p >> setLhsPrec maxPrec,
      slotCategories := slotCategoriesOf argDecls [.ident 0 0]
    }
  | .std atoms prec =>
    match checkLeftRec category argDecls atoms.toList with
    | .invalid mf => throw mf
    | .isTrailing minLeftPrec args =>
      if args.isEmpty then
        throw mf!"invalid atomic left recursive syntax"
      let p := liftToKind ctx args argDecls
      pure {
        category,
        outerPrec := prec,
        isLeading := false,
        -- Field projection is only parsed when the dialect lexes it.
        parser := trailingNode n prec minLeftPrec p (needsDotProjection := ident == q`Init.exprProj),
        -- The trailing loop can reach one position after left operands from several starts.
        slotCategories := (slotCategoriesOf argDecls args).map fun (cat, _) => (cat, false)
      }
    | .isLeading [] =>
      let fn (c : ParserContext) (s : ParserState) : ParserState :=
        s.pushSyntax (.atom (emptySourceInfo c s.pos) "")
      -- An empty-template op (`op else0 () : Else => ;`) has no concrete syntax; the empty
      -- atom at the current position gives its node a zero-width range there (`stampFn`),
      -- which a parent skips when it computes its end, as it skips the empty results of
      -- `optionalFn`, `sepByParser` and `manyParser`.
      pure {
        category,
        outerPrec := prec,
        isLeading := true,
        parser := node n { fn := fn } >> setLhsPrec prec,
        slotCategories := #[]
      }
    | .isLeading args =>
      let p := liftToKind ctx args argDecls
      pure {
        category,
        outerPrec := prec,
        isLeading := true,
        parser := node n p >> setLhsPrec prec,
        slotCategories := slotCategoriesOf argDecls args
      }

def fnDeclParser (ctx : ParsingContext) (dialect : DialectName) (decl : FunctionDecl) : Except StrataFormat DeclParser := do
  let ident := { dialect, name := decl.name }
  ctx.opSyntaxParser q`Init.Expr ident decl.argDecls decl.syntaxDef

def opDeclParser (ctx : ParsingContext) (dialect : DialectName) (decl : OpDecl) : Except StrataFormat DeclParser := do
  let cat := decl.category
  let ident := { dialect, name := decl.name }
  ctx.opSyntaxParser cat ident decl.argDecls decl.syntaxDef

def mkDialectParsers (ctx : ParsingContext) (d : Dialect) : Except StrataFormat (Array DeclParser) := do
  let dialect := d.name
  let addParser (a : Array DeclParser) (decl : Decl) : Except StrataFormat (Array DeclParser) :=
        match decl with
        -- Types and syncats are not stored in parset state.
        | .type _ | .syncat _ | .metadata _ => pure a
        | .function decl => return a.push (← ctx.fnDeclParser dialect decl)
        | .op decl => return a.push (← ctx.opDeclParser dialect decl)
  d.declarations.foldlM (init := #[]) addParser

end ParsingContext

private structure ParserState where
  -- Dynamic parser categories
  categoryMap : PrattParsingTableMap := {}
  deriving Inhabited

def runCatParser (tokenTable : TokenTable)
                 (parsingTableMap : PrattParsingTableMap)
                 (leanEnv : Lean.Environment)
                 (inputContext : InputContext)
                 (pos stopPos : String.Pos.Raw) (cat : QualifiedIdent)
                 (stringLiteralDecoder : Option StringLiteralDecoder := none)
                 (memoCategories : Option (Std.HashSet Name) := none)
                 (lexOptions : LexOptions := {}) :
                 Lean.Parser.ParserState :=
  let leanEnv := parserExt.modifyState leanEnv (fun _ => parsingTableMap)
  let leanEnv := memoCategoriesExt.modifyState leanEnv (fun _ => memoCategories)
  let leanEnv := stringLiteralDecoderExt.modifyState leanEnv (fun _ => stringLiteralDecoder)
  let leanEnv := lexOptionsExt.modifyState leanEnv (fun _ => lexOptions)
  let pmc : ParserModuleContext := { env := leanEnv, options := {} }
  let leanParserState : Lean.Parser.ParserState := {
    pos      := pos
    cache    := {
        tokenCache := { startPos := stopPos + ' ' }
        parserCache := {}
    }
  }
  let p := dynamicParser cat
  let f := andthenFn whitespace p.fn
  f.run inputContext pmc tokenTable leanParserState

end StrataDDM.Parser
