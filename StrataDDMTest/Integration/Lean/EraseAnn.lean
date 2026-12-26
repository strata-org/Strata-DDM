/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean

/-!
Tests for `StrataDDM.gen.eraseAnn`: `#strata_gen` generates, for every category, a total `mapAnn` and `erase`, and no
`BEq`. Two parses of one term at different positions differ and erase to the same term;
`mapAnn id` is the identity and erasing forgets a `mapAnn`, proved for `Tree`. Then the edge cases (builtin
categories, leaf types, deeper nesting, a mutual group, binder names), name clashes, and the option off.
`EraseAnn/Public.lean` and `EraseAnn/Import.lean` cover the use from another module.
-/

-- The `strata_gen_decreasing` tactic and its elaborator are declared in `StrataDDM`, not at the root.
/-- info: StrataDDM.evalStrataGenDecreasing : Lean.Elab.Tactic.Tactic -/
#guard_msgs in #check StrataDDM.evalStrataGenDecreasing
/-- error: Unknown identifier `evalStrataGenDecreasing` -/
#guard_msgs in #check evalStrataGenDecreasing

namespace StrataDDM.EraseAnnTests

#dialect
dialect EraseAnnTest;
category Tree;
category Leaf;
op leaf (n : Num, tag : Option Str) : Leaf => "leaf " n tag;
op node (name : Ident, kids : CommaSepBy Tree, first : Option Tree) : Tree => "node " name "(" kids ")" first;
op tip (l : Leaf) : Tree => "tip " l;
op top (t : Tree, ts : Seq Leaf) : Command => "top " t ts ";\n";
#end

set_option StrataDDM.gen.eraseAnn true in
#strata_gen EraseAnnTest

open StrataDDM

-- `mapAnn` is total: it uses no `sorry` and is not `partial`.
/--
info: '_private.StrataDDMTest.Integration.Lean.EraseAnn.0.StrataDDM.EraseAnnTests.Tree.mapAnn' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tree.mapAnn

/-- info: StrataDDM.EraseAnnTests.Tree.erase {α : Type} : Tree α → Tree Unit -/
#guard_msgs in
#check Tree.erase

-- `mapAnn` reduces by its equations, so it can be reasoned about.
example (n : Nat) :
    Leaf.mapAnn (· + 1) (.leaf 1 ⟨2, n⟩ ⟨3, none⟩) = .leaf 2 ⟨3, n⟩ ⟨4, none⟩ := by
  simp [Leaf.mapAnn]

/-! Lemmas about `mapAnn`, proved from its equations and its functional induction principle. -/

/-- `mapAnn id` gives back the same `Leaf`. -/
private theorem Leaf.mapAnn_id {α : Type} (l : Leaf α) : l.mapAnn id = l := by
  rcases l with ⟨_, ⟨_, _⟩, ⟨_, _ | _⟩⟩ <;> simp [Leaf.mapAnn]

/-- Mapping a `Leaf` with `f` and then with `g` is mapping it once with `g ∘ f`. -/
private theorem Leaf.mapAnn_comp {α β γ : Type} (f : α → β) (g : β → γ) (l : Leaf α) :
    (l.mapAnn f).mapAnn g = l.mapAnn (g ∘ f) := by
  rcases l with ⟨_, ⟨_, _⟩, ⟨_, _ | _⟩⟩ <;> simp [Leaf.mapAnn]

/-- `mapAnn id` gives back the same term. -/
private theorem Tree.mapAnn_id {α : Type} (t : Tree α) : t.mapAnn id = t := by
  induction t using Tree.mapAnn.induct with
  | case1 _ _ _ _ kids _ first ih1 ih2 =>
    rw [Tree.mapAnn.eq_1]
    cases first <;> simp_all
  | case2 => simp [Tree.mapAnn.eq_2, Leaf.mapAnn_id]

/-- `mapAnn` keeps everything but the annotations, so erasing forgets it. -/
private theorem Tree.erase_mapAnn {α β : Type} (f : α → β) (t : Tree α) : (t.mapAnn f).erase = t.erase := by
  unfold Tree.erase
  induction t using Tree.mapAnn.induct with
  | case1 _ _ _ _ kids _ first ih1 ih2 =>
    simp only [Tree.mapAnn.eq_1]
    cases first <;> simp_all [Array.map_attach_eq_pmap, Array.pmap_map]
  | case2 => simp [Tree.mapAnn.eq_2, Leaf.mapAnn_comp, Function.comp_def]

def first := #strata
program EraseAnnTest;
top node a(tip leaf 1 "x", node b() tip leaf 2) leaf 3;
#end

def second := #strata
program EraseAnnTest;
top   node a( tip leaf 1 "x" ,  node b ( ) tip leaf 2 )   leaf 3 ;
#end

-- `first` with another string, and with one child fewer.
def third := #strata
program EraseAnnTest;
top node a(tip leaf 1 "y", node b() tip leaf 2) leaf 3;
#end

def fourth := #strata
program EraseAnnTest;
top node a(tip leaf 1 "x") leaf 3;
#end

/-- The one command of a parsed program, as the generated `ofAst` reads it. -/
def command (p : Program) : Command SourceRange :=
  match p.commands with
  | #[op] => match Command.ofAst op with
    | .ok c => c
    | .error _ => default
  | _ => default

/-- Whether two commands print the same once erased. -/
def sameErased (a b : Command SourceRange) : Bool := toString (repr a.erase) == toString (repr b.erase)

-- The two parses differ in their source positions and erase to the same term.
#guard toString (repr (command first.program)) != toString (repr (command second.program))
#guard sameErased (command first.program) (command second.program)
-- A different string, and a different number of children, erase to different terms.
#guard !sameErased (command first.program) (command third.program)
#guard !sameErased (command first.program) (command fourth.program)

-- The option generates no equality: the generated types get no `BEq`, at `Unit` or otherwise.
/--
error: failed to synthesize instance of type class
  BEq (Tree Unit)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in example : BEq (Tree Unit) := inferInstance
/--
error: failed to synthesize instance of type class
  BEq (Leaf Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in example : BEq (Leaf Nat) := inferInstance
/-- error: Unknown constant `_private.StrataDDMTest.Integration.Lean.EraseAnn.0.StrataDDM.EraseAnnTests.Tree.beq` -/
#guard_msgs in #check @Tree.beq

/-- The term both programs hold, built with the generated constructors, annotated with `()`. -/
def expected : Command Unit :=
  let leaf (n : Nat) (tag : Option String) : Leaf Unit := .leaf () ⟨(), n⟩ ⟨(), tag.map (⟨(), ·⟩)⟩
  .top ()
    (.node () ⟨(), "a"⟩ ⟨(), #[.tip () (leaf 1 (some "x")), .node () ⟨(), "b"⟩ ⟨(), #[]⟩ ⟨(), some (.tip () (leaf 2 none))⟩]⟩
      ⟨(), none⟩)
    ⟨(), #[leaf 3 none]⟩

#guard toString (repr (command first.program).erase) == toString (repr expected)

end StrataDDM.EraseAnnTests

/-!
Edge cases: the builtin `Expr`, `Type` and `TypeP` categories, `@[unwrap]` arguments, `Decimal`, `ByteArray`, `Bool`
and `UStr` leaves, `Option (Seq _)`, `Seq (Option _)` and deeper nesting, a category with no constructors, and a
mutual group of three categories (`A`, `B`, `C`).

Each test term is `sample g`, whose annotations are `g` applied to distinct numbers, and whose other fields (names,
literals, `@[unwrap]` numbers, `bvar` and `fvar` indices) do not depend on `g`. So `(sample id).mapAnn h` must be
`sample h`: every annotation is mapped, and nothing else changes.
-/

namespace StrataDDM.EraseAnnCases

#dialect
dialect EraseAnnCases;

category Binding;
@[declare(name, tp)]
op mkBinding (name : Ident, tp : TypeP) : Binding => @[prec(40)] name ":" tp;

category Bindings;
@[scope(bindings)]
op mkBindings (bindings : CommaSepBy Binding) : Bindings => "(" bindings ")";

type bool;
fn trueExpr : bool => "true";
fn and (x : bool, y : bool) : bool => x " && " y;
fn lambda (tp : Type, b : Bindings, @[scope(b)] res : tp) : fnOf(b, tp) => "fun " b " => " res;
type set (a : Type);

// `A`, `B` and `C` are one mutual group.
category A;
category B;
category C;
op a1 (b : Seq B, @[unwrap] d : Num) : A => "a1 " b d;
op a2 (@[unwrap] n : Num, x : Decimal, y : ByteArray, z : Bool) : A => "a2 " n x y z;
op b1 (c : Option C, e : bool) : B => "b1 " c e;
op c1 (a : CommaSepBy A) : C => "c1 " a;
op c2 (a : SpaceSepBy (Option A)) : C => "c2 " a;
op c3 (a : Option (CommaSepBy C)) : C => "c3 " a;
op c4 (a : Option (Option (Seq (Option C)))) : C => "c4 " a;
op c5 (tp : Type, t : TypeP) : C => "c5 " tp t;
op a3 (s : UStr) : A => "a3 " s;
// No constructors.
category Empty;
op c6 (e : Option Empty) : C => "c6 " e;
op exprCmd (e : Expr) : Command => "expr " e ";";
#end

set_option StrataDDM.gen.eraseAnn true in
#strata_gen EraseAnnCases

open StrataDDM

-- Total over the mutual group and the builtins.
/--
info: '_private.StrataDDMTest.Integration.Lean.EraseAnn.0.StrataDDM.EraseAnnCases.C.mapAnn' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms C.mapAnn

/--
info: '_private.StrataDDMTest.Integration.Lean.EraseAnn.0.StrataDDM.EraseAnnCases.TypeP.mapAnn' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms TypeP.mapAnn

/-- A type with a `fvar` (with arguments), a `bvar`, an arrow, a `tvar` and a declared type. -/
def ty {β : Type} (g : Nat → β) : EraseAnnCasesType β :=
  .fvar (g 2000) 7 #[.bvar (g 2001) 1, .arrow (g 2002) (.tvar (g 2003) "a") (.set (g 2004) (.bool (g 2005)))]

/-- An expression with a binder over both `TypeP` constructors, an application, a `fvar` and a `bvar`. -/
def expr {β : Type} (g : Nat → β) : Expr β :=
  .lambda (g 2010) (ty g)
    (.mkBindings (g 2011) ⟨g 2012, #[.mkBinding (g 2013) ⟨g 2014, "x"⟩ (.expr (ty g)),
      .mkBinding (g 2016) ⟨g 2017, "y"⟩ (.type (g 2018))]⟩)
    (.app (g 2019) (.fvar (g 2020) 3) (.bvar (g 2021) 4))

/-- The `Decimal`, `ByteArray` and `Bool` leaves, and an `@[unwrap]` number. -/
def a2 {β : Type} (g : Nat → β) (k : Nat) (b : Bool) : A β :=
  .a2 (g k) 6 ⟨g (k + 1), ⟨15, -1⟩⟩ ⟨g (k + 2), ⟨#[1, 2]⟩⟩ ⟨g (k + 3), b⟩

def sample {β : Type} (g : Nat → β) : C β :=
  -- `Seq (Option A)`.
  let inner : C β := .c2 (g 1055) ⟨g 1056, #[⟨g 1057, none⟩, ⟨g 1058, some (a2 g 1059 false)⟩]⟩
  -- `Option (Seq C)`.
  let c3 : C β := .c3 (g 1052) ⟨g 1053, some ⟨g 1054, #[inner]⟩⟩
  let bs : Array (B β) := #[
    .b1 (g 1009) ⟨g 1010, some (.c5 (g 1030) (ty g) (.type (g 1031)))⟩ (expr g),
    .b1 (g 1040) ⟨g 1041, none⟩ (.and (g 1042) (.trueExpr (g 1043)) (.trueExpr (g 1044)))]
  let c1 : C β := .c1 (g 1005) ⟨g 1006, #[.a1 (g 1007) ⟨g 1008, bs⟩ 5, a2 g 1014 true]⟩
  -- `Option (Option (Seq (Option C)))`.
  .c4 (g 1000) ⟨g 1001, some ⟨g 1002, some ⟨g 1003, #[⟨g 1004, some c1⟩, ⟨g 1050, none⟩, ⟨g 1051, some c3⟩]⟩⟩⟩

#guard toString (repr ((sample id).mapAnn (· + 1000000))) == toString (repr (sample (· + 1000000)))
#guard toString (repr (sample id).erase) == toString (repr (sample fun _ => ()))
-- `mapAnn id` gives back the same term, and erasing forgets a `mapAnn`.
#guard toString (repr ((sample id).mapAnn id)) == toString (repr (sample id))
#guard toString (repr ((sample id).mapAnn (· * 3)).erase) == toString (repr (sample id).erase)
-- The same on the builtins on their own.
#guard toString (repr ((expr id).mapAnn (· + 1))) == toString (repr (expr (· + 1)))
#guard toString (repr ((ty id).mapAnn (· + 1))) == toString (repr (ty (· + 1)))
#guard toString (repr ((TypeP.expr (ty id)).mapAnn (· + 1))) == toString (repr (TypeP.expr (ty (· + 1))))
#guard toString (repr ((TypeP.type 5).mapAnn (· + 1))) == toString (repr (TypeP.type 6))

-- The test is not vacuous: `sample` prints its annotations.
#guard ((toString (repr (sample id))).splitOn "2021").length > 1

def lambdas := #strata
program EraseAnnCases;
expr fun (x : bool) => x;
expr fun (y : bool) => y;
expr   fun (x : bool) =>   x;
#end

def lam (i : Nat) : Expr SourceRange :=
  match Command.ofAst lambdas.commands[i]! with
  | .ok (.exprCmd _ e) => e
  | _ => default

-- Erasing keeps binder names: `erase` does not identify alpha-equivalent terms.
#guard toString (repr (lam 0).erase) != toString (repr (lam 1).erase)
#guard toString (repr (lam 0).erase) == toString (repr (lam 2).erase)

end StrataDDM.EraseAnnCases

/-! An op named `mapAnn` or `erase` is a constructor of that name, so the functions take fresh names. -/

namespace StrataDDM.EraseAnnClash

#dialect
dialect EraseAnnClash;
category Box;
op mapAnn (n : Num) : Box => "mapAnn " n;
op erase (b : Box) : Box => "erase " b;
#end

set_option StrataDDM.gen.eraseAnn true in
#strata_gen EraseAnnClash

/-- info: @Box.mapAnn : {α : Type} → α → Ann Nat α → Box α -/
#guard_msgs in
#check @Box.mapAnn

/-- info: @Box.mapAnn_1 : {α β : Type} → (α → β) → Box α → Box β -/
#guard_msgs in
#check @Box.mapAnn_1

/-- info: @Box.erase_1 : {α : Type} → Box α → Box Unit -/
#guard_msgs in
#check @Box.erase_1

#guard toString (repr (Box.erase (1 : Nat) (.mapAnn 2 ⟨3, 4⟩)).erase_1) ==
  toString (repr (Box.erase () (.mapAnn () ⟨(), 4⟩)))

end StrataDDM.EraseAnnClash

/-! Without the option, nothing is generated. -/

namespace StrataDDM.EraseAnnOff

#dialect
dialect EraseAnnOff;
category K;
op a : K => "a";
#end

#strata_gen EraseAnnOff

/-- error: Unknown constant `_private.StrataDDMTest.Integration.Lean.EraseAnn.0.StrataDDM.EraseAnnOff.K.mapAnn` -/
#guard_msgs in #check @K.mapAnn
/-- error: Unknown constant `_private.StrataDDMTest.Integration.Lean.EraseAnn.0.StrataDDM.EraseAnnOff.K.erase` -/
#guard_msgs in #check @K.erase
/--
error: failed to synthesize instance of type class
  BEq (K Unit)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in example : BEq (K Unit) := inferInstance

end StrataDDM.EraseAnnOff
