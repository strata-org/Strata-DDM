/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataDDM.AST
public import Lean.Parser.Basic

namespace StrataDDM

open Lean

public abbrev PrattParsingTableMap := Std.HashMap QualifiedIdent Parser.PrattParsingTables

public initialize parserExt : EnvExtension PrattParsingTableMap ←
  registerEnvExtension (pure {})

/-- The categories whose parses go through Lean's memo table, by name (`Dialect.Category`);
`none` memoizes every category. -/
public initialize memoCategoriesExt : EnvExtension (Option (Std.HashSet Name)) ←
  registerEnvExtension (pure none)

end StrataDDM
