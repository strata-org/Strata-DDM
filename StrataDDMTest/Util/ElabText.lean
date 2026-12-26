/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataDDM.Integration.Lean

/-! Elaborating program text in tests with the dialects of the current environment. -/

meta section
public section

namespace StrataDDM.Test

open StrataDDM

/-- Elaborates `text` with the dialects loaded in the current environment. -/
def elabText (text : String) : Lean.CoreM (Except (Array Lean.Message) Program) := do
  let env ← Lean.getEnv
  let input : Lean.Parser.InputContext :=
    { inputString := text, fileName := "<input>", fileMap := .ofString text }
  return Elab.elabProgram (dialectExt.getState env).loaded env input

/-- Whether `text` elaborates to the commands of `p`, source positions aside. -/
def elabsTo (text : String) (p : Program) : Lean.CoreM Bool := do
  match ← elabText text with
  | .error _ => return false
  | .ok q =>
    let erase (p : Program) := p.commands.map (·.mapAnn fun _ => ())
    return erase q == erase p

end StrataDDM.Test

end
end
