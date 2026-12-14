/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Lean.Data.Options

/-!
The options of `#strata_gen`, set with `set_option` around the command.
-/

/-- Opt-in: `#strata_gen` also generates `T.mapAnn` and `T.erase` for each category. -/
public register_option StrataDDM.gen.eraseAnn : Bool := {
  defValue := false
  descr := "`#strata_gen` also generates, for each category type `T`, functions over its annotations: a total \
    `T.mapAnn (f : α → β) : T α → T β` that maps every annotation, and `T.erase : T α → T Unit`."
}
