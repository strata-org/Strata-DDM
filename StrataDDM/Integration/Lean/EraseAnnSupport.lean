/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.Tactic.Assert

/-!
Support for the code `#strata_gen` generates under `StrataDDM.gen.eraseAnn`: `T.mapAnn` and `T.erase` (`mapAnn` to
`Unit`). Only `mapAnn` needs support: `erase` is `mapAnn`.

The generated types nest their recursion inside `Ann`, `Option` and `Array`, so `mapAnn` recurses through
`Option.attach` and `Array.attach` and is defined by well-founded recursion on `sizeOf`. `strata_gen_decreasing`
proves its recursive calls decrease: each recursive argument is a member of an option or array, possibly through
several levels, in the constructor being matched.
-/

namespace StrataDDM

public section

/-- The value in an option is smaller than the option: if `a ∈ o`, then `sizeOf a < sizeOf o`. -/
theorem Option.sizeOf_lt_of_mem {α : Type _} [SizeOf α] {a : α} {o : Option α} (h : a ∈ o) :
    sizeOf a < sizeOf o := by
  cases o <;> simp_all

/-- The value in a `some` is smaller than the option: if `o = some a`, then `sizeOf a < sizeOf o`. This is the form
`simp_wf` gives a membership `a ∈ o` in. -/
theorem Option.sizeOf_lt_of_eq_some {α : Type _} [SizeOf α] {a : α} {o : Option α} (h : o = some a) :
    sizeOf a < sizeOf o := by
  subst h; simp

end

/-- Proves a recursive call of a generated `mapAnn` decreases: for every hypothesis that a value is a member of an
array or a list, or is the value of an option (`o = some a`, as `simp_wf` states `a ∈ o`), adds that its size is
smaller, then simplifies those facts and the goal with `simp` and closes it with `omega`. -/
syntax (name := strataGenDecreasing) "strata_gen_decreasing" : tactic

public meta section

open Lean Elab Tactic Meta in
@[tactic strataGenDecreasing]
def evalStrataGenDecreasing : Tactic := fun _ => do
  evalTactic (← `(tactic| simp_wf))
  if (← getUnsolvedGoals).isEmpty then return
  let sizeHyps ← withMainContext do
    let mut sizeHyps : Array Ident := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      -- Only the membership hypotheses that `attach` introduces give a size fact.
      let ty ← instantiateMVars d.type
      let lems :=
        if ty.isAppOfArity ``Membership.mem 5 then
          [``Array.sizeOf_lt_of_mem, ``List.sizeOf_lt_of_mem, ``StrataDDM.Option.sizeOf_lt_of_mem]
        else if ty.isAppOfArity ``Eq 3 && ty.appArg!.isAppOfArity ``Option.some 2 then
          [``StrataDDM.Option.sizeOf_lt_of_eq_some]
        else []
      for lem in lems do
        let some pf ← try some <$> mkAppM lem #[d.toExpr] catch _ => pure none
          | continue
        let ty ← inferType pf
        let h := Name.mkSimple s!"h_size_{sizeHyps.size}"
        liftMetaTactic fun g => do
          let (_, g') ← (← g.assert h ty pf).intro1P
          pure [g']
        sizeHyps := sizeHyps.push (mkIdent h)
        break
    pure sizeHyps
  evalTactic (← `(tactic| ((try simp at $sizeHyps:ident* ⊢) <;> omega)))

end

end StrataDDM
