/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDMTest.Integration.Lean.EraseAnn.Public

/-!
`mapAnn` and `erase` generated in another module, used here. `mapAnn` and `erase` unfold: they are exposed.

`Leaf` does not recurse, so its `mapAnn` is a plain `match` and reduces by `rfl`. `Tree` recurses, so its `mapAnn`
is defined by well-founded recursion: it does not reduce by `rfl` or `decide`, and in this module `simp [Tree.mapAnn]`
only unfolds it to `WellFounded.fix`. Its equations, one per constructor, are derived in the defining module and
rewrite it here. (`decide` does not apply to either: the generated types have no `DecidableEq`.)
-/

namespace EraseAnnPublicD

-- Not recursive: `rfl` and `simp` unfold it.
example : Leaf.mapAnn (· + 1) (.leaf (1 : Nat) ⟨2, 3⟩ ⟨4, none⟩) = .leaf 2 ⟨3, 3⟩ ⟨5, none⟩ := rfl
example : (Leaf.leaf (1 : Nat) ⟨2, 3⟩ ⟨4, some ⟨5, "x"⟩⟩).erase = .leaf () ⟨(), 3⟩ ⟨(), some ⟨(), "x"⟩⟩ := rfl
example : (Leaf.leaf (1 : Nat) ⟨2, 3⟩ ⟨4, none⟩).erase = .leaf () ⟨(), 3⟩ ⟨(), none⟩ := by
  simp [Leaf.erase, Leaf.mapAnn]

-- Recursive: its equations, `Tree.mapAnn.eq_1` (`node`) and `Tree.mapAnn.eq_2` (`tip`), rewrite it.
example : Tree.mapAnn (· + 1) (.node (1 : Nat) ⟨2, #[]⟩) = .node 2 ⟨3, #[]⟩ := by
  simp [Tree.mapAnn.eq_1]
example : Tree.mapAnn (· + 1)
      (.node (1 : Nat) ⟨2, #[.tip 3 (.leaf 4 ⟨5, 6⟩ ⟨7, none⟩) ⟨8, some (.node 9 ⟨10, #[]⟩)⟩]⟩) =
    .node 2 ⟨3, #[.tip 4 (.leaf 5 ⟨6, 6⟩ ⟨8, none⟩) ⟨9, some (.node 10 ⟨11, #[]⟩)⟩]⟩ := by
  simp [Tree.mapAnn.eq_1, Tree.mapAnn.eq_2, Leaf.mapAnn]
example : (Tree.node (1 : Nat) ⟨2, #[]⟩).erase = .node () ⟨(), #[]⟩ := by
  simp [Tree.erase, Tree.mapAnn.eq_1]
example : Tree.mapAnn (· + 1) (.node (1 : Nat) ⟨2, #[]⟩) = .node 2 ⟨3, #[]⟩ := by
  rw [Tree.mapAnn.eq_def]; simp

end EraseAnnPublicD
