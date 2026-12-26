/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataDDM.Integration.Lean

/-!
`mapAnn` and `erase` generated in a `public section`, for `EraseAnn/Import.lean` to use from another module.
-/

public section

namespace EraseAnnPublicD

#dialect
dialect EraseAnnPublic;

// Not recursive: `mapAnn` is a plain `match`.
category Leaf;
op leaf (n : Num, tag : Option Str) : Leaf => "leaf " n tag;

// Recursive through `Seq` and `Option`: `mapAnn` is defined by well-founded recursion.
category Tree;
op node (kids : Seq Tree) : Tree => "node " kids;
op tip (l : Leaf, extra : Option Tree) : Tree => "tip " l extra;

#end

set_option StrataDDM.gen.eraseAnn true in
#strata_gen EraseAnnPublic

end EraseAnnPublicD

end
