import Lake
open Lake DSL

package «zero-flux-energy-law» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib «NavierStokesSelfContained» where
  roots := #[`NavierStokesSelfContained]
