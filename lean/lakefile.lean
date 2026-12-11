import Lake
open Lake DSL

package «stiffness» where
  leanOptions := #[
    ⟨`linter.unusedSectionVars, false⟩,
    ⟨`linter.unusedSimpArgs, false⟩
  ]

@[default_target]
lean_lib «Stiffness» where
