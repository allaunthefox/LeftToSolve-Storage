import Lake
open Lake DSL

package «LaverScalingEngine» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

lean_lib «LaverScalingEngine» where

@[default_target]
lean_exe «paranoid_replay» where
  root := `ParanoidReplay
  supportInterpreter := true
