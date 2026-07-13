import Lake
open Lake DSL

require VersoBlueprint from "../../verso-blueprint"

package RSKBlueprint where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib RSKBlueprint where

lean_exe «blueprint-gen» where
  root := `RSKBlueprintMain
