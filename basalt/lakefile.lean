import Lake
open Lake DSL

package «etna-lean-stlc-basalt» where

require «etna-lean-stlc» from ".."

require basalt from git "https://github.com/hgoldstein95/basalt" @ "ffca97ec79534b2f75b50058cfb8655a24416920"

/-- The STLC workload's properties under Basalt generators (`BasaltStlc.Gen`, `BasaltStlc.Props`). -/
@[default_target] lean_lib BasaltStlc where
  roots := #[`BasaltStlc.Gen, `BasaltStlc.Props]

/-- `lake exe etna_basalt STLC active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna_basalt where
  root := `BasaltStlc.Main
