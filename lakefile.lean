import Lake
open Lake DSL

package «etna-lean-stlc» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "f72e65236e8881ec5813c2615525ee85e03bdfa0"

/-- The STLC workload: shared declarations, the implementation with its mutants (marauders
variations), the properties, the strategies, and the runner's workload value. -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.STLC.Base, `EtnaLean.STLC.Impl, `EtnaLean.STLC.Props,
    `EtnaLean.STLC.SpecLib, `EtnaLean.STLC.Spec, `EtnaLean.STLC.Strategies,
    `EtnaLean.STLC.Registry]

/-- The ETNA runner: `lake exe etna STLC active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main
