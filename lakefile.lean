import Lake
open Lake DSL

package «etna-lean-stlc» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "2b07cafe303a10f11518c58ab7f6f67503208d73"

/-- The STLC workload: shared declarations, the implementation with its mutants (marauders
variations), the properties, the strategies, and the runner's workload value. -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.STLC.Base, `EtnaLean.STLC.Impl, `EtnaLean.STLC.Props,
    `EtnaLean.STLC.SpecLib, `EtnaLean.STLC.Spec, `EtnaLean.STLC.Strategies,
    `EtnaLean.STLC.Registry]

/-- The ETNA runner: `lake exe etna STLC active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main
