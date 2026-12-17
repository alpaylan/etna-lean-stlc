import EtnaLean.STLC.Spec
import EtnaLean.STLC.Strategies
/-!
# ETNA STLC: the workload, for the runner

The workload has one variant, `active`: the code currently active in `Impl.lean`. The correct code
is active by default; `marauders set <mutant>` (or etna-cli, before it builds) activates a mutant.
-/

namespace STLC

def workload : Etna.Workload where
  name := "STLC"
  variants := ["active"]
  strategies := Strategies.strategies.map (·.name)
  tests v s := do
    if v != "active" then none
    let st ← Strategies.strategies.find? (·.name == s)
    pure (Strategies.tests st Spec.props)

end STLC
