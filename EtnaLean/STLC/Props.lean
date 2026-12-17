import EtnaLean.STLC.Base
/-!
# ETNA STLC: the properties of one variant, as a record
-/

namespace STLC

structure Props where
  SinglePreserve : Expr → Option Bool
  MultiPreserve : Expr → Option Bool

end STLC
