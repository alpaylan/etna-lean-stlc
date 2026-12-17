import EtnaLean.Prop
import EtnaLean.STLC.Props
import EtnaLean.STLC.SpecLib
import EtnaLean.STLC.Variants.Sb_shift_var_leq
-- STLC/Spec.lean over STLC.Sb_shift_var_leq (instead of STLC.Impl), in namespace STLC.SpecSb_shift_var_leq; kept for the proofs.
set_option linter.unusedVariables false
/-!
# ETNA STLC: the properties

Port of `etna-rocq-stlc/Src/Spec.v` (`SinglePreserve` and `MultiPreserve`, 40 steps).
-/

namespace STLC.SpecSb_shift_var_leq
open STLC Typ Expr STLC.SpecLib STLC.Sb_shift_var_leq Etna

def prop_SinglePreserve (e : Expr) : Option Bool :=
  match mt e with
  | none => none
  | some t' => some (mtypeCheck (pstep e) t')

def prop_MultiPreserve (e : Expr) : Option Bool :=
  match mt e with
  | none => none
  | some t' => some (mtypeCheck (multistep 40 pstep e) t')

/-- The variant's properties, for the runner and the strategies. -/
def props : Props where
  SinglePreserve := prop_SinglePreserve
  MultiPreserve := prop_MultiPreserve

end STLC.SpecSb_shift_var_leq
