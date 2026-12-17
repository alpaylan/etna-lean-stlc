import EtnaLean.Prop
import EtnaLean.STLC.Props
import EtnaLean.STLC.SpecLib
import EtnaLean.STLC.Variants.Sb_subst_abs_no_shift
-- STLC/Spec.lean over STLC.Sb_subst_abs_no_shift (instead of STLC.Impl), in namespace STLC.SpecSb_subst_abs_no_shift; kept for the proofs.
set_option linter.unusedVariables false
/-!
# ETNA STLC: the properties

Port of `etna-rocq-stlc/Src/Spec.v` (`SinglePreserve` and `MultiPreserve`, 40 steps).
-/

namespace STLC.SpecSb_subst_abs_no_shift
open STLC Typ Expr STLC.SpecLib STLC.Sb_subst_abs_no_shift Etna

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

end STLC.SpecSb_subst_abs_no_shift
