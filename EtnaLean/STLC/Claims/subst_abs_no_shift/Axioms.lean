import EtnaLean.STLC.Claims.subst_abs_no_shift.Claims
/-!
# Axioms of the STLC/subst_abs_no_shift claims

Each must be a subset of `{propext, Classical.choice, Quot.sound}`. Check with
`lake env lean EtnaLean/STLC/Claims/subst_abs_no_shift/Axioms.lean` (not part of the `EtnaLean`
build).
-/

-- BS and non-vacuity of b
#print axioms STLC.Claims.subst_abs_no_shift.bug_sound
#print axioms STLC.Claims.subst_abs_no_shift.b_nonvacuous
-- FC
#print axioms STLC.Claims.subst_abs_no_shift.fix_correct
-- FS (refuted)
#print axioms STLC.Claims.subst_abs_no_shift.fix_sound_refuted
-- FS quantified: factoring, exact single-redex footprint, pure sound footprint, F vs b, impossibilities
#print axioms STLC.Claims.subst_abs_no_shift.prop_SinglePreserve_Sb_factors
#print axioms STLC.Claims.subst_abs_no_shift.prop_SinglePreserve_Sf_factors
#print axioms STLC.Claims.subst_abs_no_shift.P_iff_Pf_of_alphaOpt_eq
#print axioms STLC.Claims.subst_abs_no_shift.Sb_substTop_eq_Sf_substTop_iff
#print axioms STLC.Claims.subst_abs_no_shift.footprint_sound_bugFree
#print axioms STLC.Claims.subst_abs_no_shift.member_imp_pstep_ne
#print axioms STLC.Claims.subst_abs_no_shift.incompleteness_witness
#print axioms STLC.Claims.subst_abs_no_shift.collateral_witness
#print axioms STLC.Claims.subst_abs_no_shift.no_projection_on_not_member
#print axioms STLC.Claims.subst_abs_no_shift.no_refinement
#print axioms STLC.Claims.subst_abs_no_shift.erasure_witness
#print axioms STLC.Claims.subst_abs_no_shift.double_bug_cancel_witness
