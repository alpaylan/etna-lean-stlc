import EtnaLean.STLC.Claims.subst_abs_no_incr.Claims
/-!
# Axioms of the STLC / `subst_abs_no_incr` claims

Each must be a subset of `{propext, Classical.choice, Quot.sound}`. Check with
`lake env lean EtnaLean/STLC/Claims/subst_abs_no_incr/Axioms.lean` via `crun.py`.
-/

-- BS (proved)
#print axioms STLC.Claims.subst_abs_no_incr.bug_sound
-- FC (proved) and non-vacuity of b
#print axioms STLC.Claims.subst_abs_no_incr.fix_correct
#print axioms STLC.Claims.subst_abs_no_incr.member_nonvacuous
-- FS (refuted)
#print axioms STLC.Claims.subst_abs_no_incr.fix_sound_refuted
-- FS quantified: projection alpha + factoring + safe subset + impossibility on ¬member
#print axioms STLC.Claims.subst_abs_no_incr.single_factors
#print axioms STLC.Claims.subst_abs_no_incr.P_iff_Pf_of_alpha_eq
#print axioms STLC.Claims.subst_abs_no_incr.alpha_eq_of_isSafe
#print axioms STLC.Claims.subst_abs_no_incr.member_eq_false_of_isSafe
#print axioms STLC.Claims.subst_abs_no_incr.no_factoring_projection_on_not_member
-- FS quantified: footprint decomposition b ⊆ B ⊆ F and split of F \ b
#print axioms STLC.Claims.subst_abs_no_incr.footprint_B_in_F
#print axioms STLC.Claims.subst_abs_no_incr.footprint_b_in_F
#print axioms STLC.Claims.subst_abs_no_incr.incompleteness_witness
#print axioms STLC.Claims.subst_abs_no_incr.incompleteness_flat_witness
#print axioms STLC.Claims.subst_abs_no_incr.collateral_witness
-- FS quantified: pure-input footprints (`flatVars` on all terms, exact `agreeFlat` on `noNestedRedex`)
#print axioms STLC.Claims.subst_abs_no_incr.Sb_pstep_eq_Sf_pstep_of_flatVars
#print axioms STLC.Claims.subst_abs_no_incr.Sb_pstep_eq_Sf_pstep_iff_agreeFlat
#print axioms STLC.Claims.subst_abs_no_incr.footprint_flat_sound
#print axioms STLC.Claims.subst_abs_no_incr.footprint_flat_exact
#print axioms STLC.Claims.subst_abs_no_incr.agreeFlat_eq_false_of_member
#print axioms STLC.Claims.subst_abs_no_incr.double_bug_cancel_witness
