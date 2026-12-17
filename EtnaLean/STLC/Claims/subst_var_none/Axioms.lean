import EtnaLean.STLC.Claims.subst_var_none.Claims
/-!
# Axioms of the STLC/subst_var_none claims

Each must be a subset of `{propext, Classical.choice, Quot.sound}`. Check with
`lake env lean EtnaLean/STLC/Claims/subst_var_none/Axioms.lean` (via `crun.py`).
-/

-- BS (proved unconditionally)
#print axioms STLC.Claims.subst_var_none.bug_sound
-- FC (proved unconditionally)
#print axioms STLC.Claims.subst_var_none.fix_correct
-- FS (refuted)
#print axioms STLC.Claims.subst_var_none.fix_sound_refuted
-- FS quantified: projection alpha + factoring, impossibility of projection/refinement
#print axioms STLC.Claims.subst_var_none.prop_SinglePreserve_factors_Sb
#print axioms STLC.Claims.subst_var_none.prop_SinglePreserve_factors_Sf
#print axioms STLC.Claims.subst_var_none.P_iff_alpha_eq
#print axioms STLC.Claims.subst_var_none.no_projection_on_not_member
#print axioms STLC.Claims.subst_var_none.no_refinement
-- Semantic footprint F vs b: b ⊆ F, B ∖ b, F ∖ B
#print axioms STLC.Claims.subst_var_none.Sb_ne_Sf_of_member
#print axioms STLC.Claims.subst_var_none.incompleteness_witness
#print axioms STLC.Claims.subst_var_none.collateral_witness
-- Pure-input footprints (no simulation)
#print axioms STLC.Claims.subst_var_none.fix_sound_of_no_used_redex
#print axioms STLC.Claims.subst_var_none.used_agree_witness
#print axioms STLC.Claims.subst_var_none.Sb_substTop_eq_Sf_substTop_iff
#print axioms STLC.Claims.subst_var_none.Sb_pstep_eq_Sf_pstep_iff_cleanAgree
#print axioms STLC.Claims.subst_var_none.footprint_clean_sound
#print axioms STLC.Claims.subst_var_none.footprint_clean_exact
#print axioms STLC.Claims.subst_var_none.nested_collision_witness
