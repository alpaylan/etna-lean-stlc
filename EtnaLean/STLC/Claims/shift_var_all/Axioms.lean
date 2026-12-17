import EtnaLean.STLC.Claims.shift_var_all.Claims
/-!
# Axioms of the STLC/shift_var_all claims

Each must be a subset of `{propext, Classical.choice, Quot.sound}`. Check with
`lake env lean EtnaLean/STLC/Claims/shift_var_all/Axioms.lean` (via crun).
-/

-- BS
#print axioms STLC.Claims.shift_var_all.bug_sound
-- FC
#print axioms STLC.Claims.shift_var_all.fix_correct
-- FS (refuted)
#print axioms STLC.Claims.shift_var_all.fix_sound_refuted
-- FS quantified
#print axioms STLC.Claims.shift_var_all.P_iff_Pf_of_alpha_eq
#print axioms STLC.Claims.shift_var_all.no_projection_on_not_b
#print axioms STLC.Claims.shift_var_all.no_refinement
#print axioms STLC.Claims.shift_var_all.Sb_substTop_eq_Sf_substTop_iff
#print axioms STLC.Claims.shift_var_all.flat_redex_footprint
#print axioms STLC.Claims.shift_var_all.pstepSafe_sound
#print axioms STLC.Claims.shift_var_all.Sb_ne_Sf_of_member
#print axioms STLC.Claims.shift_var_all.incompleteness_witness
#print axioms STLC.Claims.shift_var_all.collateral_witness
#print axioms STLC.Claims.shift_var_all.drop_witness
#print axioms STLC.Claims.shift_var_all.cancellation_witness
