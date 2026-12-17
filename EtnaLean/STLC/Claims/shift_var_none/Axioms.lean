import EtnaLean.STLC.Claims.shift_var_none.Claims
/-!
# Axioms of the STLC/shift_var_none claims

Each must be a subset of `{propext, Classical.choice, Quot.sound}`. Check with
`lake env lean EtnaLean/STLC/Claims/shift_var_none/Axioms.lean` (not part of the `EtnaLean` build).
-/

-- BS (proved) and non-vacuity
#print axioms STLC.Claims.shift_var_none.bug_sound
#print axioms STLC.Claims.shift_var_none.member_nonvacuous
-- FC (proved)
#print axioms STLC.Claims.shift_var_none.fix_correct
-- FS (refuted)
#print axioms STLC.Claims.shift_var_none.fix_sound_refuted
-- FS quantification: alpha factoring, split of F \ b, impossibility of projection/refinement
#print axioms STLC.Claims.shift_var_none.P_factors_through_alpha
#print axioms STLC.Claims.shift_var_none.Pf_factors_through_alpha
#print axioms STLC.Claims.shift_var_none.P_iff_Pf_of_alpha_eq
#print axioms STLC.Claims.shift_var_none.incompleteness_witness
#print axioms STLC.Claims.shift_var_none.collateral_witness
#print axioms STLC.Claims.shift_var_none.no_projection_on_not_member
#print axioms STLC.Claims.shift_var_none.no_refinement
#print axioms STLC.Claims.shift_var_none.footprint_contains_bug
#print axioms STLC.Claims.shift_var_none.footprint_contains_member
-- Pure-input sound footprint `safeRedexes` (exact on no-nested-redexes)
#print axioms STLC.Claims.shift_var_none.sb_substTop_eq_sf_substTop_iff
#print axioms STLC.Claims.shift_var_none.safeRedexes_sound
#print axioms STLC.Claims.shift_var_none.safeRedexes_exact_noNestedRedex
#print axioms STLC.Claims.shift_var_none.member_implies_not_safeRedexes
#print axioms STLC.Claims.shift_var_none.argDrop_witness
#print axioms STLC.Claims.shift_var_none.shiftCancel_witness
