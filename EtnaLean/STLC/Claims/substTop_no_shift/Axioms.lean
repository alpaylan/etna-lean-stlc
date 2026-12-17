import EtnaLean.STLC.Claims.substTop_no_shift.Claims
/-!
# Axioms of the STLC/substTop_no_shift claims

Each must be a subset of `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake env lean EtnaLean/STLC/Claims/substTop_no_shift/Axioms.lean`.
-/

-- BS and non-vacuity of member
#print axioms STLC.Claims.substTop_no_shift.bug_sound
#print axioms STLC.Claims.substTop_no_shift.member_nonvacuous
-- FC
#print axioms STLC.Claims.substTop_no_shift.fix_correct
-- FS (refuted)
#print axioms STLC.Claims.substTop_no_shift.fix_sound_refuted
-- FS quantified: projection alpha + factoring, impossibility of projection on ¬member and refinement
#print axioms STLC.Claims.substTop_no_shift.prop_SinglePreserve_factors
#print axioms STLC.Claims.substTop_no_shift.P_iff_Pf_of_alpha_eq
#print axioms STLC.Claims.substTop_no_shift.no_projection_on_not_member
#print axioms STLC.Claims.substTop_no_shift.no_refinement
-- FS quantified: exact substTop footprint + pure-input sound footprint noOuterVarInRedex
#print axioms STLC.Claims.substTop_no_shift.Sb_substTop_eq_Sf_substTop_iff
#print axioms STLC.Claims.substTop_no_shift.footprint_sound_noOuterVarInRedex
#print axioms STLC.Claims.substTop_no_shift.noOuterVarInRedex_not_exact_dead
#print axioms STLC.Claims.substTop_no_shift.noOuterVarInRedex_not_exact_collide
-- FS quantified: pure-input α-safe fragment safeAlpha
#print axioms STLC.Claims.substTop_no_shift.safeAlpha_P
#print axioms STLC.Claims.substTop_no_shift.safeAlpha_alpha_eq
#print axioms STLC.Claims.substTop_no_shift.safeAlpha_covers_w_fix
-- FS quantified: footprint F vs b (b ⊆ F, B \ b, F \ B)
#print axioms STLC.Claims.substTop_no_shift.footprint_b_in_F
#print axioms STLC.Claims.substTop_no_shift.incompleteness_witness
#print axioms STLC.Claims.substTop_no_shift.collateral_witness
