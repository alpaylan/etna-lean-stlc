import EtnaLean.STLC.Claims.shift_abs_no_incr.Claims
/-!
# Axioms of the STLC/shift_abs_no_incr claims

Each must be a subset of `{propext, Classical.choice, Quot.sound}`. Check with
`lake env lean EtnaLean/STLC/Claims/shift_abs_no_incr/Axioms.lean` (through `crun.py`).
-/

-- BS (PROVED)
#print axioms STLC.Claims.shift_abs_no_incr.bug_soundness
-- FC (PROVED)
#print axioms STLC.Claims.shift_abs_no_incr.fix_correctness
-- FS (REFUTED)
#print axioms STLC.Claims.shift_abs_no_incr.fix_soundness_refuted
-- FS quantified: projection factoring, impossibility of α / refinement
#print axioms STLC.Claims.shift_abs_no_incr.single_factors_Sb
#print axioms STLC.Claims.shift_abs_no_incr.single_factors_Sf
#print axioms STLC.Claims.shift_abs_no_incr.P_iff_Pf_of_alpha_eq
#print axioms STLC.Claims.shift_abs_no_incr.no_projection_on_not_member
#print axioms STLC.Claims.shift_abs_no_incr.no_refinement
-- FS quantified: pure-input exact footprint on substTop and flat-redex pstep
#print axioms STLC.Claims.shift_abs_no_incr.substTop_eq_iff
#print axioms STLC.Claims.shift_abs_no_incr.flatAgree_iff
#print axioms STLC.Claims.shift_abs_no_incr.footprint_flat_sound
#print axioms STLC.Claims.shift_abs_no_incr.footprint_flat_exact
-- FS quantified: footprint vs b, F \ b split, nested-redex witnesses
#print axioms STLC.Claims.shift_abs_no_incr.footprint_b_sub_F
#print axioms STLC.Claims.shift_abs_no_incr.flatAgree_false_of_member
#print axioms STLC.Claims.shift_abs_no_incr.incompleteness_witness
#print axioms STLC.Claims.shift_abs_no_incr.collateral_witness
#print axioms STLC.Claims.shift_abs_no_incr.witnesses_flat
#print axioms STLC.Claims.shift_abs_no_incr.drop_witness
#print axioms STLC.Claims.shift_abs_no_incr.cancel_witness
