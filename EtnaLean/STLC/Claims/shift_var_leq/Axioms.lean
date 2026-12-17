import EtnaLean.STLC.Claims.shift_var_leq.Claims
/-!
# Axioms of the STLC/shift_var_leq claims

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake env lean EtnaLean/STLC/Claims/shift_var_leq/Axioms.lean` (not part of the build).
-/

-- BS
#print axioms STLC.Claims.shift_var_leq.bug_soundness
-- FC
#print axioms STLC.Claims.shift_var_leq.fix_correctness
-- FS
#print axioms STLC.Claims.shift_var_leq.fix_soundness_refuted
-- FS quantified: no projection on ¬b
#print axioms STLC.Claims.shift_var_leq.incompWitness_spec
#print axioms STLC.Claims.shift_var_leq.no_projection
-- FS quantified: factoring through alpha + bugFree projection
#print axioms STLC.Claims.shift_var_leq.P_iff_PU
#print axioms STLC.Claims.shift_var_leq.Pf_iff_PU
#print axioms STLC.Claims.shift_var_leq.PU_congr_alpha
#print axioms STLC.Claims.shift_var_leq.fix_soundness_bugFree_alpha
-- FS quantified: exact control-flow footprint agree
#print axioms STLC.Claims.shift_var_leq.footprint_sound
#print axioms STLC.Claims.shift_var_leq.footprint_exact
#print axioms STLC.Claims.shift_var_leq.not_agree_of_member
#print axioms STLC.Claims.shift_var_leq.not_agree_not_member_collateral
#print axioms STLC.Claims.shift_var_leq.not_agree_not_member_incomplete
