import EtnaLean.STLC.Claims.subst_var_all.Claims
/-!
# Axioms of the STLC/subst_var_all claims

Each must be a subset of `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake env lean EtnaLean/STLC/Claims/subst_var_all/Axioms.lean` (not part of the `EtnaLean` build).
-/

-- BS (proved)
#print axioms STLC.Claims.subst_var_all.bug_sound
-- FC (proved)
#print axioms STLC.Claims.subst_var_all.fix_correct
-- FS (refuted)
#print axioms STLC.Claims.subst_var_all.fsWitness_refutes
#print axioms STLC.Claims.subst_var_all.fix_sound_refuted
-- FS quantified: projection alpha, factoring lemma, impossibility on all of ¬b, clean subset
#print axioms STLC.Claims.subst_var_all.prop_SinglePreserve_eq_of_alpha_eq
#print axioms STLC.Claims.subst_var_all.P_iff_Pf_of_alpha_eq
#print axioms STLC.Claims.subst_var_all.alpha_eq_of_allRedexBodiesMatchParam
#print axioms STLC.Claims.subst_var_all.no_projection_on_not_member
-- FS quantified: exact pure-input footprint on flat-redex terms
#print axioms STLC.Claims.subst_var_all.Sb_pstep_eq_Sf_pstep_iff_agreeFlat
#print axioms STLC.Claims.subst_var_all.footprint_flat_sound
#print axioms STLC.Claims.subst_var_all.footprint_flat_exact
#print axioms STLC.Claims.subst_var_all.agreeFlat_eq_false_of_member
-- Footprint vs b: b ⊆ F and F \ b split into B \ b and F \ B, plus mechanism witnesses
#print axioms STLC.Claims.subst_var_all.Sb_ne_Sf_of_member
#print axioms STLC.Claims.subst_var_all.incompleteness_witness
#print axioms STLC.Claims.subst_var_all.collateral_witness
#print axioms STLC.Claims.subst_var_all.coincidental_var_witness
#print axioms STLC.Claims.subst_var_all.nested_cancel_witness
