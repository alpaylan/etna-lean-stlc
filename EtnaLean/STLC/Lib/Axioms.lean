import EtnaLean.STLC.Lib.Sf
/-!
# Axioms of the STLC correctness library for `Sf`

Every statement below must depend on a subset of `propext`, `Classical.choice`, `Quot.sound`.
Check with `lake env lean EtnaLean/STLC/Lib/Axioms.lean` (not part of the `EtnaLean` build).
-/

-- Shared typing equations and spec helpers
#print axioms STLC.SpecLib.getTyp_abs_some
#print axioms STLC.SpecLib.getTyp_app_some
#print axioms STLC.SpecLib.mtypeCheck_eq_true_iff
-- 1. Weakening and strengthening (shiftGo / shift)
#print axioms STLC.Sf.getTyp_shiftGo_pos_eq
#print axioms STLC.Sf.getTyp_shiftGo_pos
#print axioms STLC.Sf.getTyp_shift_one_eq
#print axioms STLC.Sf.getTyp_shift_one
#print axioms STLC.Sf.getTyp_shiftGo_neg_eq
#print axioms STLC.Sf.getTyp_shiftGo_neg
-- 2. Substitution (subst / substTop)
#print axioms STLC.Sf.getTyp_subst_eq
#print axioms STLC.Sf.getTyp_subst
#print axioms STLC.Sf.getTyp_substTop_eq
#print axioms STLC.Sf.getTyp_substTop
-- 3. Parallel step and multistep preservation
#print axioms STLC.Sf.getTyp_pstep
#print axioms STLC.Sf.getTyp_multistep
-- 4. SpecSf property theorems
#print axioms STLC.SpecSf.prop_SinglePreserve_valid
#print axioms STLC.SpecSf.prop_MultiPreserve_valid
#print axioms STLC.SpecSf.prop_SinglePreserve_holds
#print axioms STLC.SpecSf.prop_MultiPreserve_holds
