import EtnaLean.STLC.Claims.substTop_no_shift_back.Claims
/-!
# Axioms of the STLC/substTop_no_shift_back claims

Each must be a subset of `propext`, `Classical.choice`, `Quot.sound`. Check with
`lake env lean EtnaLean/STLC/Claims/substTop_no_shift_back/Axioms.lean` (not part of the
`EtnaLean` build).
-/

-- BS (proved, zero dependence on STLC.Lib.Sf)
#print axioms STLC.Claims.substTop_no_shift_back.bug_sound
-- FC (proved)
#print axioms STLC.Claims.substTop_no_shift_back.fix_correct
-- FS (refuted)
#print axioms STLC.Claims.substTop_no_shift_back.fix_sound_refuted
-- FS quantified: projection factoring, impossibilities, footprint vs b, and exactness on flat terms
#print axioms STLC.Claims.substTop_no_shift_back.single_factors
#print axioms STLC.Claims.substTop_no_shift_back.P_iff_Pf_of_alpha_eq
#print axioms STLC.Claims.substTop_no_shift_back.no_projection_on_not_member
#print axioms STLC.Claims.substTop_no_shift_back.no_refinement_witnesses
#print axioms STLC.Claims.substTop_no_shift_back.no_refinement
#print axioms STLC.Claims.substTop_no_shift_back.footprint_b_in_F
#print axioms STLC.Claims.substTop_no_shift_back.incompleteness_witness
#print axioms STLC.Claims.substTop_no_shift_back.incompleteness_oob_witness
#print axioms STLC.Claims.substTop_no_shift_back.collateral_witness
#print axioms STLC.Claims.substTop_no_shift_back.Sb_substTop_eq_Sf_substTop_iff
#print axioms STLC.Claims.substTop_no_shift_back.allRedexesClosed_sound
#print axioms STLC.Claims.substTop_no_shift_back.allRedexesClosed_exact_of_noNestedRedex
#print axioms STLC.Claims.substTop_no_shift_back.drop_witness
#print axioms STLC.Claims.substTop_no_shift_back.cancel_witness
