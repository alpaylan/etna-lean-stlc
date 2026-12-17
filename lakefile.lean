import Lake
open Lake DSL

package «etna-lean-stlc» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "f72e65236e8881ec5813c2615525ee85e03bdfa0"

/-- The STLC workload: shared declarations, the implementation with its mutants (marauders
variations), the properties, the strategies, and the runner's workload value. -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.STLC.Base, `EtnaLean.STLC.Impl, `EtnaLean.STLC.Props,
    `EtnaLean.STLC.SpecLib, `EtnaLean.STLC.Spec, `EtnaLean.STLC.Strategies,
    `EtnaLean.STLC.Registry]

/-- The ETNA runner: `lake exe etna STLC active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main

/-- The bug-quantification proofs: the correct-code library (`Lib/`), the per-mutant blind
predicates and claims (`Claims/<m>/`), and, through their imports, the per-mutant modules
(`Variants/`). Each module builds on its own (no root imports them together). The `Axioms.lean`
files are not built; `lake lean` on them prints the axioms (`axioms.txt`). -/
@[default_target] lean_lib STLCProofs where
  roots := #[`EtnaLean.STLC.Claims.shift_abs_no_incr.Claims,
    `EtnaLean.STLC.Claims.shift_abs_no_incr.Pred,
    `EtnaLean.STLC.Claims.shift_var_all.Claims,
    `EtnaLean.STLC.Claims.shift_var_all.Pred,
    `EtnaLean.STLC.Claims.shift_var_leq.BreaksHelpers,
    `EtnaLean.STLC.Claims.shift_var_leq.Claims,
    `EtnaLean.STLC.Claims.shift_var_leq.Footprint,
    `EtnaLean.STLC.Claims.shift_var_leq.Pred,
    `EtnaLean.STLC.Claims.shift_var_leq.SbHelpers,
    `EtnaLean.STLC.Claims.shift_var_leq.TypingHelpers,
    `EtnaLean.STLC.Claims.shift_var_none.Claims,
    `EtnaLean.STLC.Claims.shift_var_none.Pred,
    `EtnaLean.STLC.Claims.subst_abs_no_incr.Claims,
    `EtnaLean.STLC.Claims.subst_abs_no_incr.Pred,
    `EtnaLean.STLC.Claims.subst_abs_no_shift.Claims,
    `EtnaLean.STLC.Claims.subst_abs_no_shift.Pred,
    `EtnaLean.STLC.Claims.subst_var_all.Claims,
    `EtnaLean.STLC.Claims.subst_var_all.Pred,
    `EtnaLean.STLC.Claims.subst_var_none.Claims,
    `EtnaLean.STLC.Claims.subst_var_none.Pred,
    `EtnaLean.STLC.Claims.substTop_no_shift_back.BS,
    `EtnaLean.STLC.Claims.substTop_no_shift_back.Claims,
    `EtnaLean.STLC.Claims.substTop_no_shift_back.Pred,
    `EtnaLean.STLC.Claims.substTop_no_shift.Claims,
    `EtnaLean.STLC.Claims.substTop_no_shift.Pred,
    `EtnaLean.STLC.Lib.Sf,
    `EtnaLean.STLC.Lib.Typing,
    `EtnaLean.STLC.Variants.Sb_shift_abs_no_incr,
    `EtnaLean.STLC.Variants.Sb_shift_var_all,
    `EtnaLean.STLC.Variants.Sb_shift_var_leq,
    `EtnaLean.STLC.Variants.Sb_shift_var_none,
    `EtnaLean.STLC.Variants.Sb_subst_abs_no_incr,
    `EtnaLean.STLC.Variants.Sb_subst_abs_no_shift,
    `EtnaLean.STLC.Variants.Sb_subst_var_all,
    `EtnaLean.STLC.Variants.Sb_subst_var_none,
    `EtnaLean.STLC.Variants.Sb_substTop_no_shift_back,
    `EtnaLean.STLC.Variants.Sb_substTop_no_shift,
    `EtnaLean.STLC.Variants.Sf,
    `EtnaLean.STLC.Variants.SpecSb_shift_abs_no_incr,
    `EtnaLean.STLC.Variants.SpecSb_shift_var_all,
    `EtnaLean.STLC.Variants.SpecSb_shift_var_leq,
    `EtnaLean.STLC.Variants.SpecSb_shift_var_none,
    `EtnaLean.STLC.Variants.SpecSb_subst_abs_no_incr,
    `EtnaLean.STLC.Variants.SpecSb_subst_abs_no_shift,
    `EtnaLean.STLC.Variants.SpecSb_subst_var_all,
    `EtnaLean.STLC.Variants.SpecSb_subst_var_none,
    `EtnaLean.STLC.Variants.SpecSb_substTop_no_shift_back,
    `EtnaLean.STLC.Variants.SpecSb_substTop_no_shift,
    `EtnaLean.STLC.Variants.SpecSf]
