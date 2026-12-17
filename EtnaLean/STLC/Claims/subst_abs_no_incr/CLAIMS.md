# STLC/subst_abs_no_incr claims

b: `member x` holds when `x.e` contains a beta-redex `App (Abs tArg e1) e2` whose body `e1`
exhibits an uncancellable `subst_abs_no_incr` variable-type mismatch (or propagates an
uncancellable failure from `e2` through a top-level `Var 0` or any `Var 0` when `e2` becomes
ill-typed), and every enclosing `Abs` or non-redex `App` preserves that failure. Inside `e1`
(stopping at inner beta-redexes), at nested-`Abs` depth `d ≥ 1` with outermost inner binder type
`tOuter` and innermost inner binder type `tInner`, a mismatch occurs at `Var 0` when `isSafe e2`
and `tInner ≠ tArg` (or `e2` is guaranteed ill-typed), or at `Var d` when `tOuter ≠ tArg`. It
tracks a four-level syntactic failure strength (`unknown`, `wrongType`, `wrongRet`, `illTyped`),
structural type-preservation predicates `isSafe` and `bodyPreserved`, and three guaranteed-ill-typed
`App` patterns at depth `d ≥ 1` (`f = Var 0` with `tArg = TBool`, `f = Var d` with `tOuter = TBool`,
and `d = 1` with `App (Var 1) (Var 0)` or `App (Var 0) (Var 1)` when `isSafe e2`).

S = `pstep x.e`. The mutant's `subst n s (Abs t e)` recurses as `Abs t (subst n (shift 1 s) e)`
without incrementing `n`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `STLC.Claims.subst_abs_no_incr.bug_sound` | Proved via generalized preservation under `D` lambdas (`getTyp_subst_shift_of_substClean`, `noVarUnderAbs_and_getTyp_of_flatVars`, `getTyp_fromMaybe_Sb_pstep_of_isSafe`, `getTyp_subst_shift_of_bodyPreserved`), four-level `FailLevel.Holds` induction (`bodyFail_sound`, `exprFail_sound`), `typSize` contradiction for the `d = 1` variable-swap case (`appT_swap_none`), and step totality (`hasRedex_of_exprFail_ne_unknown`). `b` is non-vacuous (`member_nonvacuous`, size 5). |
| FC | PROVED | `STLC.Claims.subst_abs_no_incr.fix_correct` | Immediate from `STLC.SpecSf.prop_SinglePreserve_holds x.e` (`member` is not needed; `Pf` holds for all inputs). |
| FS | REFUTED | `STLC.Claims.subst_abs_no_incr.fix_sound_refuted` | Minimum-size witness (size 5): `w_fix = ⟨App (Abs TBool (Abs TBool (Var 0))) (EBool true)⟩`. Valid and `member = false` (`tInner = tArg = TBool`), while `Sb.pstep` returns `some (Abs TBool (EBool true))` and `Sf.pstep` returns `some (Abs TBool (Var 0))`. Checked by `decide`. |
| FS quantified | PROVED (projection `α` on `isSafe` + factoring; exact pure-input footprint `agreeFlat` on `noNestedRedex`; full decomposition of `F` vs `B` vs `b`) | `single_factors`, `P_iff_Pf_of_alpha_eq`, `alpha_eq_of_isSafe`, `member_eq_false_of_isSafe`, `no_factoring_projection_on_not_member`, `footprint_B_in_F`, `footprint_b_in_F`, `incompleteness_witness`, `incompleteness_flat_witness`, `collateral_witness`, `Sb_pstep_eq_Sf_pstep_of_flatVars`, `Sb_pstep_eq_Sf_pstep_iff_agreeFlat`, `footprint_flat_sound`, `footprint_flat_exact`, `agreeFlat_eq_false_of_member`, `double_bug_cancel_witness` | **Projection & factoring:** `P` reads `pstep x.e` only through `α o := o.map (getTyp [])` (`single_factors`, `P_iff_Pf_of_alpha_eq`). On the pure structural subset `isSafe` (`isSafe ⊆ ¬b`, `member_eq_false_of_isSafe`), `α (Sb x) = α (Sf x)` (`alpha_eq_of_isSafe`). **No factoring projection works on all of `¬b`** (`no_factoring_projection_on_not_member`), because `b` is partial (`B \ b ≠ ∅`). **Footprint decomposition (`F = {Valid x \| Sb x ≠ Sf x}`):** `b ⊆ B ⊆ F` (`bug_sound`, `footprint_B_in_F`, `footprint_b_in_F`). `F \ b` splits into two non-empty parts: (1) **Predicate incompleteness `B \ b`**, witnessed for both gap kinds from `OUTCOME.md` — nested-redex creation (`incompleteness_witness`, size 8: `App (Abs TBool (Abs (TBool→TBool) (App (Abs TBool (Var 1)) (EBool true)))) (EBool true)`) and flat double-mismatch (`incompleteness_flat_witness`, size 9: `App (Abs ((TBool→TBool)→TBool) (Abs (TBool→TBool) (Abs (TBool→TBool) (App (Var 2) (Var 0))))) (Abs (TBool→TBool) (EBool true))`); (2) **Collateral change `F \ B`** (`collateral_witness`, size 5, `w_fix`): outputs differ in AST, but have the same type `α`, so `P` holds. **Clean (non-simulation) footprints:** `flatVars` is a pure-input sufficient condition for `Sb x = Sf x` on all terms (`Sb_pstep_eq_Sf_pstep_of_flatVars`). On `noNestedRedex` (no beta-redex inside a beta-redex body), `agreeFlat` (`noBadVar 0 e1 && (!hasTopVar0 e1 \|\| agreeFlat e2)`) is a **pure-input exact footprint** (clean, not control-flow): `Sb x = Sf x ↔ agreeFlat x.e = true` (`Sb_pstep_eq_Sf_pstep_iff_agreeFlat`), with `b ⊆ ¬agreeFlat` (`agreeFlat_eq_false_of_member`), and `¬agreeFlat \ b` still splits into both `B \ b` (`incompleteness_flat_witness`) and `F \ B` (`collateral_witness`). **Why no compositional structural footprint is exact on arbitrary nested redexes:** `double_bug_cancel_witness` (`w_cancel`, size 8: `App (Abs TBool (App (Abs TBool (Abs TBool (Var 1))) (EBool true))) (EBool true)`) shows inner and outer `subst_abs_no_incr` bugs cancelling to produce `Sf`'s exact AST (`Sb = Sf = some (Abs TBool (EBool true))`) even though the inner redex diverges (`Sb ≠ Sf`) and leaves `Var 0` under `Abs TBool`. |

effort: BS 1109 lines (1064 non-blank), FC 14 lines (10 non-blank, incl. non-vacuity witness), FS (+ quant) 578 lines (528 non-blank); BS uses Sf correctness? no (uses only `STLC.Lib.Typing` and `STLC.Lib.Sf`'s basic shift weakening/strengthening/`NoOcc` lemmas: `getTyp_shift_one_eq`, `getTyp_shift_one`, `getTyp_shiftGo_neg_eq`, `noOcc_shiftGo_one_cut`, `noOcc_shiftGo_one_of_le`); FS (+ quant) uses Sf correctness? partially — the FS refutation (`fix_sound_refuted`), factoring (`single_factors`, `P_iff_Pf_of_alpha_eq`), pure-input footprints (`Sb_pstep_eq_Sf_pstep_of_flatVars`, `Sb_pstep_eq_Sf_pstep_iff_agreeFlat`, `footprint_flat_sound`, `footprint_flat_exact`), and witnesses (`incompleteness_witness`, `incompleteness_flat_witness`, `collateral_witness`, `double_bug_cancel_witness`) do NOT use Sf correctness; the semantic bridge theorems (`alpha_eq_of_isSafe`, `member_eq_false_of_isSafe`, `footprint_B_in_F`, `footprint_b_in_F`, `agreeFlat_eq_false_of_member`, `no_factoring_projection_on_not_member`) use `STLC.Sf.getTyp_pstep` and `STLC.SpecSf.prop_SinglePreserve_holds`.

axioms:
```
'STLC.Claims.subst_abs_no_incr.bug_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.fix_correct' depends on axioms: [propext, Quot.sound]
'STLC.Claims.subst_abs_no_incr.member_nonvacuous' depends on axioms: [propext]
'STLC.Claims.subst_abs_no_incr.fix_sound_refuted' depends on axioms: [propext]
'STLC.Claims.subst_abs_no_incr.single_factors' depends on axioms: [propext]
'STLC.Claims.subst_abs_no_incr.P_iff_Pf_of_alpha_eq' depends on axioms: [propext]
'STLC.Claims.subst_abs_no_incr.alpha_eq_of_isSafe' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.member_eq_false_of_isSafe' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.no_factoring_projection_on_not_member' depends on axioms: [propext, Quot.sound]
'STLC.Claims.subst_abs_no_incr.footprint_B_in_F' depends on axioms: [propext, Quot.sound]
'STLC.Claims.subst_abs_no_incr.footprint_b_in_F' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.incompleteness_witness' depends on axioms: [propext]
'STLC.Claims.subst_abs_no_incr.incompleteness_flat_witness' depends on axioms: [propext]
'STLC.Claims.subst_abs_no_incr.collateral_witness' depends on axioms: [propext]
'STLC.Claims.subst_abs_no_incr.Sb_pstep_eq_Sf_pstep_of_flatVars' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.Sb_pstep_eq_Sf_pstep_iff_agreeFlat' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.footprint_flat_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.footprint_flat_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.agreeFlat_eq_false_of_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.subst_abs_no_incr.double_bug_cancel_witness' depends on axioms: [propext]
```

what was hard:
- **Unified `substClean` / `bodyPreserved` / `flatVars` preservation:** `flatVars`, `isSafe`, `bodyFail`, `exprFail`, and `agreeFlat` all pattern-match on `App (Abs _ e1) e2` and recurse directly on `e1`, so plain `induction e` does not provide the right IH for `e1`. Direct structural recursion splitting `App` into `Abs` / `Var` / `EBool` / `App` (with shared non-Abs helper lemmas `bodyFail_sound_app_nonabs` and `exprFail_sound_app_nonabs`) kept the proofs clean and termination automatic.
- **Generalized `substTop` under `D` lambdas:** tracking `CtxMatch D tOuter tInner` (`D[0]? = some tInner` and `D[D.length - 1]? = some tOuter` for `D ≠ []`) together with the disjunction `(NoOcc D.length s' ∧ getTyp (D ++ tArg :: G) s' = some tArg) ∨ hasVar0 e = false` let one lemma (`getTyp_subst_shift_of_substClean`) cover `flatVars` (via `noVarUnderAbs → substClean`), `isSafe`, and both branches of `bodyPreserved` (including ill-typed `e2` when `!hasVar0 e`).
- **Four-level `FailLevel` soundness & `d = 1` swap:** `FailLevel` only derives `BEq` (no `LawfulBEq`), requiring explicit reflection lemmas, and the `d = 1` `App (Var 1) (Var 0)` / `App (Var 0) (Var 1)` pattern needed a `typSize` contradiction (`appT_swap_none`) showing no two types can mutually be arrow types over each other.
- **Footprint exactness vs nested redexes:** proving `Sb_subst_shift_eq_Sf_iff` cleanly used a lightweight `TopVarGe` invariant (`shift 1` increments the top-level variable floor, so `shiftGo (-1) d s'` can never equal `Var 0` or `Var (d - 1)` for `d ≥ 1`), giving the pure-input exact footprint `agreeFlat` on `noNestedRedex` — while discovering `w_cancel` (double-bug cancellation) explained why exactness cannot lift compositionally to nested redexes.
