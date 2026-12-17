# STLC/shift_var_leq claims
b: A closed well-typed term `e` satisfies `b` (`breaks [] e`) when it contains a reachable beta-redex `App (Abs t1 e1) e2` in a non-empty ambient context `ctx = t0 :: _` where: (1) `e2` is `bugFree` and retains free variable `0` (`mustKeepFreeVar 0 e2`, i.e., `Var 0` occurs free outside all beta-redex arguments), and (2) `e1` contains a surviving occurrence of its parameter beneath at least one `Abs` binder whose innermost surviving binder type `tk` differs from `t0`, with every sibling in enclosing non-redex applications kept type-stable (`substSafe`) so two type changes cannot cancel; AND the resulting type error or type change propagates to the root through enclosing `Abs`, non-redex `App` (with a `bugFree` sibling), or an enclosing beta-redex whose outer substitution cannot mask it (body doesn't use `Var 0`, or argument is `bugFree` without free `Var 0`, or body passes the broken argument directly at depth 0 via `usesVar0AtTop`).

S = `pstep x.e` (`Sb = STLC.Sb_shift_var_leq.pstep`, `Sf = STLC.Sf.pstep`).
`Valid x` = `isJust (mt x.e) = true` (closed well-typed term).
`P` = `Holds (SpecSb_shift_var_leq.prop_SinglePreserve x.e)`; `Pf` = `Holds (SpecSf.prop_SinglePreserve x.e)`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` | Closed-form characterization `sbSubstTopAt`/`sbLiftGo` of `Sb.substTop`, preservation of `NoOcc`, `mustKeepFreeVar → hasFreeVar`, `noOtherAbs`, and `!hasFreeVarUnderAbs false 0` under `Sb.pstep`, unique sensitivity of STLC typing to a single variable (`getTyp_ne_of_ctx_diff_at`), and `Binder`/`applyDropsAux` tracking surviving vs redex-eliminated binders in `substBreaks`. |
| FC | PROVED | `fix_correctness` | Direct from `STLC.SpecSf.prop_SinglePreserve_holds` (holds on every closed well-typed term). |
| FS | REFUTED | `fix_soundness_refuted` | Minimal witness `fsWitness = ⟨Abs TBool (App (Abs TBool (Abs TBool (Var 1))) (Var 0))⟩` (size 6), checked by `rfl`/`decide`. `Sb` captures `Var 0` under the inner `Abs TBool` (`Abs TBool (Abs TBool (Var 0))`) while `Sf` keeps it bound to the outer `Abs TBool` (`Abs TBool (Abs TBool (Var 1))`); both have type `TBool → TBool → TBool`, so `member = false` and `P` holds. |
| FS quantified: projection `α` on `¬b` | REFUTED | `no_projection` (`incompWitness_spec`) | Because `member` is partial on arbitrary STLC terms, no projection `α` through which `P`/`Pf` factor can satisfy `Valid x → member x = false → α (Sb x) = α (Sf x)`. Witness `incompWitness = ⟨Abs TBool (App (Abs TBool (App (Abs (TFun (TFun TBool TBool) TBool) (Var 0)) (Abs (TFun TBool TBool) (Var 1)))) (Var 0))⟩` (size 9): `Valid`, `member = false`, `¬ P`, `Pf`. |
| FS quantified: factoring + `bugFree` projection | PROVED (on `bugFree`) | `P_iff_PU`, `Pf_iff_PU`, `PU_congr_alpha`, `fix_soundness_bugFree_alpha` | `P` and `Pf` factor through `alpha o = o.map (getTyp [])` via a single predicate `PU`. On the pure static input condition `bugFree [] x.e = true` (strictly stronger than `¬member`), `alpha (Sb x) = alpha (Sf x)`. |
| FS quantified: exact **control-flow footprint** `agree` | PROVED | `footprint_sound`, `footprint_exact`, `not_agree_of_member`, `not_agree_not_member_collateral`, `not_agree_not_member_incomplete` | **Control-flow footprint** (calls `Sf.pstep` on redex bodies/arguments to test whether `Var 0` survives under `Abs` in `e1'` and free in `e2'`; a pure static input condition cannot be exact because inner redexes can erase or relocate `Var 0` during the parallel step). Proved via the `SubDiff` no-cancellation invariant (`Sb` and `Sf` differences in a redex body can never cancel under outer `substTop`). Relation to `b`: `b ⊆ ¬agree` (`not_agree_of_member`); `¬agree ⊄ b`, with `¬agree ∖ b` splitting into collateral type-preserving capture (`fsWitness`: `member = false`, `¬agree`, `P` holds, `alpha` agrees) and predicate incompleteness (`incompWitness`: `member = false`, `¬agree`, `¬ P`). |

effort: BS 1701 lines (`TypingHelpers.lean` 233 + `SbHelpers.lean` 779 + `BreaksHelpers.lean` 669 + `Claims.lean` 20), FS (+ quant) 705 lines (`Footprint.lean` 565 + `Claims.lean` 140; shares `sbLiftGo`/`sbSubstTopAt` from `SbHelpers.lean`); BS/FS uses Sf correctness? BS: no (only `STLC.Lib.Typing`); FS (`fix_soundness_refuted`, `footprint_sound`, `footprint_exact`, `PU_congr_alpha`): no (only the basic equations `Sf.fromMaybe_pstep_abs` / `Sf.fromMaybe_pstep_app_nonabs`), while `fix_correctness`, `no_projection`/`incompWitness_spec`, `fix_soundness_bugFree_alpha`, and `not_agree_of_member` use `SpecSf.prop_SinglePreserve_holds` / `Sf.getTyp_pstep` from `STLC.Lib.Sf`.

axioms:
```
'STLC.Claims.shift_var_leq.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.shift_var_leq.fix_correctness' depends on axioms: [propext, Quot.sound]
'STLC.Claims.shift_var_leq.fix_soundness_refuted' depends on axioms: [propext]
'STLC.Claims.shift_var_leq.incompWitness_spec' depends on axioms: [propext, Quot.sound]
'STLC.Claims.shift_var_leq.no_projection' depends on axioms: [propext, Quot.sound]
'STLC.Claims.shift_var_leq.P_iff_PU' depends on axioms: [propext]
'STLC.Claims.shift_var_leq.Pf_iff_PU' depends on axioms: [propext]
'STLC.Claims.shift_var_leq.PU_congr_alpha' depends on axioms: [propext]
'STLC.Claims.shift_var_leq.fix_soundness_bugFree_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.shift_var_leq.footprint_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.shift_var_leq.footprint_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.shift_var_leq.not_agree_of_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'STLC.Claims.shift_var_leq.not_agree_not_member_collateral' depends on axioms: [propext]
'STLC.Claims.shift_var_leq.not_agree_not_member_incomplete' depends on axioms: [propext]
```

what was hard:
- **Unique sensitivity of STLC typing (`getTyp_ne_of_ctx_diff_at`):** when both `f` and `a` in `App f a` mention the changed variable `j`, naive induction fails. Tracking `TypDiff t0 tk τ1 τ2` via `EqDomSuffix` (peeling equal-domain arrows along the right spine of `(t0, tk)`) plus `mkFuns` prefixes gives a clean `typSize` contradiction (`typSize (TFun A1 τ1) ≤ typSize q1 ≤ typSize A1`) once `A1 ≠ A2` halts `EqDomSuffix`.
- **Surviving vs eliminated binders in `substBreaks`:** the `App (Abs t body) _` arm drops binder `t` via `Sb.shift (-1)` while preserving `inner`, even when `Abs` binders occur below an eliminated redex. Representing enclosing binders as `List Binder` (`keep` vs `drop`) with `applyDropsAux` and `elimOk` lets `substBreaks_sound` and `substSafe_sound` go through cleanly in one structural recursion.
- **Preservation of `!hasFreeVarUnderAbs false 0` under `Sb.pstep`:** unlike `Sf.pstep`, this holds specifically *because* the `n ≤ c` bug captures `Var 0` at index `< k` beneath `k ≥ 1` binders (`noOcc_sbLiftGo_pos`).
- **Exactness of the control-flow footprint (`Footprint.lean`):** proving `Sb.pstep e = Sf.pstep e → agree e = true` requires showing that a difference between `Sb.pstep e1` and `Sf.pstep e1` inside a redex body can never be cancelled by an enclosing `substTop`. The `SubDiff` invariant (at every differing position at depth `d`, `Sb` has a strictly bound `Var m` with `m < d` while `Sf` is non-`Var` or `Var n` with `m < n`) is preserved by both `lift` and `substTop` and rules out cancellation directly.
