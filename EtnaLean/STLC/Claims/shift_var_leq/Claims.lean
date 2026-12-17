import EtnaLean.STLC.Claims.shift_var_leq.Pred
import EtnaLean.STLC.Claims.shift_var_leq.BreaksHelpers
import EtnaLean.STLC.Claims.shift_var_leq.Footprint
import EtnaLean.STLC.Lib.Sf
/-!
# Bug-quantification claims for STLC/shift_var_leq

- **BS** (`bug_soundness`): PROVED.
- **FC** (`fix_correctness`): PROVED (from `STLC.SpecSf.prop_SinglePreserve_holds`).
- **FS** (`fix_soundness_refuted`): REFUTED (`fsWitness`, size 6).
- **FS quantified**:
  - Projection `α` on `¬member`: REFUTED (`no_projection`, via `incompWitness`, size 9) because
    `member` is partial on arbitrary STLC terms.
  - Factoring of `P`/`Pf` through `alpha o = o.map (getTyp [])` (`P_iff_PU`, `Pf_iff_PU`,
    `PU_congr_alpha`) and projection on the pure input condition `bugFree [] x.e = true`
    (`fix_soundness_bugFree_alpha`).
  - Exact **control-flow footprint** `agree` (`footprint_sound`, `footprint_exact`):
    `member ⊆ ¬agree` (`not_agree_of_member`), and `¬agree ∖ member` splits into collateral
    type-preserving capture (`not_agree_not_member_collateral`, `fsWitness`) and predicate
    incompleteness (`not_agree_not_member_incomplete`, `incompWitness`).
-/

namespace STLC.Claims.shift_var_leq
open STLC Typ Expr STLC.SpecLib Etna

/-! ## 1. Bug soundness (BS): PROVED -/

theorem bug_soundness : ∀ x : Input, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨t, ht⟩ := isJust_eq_true_iff.mp hv
  obtain ⟨e', hstep⟩ := breaks_pstep_isSome hm
  have hne := breaks_sound hm ht
  rw [hstep] at hne
  simp only [Sb_shift_var_leq.fromMaybe] at hne
  simp only [P, SpecSb_shift_var_leq.prop_SinglePreserve, ht, Holds, ne_eq,
    Option.some.injEq] at hP
  have hmt : mtypeCheck (Sb_shift_var_leq.pstep x.e) t = true := by
    cases h : mtypeCheck (Sb_shift_var_leq.pstep x.e) t
    · exact absurd h hP
    · rfl
  exact hne ((mtypeCheck_eq_true_iff.mp hmt) e' hstep)

/-! ## 2. Fix correctness (FC): PROVED -/

theorem fix_correctness : ∀ x : Input, Valid x → member x = true → Pf x := by
  intro x _ _
  exact SpecSf.prop_SinglePreserve_holds x.e

/-! ## 3. Fix soundness (FS): REFUTED -/

/-- Smallest valid non-member where `Sb.pstep ≠ Sf.pstep`: `(λ:B. ((λ:B. λ:B. v1) v0))`.
    `Sb` captures `v0` under the inner `λ:B` (`λ:B. λ:B. v0`), while `Sf` keeps it bound to the
    outer `λ:B` (`λ:B. λ:B. v1`). Both have type `B → B → B`, so `P` still holds. -/
def fsWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (Abs TBool (Var 1))) (Var 0))⟩

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_shift_var_leq.pstep fsWitness.e ≠ Sf.pstep fsWitness.e :=
  ⟨rfl, rfl, by decide⟩

/-! ## 4. FS quantified: no projection on `¬member`, factoring + `bugFree` projection, and
        exact control-flow footprint `agree` -/

/-- Valid non-member where `P` fails (size 9):
    `λ:B. (λ:B. ((λ:(B→B)→B. v0) (λ:(B→B). v1))) v0`.
    The inner beta-redex `(λ. v0) (λ:(B→B). v1)` moves `v1` beneath `λ:(B→B)` without satisfying
    `substBreaks`'s `!hasFreeVar 0 body` guard, so `member = false`; then the outer contraction
    captures `v0 : B` under `λ:(B→B)`, changing the term's type from `B → (B→B) → B` to
    `B → (B→B) → (B→B)`. -/
def incompWitness : Input :=
  ⟨Abs TBool
    (App (Abs TBool
      (App (Abs (TFun (TFun TBool TBool) TBool) (Var 0))
           (Abs (TFun TBool TBool) (Var 1))))
      (Var 0))⟩

theorem incompWitness_spec :
    Valid incompWitness ∧ member incompWitness = false ∧
      ¬ P incompWitness ∧ Pf incompWitness ∧
      Sb_shift_var_leq.pstep incompWitness.e ≠ Sf.pstep incompWitness.e := by
  refine ⟨rfl, rfl, ?_, ?_, by decide⟩
  · intro hP
    exact hP rfl
  · exact SpecSf.prop_SinglePreserve_holds incompWitness.e

/-- No projection `α` through which `P` and `Pf` factor can agree on all valid non-members. -/
theorem no_projection {β : Type} (α : Option Expr → β) (Q : Expr → β → Prop)
    (hP : ∀ x, Valid x → (P x ↔ Q x.e (α (Sb_shift_var_leq.pstep x.e))))
    (hPf : ∀ x, Valid x → (Pf x ↔ Q x.e (α (Sf.pstep x.e)))) :
    ∃ x, Valid x ∧ member x = false ∧
      α (Sb_shift_var_leq.pstep x.e) ≠ α (Sf.pstep x.e) := by
  obtain ⟨hv, hm, hnP, hPf_w, _⟩ := incompWitness_spec
  refine ⟨incompWitness, hv, hm, ?_⟩
  intro heq
  have hq : Q incompWitness.e (α (Sf.pstep incompWitness.e)) := (hPf incompWitness hv).mp hPf_w
  rw [← heq] at hq
  exact hnP ((hP incompWitness hv).mpr hq)

/-- Projection `α`: the closed type (if any) of the stepped output. -/
def alpha (o : Option Expr) : Option (Option Typ) := o.map (getTyp [])

/-- Unified property predicate on an input term and a step output. -/
def PU (e : Expr) (o : Option Expr) : Prop :=
  Holds (match mt e with | none => none | some t' => some (mtypeCheck o t'))

theorem P_iff_PU (x : Input) : P x ↔ PU x.e (Sb_shift_var_leq.pstep x.e) := Iff.rfl

theorem Pf_iff_PU (x : Input) : Pf x ↔ PU x.e (Sf.pstep x.e) := Iff.rfl

/-- Factoring lemma: `PU` reads the step output only through `alpha`. -/
theorem PU_congr_alpha {e : Expr} {o1 o2 : Option Expr} (h : alpha o1 = alpha o2) :
    PU e o1 ↔ PU e o2 := by
  have hm : ∀ t, mtypeCheck o1 t = mtypeCheck o2 t := by
    intro t
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some e2 => simp [alpha] at h
    | some e1 =>
      cases o2 with
      | none => simp [alpha] at h
      | some e2 =>
        simp only [alpha, Option.map_some, Option.some.injEq] at h
        simp [mtypeCheck, typeCheck, h]
  unfold PU
  cases mt e with
  | none => exact Iff.rfl
  | some t' => simp [hm t']

/-- On the pure input condition `bugFree [] x.e = true` (strictly stronger than `¬member`),
    `Sb` and `Sf` agree up to `alpha`. -/
theorem fix_soundness_bugFree_alpha (x : Input) (hv : Valid x) (hbf : bugFree [] x.e = true) :
    alpha (Sb_shift_var_leq.pstep x.e) = alpha (Sf.pstep x.e) := by
  obtain ⟨t, ht⟩ := isJust_eq_true_iff.mp hv
  have hnone := sb_pstep_eq_none_iff_sf x.e
  cases hb : Sb_shift_var_leq.pstep x.e with
  | none =>
    rw [hnone.mp hb]
  | some eb =>
    cases hf : Sf.pstep x.e with
    | none => exact absurd (hnone.mpr hf) (by rw [hb]; simp)
    | some ef =>
      have htb := getTyp_fromMaybe_pstep_of_bugFree hbf ht
      rw [hb] at htb
      simp only [Sb_shift_var_leq.fromMaybe] at htb
      have htf := Sf.getTyp_pstep ht hf
      simp [alpha, htb, htf]

/-- Exact control-flow footprint (`agree` calls `Sf.pstep`): soundness direction. -/
theorem footprint_sound (x : Input) (_hv : Valid x) (ha : agree x.e = true) :
    Sb_shift_var_leq.pstep x.e = Sf.pstep x.e :=
  (sb_pstep_eq_sf_pstep_iff_agree x.e).mpr ha

/-- Exact control-flow footprint (`agree` calls `Sf.pstep`): exactness direction. -/
theorem footprint_exact (x : Input) (_hv : Valid x) (ha : agree x.e = false) :
    Sb_shift_var_leq.pstep x.e ≠ Sf.pstep x.e := by
  intro heq
  have ht := (sb_pstep_eq_sf_pstep_iff_agree x.e).mp heq
  rw [ha] at ht
  contradiction

/-- Every valid member lies inside the footprint (`b ⊆ ¬agree`). -/
theorem not_agree_of_member (x : Input) (hv : Valid x) (hm : member x = true) :
    agree x.e = false := by
  cases ha : agree x.e with
  | false => rfl
  | true =>
    have heq := footprint_sound x hv ha
    have hPf := fix_correctness x hv hm
    have hP : P x := (P_iff_PU x).mpr (heq ▸ (Pf_iff_PU x).mp hPf)
    exact absurd hP (bug_soundness x hv hm)

/-- `¬agree ∖ b`, kind 1 (collateral change): `Sb ≠ Sf`, `member = false`, yet `P` and `alpha`
    both hold (`fsWitness`). -/
theorem not_agree_not_member_collateral :
    Valid fsWitness ∧ member fsWitness = false ∧ agree fsWitness.e = false ∧
      P fsWitness ∧
      alpha (Sb_shift_var_leq.pstep fsWitness.e) = alpha (Sf.pstep fsWitness.e) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  simp only [P, Holds]
  decide

/-- `¬agree ∖ b`, kind 2 (predicate incompleteness): `Sb ≠ Sf`, `member = false`, and `¬ P`
    (`incompWitness`). -/
theorem not_agree_not_member_incomplete :
    Valid incompWitness ∧ member incompWitness = false ∧ agree incompWitness.e = false ∧
      ¬ P incompWitness :=
  ⟨rfl, rfl, rfl, fun hP => hP rfl⟩

end STLC.Claims.shift_var_leq
