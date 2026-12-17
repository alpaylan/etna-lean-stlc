import EtnaLean.STLC.Claims.shift_var_leq.SbHelpers
import EtnaLean.STLC.Lib.Sf
/-!
# Exact control-flow footprint for STLC/shift_var_leq

Characterizes `Sb_shift_var_leq.pstep e = Sf.pstep e` via an exact boolean predicate `agree e`.
Because parallel reduction reduces the body and argument of each beta-redex before contracting it,
whether the outer contraction hits the changed `n = c` branch depends on whether free variable `0`
survives in `e1'` (beneath an `Abs`) and in `e2'`; hence `agree` calls `Sf.pstep` and is a
**control-flow footprint** (not a pure static input condition).
-/

namespace STLC.Claims.shift_var_leq
open STLC Typ Expr STLC.SpecLib

/-! ## 1. Closed form for `Sf.substTop`: `sfLiftGo` and `sfSubstTopAt` -/

def sfShiftGoIter : Nat → Nat → Expr → Expr
  | 0, _, e => e
  | n + 1, j, e => Sf.shiftGo 1 (j : Int) (sfShiftGoIter n j e)

def sfLiftGo (k j : Nat) : Expr → Expr
  | Var n => if n < j then Var n else Var (n + k)
  | EBool b => EBool b
  | Abs t body => Abs t (sfLiftGo k (j + 1) body)
  | App a b => App (sfLiftGo k j a) (sfLiftGo k j b)

def sfSubstTopAt (k : Nat) (s : Expr) : Expr → Expr
  | Var m =>
    if m = k then sfLiftGo k 0 s
    else if m < k then Var m
    else Var (m - 1)
  | EBool b => EBool b
  | Abs t body => Abs t (sfSubstTopAt (k + 1) s body)
  | App a b => App (sfSubstTopAt k s a) (sfSubstTopAt k s b)

theorem sfShiftGoIter_var (n j m : Nat) :
    sfShiftGoIter n j (Var m) = if m < j then Var m else Var (m + n) := by
  induction n with
  | zero =>
    simp only [sfShiftGoIter, Nat.add_zero]
    split <;> rfl
  | succ n ih =>
    simp only [sfShiftGoIter, ih]
    split
    · simp only [Sf.shiftGo, Int.toNat_natCast]
      split
      · rfl
      · omega
    · simp only [Sf.shiftGo, Int.toNat_natCast]
      split
      · omega
      · congr 1

theorem sfShiftGoIter_bool (n j : Nat) (b : Bool) :
    sfShiftGoIter n j (EBool b) = EBool b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sfShiftGoIter, ih, Sf.shiftGo]

theorem sfShiftGoIter_abs (n j : Nat) (t : Typ) (body : Expr) :
    sfShiftGoIter n j (Abs t body) = Abs t (sfShiftGoIter n (j + 1) body) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sfShiftGoIter, ih, Sf.shiftGo]
    have hc : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    rw [hc]

theorem sfShiftGoIter_app (n j : Nat) (a b : Expr) :
    sfShiftGoIter n j (App a b) = App (sfShiftGoIter n j a) (sfShiftGoIter n j b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sfShiftGoIter, ih, Sf.shiftGo]

theorem sf_shiftGo_neg_sfShiftGoIter (k j : Nat) (s : Expr) :
    Sf.shiftGo (-1) ((k + j : Nat) : Int) (sfShiftGoIter (k + 1) j s) =
      sfLiftGo k j s := by
  induction s generalizing j with
  | Var m =>
    rw [sfShiftGoIter_var]
    simp only [sfLiftGo]
    split
    · simp only [Sf.shiftGo, Int.toNat_natCast]
      split
      · rfl
      · omega
    · simp only [Sf.shiftGo, Int.toNat_natCast]
      split
      · omega
      · congr 1; omega
  | EBool b =>
    rw [sfShiftGoIter_bool]
    rfl
  | Abs t body ih =>
    rw [sfShiftGoIter_abs]
    simp only [Sf.shiftGo, sfLiftGo]
    have hc : 1 + ((k + j : Nat) : Int) = ((k + (j + 1) : Nat) : Int) := by omega
    rw [hc, ih (j + 1)]
  | App a b iha ihb =>
    rw [sfShiftGoIter_app]
    simp only [Sf.shiftGo, sfLiftGo, iha j, ihb j]

theorem sf_shiftGo_subst_eq_sfSubstTopAt (k : Nat) (s e : Expr) :
    Sf.shiftGo (-1) (k : Int) (Sf.subst k (sfShiftGoIter (k + 1) 0 s) e) =
      sfSubstTopAt k s e := by
  induction e generalizing k with
  | Var m =>
    simp only [Sf.subst, sfSubstTopAt]
    split
    · have hk : ((k + 0 : Nat) : Int) = (k : Int) := by omega
      rw [← hk]
      exact sf_shiftGo_neg_sfShiftGoIter k 0 s
    · simp only [Sf.shiftGo, Int.toNat_natCast]
      split
      · rfl
      · congr 1; omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [Sf.subst, Sf.shiftGo, sfSubstTopAt]
    have hc : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hc]
    have hsh : Sf.shift 1 (sfShiftGoIter (k + 1) 0 s) = sfShiftGoIter (k + 2) 0 s := rfl
    rw [hsh, ih (k + 1)]
  | App a b iha ihb =>
    simp only [Sf.subst, Sf.shiftGo, sfSubstTopAt, iha k, ihb k]

theorem sf_substTop_eq_sfSubstTopAt (s e : Expr) :
    Sf.substTop s e = sfSubstTopAt 0 s e :=
  sf_shiftGo_subst_eq_sfSubstTopAt 0 s e

theorem sfLiftGo_zero (j : Nat) (s : Expr) : sfLiftGo 0 j s = s := by
  induction s generalizing j with
  | Var m => simp only [sfLiftGo, Nat.add_zero]; split <;> rfl
  | EBool _ => rfl
  | Abs t body ih => simp [sfLiftGo, ih (j + 1)]
  | App a b iha ihb => simp [sfLiftGo, iha j, ihb j]

theorem sf_fromMaybe_pstep_beta (t : Typ) (body e2 : Expr) :
    Sf.fromMaybe (App (Abs t body) e2) (Sf.pstep (App (Abs t body) e2)) =
      Sf.substTop
        (Sf.fromMaybe e2 (Sf.pstep e2))
        (Sf.fromMaybe body (Sf.pstep body)) := rfl

/-! ## 2. No-cancellation invariant `SubDiff` -/

/-- Structural relation between `Sb` and `Sf` outputs at binder depth `d`: at any position where
    they differ, `Sb` has a strictly bound `Var m` (`m < d`) while `Sf` is either non-`Var` or
    `Var n` with `m < n`. -/
inductive SubDiff : Nat → Expr → Expr → Prop where
  | eq (d : Nat) (e : Expr) : SubDiff d e e
  | varLt (d m : Nat) (v : Expr) :
      m < d → (∀ n, v = Var n → m < n) → SubDiff d (Var m) v
  | abs (d : Nat) (t : Typ) {u v : Expr} :
      SubDiff (d + 1) u v → SubDiff d (Abs t u) (Abs t v)
  | app (d : Nat) {u1 u2 v1 v2 : Expr} :
      SubDiff d u1 v1 → SubDiff d u2 v2 → SubDiff d (App u1 u2) (App v1 v2)

theorem SubDiff.mono {d1 d2 : Nat} {u v : Expr} (hle : d1 ≤ d2) (h : SubDiff d1 u v) :
    SubDiff d2 u v := by
  induction h generalizing d2 with
  | eq _ e => exact SubDiff.eq _ e
  | varLt _ m v hlt hgt => exact SubDiff.varLt _ m v (by omega) hgt
  | abs _ t _ ih => exact SubDiff.abs _ t (ih (by omega))
  | app _ _ _ ih1 ih2 => exact SubDiff.app _ (ih1 hle) (ih2 hle)

theorem sfLiftGo_eq_var_inv {k j n : Nat} {v : Expr}
    (h : sfLiftGo k j v = Var n) :
    ∃ r, v = Var r ∧ ((r < j ∧ n = r) ∨ (j ≤ r ∧ n = r + k)) := by
  cases v with
  | Var r =>
    simp only [sfLiftGo] at h
    split at h
    · injection h with hnr
      exact ⟨r, rfl, Or.inl ⟨‹r < j›, hnr.symm⟩⟩
    · injection h with hnr
      exact ⟨r, rfl, Or.inr ⟨by omega, hnr.symm⟩⟩
  | EBool _ => simp [sfLiftGo] at h
  | Abs _ _ => simp [sfLiftGo] at h
  | App _ _ => simp [sfLiftGo] at h

theorem subDiff_sbLiftGo_sfLiftGo_eq (k j : Nat) (e : Expr) :
    SubDiff (k + j) (sbLiftGo k j e) (sfLiftGo k j e) := by
  induction e generalizing j with
  | Var n =>
    simp only [sbLiftGo, sfLiftGo]
    by_cases hlt : n < j
    · have hle : n ≤ j := by omega
      simp only [hle, hlt, ↓reduceIte]
      exact SubDiff.eq _ _
    · by_cases heq : n = j
      · subst heq
        simp only [Nat.le_refl, Nat.lt_irrefl, ↓reduceIte]
        cases k with
        | zero =>
          simp only [Nat.add_zero]
          exact SubDiff.eq _ _
        | succ k' =>
          apply SubDiff.varLt _ _ _ (by omega)
          intro r hr
          injection hr with hnr
          omega
      · have hgt : ¬ (n ≤ j) := by omega
        simp only [hgt, hlt, ↓reduceIte]
        exact SubDiff.eq _ _
  | EBool _ => exact SubDiff.eq _ _
  | Abs t body ih =>
    simp only [sbLiftGo, sfLiftGo]
    apply SubDiff.abs
    have h : k + j + 1 = k + (j + 1) := by omega
    rw [h]
    exact ih (j + 1)
  | App a b iha ihb =>
    exact SubDiff.app _ (iha j) (ihb j)

theorem subDiff_sbLiftGo_sfLiftGo (k j : Nat) {u v : Expr} (h : SubDiff j u v) :
    SubDiff (k + j) (sbLiftGo k j u) (sfLiftGo k j v) := by
  induction h with
  | eq d e => exact subDiff_sbLiftGo_sfLiftGo_eq k d e
  | varLt d m v hlt hgt =>
    simp only [sbLiftGo]
    have hle : m ≤ d := by omega
    simp only [hle, ↓reduceIte]
    apply SubDiff.varLt _ _ _ (by omega)
    intro n hn
    obtain ⟨r, rfl, hcase⟩ := sfLiftGo_eq_var_inv hn
    have hmr : m < r := hgt r rfl
    rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hmr
    · omega
  | abs d t _ ih =>
    simp only [sbLiftGo, sfLiftGo]
    apply SubDiff.abs
    have hc : k + d + 1 = k + (d + 1) := by omega
    rw [hc]
    exact ih
  | app d _ _ ih1 ih2 =>
    exact SubDiff.app _ ih1 ih2

theorem sfSubstTopAt_eq_var_gt {k m n : Nat} {s v : Expr}
    (hlt : m < k) (hgt : ∀ r, v = Var r → m < r)
    (heq : sfSubstTopAt k s v = Var n) : m < n := by
  cases v with
  | Var r =>
    have hmr : m < r := hgt r rfl
    simp only [sfSubstTopAt] at heq
    split at heq
    · obtain ⟨q, _, hq⟩ := sfLiftGo_eq_var_inv heq
      rcases hq with ⟨hqlt, _⟩ | ⟨_, rfl⟩
      · omega
      · omega
    · split at heq
      · injection heq with hnr; omega
      · injection heq with hnr; omega
  | EBool _ => simp [sfSubstTopAt] at heq
  | Abs _ _ => simp [sfSubstTopAt] at heq
  | App _ _ => simp [sfSubstTopAt] at heq

theorem subDiff_sbSubstTopAt_sfSubstTopAt_eq (k : Nat) {s1 s2 : Expr}
    (hs : SubDiff 0 s1 s2) (e : Expr) :
    SubDiff k (sbSubstTopAt k s1 e) (sfSubstTopAt k s2 e) := by
  induction e generalizing k with
  | Var m =>
    simp only [sbSubstTopAt, sfSubstTopAt]
    split
    · simpa using subDiff_sbLiftGo_sfLiftGo k 0 hs
    · split <;> exact SubDiff.eq _ _
  | EBool _ => exact SubDiff.eq _ _
  | Abs t body ih =>
    exact SubDiff.abs _ _ (ih (k + 1))
  | App a b iha ihb =>
    exact SubDiff.app _ (iha k) (ihb k)

theorem subDiff_sbSubstTopAt_sfSubstTopAt (k : Nat) {s1 s2 e1 e2 : Expr}
    (hs : SubDiff 0 s1 s2) (he : SubDiff k e1 e2) :
    SubDiff k (sbSubstTopAt k s1 e1) (sfSubstTopAt k s2 e2) := by
  induction he with
  | eq d e => exact subDiff_sbSubstTopAt_sfSubstTopAt_eq d hs e
  | varLt d m v hlt hgt =>
    simp only [sbSubstTopAt]
    have hne : m ≠ d := by omega
    simp only [hne, hlt, ↓reduceIte]
    apply SubDiff.varLt _ _ _ hlt
    intro n hn
    exact sfSubstTopAt_eq_var_gt hlt hgt hn
  | abs d t _ ih =>
    exact SubDiff.abs _ _ ih
  | app d _ _ ih1 ih2 =>
    exact SubDiff.app _ ih1 ih2

theorem subDiff_fromMaybe_pstep (e : Expr) :
    SubDiff 0 (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e))
              (Sf.fromMaybe e (Sf.pstep e)) := by
  match e with
  | Var _ => exact SubDiff.eq _ _
  | EBool _ => exact SubDiff.eq _ _
  | Abs t body =>
    rw [sb_fromMaybe_pstep_abs, Sf.fromMaybe_pstep_abs]
    exact SubDiff.abs 0 t ((subDiff_fromMaybe_pstep body).mono (Nat.zero_le 1))
  | App (Abs t body) e2 =>
    rw [sb_fromMaybe_pstep_beta, sf_fromMaybe_pstep_beta,
      sb_substTop_eq_sbSubstTopAt, sf_substTop_eq_sfSubstTopAt]
    exact subDiff_sbSubstTopAt_sfSubstTopAt 0
      (subDiff_fromMaybe_pstep e2) (subDiff_fromMaybe_pstep body)
  | App (Var n) e2 =>
    rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    exact SubDiff.app 0 (SubDiff.eq _ _) (subDiff_fromMaybe_pstep e2)
  | App (EBool b) e2 =>
    rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    exact SubDiff.app 0 (SubDiff.eq _ _) (subDiff_fromMaybe_pstep e2)
  | App (App f a) e2 =>
    rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    exact SubDiff.app 0 (subDiff_fromMaybe_pstep (App f a)) (subDiff_fromMaybe_pstep e2)

/-! ## 3. Exact equality characterization for `substTop` and `pstep` -/

theorem sbLiftGo_eq_sfLiftGo_pos_iff {k : Nat} (hk : 1 ≤ k) (j : Nat) (u v : Expr) :
    sbLiftGo k j u = sfLiftGo k j v ↔ u = v ∧ NoOcc j v := by
  induction u generalizing j v with
  | Var n1 =>
    cases v with
    | Var n2 =>
      simp only [sbLiftGo, sfLiftGo, NoOcc]
      constructor
      · intro heq
        split at heq <;> split at heq <;>
          (injection heq with h; exact ⟨by congr 1; try omega, by omega⟩)
      · rintro ⟨heq, hne⟩
        injection heq with h; subst h
        split <;> split <;> first | rfl | omega
    | EBool _ => simp [sbLiftGo, sfLiftGo]; split <;> simp
    | Abs _ _ => simp [sbLiftGo, sfLiftGo]; split <;> simp
    | App _ _ => simp [sbLiftGo, sfLiftGo]; split <;> simp
  | EBool b1 =>
    cases v with
    | Var _ => simp [sbLiftGo, sfLiftGo]; split <;> simp
    | EBool _ => simp [sbLiftGo, sfLiftGo, NoOcc]
    | Abs _ _ => simp [sbLiftGo, sfLiftGo]
    | App _ _ => simp [sbLiftGo, sfLiftGo]
  | Abs t1 b1 ih =>
    cases v with
    | Var _ => simp [sbLiftGo, sfLiftGo]; split <;> simp
    | EBool _ => simp [sbLiftGo, sfLiftGo]
    | Abs t2 b2 =>
      simp only [sbLiftGo, sfLiftGo, NoOcc, Abs.injEq, ih (j + 1) b2, and_assoc]
    | App _ _ => simp [sbLiftGo, sfLiftGo]
  | App a1 b1 iha ihb =>
    cases v with
    | Var _ => simp [sbLiftGo, sfLiftGo]; split <;> simp
    | EBool _ => simp [sbLiftGo, sfLiftGo]
    | Abs _ _ => simp [sbLiftGo, sfLiftGo]
    | App a2 b2 =>
      simp only [sbLiftGo, sfLiftGo, NoOcc, App.injEq, iha j a2, ihb j b2]
      grind

theorem sbSubstTopAt_eq_sfSubstTopAt_imp_body_eq {k : Nat} {s1 s2 e1 e2 : Expr}
    (hdiff : SubDiff k e1 e2)
    (heq : sbSubstTopAt k s1 e1 = sfSubstTopAt k s2 e2) : e1 = e2 := by
  induction hdiff with
  | eq _ _ => rfl
  | varLt d m v hlt hgt =>
    simp only [sbSubstTopAt] at heq
    have hne : m ≠ d := by omega
    simp only [hne, hlt, ↓reduceIte] at heq
    have h := sfSubstTopAt_eq_var_gt hlt hgt heq.symm
    omega
  | abs d t _ ih =>
    simp only [sbSubstTopAt, sfSubstTopAt, Abs.injEq] at heq
    exact congrArg (Abs t) (ih heq.2)
  | app d _ _ ih1 ih2 =>
    simp only [sbSubstTopAt, sfSubstTopAt, App.injEq] at heq
    rw [ih1 heq.1, ih2 heq.2]

theorem sbSubstTopAt_eq_sfSubstTopAt_pos_iff {k : Nat} (hk : 1 ≤ k) (s1 s2 e : Expr) :
    sbSubstTopAt k s1 e = sfSubstTopAt k s2 e ↔ NoOcc k e ∨ (s1 = s2 ∧ NoOcc 0 s2) := by
  induction e generalizing k with
  | Var m =>
    simp only [sbSubstTopAt, sfSubstTopAt, NoOcc]
    by_cases heq : m = k
    · subst heq
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_or]
      exact sbLiftGo_eq_sfLiftGo_pos_iff hk 0 s1 s2
    · simp only [heq, ↓reduceIte, ne_eq, not_false_eq_true, true_or]
  | EBool _ => simp [sbSubstTopAt, sfSubstTopAt, NoOcc]
  | Abs t body ih =>
    simp only [sbSubstTopAt, sfSubstTopAt, Abs.injEq, true_and, NoOcc]
    exact ih (by omega)
  | App a b iha ihb =>
    simp only [sbSubstTopAt, sfSubstTopAt, App.injEq, NoOcc, iha hk, ihb hk]
    grind

theorem hasFreeVarUnderAbs_false_of_noOcc {e : Expr} (h : NoOcc 0 e) :
    hasFreeVarUnderAbs false 0 e = false := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ body _ =>
    simp only [NoOcc] at h
    simp only [hasFreeVarUnderAbs, hasFreeVarUnderAbs_true_eq]
    exact (hasFreeVar_eq_false_iff_noOcc 1 body).mpr h
  | App a b iha ihb =>
    simp only [NoOcc] at h
    simp [hasFreeVarUnderAbs, iha h.1, ihb h.2]

theorem sbSubstTopAt_eq_sfSubstTopAt_zero_iff (s1 s2 e : Expr) :
    sbSubstTopAt 0 s1 e = sfSubstTopAt 0 s2 e ↔
      NoOcc 0 e ∨ (s1 = s2 ∧ (hasFreeVarUnderAbs false 0 e = false ∨ NoOcc 0 s2)) := by
  induction e with
  | Var m =>
    simp only [sbSubstTopAt, sfSubstTopAt, NoOcc, hasFreeVarUnderAbs]
    cases m with
    | zero =>
      simp [sbLiftGo_zero, sfLiftGo_zero]
    | succ m' =>
      simp
  | EBool _ => simp [sbSubstTopAt, sfSubstTopAt, NoOcc]
  | Abs t body _ =>
    simp only [sbSubstTopAt, sfSubstTopAt, Abs.injEq, true_and, NoOcc,
      hasFreeVarUnderAbs, hasFreeVarUnderAbs_true_eq, hasFreeVar_eq_false_iff_noOcc]
    rw [sbSubstTopAt_eq_sfSubstTopAt_pos_iff (Nat.le_refl 1) s1 s2 body]
    grind
  | App a b iha ihb =>
    simp only [sbSubstTopAt, sfSubstTopAt, App.injEq, NoOcc,
      hasFreeVarUnderAbs, Bool.or_eq_false_iff, iha, ihb]
    constructor
    · rintro ⟨ha, hb⟩
      rcases ha with hnoa | ⟨rfl, hfa | hnos⟩
      · rcases hb with hnob | ⟨rfl, hfb | hnos⟩
        · exact Or.inl ⟨hnoa, hnob⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨hasFreeVarUnderAbs_false_of_noOcc hnoa, hfb⟩⟩
        · exact Or.inr ⟨rfl, Or.inr hnos⟩
      · rcases hb with hnob | ⟨_, hfb | hnos⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨hfa, hasFreeVarUnderAbs_false_of_noOcc hnob⟩⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨hfa, hfb⟩⟩
        · exact Or.inr ⟨rfl, Or.inr hnos⟩
      · rcases hb with hnob | ⟨_, _ | _⟩
        · exact Or.inr ⟨rfl, Or.inr hnos⟩
        · exact Or.inr ⟨rfl, Or.inr hnos⟩
        · exact Or.inr ⟨rfl, Or.inr hnos⟩
    · rintro (⟨hnoa, hnob⟩ | ⟨rfl, ⟨hfa, hfb⟩ | hnos⟩)
      · exact ⟨Or.inl hnoa, Or.inl hnob⟩
      · exact ⟨Or.inr ⟨rfl, Or.inl hfa⟩, Or.inr ⟨rfl, Or.inl hfb⟩⟩
      · exact ⟨Or.inr ⟨rfl, Or.inr hnos⟩, Or.inr ⟨rfl, Or.inr hnos⟩⟩

/-! ## 4. Exact control-flow footprint `agree` -/

/-- Exact control-flow footprint of `Sb_shift_var_leq.pstep = Sf.pstep`: holds iff no reachable
    beta-redex substitutes an argument carrying free `Var 0` beneath an `Abs` in its reduced body.
    Calls `Sf.pstep` on redex bodies/arguments, so it is a **control-flow footprint**. -/
def agree : Expr → Bool
  | Var _ | EBool _ => true
  | Abs _ body => agree body
  | App (Abs _ e1) e2 =>
    let e1' := Sf.fromMaybe e1 (Sf.pstep e1)
    let e2' := Sf.fromMaybe e2 (Sf.pstep e2)
    agree e1 && (!hasFreeVar 0 e1' ||
      (agree e2 && (!hasFreeVarUnderAbs false 0 e1' || !hasFreeVar 0 e2')))
  | App e1 e2 => agree e1 && agree e2

theorem agree_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    agree (App e1 e2) = (agree e1 && agree e2) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

theorem sb_pstep_eq_none_iff_sf (e : Expr) :
    Sb_shift_var_leq.pstep e = none ↔ Sf.pstep e = none := by
  induction e with
  | Var _ => simp [Sb_shift_var_leq.pstep, Sf.pstep]
  | EBool _ => simp [Sb_shift_var_leq.pstep, Sf.pstep]
  | Abs t body ih =>
    simp only [Sb_shift_var_leq.pstep, Sf.pstep, Option.bind_eq_bind]
    cases hb : Sb_shift_var_leq.pstep body <;> cases hf : Sf.pstep body <;>
      simp [hb, hf] at ih ⊢
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t body =>
      simp [Sb_shift_var_leq.pstep, Sf.pstep]
    | Var n =>
      simp only [Sb_shift_var_leq.pstep, Sf.pstep]
      cases hb2 : Sb_shift_var_leq.pstep e2 <;> cases hf2 : Sf.pstep e2 <;>
        simp [hb2, hf2] at ih2 ⊢
    | EBool b =>
      simp only [Sb_shift_var_leq.pstep, Sf.pstep]
      cases hb2 : Sb_shift_var_leq.pstep e2 <;> cases hf2 : Sf.pstep e2 <;>
        simp [hb2, hf2] at ih2 ⊢
    | App f a =>
      simp only [Sb_shift_var_leq.pstep, Sf.pstep]
      cases hb1 : Sb_shift_var_leq.pstep (App f a) <;>
      cases hf1 : Sf.pstep (App f a) <;>
      cases hb2 : Sb_shift_var_leq.pstep e2 <;>
      cases hf2 : Sf.pstep e2 <;>
        simp [hb1, hf1, hb2, hf2] at ih1 ih2 ⊢

theorem sb_fromMaybe_eq_sf_fromMaybe_iff_pstep_eq (e : Expr) :
    Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e) = Sf.fromMaybe e (Sf.pstep e) ↔
      Sb_shift_var_leq.pstep e = Sf.pstep e := by
  have hnone := sb_pstep_eq_none_iff_sf e
  cases hb : Sb_shift_var_leq.pstep e <;> cases hf : Sf.pstep e
  · simp [Sb_shift_var_leq.fromMaybe, Sf.fromMaybe]
  · simp [hb, hf] at hnone
  · simp [hb, hf] at hnone
  · simp [Sb_shift_var_leq.fromMaybe, Sf.fromMaybe]

theorem sb_fromMaybe_eq_sf_fromMaybe_iff_agree (e : Expr) :
    Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e) = Sf.fromMaybe e (Sf.pstep e) ↔
      agree e = true := by
  induction e with
  | Var _ => simp [Sb_shift_var_leq.pstep, Sf.pstep, Sb_shift_var_leq.fromMaybe, Sf.fromMaybe, agree]
  | EBool _ => simp [Sb_shift_var_leq.pstep, Sf.pstep, Sb_shift_var_leq.fromMaybe, Sf.fromMaybe, agree]
  | Abs t body ih =>
    rw [sb_fromMaybe_pstep_abs, Sf.fromMaybe_pstep_abs]
    simp only [Abs.injEq, true_and, agree]
    exact ih
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t body =>
      rw [sb_fromMaybe_pstep_beta, sf_fromMaybe_pstep_beta,
        sb_substTop_eq_sbSubstTopAt, sf_substTop_eq_sfSubstTopAt]
      rw [sb_fromMaybe_pstep_abs, Sf.fromMaybe_pstep_abs] at ih1
      simp only [Abs.injEq, true_and, agree] at ih1
      simp only [agree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        hasFreeVar_eq_false_iff_noOcc]
      constructor
      · intro heq
        have hbody_eq := sbSubstTopAt_eq_sfSubstTopAt_imp_body_eq (subDiff_fromMaybe_pstep body) heq
        rw [hbody_eq] at heq
        have hcond := (sbSubstTopAt_eq_sfSubstTopAt_zero_iff _ _ _).mp heq
        refine ⟨ih1.mp hbody_eq, ?_⟩
        rcases hcond with hno1 | ⟨he2_eq, hfu | hno2⟩
        · exact Or.inl hno1
        · exact Or.inr ⟨ih2.mp he2_eq, Or.inl hfu⟩
        · exact Or.inr ⟨ih2.mp he2_eq, Or.inr hno2⟩
      · rintro ⟨ha1, hrest⟩
        have hbody_eq := ih1.mpr ha1
        rw [hbody_eq]
        rw [sbSubstTopAt_eq_sfSubstTopAt_zero_iff]
        rcases hrest with hno1 | ⟨ha2, hfu | hno2⟩
        · exact Or.inl hno1
        · exact Or.inr ⟨ih2.mpr ha2, Or.inl hfu⟩
        · exact Or.inr ⟨ih2.mpr ha2, Or.inr hno2⟩
    | Var n =>
      have hna : ∀ t b, Var n ≠ Abs t b := fun _ _ h => by cases h
      rw [sb_fromMaybe_pstep_app_nonabs hna, Sf.fromMaybe_pstep_app_nonabs hna, agree_app_nonabs hna]
      simp only [App.injEq, Bool.and_eq_true, ih1, ih2]
    | EBool b =>
      have hna : ∀ t e, EBool b ≠ Abs t e := fun _ _ h => by cases h
      rw [sb_fromMaybe_pstep_app_nonabs hna, Sf.fromMaybe_pstep_app_nonabs hna, agree_app_nonabs hna]
      simp only [App.injEq, Bool.and_eq_true, ih1, ih2]
    | App f a =>
      have hna : ∀ t e, App f a ≠ Abs t e := fun _ _ h => by cases h
      rw [sb_fromMaybe_pstep_app_nonabs hna, Sf.fromMaybe_pstep_app_nonabs hna, agree_app_nonabs hna]
      simp only [App.injEq, Bool.and_eq_true, ih1, ih2]

theorem sb_pstep_eq_sf_pstep_iff_agree (e : Expr) :
    Sb_shift_var_leq.pstep e = Sf.pstep e ↔ agree e = true :=
  (sb_fromMaybe_eq_sf_fromMaybe_iff_pstep_eq e).symm.trans
    (sb_fromMaybe_eq_sf_fromMaybe_iff_agree e)

end STLC.Claims.shift_var_leq
