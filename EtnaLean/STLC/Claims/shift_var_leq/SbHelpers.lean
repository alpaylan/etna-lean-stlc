import EtnaLean.STLC.Claims.shift_var_leq.TypingHelpers
/-!
# Buggy-code (`Sb_shift_var_leq`) helpers and `bugFree` soundness

1. Basic equations for `Sb.fromMaybe`, `Sb.pstep`, `Sb.shiftGo`, `Sb.subst`.
2. Direct closed form `sbSubstTopAt` / `sbLiftGo` for `Sb.substTop`, with exact typing equations.
3. Preservation of `NoOcc` (`!hasFreeVar`), `mustKeepFreeVar → hasFreeVar`, `noOtherAbs`, and
   `!hasFreeVarUnderAbs false 0` under `Sb.pstep`.
4. Soundness of `bugFree`: `bugFree ctx e = true` guarantees type preservation under `Sb.pstep`.
-/

namespace STLC.Claims.shift_var_leq
open STLC Typ Expr STLC.SpecLib

/-! ## 1. Basic `Sb` equations -/

theorem sb_fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    Sb_shift_var_leq.fromMaybe (Abs t e) (Sb_shift_var_leq.pstep (Abs t e)) =
      Abs t (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) := by
  simp only [Sb_shift_var_leq.pstep, Option.bind_eq_bind]
  cases Sb_shift_var_leq.pstep e <;> rfl

theorem sb_fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb_shift_var_leq.fromMaybe (App e1 e2) (Sb_shift_var_leq.pstep (App e1 e2)) =
      App (Sb_shift_var_leq.fromMaybe e1 (Sb_shift_var_leq.pstep e1))
          (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [Sb_shift_var_leq.pstep]
    cases Sb_shift_var_leq.pstep (Var n) <;> cases Sb_shift_var_leq.pstep e2 <;> rfl
  | EBool b =>
    simp only [Sb_shift_var_leq.pstep]
    cases Sb_shift_var_leq.pstep (EBool b) <;> cases Sb_shift_var_leq.pstep e2 <;> rfl
  | App f a =>
    simp only [Sb_shift_var_leq.pstep]
    cases Sb_shift_var_leq.pstep (App f a) <;> cases Sb_shift_var_leq.pstep e2 <;> rfl

theorem sb_fromMaybe_pstep_beta (t : Typ) (body e2 : Expr) :
    Sb_shift_var_leq.fromMaybe (App (Abs t body) e2)
      (Sb_shift_var_leq.pstep (App (Abs t body) e2)) =
    Sb_shift_var_leq.substTop
      (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2))
      (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body)) := rfl

theorem sb_subst_eq_self_of_noOcc (k : Nat) (s : Expr) {e : Expr} (h : NoOcc k e) :
    Sb_shift_var_leq.subst k s e = e := by
  induction e generalizing k s with
  | Var m =>
    simp only [NoOcc] at h
    simp [Sb_shift_var_leq.subst, h]
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [NoOcc] at h
    simp [Sb_shift_var_leq.subst, ih (k + 1) _ h]
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at h
    simp [Sb_shift_var_leq.subst, ih1 k s h.1, ih2 k s h.2]

theorem sb_substTop_eq_shift_neg_of_noOcc (s : Expr) {e : Expr} (h : NoOcc 0 e) :
    Sb_shift_var_leq.substTop s e = Sb_shift_var_leq.shift (-1) e := by
  unfold Sb_shift_var_leq.substTop
  rw [sb_subst_eq_self_of_noOcc 0 _ h]

theorem getTyp_sb_shiftGo_neg_eq (D G : Ctx) (A : Typ) {e : Expr} (h : NoOcc D.length e) :
    getTyp (D ++ G) (Sb_shift_var_leq.shiftGo (-1) (D.length : Int) e) =
      getTyp (D ++ A :: G) e := by
  induction e generalizing D with
  | Var n =>
    simp only [NoOcc] at h
    simp only [Sb_shift_var_leq.shiftGo]
    split
    · rename_i hle
      have hlt : n < D.length := by omega
      simp only [getTyp_var, List.getElem?_append_left hlt]
    · rename_i hgt
      have hidx : ((n : Int) + -1).toNat = n - 1 := by omega
      rw [hidx]
      simp only [getTyp_var]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have hsub : n - D.length = (n - 1 - D.length) + 1 := by omega
      rw [hsub]
      rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [NoOcc] at h
    simp only [Sb_shift_var_leq.shiftGo, getTyp_abs]
    have hc : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]; omega
    rw [hc]
    exact congrArg (Option.map (TFun t)) (ih (t :: D) h)
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at h
    simp only [Sb_shift_var_leq.shiftGo, getTyp_app, ih1 D h.1, ih2 D h.2]

/-! ## 2. Closed form for `Sb.substTop`: `sbLiftGo` and `sbSubstTopAt` -/

/-- `n`-fold iteration of `Sb.shiftGo 1 j`. -/
def sbShiftGoIter : Nat → Nat → Expr → Expr
  | 0, _, e => e
  | n + 1, j, e => Sb_shift_var_leq.shiftGo 1 (j : Int) (sbShiftGoIter n j e)

/-- Closed form of `Sb.shiftGo (-1) (k + j) (sbShiftGoIter (k + 1) j s)`. -/
def sbLiftGo (k j : Nat) : Expr → Expr
  | Var n => if n ≤ j then Var n else Var (n + k)
  | EBool b => EBool b
  | Abs t body => Abs t (sbLiftGo k (j + 1) body)
  | App a b => App (sbLiftGo k j a) (sbLiftGo k j b)

theorem sbShiftGoIter_var (n j m : Nat) :
    sbShiftGoIter n j (Var m) = if m ≤ j then Var m else Var (m + n) := by
  induction n with
  | zero =>
    simp only [sbShiftGoIter, Nat.add_zero]
    split <;> rfl
  | succ n ih =>
    simp only [sbShiftGoIter, ih]
    split
    · rename_i hle
      simp only [Sb_shift_var_leq.shiftGo]
      split
      · rfl
      · omega
    · rename_i hgt
      simp only [Sb_shift_var_leq.shiftGo]
      split
      · omega
      · congr 1

theorem sbShiftGoIter_bool (n j : Nat) (b : Bool) :
    sbShiftGoIter n j (EBool b) = EBool b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sbShiftGoIter, ih, Sb_shift_var_leq.shiftGo]

theorem sbShiftGoIter_abs (n j : Nat) (t : Typ) (body : Expr) :
    sbShiftGoIter n j (Abs t body) = Abs t (sbShiftGoIter n (j + 1) body) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sbShiftGoIter, ih, Sb_shift_var_leq.shiftGo]
    have hc : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    rw [hc]

theorem sbShiftGoIter_app (n j : Nat) (a b : Expr) :
    sbShiftGoIter n j (App a b) = App (sbShiftGoIter n j a) (sbShiftGoIter n j b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sbShiftGoIter, ih, Sb_shift_var_leq.shiftGo]

theorem sb_shiftGo_neg_sbShiftGoIter (k j : Nat) (s : Expr) :
    Sb_shift_var_leq.shiftGo (-1) ((k + j : Nat) : Int) (sbShiftGoIter (k + 1) j s) =
      sbLiftGo k j s := by
  induction s generalizing j with
  | Var m =>
    rw [sbShiftGoIter_var]
    simp only [sbLiftGo]
    split
    · simp only [Sb_shift_var_leq.shiftGo]
      split
      · rfl
      · omega
    · simp only [Sb_shift_var_leq.shiftGo]
      split
      · omega
      · congr 1; omega
  | EBool b =>
    rw [sbShiftGoIter_bool]
    rfl
  | Abs t body ih =>
    rw [sbShiftGoIter_abs]
    simp only [Sb_shift_var_leq.shiftGo, sbLiftGo]
    have hc : 1 + ((k + j : Nat) : Int) = ((k + (j + 1) : Nat) : Int) := by omega
    rw [hc, ih (j + 1)]
  | App a b iha ihb =>
    rw [sbShiftGoIter_app]
    simp only [Sb_shift_var_leq.shiftGo, sbLiftGo, iha j, ihb j]

/-- Closed form of `Sb.shiftGo (-1) k (Sb.subst k (sbShiftGoIter (k + 1) 0 s) e)`. -/
def sbSubstTopAt (k : Nat) (s : Expr) : Expr → Expr
  | Var m =>
    if m = k then sbLiftGo k 0 s
    else if m < k then Var m
    else Var (m - 1)
  | EBool b => EBool b
  | Abs t body => Abs t (sbSubstTopAt (k + 1) s body)
  | App a b => App (sbSubstTopAt k s a) (sbSubstTopAt k s b)

theorem sb_shiftGo_subst_eq_sbSubstTopAt (k : Nat) (s e : Expr) :
    Sb_shift_var_leq.shiftGo (-1) (k : Int)
      (Sb_shift_var_leq.subst k (sbShiftGoIter (k + 1) 0 s) e) =
    sbSubstTopAt k s e := by
  induction e generalizing k with
  | Var m =>
    simp only [Sb_shift_var_leq.subst, sbSubstTopAt]
    split
    · rename_i heq
      have hk : ((k + 0 : Nat) : Int) = (k : Int) := by omega
      rw [← hk]
      exact sb_shiftGo_neg_sbShiftGoIter k 0 s
    · rename_i hne
      simp only [Sb_shift_var_leq.shiftGo]
      split <;> split
      · rfl
      · omega
      · omega
      · congr 1; omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [Sb_shift_var_leq.subst, Sb_shift_var_leq.shiftGo, sbSubstTopAt]
    have hc : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hc]
    have hsh : Sb_shift_var_leq.shift 1 (sbShiftGoIter (k + 1) 0 s) =
        sbShiftGoIter (k + 2) 0 s := rfl
    rw [hsh, ih (k + 1)]
  | App a b iha ihb =>
    simp only [Sb_shift_var_leq.subst, Sb_shift_var_leq.shiftGo, sbSubstTopAt, iha k, ihb k]

theorem sb_substTop_eq_sbSubstTopAt (s e : Expr) :
    Sb_shift_var_leq.substTop s e = sbSubstTopAt 0 s e :=
  sb_shiftGo_subst_eq_sbSubstTopAt 0 s e

theorem sbLiftGo_zero (j : Nat) (s : Expr) : sbLiftGo 0 j s = s := by
  induction s generalizing j with
  | Var m => simp only [sbLiftGo, Nat.add_zero]; split <;> rfl
  | EBool _ => rfl
  | Abs t body ih => simp [sbLiftGo, ih (j + 1)]
  | App a b iha ihb => simp [sbLiftGo, iha j, ihb j]

/-! ## 3. Exact typing of `sbLiftGo` and `sbSubstTopAt` -/

theorem getTyp_sbLiftGo (S D : Ctx) (t0 : Typ) (G : Ctx) (s : Expr) :
    getTyp (S ++ D ++ t0 :: G) (sbLiftGo D.length S.length s) =
      getTyp (S ++ (match D with | [] => t0 | tk :: _ => tk) :: G) s := by
  induction s generalizing S with
  | Var n =>
    simp only [sbLiftGo]
    split
    · rename_i hle
      by_cases hlt : n < S.length
      · simp only [getTyp_var, List.append_assoc, List.getElem?_append_left hlt]
      · have heq : n = S.length := by omega
        subst heq
        simp only [getTyp_var, List.append_assoc,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        cases D <;> rfl
    · rename_i hgt
      simp only [getTyp_var, List.append_assoc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      rw [List.getElem?_append_right (by omega)]
      have h1 : n + D.length - S.length - D.length = (n - S.length - 1) + 1 := by omega
      have h2 : n - S.length = (n - S.length - 1) + 1 := by omega
      rw [h1, h2]
      rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [sbLiftGo, getTyp_abs]
    exact congrArg (Option.map (TFun t)) (ih (t :: S))
  | App a b iha ihb =>
    simp only [sbLiftGo, getTyp_app, iha S, ihb S]

theorem getTyp_sbLiftGo_noOcc (S D G : Ctx) {s : Expr} (hno : NoOcc S.length s) :
    getTyp (S ++ D ++ G) (sbLiftGo D.length S.length s) = getTyp (S ++ G) s := by
  induction s generalizing S with
  | Var n =>
    simp only [NoOcc] at hno
    simp only [sbLiftGo]
    split
    · rename_i hle
      have hlt : n < S.length := by omega
      simp only [getTyp_var, List.append_assoc, List.getElem?_append_left hlt]
    · rename_i hgt
      simp only [getTyp_var, List.append_assoc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      rw [List.getElem?_append_right (by omega)]
      have hsub : n + D.length - S.length - D.length = n - S.length := by omega
      rw [hsub]
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [NoOcc] at hno
    simp only [sbLiftGo, getTyp_abs]
    exact congrArg (Option.map (TFun t)) (ih (t :: S) hno)
  | App a b iha ihb =>
    simp only [NoOcc] at hno
    simp only [sbLiftGo, getTyp_app, iha S hno.1, ihb S hno.2]

theorem getTyp_sbSubstTopAt_of_noOcc_body (D G : Ctx) (t1 : Typ) (s : Expr) {e : Expr}
    (hno : NoOcc D.length e) :
    getTyp (D ++ G) (sbSubstTopAt D.length s e) = getTyp (D ++ t1 :: G) e := by
  induction e generalizing D with
  | Var m =>
    simp only [NoOcc] at hno
    simp only [sbSubstTopAt]
    split
    · exact absurd ‹m = D.length› hno
    · split
      · rename_i hlt
        simp only [getTyp_var, List.getElem?_append_left hlt]
      · rename_i hge
        simp only [getTyp_var]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hsub : m - D.length = (m - 1 - D.length) + 1 := by omega
        rw [hsub]
        rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [NoOcc] at hno
    simp only [sbSubstTopAt, getTyp_abs]
    exact congrArg (Option.map (TFun t)) (ih (t :: D) hno)
  | App a b iha ihb =>
    simp only [NoOcc] at hno
    simp only [sbSubstTopAt, getTyp_app, iha D hno.1, ihb D hno.2]

theorem getTyp_sbSubstTopAt_of_noOcc_arg (D G : Ctx) {t1 : Typ} {s : Expr}
    (hno : NoOcc 0 s) (hs : getTyp G s = some t1) (e : Expr) :
    getTyp (D ++ G) (sbSubstTopAt D.length s e) = getTyp (D ++ t1 :: G) e := by
  induction e generalizing D with
  | Var m =>
    simp only [sbSubstTopAt]
    split
    · rename_i heq
      subst heq
      have hl := getTyp_sbLiftGo_noOcc [] D G hno
      simp only [List.nil_append, List.length_nil] at hl
      rw [hl, hs]
      simp [getTyp_var]
    · split
      · rename_i hlt
        simp only [getTyp_var, List.getElem?_append_left hlt]
      · rename_i hne hge
        simp only [getTyp_var]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hsub : m - D.length = (m - 1 - D.length) + 1 := by omega
        rw [hsub]
        rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [sbSubstTopAt, getTyp_abs]
    exact congrArg (Option.map (TFun t)) (ih (t :: D))
  | App a b iha ihb =>
    simp only [sbSubstTopAt, getTyp_app, iha D, ihb D]

theorem getTyp_sbSubstTopAt_of_noOtherAbs (D G : Ctx) {t0 t1 : Typ} {s : Expr}
    (hs : getTyp (t0 :: G) s = some t1) {e : Expr}
    (hhead : ∀ tk, D.head? = some tk → tk = t0)
    (hno : noOtherAbs t0 e = true) :
    getTyp (D ++ t0 :: G) (sbSubstTopAt D.length s e) =
      getTyp (D ++ t1 :: t0 :: G) e := by
  induction e generalizing D with
  | Var m =>
    simp only [sbSubstTopAt]
    split
    · rename_i heq
      subst heq
      have hl := getTyp_sbLiftGo [] D t0 G s
      simp only [List.nil_append, List.length_nil] at hl
      rw [hl]
      cases D with
      | nil =>
        simp [hs, getTyp_var]
      | cons tk D' =>
        have htk : tk = t0 := hhead tk rfl
        subst htk
        simp [hs, getTyp_var]
    · split
      · rename_i hlt
        simp only [getTyp_var, List.getElem?_append_left hlt]
      · rename_i hne hge
        simp only [getTyp_var]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hsub : m - D.length = (m - 1 - D.length) + 1 := by omega
        rw [hsub]
        rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noOtherAbs, Bool.and_eq_true, decide_eq_true_eq] at hno
    simp only [sbSubstTopAt, getTyp_abs]
    have hhead' : ∀ tk, (t :: D).head? = some tk → tk = t0 := by
      intro tk hk
      simp only [List.head?_cons, Option.some.injEq] at hk
      exact hk ▸ hno.1
    exact congrArg (Option.map (TFun t)) (ih (t :: D) hhead' hno.2)
  | App a b iha ihb =>
    simp only [noOtherAbs, Bool.and_eq_true] at hno
    simp only [sbSubstTopAt, getTyp_app, iha D hhead hno.1, ihb D hhead hno.2]

theorem getTyp_sbSubstTopAt_of_noUnderAbs (G : Ctx) {t0 t1 : Typ} {s : Expr}
    (hs : getTyp (t0 :: G) s = some t1) {e : Expr}
    (hno : hasFreeVarUnderAbs false 0 e = false) :
    getTyp (t0 :: G) (sbSubstTopAt 0 s e) = getTyp (t1 :: t0 :: G) e := by
  induction e with
  | Var m =>
    simp only [sbSubstTopAt]
    cases m with
    | zero =>
      simp [sbLiftGo_zero, hs, getTyp_var]
    | succ m' =>
      simp [getTyp_var]
  | EBool _ => rfl
  | Abs t body _ =>
    simp only [hasFreeVarUnderAbs, hasFreeVarUnderAbs_true_eq] at hno
    have hno' : NoOcc ([t] : Ctx).length body :=
      (hasFreeVar_eq_false_iff_noOcc 1 body).mp hno
    simp only [sbSubstTopAt, getTyp_abs]
    exact congrArg (Option.map (TFun t))
      (getTyp_sbSubstTopAt_of_noOcc_body [t] (t0 :: G) t1 s hno')
  | App a b iha ihb =>
    simp only [hasFreeVarUnderAbs, Bool.or_eq_false_iff] at hno
    simp only [sbSubstTopAt, getTyp_app, iha hno.1, ihb hno.2]

/-! ## 4. Invariant preservation under `Sb.pstep` -/

theorem noOcc_sbLiftGo_pos {k : Nat} (hk : 1 ≤ k) (j : Nat) (s : Expr) :
    NoOcc (k + j) (sbLiftGo k j s) := by
  induction s generalizing j with
  | Var m =>
    simp only [sbLiftGo]
    split <;> simp only [NoOcc] <;> omega
  | EBool _ => trivial
  | Abs t body ih =>
    simp only [sbLiftGo, NoOcc]
    have h : k + j + 1 = k + (j + 1) := by omega
    rw [h]
    exact ih (j + 1)
  | App a b iha ihb =>
    exact ⟨iha j, ihb j⟩

theorem noOcc_sbLiftGo_of_noOcc (k j d : Nat) {s : Expr} (h : NoOcc (j + d) s) :
    NoOcc (k + j + d) (sbLiftGo k j s) := by
  induction s generalizing j with
  | Var m =>
    simp only [NoOcc] at h
    simp only [sbLiftGo]
    split <;> simp only [NoOcc] <;> omega
  | EBool _ => trivial
  | Abs t body ih =>
    simp only [NoOcc] at h
    simp only [sbLiftGo, NoOcc]
    have h1 : j + d + 1 = (j + 1) + d := by omega
    have h2 : k + j + d + 1 = k + (j + 1) + d := by omega
    rw [h2]
    exact ih (j + 1) (h1 ▸ h)
  | App a b iha ihb =>
    simp only [NoOcc] at h
    exact ⟨iha j h.1, ihb j h.2⟩

theorem noOcc_sbSubstTopAt (k d : Nat) {s e : Expr}
    (hs : NoOcc d s) (he : NoOcc (k + d + 1) e) :
    NoOcc (k + d) (sbSubstTopAt k s e) := by
  induction e generalizing k with
  | Var m =>
    simp only [NoOcc] at he
    simp only [sbSubstTopAt]
    split
    · have hl := noOcc_sbLiftGo_of_noOcc k 0 d (by simpa using hs)
      simpa using hl
    · split <;> simp only [NoOcc] <;> omega
  | EBool _ => trivial
  | Abs t body ih =>
    simp only [NoOcc] at he
    simp only [sbSubstTopAt, NoOcc]
    have h1 : k + d + 1 + 1 = (k + 1) + d + 1 := by omega
    have h2 : k + d + 1 = (k + 1) + d := by omega
    rw [h2]
    exact ih (k + 1) (h1 ▸ he)
  | App a b iha ihb =>
    simp only [NoOcc] at he
    exact ⟨iha k he.1, ihb k he.2⟩

theorem noOcc_fromMaybe_pstep {d : Nat} {e : Expr} (h : NoOcc d e) :
    NoOcc d (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) := by
  induction e generalizing d with
  | Var _ => exact h
  | EBool _ => trivial
  | Abs t body ih =>
    rw [sb_fromMaybe_pstep_abs]
    exact ih h
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at h
    cases e1 with
    | Abs t body =>
      rw [sb_fromMaybe_pstep_beta, sb_substTop_eq_sbSubstTopAt]
      have hb := ih1 h.1
      rw [sb_fromMaybe_pstep_abs] at hb
      have he2 := ih2 h.2
      simpa using noOcc_sbSubstTopAt 0 d he2 (by simpa [NoOcc] using hb)
    | Var n =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact ⟨ih1 h.1, ih2 h.2⟩
    | EBool b =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact ⟨ih1 h.1, ih2 h.2⟩
    | App f a =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact ⟨ih1 h.1, ih2 h.2⟩

theorem hasFreeVar_false_fromMaybe_pstep {d : Nat} {e : Expr}
    (h : hasFreeVar d e = false) :
    hasFreeVar d (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) = false :=
  (hasFreeVar_eq_false_iff_noOcc d _).mpr
    (noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc d e).mp h))

theorem hasFreeVar_sbSubstTopAt_of_succ (k d : Nat) (s : Expr) {e : Expr}
    (h : hasFreeVar (k + d + 1) e = true) :
    hasFreeVar (k + d) (sbSubstTopAt k s e) = true := by
  induction e generalizing k with
  | Var m =>
    simp only [hasFreeVar, beq_iff_eq] at h
    subst h
    simp only [sbSubstTopAt]
    split
    · omega
    · split
      · omega
      · simp [hasFreeVar]
  | EBool _ => simp [hasFreeVar] at h
  | Abs t body ih =>
    simp only [hasFreeVar] at h
    simp only [sbSubstTopAt, hasFreeVar]
    have h1 : k + d + 1 + 1 = (k + 1) + d + 1 := by omega
    have h2 : k + d + 1 = (k + 1) + d := by omega
    rw [h2]
    exact ih (k + 1) (h1 ▸ h)
  | App a b iha ihb =>
    simp only [hasFreeVar, Bool.or_eq_true] at h
    simp only [sbSubstTopAt, hasFreeVar, Bool.or_eq_true]
    rcases h with ha | hb
    · exact Or.inl (iha k ha)
    · exact Or.inr (ihb k hb)

theorem hasFreeVar_fromMaybe_pstep_of_mustKeep {d : Nat} {e : Expr}
    (h : mustKeepFreeVar d e = true) :
    hasFreeVar d (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) = true := by
  induction e generalizing d with
  | Var m =>
    simpa [Sb_shift_var_leq.pstep, Sb_shift_var_leq.fromMaybe, mustKeepFreeVar, hasFreeVar] using h
  | EBool _ => simp [mustKeepFreeVar] at h
  | Abs t body ih =>
    rw [sb_fromMaybe_pstep_abs]
    exact ih h
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t body =>
      simp only [mustKeepFreeVar] at h
      rw [sb_fromMaybe_pstep_beta, sb_substTop_eq_sbSubstTopAt]
      have hb := ih1 h
      rw [sb_fromMaybe_pstep_abs] at hb
      simp only [hasFreeVar] at hb
      simpa using hasFreeVar_sbSubstTopAt_of_succ 0 d _ (by simpa using hb)
    | Var n =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [mustKeepFreeVar, Bool.or_eq_true] at h
      simp only [hasFreeVar, Bool.or_eq_true]
      rcases h with h1 | h2
      · exact Or.inl (ih1 h1)
      · exact Or.inr (ih2 h2)
    | EBool b =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [mustKeepFreeVar, Bool.or_eq_true] at h
      simp only [hasFreeVar, Bool.or_eq_true]
      rcases h with h1 | h2
      · exact Or.inl (ih1 h1)
      · exact Or.inr (ih2 h2)
    | App f a =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [mustKeepFreeVar, Bool.or_eq_true] at h
      simp only [hasFreeVar, Bool.or_eq_true]
      rcases h with h1 | h2
      · exact Or.inl (ih1 h1)
      · exact Or.inr (ih2 h2)

theorem noOtherAbs_sbLiftGo (t0 : Typ) (k j : Nat) {s : Expr}
    (h : noOtherAbs t0 s = true) :
    noOtherAbs t0 (sbLiftGo k j s) = true := by
  induction s generalizing j with
  | Var _ => simp only [sbLiftGo]; split <;> rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noOtherAbs, Bool.and_eq_true] at h
    simp [sbLiftGo, noOtherAbs, h.1, ih (j + 1) h.2]
  | App a b iha ihb =>
    simp only [noOtherAbs, Bool.and_eq_true] at h
    simp [sbLiftGo, noOtherAbs, iha j h.1, ihb j h.2]

theorem noOtherAbs_sbSubstTopAt (t0 : Typ) (k : Nat) {s e : Expr}
    (hs : noOtherAbs t0 s = true) (he : noOtherAbs t0 e = true) :
    noOtherAbs t0 (sbSubstTopAt k s e) = true := by
  induction e generalizing k with
  | Var _ =>
    simp only [sbSubstTopAt]
    split
    · exact noOtherAbs_sbLiftGo t0 k 0 hs
    · split <;> rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noOtherAbs, Bool.and_eq_true] at he
    simp [sbSubstTopAt, noOtherAbs, he.1, ih (k + 1) he.2]
  | App a b iha ihb =>
    simp only [noOtherAbs, Bool.and_eq_true] at he
    simp [sbSubstTopAt, noOtherAbs, iha k he.1, ihb k he.2]

theorem noOtherAbs_fromMaybe_pstep (t0 : Typ) {e : Expr} (h : noOtherAbs t0 e = true) :
    noOtherAbs t0 (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) = true := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t body ih =>
    rw [sb_fromMaybe_pstep_abs]
    simp only [noOtherAbs, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | App e1 e2 ih1 ih2 =>
    simp only [noOtherAbs, Bool.and_eq_true] at h
    cases e1 with
    | Abs t body =>
      rw [sb_fromMaybe_pstep_beta, sb_substTop_eq_sbSubstTopAt]
      have h1 := ih1 h.1
      rw [sb_fromMaybe_pstep_abs] at h1
      simp only [noOtherAbs, Bool.and_eq_true] at h1
      exact noOtherAbs_sbSubstTopAt t0 0 (ih2 h.2) h1.2
    | Var n =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp [noOtherAbs, ih1 h.1, ih2 h.2]
    | EBool b =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp [noOtherAbs, ih1 h.1, ih2 h.2]
    | App f a =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp [noOtherAbs, ih1 h.1, ih2 h.2]

/-- Crucially relies on the `n ≤ c` bug: substituting `s` beneath `k ≥ 1` binders captures
    `Var 0` of `s` at index `< k`, so `NoOcc k (sbLiftGo k 0 s)` holds unconditionally. -/
theorem noOcc_sbSubstTopAt_pos {k : Nat} (hk : 1 ≤ k) (s : Expr) {e : Expr}
    (he : NoOcc (k + 1) e) :
    NoOcc k (sbSubstTopAt k s e) := by
  induction e generalizing k with
  | Var m =>
    simp only [NoOcc] at he
    simp only [sbSubstTopAt]
    split
    · simpa using noOcc_sbLiftGo_pos hk 0 s
    · split <;> simp only [NoOcc] <;> omega
  | EBool _ => trivial
  | Abs t body ih =>
    simp only [NoOcc] at he
    simp only [sbSubstTopAt, NoOcc]
    exact ih (by omega) he
  | App a b iha ihb =>
    simp only [NoOcc] at he
    exact ⟨iha hk he.1, ihb hk he.2⟩

theorem hasFreeVarUnderAbs_false_sbSubstTopAt {s e : Expr}
    (hs : hasFreeVarUnderAbs false 0 s = false) (he : NoOcc 1 e) :
    hasFreeVarUnderAbs false 0 (sbSubstTopAt 0 s e) = false := by
  induction e with
  | Var m =>
    simp only [sbSubstTopAt]
    cases m with
    | zero => simpa [sbLiftGo_zero] using hs
    | succ m' => rfl
  | EBool _ => rfl
  | Abs t body _ =>
    simp only [NoOcc] at he
    simp only [sbSubstTopAt, hasFreeVarUnderAbs, hasFreeVarUnderAbs_true_eq]
    exact (hasFreeVar_eq_false_iff_noOcc 1 _).mpr (noOcc_sbSubstTopAt_pos (Nat.le_refl 1) s he)
  | App a b iha ihb =>
    simp only [NoOcc] at he
    simp [sbSubstTopAt, hasFreeVarUnderAbs, iha he.1, ihb he.2]

theorem hasFreeVarUnderAbs_false_fromMaybe_pstep {e : Expr}
    (h : hasFreeVarUnderAbs false 0 e = false) :
    hasFreeVarUnderAbs false 0
      (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) = false := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t body _ =>
    rw [sb_fromMaybe_pstep_abs]
    simp only [hasFreeVarUnderAbs, hasFreeVarUnderAbs_true_eq] at h ⊢
    exact hasFreeVar_false_fromMaybe_pstep h
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeVarUnderAbs, Bool.or_eq_false_iff] at h
    cases e1 with
    | Abs t body =>
      rw [sb_fromMaybe_pstep_beta, sb_substTop_eq_sbSubstTopAt]
      simp only [hasFreeVarUnderAbs, hasFreeVarUnderAbs_true_eq] at h
      have hbody : NoOcc 1 (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body)) :=
        noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 1 body).mp h.1)
      exact hasFreeVarUnderAbs_false_sbSubstTopAt (ih2 h.2) hbody
    | Var n =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp [hasFreeVarUnderAbs, ih1 h.1, ih2 h.2]
    | EBool b =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp [hasFreeVarUnderAbs, ih1 h.1, ih2 h.2]
    | App f a =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp [hasFreeVarUnderAbs, ih1 h.1, ih2 h.2]

/-! ## 5. Soundness of `bugFree` -/

/-- Every closed term (typed in `[]`) has no free variables at any index. -/
theorem noOcc_of_getTyp_closed (D : Ctx) {e : Expr} {T : Typ}
    (h : getTyp D e = some T) : NoOcc D.length e := by
  induction e generalizing D T with
  | Var m =>
    simp only [getTyp_var] at h
    simp only [NoOcc]
    intro heq; subst heq
    simp at h
  | EBool _ => trivial
  | Abs t body ih =>
    obtain ⟨U, _, hb⟩ := getTyp_abs_some h
    exact ih (t :: D) hb
  | App a b iha ihb =>
    obtain ⟨A, ha, hb⟩ := getTyp_app_some h
    exact ⟨iha D ha, ihb D hb⟩

/-- On any `bugFree` well-typed term, `Sb.pstep` preserves typing. -/
theorem getTyp_fromMaybe_pstep_of_bugFree {ctx : Ctx} {e : Expr} {T : Typ}
    (hbf : bugFree ctx e = true) (ht : getTyp ctx e = some T) :
    getTyp ctx (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) = some T := by
  induction e generalizing ctx T with
  | Var _ => exact ht
  | EBool _ => exact ht
  | Abs t body ih =>
    obtain ⟨U, rfl, hb⟩ := getTyp_abs_some ht
    rw [sb_fromMaybe_pstep_abs, getTyp_abs, ih hbf hb]
    rfl
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    cases e1 with
    | Abs t body =>
      simp only [bugFree, Bool.and_eq_true] at hbf
      rcases hbf with ⟨⟨hbf1, hbf2⟩, hguard⟩
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
      injection hfun with htA hUT
      subst htA; subst hUT
      have hb' := ih1 hbf1 (by rw [getTyp_abs, hb]; rfl)
      rw [sb_fromMaybe_pstep_abs] at hb'
      obtain ⟨U', hfun', hbody'⟩ := getTyp_abs_some hb'
      injection hfun' with _ hU'
      subst hU'
      have he2' := ih2 hbf2 h2
      rw [sb_fromMaybe_pstep_beta, sb_substTop_eq_sbSubstTopAt]
      cases ctx with
      | nil =>
        have hno2 : NoOcc 0 (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) :=
          noOcc_of_getTyp_closed [] he2'
        have hsub := getTyp_sbSubstTopAt_of_noOcc_arg [] [] hno2 he2'
          (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body))
        simpa [hbody'] using hsub
      | cons t0 G =>
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hguard
        rcases hguard with (hf2 | hfu1) | hnoa
        · have hno2 : NoOcc 0 (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) :=
            noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 e2).mp hf2)
          have hsub := getTyp_sbSubstTopAt_of_noOcc_arg [] (t0 :: G) hno2 he2'
            (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body))
          simpa [hbody'] using hsub
        · have hfu1' := hasFreeVarUnderAbs_false_fromMaybe_pstep hfu1
          rw [getTyp_sbSubstTopAt_of_noUnderAbs G he2' hfu1', hbody']
        · have hnoa' := noOtherAbs_fromMaybe_pstep t0 hnoa
          have hsub := getTyp_sbSubstTopAt_of_noOtherAbs [] G he2'
            (fun _ hk => by simp at hk) hnoa'
          simpa [hbody'] using hsub
    | Var n =>
      simp only [bugFree, Bool.and_eq_true] at hbf
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (ih1 rfl h1) (ih2 hbf.2 h2)
    | EBool b =>
      simp only [bugFree, Bool.and_eq_true] at hbf
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (ih1 rfl h1) (ih2 hbf.2 h2)
    | App f a =>
      simp only [bugFree, Bool.and_eq_true] at hbf
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (ih1 hbf.1 h1) (ih2 hbf.2 h2)

end STLC.Claims.shift_var_leq
