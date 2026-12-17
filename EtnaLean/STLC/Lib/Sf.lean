import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Variants.SpecSf
/-!
# The correct STLC code `Sf` against the specification

Correctness library for `Variants/Sf.lean` and `Variants/SpecSf.lean`:
1. Weakening and strengthening for `shiftGo` / `shift`.
2. Typing preservation for `subst` and `substTop`.
3. Typing preservation for `pstep` and `multistep`.
4. Fix correctness: `prop_SinglePreserve` and `prop_MultiPreserve` return `some true` on every
   well-typed closed term (and satisfy `Etna.Holds` unconditionally).

Proof guide: `rocq-etna/stlc/StlcLib.v`.
-/

namespace STLC.Sf
open STLC Typ Expr STLC.SpecLib

/-! ## 1. Weakening and strengthening (`shiftGo`, `shift`) -/

/-- Lifting by `1` at cutoff `D.length` preserves typing when inserting `A` at index `D.length`. -/
theorem getTyp_shiftGo_pos_eq (D G : Ctx) (A : Typ) (e : Expr) :
    getTyp (D ++ A :: G) (shiftGo 1 (D.length : Int) e) = getTyp (D ++ G) e := by
  induction e generalizing D with
  | Var n =>
    simp only [shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [getTyp_var, List.getElem?_append_left hlt]
    · rename_i hge
      have hle : D.length ≤ n := Nat.le_of_not_lt hge
      have hidx : ((n : Int) + 1).toNat = n + 1 := by omega
      rw [hidx]
      simp only [getTyp_var]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right hle]
      have hsub : n + 1 - D.length = (n - D.length) + 1 := by omega
      rw [hsub]
      rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [shiftGo, getTyp_abs]
    have hlen : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]
      omega
    rw [hlen]
    exact congrArg (Option.map (TFun t)) (ih (t :: D))
  | App e1 e2 ih1 ih2 =>
    simp only [shiftGo, getTyp_app, ih1 D, ih2 D]

theorem getTyp_shiftGo_pos (D G : Ctx) (A : Typ) {e : Expr} {T : Typ}
    (h : getTyp (D ++ G) e = some T) :
    getTyp (D ++ A :: G) (shiftGo 1 (D.length : Int) e) = some T := by
  rw [getTyp_shiftGo_pos_eq, h]

theorem getTyp_shift_one_eq (ctx : Ctx) (A : Typ) (e : Expr) :
    getTyp (A :: ctx) (shift 1 e) = getTyp ctx e :=
  getTyp_shiftGo_pos_eq [] ctx A e

theorem getTyp_shift_one {ctx : Ctx} {A T : Typ} {e : Expr} (h : getTyp ctx e = some T) :
    getTyp (A :: ctx) (shift 1 e) = some T := by
  rw [getTyp_shift_one_eq, h]

/-- Lifting by `1` at cutoff `k` leaves `Var k` unused. -/
theorem noOcc_shiftGo_one_cut (e : Expr) (k : Nat) :
    NoOcc k (shiftGo 1 (k : Int) e) := by
  induction e generalizing k with
  | Var n =>
    simp only [shiftGo, Int.toNat_natCast]
    split <;> simp only [NoOcc] <;> omega
  | EBool _ => trivial
  | Abs t e ih =>
    simp only [shiftGo, NoOcc]
    have hcut : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact ih (k + 1)
  | App e1 e2 ih1 ih2 =>
    exact ⟨ih1 k, ih2 k⟩

/-- Lifting by `1` at cutoff `k ≤ j` moves non-occurrence of `Var j` to `Var (j + 1)`. -/
theorem noOcc_shiftGo_one_of_le (e : Expr) {k j : Nat} (hk : k ≤ j) (h : NoOcc j e) :
    NoOcc (j + 1) (shiftGo 1 (k : Int) e) := by
  induction e generalizing k j with
  | Var n =>
    simp only [NoOcc] at h
    simp only [shiftGo, Int.toNat_natCast]
    split <;> simp only [NoOcc] <;> omega
  | EBool _ => trivial
  | Abs t e ih =>
    simp only [NoOcc] at h
    simp only [shiftGo, NoOcc]
    have hcut : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact ih (by omega) h
  | App e1 e2 ih1 ih2 =>
    exact ⟨ih1 hk h.1, ih2 hk h.2⟩

/-- Substituting a term without `Var c` at index `c` leaves `Var c` unused. -/
theorem noOcc_subst (e : Expr) (c : Nat) {s : Expr} (hs : NoOcc c s) :
    NoOcc c (subst c s e) := by
  induction e generalizing c s with
  | Var n =>
    simp only [subst]
    split
    · exact hs
    · rename_i hne
      exact hne
  | EBool _ => trivial
  | Abs t e ih =>
    simp only [subst, NoOcc]
    exact ih (c + 1) (noOcc_shiftGo_one_of_le s (Nat.zero_le c) hs)
  | App e1 e2 ih1 ih2 =>
    exact ⟨ih1 c hs, ih2 c hs⟩

/-- Lowering by `1` at cutoff `D.length` removes the unused binder `A` at index `D.length`. -/
theorem getTyp_shiftGo_neg_eq (D G : Ctx) (A : Typ) {e : Expr} (h : NoOcc D.length e) :
    getTyp (D ++ G) (shiftGo (-1) (D.length : Int) e) = getTyp (D ++ A :: G) e := by
  induction e generalizing D with
  | Var n =>
    simp only [NoOcc] at h
    simp only [shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [getTyp_var, List.getElem?_append_left hlt]
    · rename_i hge
      have hidx : ((n : Int) + (-1)).toNat = n - 1 := by omega
      rw [hidx]
      simp only [getTyp_var]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have hsub : n - D.length = (n - 1 - D.length) + 1 := by omega
      rw [hsub]
      rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [NoOcc] at h
    simp only [shiftGo, getTyp_abs]
    have hlen : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]
      omega
    rw [hlen]
    exact congrArg (Option.map (TFun t)) (ih (t :: D) h)
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at h
    simp only [shiftGo, getTyp_app, ih1 D h.1, ih2 D h.2]

theorem getTyp_shiftGo_neg (D G : Ctx) (A : Typ) {e : Expr} {T : Typ}
    (hno : NoOcc D.length e) (h : getTyp (D ++ A :: G) e = some T) :
    getTyp (D ++ G) (shiftGo (-1) (D.length : Int) e) = some T := by
  rw [getTyp_shiftGo_neg_eq D G A hno, h]

/-! ## 2. Substitution (`subst`, `substTop`) -/

/-- Substituting a term of type `A` for `Var n` (with `ctx[n]? = some A`) preserves typing. -/
theorem getTyp_subst_eq {ctx : Ctx} {n : Nat} {s : Expr} {A : Typ}
    (hn : ctx[n]? = some A) (hs : getTyp ctx s = some A) (e : Expr) :
    getTyp ctx (subst n s e) = getTyp ctx e := by
  induction e generalizing ctx n s with
  | Var m =>
    simp only [subst]
    split
    · rename_i heq
      subst heq
      rw [getTyp_var, hs, hn]
    · rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [subst, getTyp_abs]
    have hn' : (t :: ctx)[n + 1]? = some A := hn
    have hs' : getTyp (t :: ctx) (shift 1 s) = some A := getTyp_shift_one hs
    exact congrArg (Option.map (TFun t)) (ih hn' hs')
  | App e1 e2 ih1 ih2 =>
    simp only [subst, getTyp_app, ih1 hn hs, ih2 hn hs]

theorem getTyp_subst {ctx : Ctx} {n : Nat} {s e : Expr} {A T : Typ}
    (he : getTyp ctx e = some T) (hn : ctx[n]? = some A) (hs : getTyp ctx s = some A) :
    getTyp ctx (subst n s e) = some T := by
  rw [getTyp_subst_eq hn hs, he]

/-- Top-level beta-substitution removes the bound variable `A` and preserves typing. -/
theorem getTyp_substTop_eq {ctx : Ctx} {e2 : Expr} {A : Typ}
    (he2 : getTyp ctx e2 = some A) (e1 : Expr) :
    getTyp ctx (substTop e2 e1) = getTyp (A :: ctx) e1 := by
  unfold substTop shift
  have hno : NoOcc ([] : Ctx).length (subst 0 (shiftGo 1 0 e2) e1) :=
    noOcc_subst e1 0 (noOcc_shiftGo_one_cut e2 0)
  have hneg : getTyp ctx (shiftGo (-1) 0 (subst 0 (shiftGo 1 0 e2) e1)) =
      getTyp (A :: ctx) (subst 0 (shiftGo 1 0 e2) e1) :=
    getTyp_shiftGo_neg_eq [] ctx A hno
  exact hneg.trans (getTyp_subst_eq (ctx := A :: ctx) (n := 0) (A := A) rfl (getTyp_shift_one he2) e1)

theorem getTyp_substTop {ctx : Ctx} {e1 e2 : Expr} {A B : Typ}
    (he1 : getTyp (A :: ctx) e1 = some B) (he2 : getTyp ctx e2 = some A) :
    getTyp ctx (substTop e2 e1) = some B := by
  rw [getTyp_substTop_eq he2, he1]

/-! ## 3. Parallel step and multistep preservation (`pstep`, `multistep`) -/

theorem fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    fromMaybe (Abs t e) (pstep (Abs t e)) = Abs t (fromMaybe e (pstep e)) := by
  simp only [pstep, Option.bind_eq_bind]
  cases pstep e <;> rfl

theorem fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    fromMaybe (App e1 e2) (pstep (App e1 e2)) =
      App (fromMaybe e1 (pstep e1)) (fromMaybe e2 (pstep e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [pstep]
    cases pstep (Var n) <;> cases pstep e2 <;> rfl
  | EBool b =>
    simp only [pstep]
    cases pstep (EBool b) <;> cases pstep e2 <;> rfl
  | App f a =>
    simp only [pstep]
    cases pstep (App f a) <;> cases pstep e2 <;> rfl

/-- Parallel reduction (defaulting to the input when in normal form) preserves typing. -/
theorem getTyp_fromMaybe_pstep {ctx : Ctx} {e : Expr} {T : Typ}
    (h : getTyp ctx e = some T) :
    getTyp ctx (fromMaybe e (pstep e)) = some T := by
  induction e generalizing ctx T with
  | Var n => exact h
  | EBool b => exact h
  | Abs t e ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some h
    rw [fromMaybe_pstep_abs, getTyp_abs, ih hu]
    rfl
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    have h1' := ih1 h1
    have h2' := ih2 h2
    cases e1 with
    | Abs t b =>
      simp only [pstep, fromMaybe]
      rw [fromMaybe_pstep_abs] at h1'
      obtain ⟨U, hfun, hb'⟩ := getTyp_abs_some h1'
      injection hfun with ht hu
      subst ht; subst hu
      exact getTyp_substTop hb' h2'
    | Var n =>
      rw [fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq h1' h2'
    | EBool b =>
      rw [fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq h1' h2'
    | App f a =>
      rw [fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq h1' h2'

/-- Subject reduction for one parallel step `Sf.pstep`. -/
theorem getTyp_pstep {ctx : Ctx} {e e' : Expr} {T : Typ}
    (h : getTyp ctx e = some T) (hs : pstep e = some e') :
    getTyp ctx e' = some T := by
  have hfm := getTyp_fromMaybe_pstep h
  rw [hs] at hfm
  exact hfm

/-- Any type-preserving single-step function yields a type-preserving `multistep`. -/
theorem getTyp_multistep_of_step {step : Expr → Option Expr}
    (hstep : ∀ ctx e e' T, getTyp ctx e = some T → step e = some e' → getTyp ctx e' = some T)
    {ctx : Ctx} {f : Nat} {e e' : Expr} {T : Typ}
    (h : getTyp ctx e = some T) (hm : multistep f step e = some e') :
    getTyp ctx e' = some T := by
  induction f generalizing e with
  | zero => contradiction
  | succ f ih =>
    simp only [multistep] at hm
    cases hs : step e with
    | none =>
      rw [hs] at hm
      injection hm with heq
      subst heq
      exact h
    | some e1 =>
      rw [hs] at hm
      exact ih (hstep ctx e e1 T h hs) hm

/-- Subject reduction for `Sf.multistep f Sf.pstep`. -/
theorem getTyp_multistep {ctx : Ctx} {f : Nat} {e e' : Expr} {T : Typ}
    (h : getTyp ctx e = some T) (hm : multistep f pstep e = some e') :
    getTyp ctx e' = some T :=
  getTyp_multistep_of_step (fun _ _ _ _ => getTyp_pstep) h hm

end STLC.Sf

/-! ## 4. The properties of `SpecSf` on valid inputs -/

namespace STLC.SpecSf
open STLC Typ Expr STLC.SpecLib STLC.Sf Etna

theorem prop_SinglePreserve_valid {e : Expr} (h : isJust (mt e) = true) :
    prop_SinglePreserve e = some true := by
  obtain ⟨t, ht⟩ := isJust_eq_true_iff.mp h
  simp only [prop_SinglePreserve, ht, Option.some.injEq]
  exact mtypeCheck_eq_true_iff.mpr (fun e' hs => getTyp_pstep ht hs)

theorem prop_MultiPreserve_valid {e : Expr} (h : isJust (mt e) = true) :
    prop_MultiPreserve e = some true := by
  obtain ⟨t, ht⟩ := isJust_eq_true_iff.mp h
  simp only [prop_MultiPreserve, ht, Option.some.injEq]
  exact mtypeCheck_eq_true_iff.mpr (fun e' hm => getTyp_multistep ht hm)

theorem prop_SinglePreserve_holds (e : Expr) : Holds (prop_SinglePreserve e) := by
  unfold Holds
  cases h : mt e with
  | none => simp [prop_SinglePreserve, h]
  | some t =>
    rw [prop_SinglePreserve_valid (isJust_eq_true_iff.mpr ⟨t, h⟩)]
    decide

theorem prop_MultiPreserve_holds (e : Expr) : Holds (prop_MultiPreserve e) := by
  unfold Holds
  cases h : mt e with
  | none => simp [prop_MultiPreserve, h]
  | some t =>
    rw [prop_MultiPreserve_valid (isJust_eq_true_iff.mpr ⟨t, h⟩)]
    decide

end STLC.SpecSf
