import EtnaLean.STLC.Claims.subst_abs_no_shift.Pred
import EtnaLean.STLC.Lib.Sf
/-!
# STLC/subst_abs_no_shift: bug soundness, fix correctness, and fix soundness

Mutant `subst_abs_no_shift` omits `shift 1` on the substituted term `s` in the `Abs` branch of
`subst`: `Abs t e => Abs t (subst (n + 1) s e)` instead of `Abs t (subst (n + 1) (shift 1 s) e)`.

- **Bug soundness (`bug_sound`)**: PROVED. On valid inputs with `member x = true`, `Sb.pstep`
  breaks `SinglePreserve`.
- **Fix correctness (`fix_correct`)**: PROVED directly from `SpecSf.prop_SinglePreserve_holds`.
- **Fix soundness (`fix_sound_refuted`)**: REFUTED by a minimal 6-node valid witness `w_fix`
  where variable capture lands on another binder of the same type `TBool`.
- **FS quantification**:
  - `SinglePreserve` factors through `alphaOpt o := o.map (getTyp [])`
    (`prop_SinglePreserve_Sb_factors`, `prop_SinglePreserve_Sf_factors`, `P_iff_Pf_of_alphaOpt_eq`),
    but no projection `α` works on all of `¬b` (`no_projection_on_not_member`) because `b` is
    incomplete (`incompleteness_witness`).
  - No refinement `Sf = r ∘ Sb` exists (`no_refinement`).
  - At a single β-contraction, `Sb.substTop s e = Sf.substTop s e ↔ hasFreeVar 0 s = false ∨
    hasBoundVar 0 e = false` (`Sb_substTop_eq_Sf_substTop_iff`).
  - Across `pstep`, `bugFree` is a pure-input sound sufficient condition (`footprint_sound_bugFree`).
    The true footprint `F := {x | Sb.pstep x.e ≠ Sf.pstep x.e}` satisfies `b ⊆ F`
    (`member_imp_pstep_ne`), and `F \ b` splits into predicate incompleteness `B \ b`
    (`incompleteness_witness`) and true collateral changes `F \ B` (`collateral_witness`).
    Neither `bugFree` nor "no executed redex triggers the bug" is exact on nested parallel steps
    (`erasure_witness`, `double_bug_cancel_witness`).
-/

namespace STLC.Claims.subst_abs_no_shift
open STLC Typ Expr STLC.SpecLib Etna

abbrev Sb_pstep := STLC.Sb_subst_abs_no_shift.pstep
abbrev Sf_pstep := STLC.Sf.pstep

/-- One parallel step under `Sb`, defaulting to the input when in normal form. -/
def stepSb (e : Expr) : Expr :=
  Sb_subst_abs_no_shift.fromMaybe e (Sb_subst_abs_no_shift.pstep e)

/-- One parallel step under `Sf`, defaulting to the input when in normal form. -/
def stepSf (e : Expr) : Expr :=
  Sf.fromMaybe e (Sf.pstep e)

/-! ## 1. Shared syntactic, shift, and `bugFree` helpers -/

theorem Sb_shiftGo_eq_Sf (d c : Int) (e : Expr) :
    Sb_subst_abs_no_shift.shiftGo d c e = Sf.shiftGo d c e := by
  induction e generalizing c with
  | Var n => rfl
  | EBool b => rfl
  | Abs t e ih => simp [Sb_subst_abs_no_shift.shiftGo, Sf.shiftGo, ih]
  | App e1 e2 ih1 ih2 => simp [Sb_subst_abs_no_shift.shiftGo, Sf.shiftGo, ih1, ih2]

theorem Sb_shift_eq_Sf (d : Int) (e : Expr) :
    Sb_subst_abs_no_shift.shift d e = Sf.shift d e :=
  Sb_shiftGo_eq_Sf d 0 e

theorem Sb_fromMaybe_eq_Sf {α : Type} (a : α) (o : Option α) :
    Sb_subst_abs_no_shift.fromMaybe a o = Sf.fromMaybe a o := by
  cases o <;> rfl

theorem stepSb_var (n : Nat) : stepSb (Var n) = Var n := rfl

theorem stepSb_abs (t : Typ) (e : Expr) :
    stepSb (Abs t e) = Abs t (stepSb e) := by
  unfold stepSb
  simp only [Sb_subst_abs_no_shift.pstep, Option.bind_eq_bind]
  cases Sb_subst_abs_no_shift.pstep e <;> rfl

theorem stepSb_app_abs (t : Typ) (e1 e2 : Expr) :
    stepSb (App (Abs t e1) e2) = Sb_subst_abs_no_shift.substTop (stepSb e2) (stepSb e1) := rfl

theorem stepSb_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    stepSb (App e1 e2) = App (stepSb e1) (stepSb e2) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n | EBool _ | App _ _ =>
    unfold stepSb
    simp only [Sb_subst_abs_no_shift.pstep]
    cases Sb_subst_abs_no_shift.pstep _ <;> cases Sb_subst_abs_no_shift.pstep e2 <;> rfl

theorem pstep_app_nonabs_eq {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b)
    (h1 : Sb_pstep e1 = Sf_pstep e1) (h2 : Sb_pstep e2 = Sf_pstep e2) :
    Sb_pstep (App e1 e2) = Sf_pstep (App e1 e2) := by
  unfold Sb_pstep Sf_pstep at h1 h2 ⊢
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ | EBool _ =>
    simp only [Sb_subst_abs_no_shift.pstep, Sf.pstep, h2]
    cases Sf.pstep e2 <;> rfl
  | App _ _ =>
    simp only [Sb_subst_abs_no_shift.pstep, Sf.pstep]
    rw [h1, h2]
    cases Sf.pstep _ <;> cases Sf.pstep e2 <;> rfl

theorem bugFree_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    bugFree (App e1 e2) = (bugFree e1 && bugFree e2) := by
  cases e1 with | Abs t b => exact absurd rfl (h t b) | _ => rfl

theorem staysIllTyped_app_nonabs (ctx' : Ctx) {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    staysIllTyped ctx' (App e1 e2) =
      (staysIllTyped ctx' e1 || staysIllTyped ctx' e2 ||
        match getTyp ctx' e1, getTyp ctx' e2 with
        | some TBool, _ => true
        | some (TFun t1 _), some t2 => t1 != t2
        | _, _ => false) := by
  cases e1 with | Abs t b => exact absurd rfl (h t b) | _ => rfl

theorem substBreaks_app_nonabs (ctx : Ctx) (tArg : Typ) (e2 : Expr) (γ : Ctx)
    {f a : Expr} (h : ∀ t b, f ≠ Abs t b) :
    substBreaks ctx tArg e2 γ (App f a) =
      ((substBreaks ctx tArg e2 γ f && subPreserves γ.length a) ||
       (substBreaks ctx tArg e2 γ a && subPreserves γ.length f)) := by
  cases f with | Abs t b => exact absurd rfl (h t b) | _ => rfl

theorem failsInCtx_app_nonabs (ctx : Ctx) {f a : Expr} (h : ∀ t b, f ≠ Abs t b) :
    failsInCtx ctx (App f a) =
      ((failsInCtx ctx f && bugFree a) || (failsInCtx ctx a && bugFree f)) := by
  cases f with | Abs t b => exact absurd rfl (h t b) | _ => rfl

theorem hasVar_eq_false_iff_noOcc (n : Nat) (e : Expr) :
    hasVar n e = false ↔ NoOcc n e := by
  induction e generalizing n with
  | Var m => simp [hasVar, NoOcc]
  | EBool _ => simp [hasVar, NoOcc]
  | Abs _ e ih => exact ih (n + 1)
  | App e1 e2 ih1 ih2 => simp [hasVar, NoOcc, ih1, ih2]

theorem hasBoundVar_eq_false_of_hasVar {n : Nat} {e : Expr} (h : hasVar n e = false) :
    hasBoundVar n e = false := by
  induction e generalizing n with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ e => exact h
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [hasBoundVar, ih1 h.1, ih2 h.2]

theorem hasVar_eq_false_of_hasFreeVar {d n : Nat} (hd : d ≤ n) {e : Expr}
    (h : hasFreeVar d e = false) : hasVar n e = false := by
  induction e generalizing d n with
  | Var m =>
    simp only [hasFreeVar, decide_eq_false_iff_not, Nat.not_le] at h
    simp only [hasVar, beq_eq_false_iff_ne]
    omega
  | EBool _ => rfl
  | Abs _ e ih => exact ih (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeVar, Bool.or_eq_false_iff] at h
    simp [hasVar, ih1 hd h.1, ih2 hd h.2]

theorem shiftGo_eq_of_hasFreeVar_false (d : Int) {c : Nat} {e : Expr}
    (h : hasFreeVar c e = false) : Sf.shiftGo d (c : Int) e = e := by
  induction e generalizing c with
  | Var m =>
    simp only [hasFreeVar, decide_eq_false_iff_not, Nat.not_le] at h
    simp [Sf.shiftGo, h]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.shiftGo]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut, ih h]
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeVar, Bool.or_eq_false_iff] at h
    simp [Sf.shiftGo, ih1 h.1, ih2 h.2]

theorem shift_eq_of_closed (d : Int) {e : Expr} (h : hasFreeVar 0 e = false) :
    Sf.shift d e = e :=
  shiftGo_eq_of_hasFreeVar_false d (c := 0) h

theorem hasVar_shiftGo_one {c n : Nat} (hc : c ≤ n) {e : Expr} (h : hasVar n e = false) :
    hasVar (n + 1) (Sf.shiftGo 1 (c : Int) e) = false :=
  (hasVar_eq_false_iff_noOcc _ _).mpr
    (Sf.noOcc_shiftGo_one_of_le e hc ((hasVar_eq_false_iff_noOcc _ _).mp h))

theorem hasVar_shiftGo_one_self (c : Nat) (e : Expr) :
    hasVar c (Sf.shiftGo 1 (c : Int) e) = false :=
  (hasVar_eq_false_iff_noOcc _ _).mpr (Sf.noOcc_shiftGo_one_cut e c)

theorem hasFreeVar_shiftGo_one {c d : Nat} (hc : c ≤ d) {e : Expr}
    (h : hasFreeVar d e = false) : hasFreeVar (d + 1) (Sf.shiftGo 1 (c : Int) e) = false := by
  induction e generalizing c d with
  | Var m =>
    simp only [hasFreeVar, decide_eq_false_iff_not, Nat.not_le] at h
    simp only [Sf.shiftGo, Int.toNat_natCast]
    split <;> (simp only [hasFreeVar, decide_eq_false_iff_not]; omega)
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.shiftGo, hasFreeVar]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact ih (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeVar, Bool.or_eq_false_iff] at h
    simp [Sf.shiftGo, hasFreeVar, ih1 hc h.1, ih2 hc h.2]

theorem hasBoundVar_shiftGo_one {c n : Nat} (hc : c ≤ n) {e : Expr}
    (h : hasBoundVar n e = false) : hasBoundVar (n + 1) (Sf.shiftGo 1 (c : Int) e) = false := by
  induction e generalizing c n with
  | Var m => simp only [Sf.shiftGo]; split <;> rfl
  | EBool _ => rfl
  | Abs t e _ =>
    simp only [Sf.shiftGo, hasBoundVar]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact hasVar_shiftGo_one (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [hasBoundVar, Bool.or_eq_false_iff] at h
    simp [Sf.shiftGo, hasBoundVar, ih1 hc h.1, ih2 hc h.2]

theorem hasVar_shiftGo_neg {c n : Nat} (hc : c ≤ n) {e : Expr}
    (hcut : hasVar c e = false) (hn : hasVar (n + 1) e = false) :
    hasVar n (Sf.shiftGo (-1) (c : Int) e) = false := by
  induction e generalizing c n with
  | Var m =>
    simp only [hasVar, beq_eq_false_iff_ne] at hcut hn
    simp only [Sf.shiftGo, Int.toNat_natCast]
    split <;> (simp only [hasVar, beq_eq_false_iff_ne]; omega)
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.shiftGo, hasVar]
    have h1 : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [h1]
    exact ih (by omega) hcut hn
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at hcut hn
    simp [Sf.shiftGo, hasVar, ih1 hc hcut.1 hn.1, ih2 hc hcut.2 hn.2]

theorem hasFreeVar_shiftGo_neg {c d : Nat} (hc : c ≤ d) {e : Expr}
    (hcut : hasVar c e = false) (hd : hasFreeVar (d + 1) e = false) :
    hasFreeVar d (Sf.shiftGo (-1) (c : Int) e) = false := by
  induction e generalizing c d with
  | Var m =>
    simp only [hasVar, beq_eq_false_iff_ne] at hcut
    simp only [hasFreeVar, decide_eq_false_iff_not, Nat.not_le] at hd
    simp only [Sf.shiftGo, Int.toNat_natCast]
    split <;> (simp only [hasFreeVar, decide_eq_false_iff_not]; omega)
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.shiftGo, hasFreeVar]
    have h1 : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [h1]
    exact ih (by omega) hcut hd
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at hcut
    simp only [hasFreeVar, Bool.or_eq_false_iff] at hd
    simp [Sf.shiftGo, hasFreeVar, ih1 hc hcut.1 hd.1, ih2 hc hcut.2 hd.2]

theorem hasBoundVar_shiftGo_neg {c n : Nat} (hc : c ≤ n) {e : Expr}
    (hcut : hasVar c e = false) (hn : hasBoundVar (n + 1) e = false) :
    hasBoundVar n (Sf.shiftGo (-1) (c : Int) e) = false := by
  induction e generalizing c n with
  | Var m => simp only [Sf.shiftGo]; split <;> rfl
  | EBool _ => rfl
  | Abs t e _ =>
    simp only [Sf.shiftGo, hasBoundVar]
    have h1 : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [h1]
    exact hasVar_shiftGo_neg (by omega) hcut hn
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at hcut
    simp only [hasBoundVar, Bool.or_eq_false_iff] at hn
    simp [Sf.shiftGo, hasBoundVar, ih1 hc hcut.1 hn.1, ih2 hc hcut.2 hn.2]

theorem Sb_subst_eq_of_hasVar_false {n : Nat} {s e : Expr} (h : hasVar n e = false) :
    Sb_subst_abs_no_shift.subst n s e = e := by
  induction e generalizing n s with
  | Var m =>
    simp only [hasVar, beq_eq_false_iff_ne] at h
    simp [Sb_subst_abs_no_shift.subst, h]
  | EBool _ => rfl
  | Abs t e ih => simp [Sb_subst_abs_no_shift.subst, ih h]
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [Sb_subst_abs_no_shift.subst, ih1 h.1, ih2 h.2]

theorem Sf_subst_eq_of_hasVar_false {n : Nat} {s e : Expr} (h : hasVar n e = false) :
    Sf.subst n s e = e := by
  induction e generalizing n s with
  | Var m =>
    simp only [hasVar, beq_eq_false_iff_ne] at h
    simp [Sf.subst, h]
  | EBool _ => rfl
  | Abs t e ih => simp [Sf.subst, ih h]
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp [Sf.subst, ih1 h.1, ih2 h.2]

theorem Sb_subst_eq_Sf_subst_of_closed {n : Nat} {s : Expr} (hs : hasFreeVar 0 s = false)
    (e : Expr) : Sb_subst_abs_no_shift.subst n s e = Sf.subst n s e := by
  induction e generalizing n with
  | Var m => rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_subst_abs_no_shift.subst, Sf.subst]
    rw [shift_eq_of_closed 1 hs, ih]
  | App e1 e2 ih1 ih2 => simp [Sb_subst_abs_no_shift.subst, Sf.subst, ih1, ih2]

theorem Sb_subst_eq_Sf_subst_of_hasBoundVar_false {n : Nat} {s e : Expr}
    (hb : hasBoundVar n e = false) : Sb_subst_abs_no_shift.subst n s e = Sf.subst n s e := by
  induction e generalizing n with
  | Var m => rfl
  | EBool _ => rfl
  | Abs t e _ =>
    simp only [Sb_subst_abs_no_shift.subst, Sf.subst]
    rw [Sb_subst_eq_of_hasVar_false hb, Sf_subst_eq_of_hasVar_false hb]
  | App e1 e2 ih1 ih2 =>
    simp only [hasBoundVar, Bool.or_eq_false_iff] at hb
    simp [Sb_subst_abs_no_shift.subst, Sf.subst, ih1 hb.1, ih2 hb.2]

theorem Sb_substTop_eq_Sf_substTop {s e : Expr}
    (h : hasFreeVar 0 s = false ∨ hasBoundVar 0 e = false) :
    Sb_subst_abs_no_shift.substTop s e = Sf.substTop s e := by
  unfold Sb_subst_abs_no_shift.substTop Sf.substTop
  rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf]
  rcases h with hs | he
  · have hs1 : hasFreeVar 0 (Sf.shift 1 s) = false := by
      rw [shift_eq_of_closed 1 hs]; exact hs
    rw [Sb_subst_eq_Sf_subst_of_closed hs1]
  · rw [Sb_subst_eq_Sf_subst_of_hasBoundVar_false he]

theorem hasVar_Sf_subst_self {k : Nat} {s : Expr} (hs : hasVar k s = false) (e : Expr) :
    hasVar k (Sf.subst k s e) = false :=
  (hasVar_eq_false_iff_noOcc _ _).mpr
    (Sf.noOcc_subst e k ((hasVar_eq_false_iff_noOcc _ _).mp hs))

theorem hasVar_Sf_subst {k n : Nat} {s e : Expr}
    (hs : hasVar n s = false) (he : hasVar n e = false) :
    hasVar n (Sf.subst k s e) = false := by
  induction e generalizing k n s with
  | Var m => simp only [Sf.subst]; split <;> assumption
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.subst, hasVar]
    exact ih (hasVar_shiftGo_one (Nat.zero_le n) hs) he
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at he
    simp [Sf.subst, hasVar, ih1 hs he.1, ih2 hs he.2]

theorem hasFreeVar_Sf_subst {k d : Nat} {s e : Expr}
    (hs : hasFreeVar d s = false) (he : hasFreeVar d e = false) :
    hasFreeVar d (Sf.subst k s e) = false := by
  induction e generalizing k d s with
  | Var m => simp only [Sf.subst]; split <;> assumption
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.subst, hasFreeVar]
    exact ih (hasFreeVar_shiftGo_one (Nat.zero_le d) hs) he
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeVar, Bool.or_eq_false_iff] at he
    simp [Sf.subst, hasFreeVar, ih1 hs he.1, ih2 hs he.2]

theorem hasBoundVar_Sf_subst {k n : Nat} {s e : Expr}
    (hk : hasBoundVar k e = false) (hs : hasBoundVar n s = false) (he : hasBoundVar n e = false) :
    hasBoundVar n (Sf.subst k s e) = false := by
  induction e generalizing k n s with
  | Var m => simp only [Sf.subst]; split; exact hs; rfl
  | EBool _ => rfl
  | Abs t e _ =>
    simp only [Sf.subst, hasBoundVar]
    rw [Sf_subst_eq_of_hasVar_false hk]
    exact he
  | App e1 e2 ih1 ih2 =>
    simp only [hasBoundVar, Bool.or_eq_false_iff] at hk he
    simp [Sf.subst, hasBoundVar, ih1 hk.1 hs he.1, ih2 hk.2 hs he.2]

theorem hasVar_Sf_substTop {n : Nat} {s e : Expr}
    (hs : hasVar n s = false) (he : hasVar (n + 1) e = false) :
    hasVar n (Sf.substTop s e) = false := by
  unfold Sf.substTop Sf.shift
  apply hasVar_shiftGo_neg (Nat.zero_le n)
  · exact hasVar_Sf_subst_self (hasVar_shiftGo_one_self 0 s) e
  · exact hasVar_Sf_subst (hasVar_shiftGo_one (Nat.zero_le n) hs) he

theorem hasFreeVar_Sf_substTop {d : Nat} {s e : Expr}
    (hs : hasFreeVar d s = false) (he : hasFreeVar (d + 1) e = false) :
    hasFreeVar d (Sf.substTop s e) = false := by
  unfold Sf.substTop Sf.shift
  apply hasFreeVar_shiftGo_neg (Nat.zero_le d)
  · exact hasVar_Sf_subst_self (hasVar_shiftGo_one_self 0 s) e
  · exact hasFreeVar_Sf_subst (hasFreeVar_shiftGo_one (Nat.zero_le d) hs) he

theorem hasBoundVar_Sf_substTop {n : Nat} {s e : Expr}
    (hguard : hasFreeVar 0 s = false ∨ hasBoundVar 0 e = false)
    (hs : hasBoundVar n s = false) (he : hasVar (n + 1) e = false) :
    hasBoundVar n (Sf.substTop s e) = false := by
  rcases hguard with hclosed | hnobound
  · exact hasBoundVar_eq_false_of_hasVar
      (hasVar_Sf_substTop (hasVar_eq_false_of_hasFreeVar (Nat.zero_le n) hclosed) he)
  · unfold Sf.substTop Sf.shift
    apply hasBoundVar_shiftGo_neg (Nat.zero_le n)
    · exact hasVar_Sf_subst_self (hasVar_shiftGo_one_self 0 s) e
    · exact hasBoundVar_Sf_subst hnobound
        (hasBoundVar_shiftGo_one (Nat.zero_le n) hs)
        (hasBoundVar_eq_false_of_hasVar he)

/-- Combined `bugFree` invariant: on every `bugFree` term, `Sb.pstep = Sf.pstep` and parallel
reduction preserves non-occurrence for `hasVar`, `hasFreeVar`, and `hasBoundVar`. Proved by
strong induction on `sizeSTLC e` so the `App (Abs t b) e2` case has the IH directly on `b`. -/
theorem bugFree_pstep_inv (e : Expr) (hb : bugFree e = true) :
    Sb_pstep e = Sf_pstep e ∧
    (∀ n, hasVar n e = false → hasVar n (stepSf e) = false) ∧
    (∀ d, hasFreeVar d e = false → hasFreeVar d (stepSf e) = false) ∧
    (∀ n, hasBoundVar n e = false → hasBoundVar n (stepSf e) = false) := by
  suffices h : ∀ k e, sizeSTLC e ≤ k → bugFree e = true →
      Sb_pstep e = Sf_pstep e ∧
      (∀ n, hasVar n e = false → hasVar n (stepSf e) = false) ∧
      (∀ d, hasFreeVar d e = false → hasFreeVar d (stepSf e) = false) ∧
      (∀ n, hasBoundVar n e = false → hasBoundVar n (stepSf e) = false) from
    h (sizeSTLC e) e (Nat.le_refl _) hb
  intro k
  induction k with
  | zero => intro e hsz; cases e <;> simp [sizeSTLC] at hsz
  | succ k ih =>
    intro e hsz hb
    cases e with
    | Var _ => exact ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩
    | EBool _ => exact ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩
    | Abs t body =>
      simp only [sizeSTLC] at hsz
      have ⟨hp, hvar, hfree, _⟩ := ih body (by omega) hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Sb_pstep, Sf_pstep, Sb_subst_abs_no_shift.pstep, Sf.pstep, hp]
      · intro n hn
        change hasVar n (Sf.fromMaybe (Abs t body) (Sf.pstep (Abs t body))) = false
        rw [Sf.fromMaybe_pstep_abs]; exact hvar (n + 1) hn
      · intro d hd
        change hasFreeVar d (Sf.fromMaybe (Abs t body) (Sf.pstep (Abs t body))) = false
        rw [Sf.fromMaybe_pstep_abs]; exact hfree (d + 1) hd
      · intro n hn
        change hasBoundVar n (Sf.fromMaybe (Abs t body) (Sf.pstep (Abs t body))) = false
        rw [Sf.fromMaybe_pstep_abs]; exact hvar (n + 1) hn
    | App e1 e2 =>
      by_cases habs : ∃ t b, e1 = Abs t b
      · obtain ⟨t, b, rfl⟩ := habs
        simp only [sizeSTLC] at hsz
        simp only [bugFree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
        obtain ⟨⟨hb1, hb2⟩, hguard⟩ := hb
        have ⟨hp1, hvar1, hfree1, hbound1⟩ := ih b (by omega) hb1
        have ⟨hp2, hvar2, hfree2, hbound2⟩ := ih e2 (by omega) hb2
        have hguard' : hasFreeVar 0 (stepSf e2) = false ∨ hasBoundVar 0 (stepSf b) = false := by
          rcases hguard with h2 | h1
          · exact Or.inl (hfree2 0 h2)
          · exact Or.inr (hbound1 0 h1)
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold Sb_pstep Sf_pstep at hp1 hp2 ⊢
          simp only [Sb_subst_abs_no_shift.pstep, Sf.pstep, Option.some.injEq]
          rw [Sb_fromMaybe_eq_Sf, Sb_fromMaybe_eq_Sf, hp1, hp2]
          exact Sb_substTop_eq_Sf_substTop hguard'
        · intro n hn
          simp only [hasVar, Bool.or_eq_false_iff] at hn
          exact hasVar_Sf_substTop (hvar2 n hn.2) (hvar1 (n + 1) hn.1)
        · intro d hd
          simp only [hasFreeVar, Bool.or_eq_false_iff] at hd
          exact hasFreeVar_Sf_substTop (hfree2 d hd.2) (hfree1 (d + 1) hd.1)
        · intro n hn
          simp only [hasBoundVar, Bool.or_eq_false_iff] at hn
          exact hasBoundVar_Sf_substTop hguard' (hbound2 n hn.2) (hvar1 (n + 1) hn.1)
      · have hna : ∀ t b, e1 ≠ Abs t b := fun t b h => habs ⟨t, b, h⟩
        rw [bugFree_app_nonabs hna, Bool.and_eq_true] at hb
        have hsz1 : sizeSTLC e1 ≤ k := by simp only [sizeSTLC] at hsz; omega
        have hsz2 : sizeSTLC e2 ≤ k := by simp only [sizeSTLC] at hsz; omega
        have ⟨hp1, hvar1, hfree1, hbound1⟩ := ih e1 hsz1 hb.1
        have ⟨hp2, hvar2, hfree2, hbound2⟩ := ih e2 hsz2 hb.2
        refine ⟨pstep_app_nonabs_eq hna hp1 hp2, ?_, ?_, ?_⟩
        · intro n hn
          have ⟨hn1, hn2⟩ := Bool.or_eq_false_iff.mp hn
          change hasVar n (Sf.fromMaybe _ (Sf.pstep _)) = false
          rw [Sf.fromMaybe_pstep_app_nonabs hna]
          exact Bool.or_eq_false_iff.mpr ⟨hvar1 n hn1, hvar2 n hn2⟩
        · intro d hd
          have ⟨hd1, hd2⟩ := Bool.or_eq_false_iff.mp hd
          change hasFreeVar d (Sf.fromMaybe _ (Sf.pstep _)) = false
          rw [Sf.fromMaybe_pstep_app_nonabs hna]
          exact Bool.or_eq_false_iff.mpr ⟨hfree1 d hd1, hfree2 d hd2⟩
        · intro n hn
          have ⟨hn1, hn2⟩ := Bool.or_eq_false_iff.mp hn
          change hasBoundVar n (Sf.fromMaybe _ (Sf.pstep _)) = false
          rw [Sf.fromMaybe_pstep_app_nonabs hna]
          exact Bool.or_eq_false_iff.mpr ⟨hbound1 n hn1, hbound2 n hn2⟩

theorem Sb_pstep_eq_Sf_pstep_of_bugFree {e : Expr} (hb : bugFree e = true) :
    Sb_pstep e = Sf_pstep e :=
  (bugFree_pstep_inv e hb).1

theorem stepSb_eq_stepSf_of_bugFree {e : Expr} (hb : bugFree e = true) :
    stepSb e = stepSf e := by
  unfold stepSb stepSf
  rw [Sb_fromMaybe_eq_Sf]
  exact congrArg (Sf.fromMaybe e) (Sb_pstep_eq_Sf_pstep_of_bugFree hb)

theorem hasVar_stepSb_of_bugFree {e : Expr} {n : Nat}
    (hb : bugFree e = true) (h : hasVar n e = false) : hasVar n (stepSb e) = false := by
  rw [stepSb_eq_stepSf_of_bugFree hb]
  exact (bugFree_pstep_inv e hb).2.1 n h

theorem hasFreeVar_stepSb_of_bugFree {e : Expr} {d : Nat}
    (hb : bugFree e = true) (h : hasFreeVar d e = false) : hasFreeVar d (stepSb e) = false := by
  rw [stepSb_eq_stepSf_of_bugFree hb]
  exact (bugFree_pstep_inv e hb).2.2.1 d h

theorem hasBoundVar_stepSb_of_bugFree {e : Expr} {n : Nat}
    (hb : bugFree e = true) (h : hasBoundVar n e = false) : hasBoundVar n (stepSb e) = false := by
  rw [stepSb_eq_stepSf_of_bugFree hb]
  exact (bugFree_pstep_inv e hb).2.2.2 n h

theorem getTyp_stepSb_of_bugFree {ctx : Ctx} {e : Expr} {T : Typ}
    (hb : bugFree e = true) (ht : getTyp ctx e = some T) :
    getTyp ctx (stepSb e) = some T := by
  rw [stepSb_eq_stepSf_of_bugFree hb]
  exact Sf.getTyp_fromMaybe_pstep ht

/-! ## 2. Bug Soundness (BS) -/

theorem getElem?_cons_length_eq_lastTyp (g : Typ) (rest : Ctx) :
    (g :: rest)[rest.length]? = some (lastTyp g rest) := by
  induction rest generalizing g with
  | nil => rfl
  | cons g' rest ih => exact ih g'

/-- Exact context-lookup identity for an unshifted substitution under `γ = g :: rest` binders
and `δ` internal binders of `s`. -/
theorem getTyp_captured_shiftGo (δ : Ctx) (g : Typ) (rest ctx : Ctx) (s : Expr) :
    getTyp (δ ++ (g :: rest) ++ ctx)
      (Sf.shiftGo (-1) ((δ.length + (g :: rest).length : Nat) : Int)
        (Sf.shiftGo 1 (δ.length : Int) s)) =
    getTyp (δ ++ capturedCtx (g :: rest) ctx) s := by
  induction s generalizing δ with
  | Var n =>
    simp only [Sf.shiftGo, Int.toNat_natCast]
    by_cases hlt : n < δ.length
    · have hlt2 : n < δ.length + (g :: rest).length := by omega
      simp only [hlt, ↓reduceIte, Sf.shiftGo, Int.toNat_natCast, hlt2, getTyp_var]
      rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have hge : δ.length ≤ n := Nat.le_of_not_lt hlt
      have hidx1 : ((n : Int) + 1).toNat = n + 1 := by omega
      simp only [hlt, ↓reduceIte, hidx1, Sf.shiftGo, Int.toNat_natCast]
      by_cases hlt2 : n + 1 < δ.length + (g :: rest).length
      · simp only [hlt2, ↓reduceIte, getTyp_var]
        rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_right hge]
        have hsub1 : n + 1 - δ.length = (n - δ.length) + 1 := by omega
        have hlt_rest : n - δ.length < rest.length := by
          simp only [List.length_cons] at hlt2; omega
        rw [hsub1, List.getElem?_append_left (by simp only [List.length_cons]; omega)]
        simp only [capturedCtx, List.append_assoc]
        rw [List.getElem?_append_left hlt_rest]
        rfl
      · have hidx2 : (((n + 1 : Nat) : Int) + (-1)).toNat = n := by omega
        simp only [hlt2, ↓reduceIte, hidx2, getTyp_var]
        rw [List.append_assoc, List.getElem?_append_right hge, List.getElem?_append_right hge]
        by_cases heq : n - δ.length = rest.length
        · rw [heq, List.getElem?_append_left (by simp), getElem?_cons_length_eq_lastTyp]
          simp only [capturedCtx, List.append_assoc]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        · have hge_g : (g :: rest).length ≤ n - δ.length := by
            simp only [List.length_cons] at hlt2 ⊢; omega
          rw [List.getElem?_append_right hge_g]
          simp only [capturedCtx]
          have hlen_cap : (rest ++ [lastTyp g rest]).length = (g :: rest).length := by simp
          rw [List.getElem?_append_right (by rw [hlen_cap]; exact hge_g), hlen_cap]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.shiftGo, getTyp_abs]
    have h1 : 1 + (δ.length : Int) = ((t :: δ).length : Int) := by simp; omega
    have h2 : 1 + ((δ.length + (g :: rest).length : Nat) : Int) =
        (((t :: δ).length + (g :: rest).length : Nat) : Int) := by simp; omega
    rw [h1, h2]
    exact congrArg (Option.map (TFun t)) (ih (t :: δ))
  | App e1 e2 ih1 ih2 =>
    simp only [Sf.shiftGo, getTyp_app, ih1 δ, ih2 δ]

theorem getTyp_captured (g : Typ) (rest ctx : Ctx) (s : Expr) :
    getTyp ((g :: rest) ++ ctx)
      (Sf.shiftGo (-1) ((g :: rest).length : Int) (Sf.shift 1 s)) =
    getTyp (capturedCtx (g :: rest) ctx) s := by
  simpa [Sf.shift] using getTyp_captured_shiftGo [] g rest ctx s

/-- `staysIllTyped` guarantees a `bugFree` term remains ill-typed after parallel reduction. -/
theorem getTyp_stepSb_eq_none_of_staysIllTyped (ctx' : Ctx) (u : Expr)
    (hb : bugFree u = true) (hs : staysIllTyped ctx' u = true) :
    getTyp ctx' (stepSb u) = none := by
  suffices h : ∀ k ctx' u, sizeSTLC u ≤ k → bugFree u = true → staysIllTyped ctx' u = true →
      getTyp ctx' (stepSb u) = none from
    h (sizeSTLC u) ctx' u (Nat.le_refl _) hb hs
  intro k
  induction k with
  | zero => intro _ u hsz; cases u <;> simp [sizeSTLC] at hsz
  | succ k ih =>
    intro ctx' u hsz hb hs
    cases u with
    | Var n =>
      simp only [staysIllTyped, Option.isNone_iff_eq_none] at hs
      exact hs
    | EBool _ => simp [staysIllTyped] at hs
    | Abs t e =>
      simp only [sizeSTLC] at hsz
      rw [stepSb_abs, getTyp_abs, ih (t :: ctx') e (by omega) hb hs]
      rfl
    | App e1 e2 =>
      by_cases habs : ∃ t b, e1 = Abs t b
      · obtain ⟨t, b, rfl⟩ := habs
        simp only [sizeSTLC] at hsz
        simp only [bugFree, Bool.and_eq_true] at hb
        simp only [staysIllTyped, Bool.and_eq_true, Bool.not_eq_true'] at hs
        have hb1 : bugFree b = true := hb.1.1
        have hno : hasVar 0 (stepSb b) = false := hasVar_stepSb_of_bugFree hb1 hs.2
        have hnone : getTyp (t :: ctx') (stepSb b) = none := ih (t :: ctx') b (by omega) hb1 hs.1
        rw [stepSb_app_abs]
        unfold Sb_subst_abs_no_shift.substTop
        rw [Sb_subst_eq_of_hasVar_false hno, Sb_shift_eq_Sf]
        unfold Sf.shift
        have hneg := Sf.getTyp_shiftGo_neg_eq [] ctx' t
          ((hasVar_eq_false_iff_noOcc 0 (stepSb b)).mp hno)
        simpa [hnone] using hneg
      · have hna : ∀ t b, e1 ≠ Abs t b := fun t b h => habs ⟨t, b, h⟩
        rw [bugFree_app_nonabs hna, Bool.and_eq_true] at hb
        rw [staysIllTyped_app_nonabs ctx' hna, Bool.or_eq_true, Bool.or_eq_true] at hs
        have hsz1 : sizeSTLC e1 ≤ k := by simp only [sizeSTLC] at hsz; omega
        have hsz2 : sizeSTLC e2 ≤ k := by simp only [sizeSTLC] at hsz; omega
        rw [stepSb_app_nonabs hna, getTyp_app]
        rcases hs with (h1 | h2) | h3
        · rw [ih ctx' e1 hsz1 hb.1 h1]; rfl
        · rw [ih ctx' e2 hsz2 hb.2 h2]
          cases getTyp ctx' (stepSb e1) with
          | none => rfl
          | some t1 => cases t1 <;> rfl
        · cases hm : getTyp ctx' e1 with
          | none => simp [hm] at h3
          | some t1 =>
            cases t1 with
            | TBool => rw [getTyp_stepSb_of_bugFree hb.1 hm]; rfl
            | TFun t11 t12 =>
              cases he2 : getTyp ctx' e2 with
              | none => simp [hm, he2] at h3
              | some t2 =>
                simp only [hm, he2, bne_iff_ne] at h3
                rw [getTyp_stepSb_of_bugFree hb.1 hm, getTyp_stepSb_of_bugFree hb.2 he2]
                simp [appT, h3]

/-- Sibling subterms satisfying `subPreserves` retain their type under the buggy substitution. -/
theorem getTyp_subst_of_subPreserves {ctx γ : Ctx} {tArg A : Typ} {e2 u : Expr}
    (he2 : getTyp ctx e2 = some tArg) (hbu : bugFree u = true)
    (htu : getTyp (γ ++ tArg :: ctx) u = some A)
    (hsp : subPreserves γ.length u = true) :
    getTyp (γ ++ ctx)
      (Sf.shiftGo (-1) (γ.length : Int)
        (Sb_subst_abs_no_shift.subst γ.length (Sf.shift 1 e2) (stepSb u))) = some A := by
  have htu' : getTyp (γ ++ tArg :: ctx) (stepSb u) = some A := getTyp_stepSb_of_bugFree hbu htu
  simp only [subPreserves, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hsp
  rcases hsp with hnovar | ⟨hlen0, hnobound⟩
  · have hnovar' : hasVar γ.length (stepSb u) = false := hasVar_stepSb_of_bugFree hbu hnovar
    rw [Sb_subst_eq_of_hasVar_false hnovar']
    rw [Sf.getTyp_shiftGo_neg_eq γ ctx tArg ((hasVar_eq_false_iff_noOcc _ _).mp hnovar')]
    exact htu'
  · cases γ with
    | cons _ _ => simp at hlen0
    | nil =>
      have hnobound' : hasBoundVar 0 (stepSb u) = false := hasBoundVar_stepSb_of_bugFree hbu hnobound
      simp only [List.nil_append, List.length_nil] at htu' ⊢
      rw [Sb_subst_eq_Sf_subst_of_hasBoundVar_false hnobound']
      change getTyp ctx (Sf.substTop e2 (stepSb u)) = some A
      rw [Sf.getTyp_substTop_eq he2, htu']

/-- When `substBreaks` holds on a `bugFree` subterm `u`, the buggy substitution changes or breaks
`u`'s type. -/
theorem getTyp_subst_ne_of_substBreaks {ctx γ : Ctx} {tArg U : Typ} {e2 u : Expr}
    (hbe2 : bugFree e2 = true) (hte2 : getTyp ctx e2 = some tArg)
    (hbu : bugFree u = true) (htu : getTyp (γ ++ tArg :: ctx) u = some U)
    (hsb : substBreaks ctx tArg e2 γ u = true) :
    getTyp (γ ++ ctx)
      (Sf.shiftGo (-1) (γ.length : Int)
        (Sb_subst_abs_no_shift.subst γ.length (Sf.shift 1 (stepSb e2)) (stepSb u))) ≠ some U := by
  induction u generalizing γ U with
  | Var m =>
    simp only [substBreaks] at hsb
    split at hsb
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
      obtain ⟨rfl, hne⟩ := hcond
      cases γ with
      | nil => exact absurd rfl hne
      | cons g rest =>
        have hU : tArg = U := by
          simp only [getTyp_var, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at htu
          exact htu
        rcases hU with rfl
        rw [stepSb_var]
        simp only [Sb_subst_abs_no_shift.subst, ↓reduceIte]
        rw [getTyp_captured]
        simp only [Bool.or_eq_true] at hsb
        rcases hsb with hill | hmis
        · rw [getTyp_stepSb_eq_none_of_staysIllTyped _ _ hbe2 hill]
          simp
        · cases ht' : getTyp (capturedCtx (g :: rest) ctx) e2 with
          | none => simp [ht'] at hmis
          | some t' =>
            simp only [ht', bne_iff_ne] at hmis
            rw [getTyp_stepSb_of_bugFree hbe2 ht']
            intro h; injection h with heq; exact hmis heq
    · contradiction
  | EBool _ => simp [substBreaks] at hsb
  | Abs t body ih =>
    obtain ⟨V, rfl, hv⟩ := getTyp_abs_some htu
    rw [stepSb_abs]
    simp only [Sb_subst_abs_no_shift.subst, Sf.shiftGo, getTyp_abs]
    have h1 : 1 + (γ.length : Int) = ((t :: γ).length : Int) := by simp; omega
    rw [h1]
    have hne := ih (γ := t :: γ) hbu hv hsb
    intro h
    have h' : Option.map (TFun t)
        (getTyp ((t :: γ) ++ ctx)
          (Sf.shiftGo (-1) ((t :: γ).length : Int)
            (Sb_subst_abs_no_shift.subst (t :: γ).length (Sf.shift 1 (stepSb e2)) (stepSb body)))) =
        some (TFun t V) := h
    cases hg : getTyp ((t :: γ) ++ ctx)
      (Sf.shiftGo (-1) ((t :: γ).length : Int)
        (Sb_subst_abs_no_shift.subst (t :: γ).length (Sf.shift 1 (stepSb e2)) (stepSb body))) with
    | none => rw [hg] at h'; simp at h'
    | some W =>
      rw [hg] at h'
      simp only [Option.map_some, Option.some.injEq, TFun.injEq] at h'
      exact hne (by rw [hg, h'.2])
  | App f a ihf iha =>
    by_cases habs : ∃ t b, f = Abs t b
    · obtain ⟨t, b, rfl⟩ := habs
      simp [substBreaks] at hsb
    · have hna : ∀ t b, f ≠ Abs t b := fun t b h => habs ⟨t, b, h⟩
      rw [bugFree_app_nonabs hna, Bool.and_eq_true] at hbu
      rw [substBreaks_app_nonabs _ _ _ _ hna, Bool.or_eq_true, Bool.and_eq_true,
          Bool.and_eq_true] at hsb
      obtain ⟨A, hf, ha⟩ := getTyp_app_some htu
      rw [stepSb_app_nonabs hna]
      simp only [Sb_subst_abs_no_shift.subst, Sf.shiftGo, getTyp_app]
      have hte2' : getTyp ctx (stepSb e2) = some tArg := getTyp_stepSb_of_bugFree hbe2 hte2
      rcases hsb with ⟨hsbf, hspa⟩ | ⟨hsba, hspf⟩
      · have hnef := ihf hbu.1 hf hsbf
        have hok := getTyp_subst_of_subPreserves hte2' hbu.2 ha hspa
        intro h
        obtain ⟨A', hf', ha'⟩ := getTyp_app_some (by rw [getTyp_app]; exact h)
        rw [hok] at ha'; injection ha' with hA; subst hA
        exact hnef hf'
      · have hnea := iha hbu.2 ha hsba
        have hok := getTyp_subst_of_subPreserves hte2' hbu.1 hf hspf
        intro h
        obtain ⟨A', hf', ha'⟩ := getTyp_app_some (by rw [getTyp_app]; exact h)
        rw [hok] at hf'; injection hf' with hfun; injection hfun with hA _; subst hA
        exact hnea ha'

/-- Main BS lemma: `failsInCtx ctx e = true` on a well-typed term guarantees `stepSb e` does not
keep its type `T`. -/
theorem getTyp_stepSb_ne_of_failsInCtx (ctx : Ctx) (e : Expr) {T : Typ}
    (ht : getTyp ctx e = some T) (hf : failsInCtx ctx e = true) :
    getTyp ctx (stepSb e) ≠ some T := by
  suffices h : ∀ k ctx e T, sizeSTLC e ≤ k → getTyp ctx e = some T →
      failsInCtx ctx e = true → getTyp ctx (stepSb e) ≠ some T from
    h (sizeSTLC e) ctx e T (Nat.le_refl _) ht hf
  intro k
  induction k with
  | zero => intro _ e _ hsz; cases e <;> simp [sizeSTLC] at hsz
  | succ k ih =>
    intro ctx e T hsz ht hf
    cases e with
    | Var _ => simp [failsInCtx] at hf
    | EBool _ => simp [failsInCtx] at hf
    | Abs t body =>
      simp only [sizeSTLC] at hsz
      obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
      rw [stepSb_abs, getTyp_abs]
      have hne := ih (t :: ctx) body U (by omega) hu hf
      intro h
      cases h' : getTyp (t :: ctx) (stepSb body) with
      | none => simp [h'] at h
      | some W =>
        simp only [h', Option.map_some, Option.some.injEq, TFun.injEq] at h
        exact hne (by rw [h', h.2])
    | App e1 e2 =>
      by_cases habs : ∃ t b, e1 = Abs t b
      · obtain ⟨t, b, rfl⟩ := habs
        simp only [sizeSTLC] at hsz
        obtain ⟨A, habs', he2⟩ := getTyp_app_some ht
        obtain ⟨U, hfun, hb⟩ := getTyp_abs_some habs'
        injection hfun with htA hUT
        rcases htA.symm with rfl; rcases hUT.symm with rfl
        rw [stepSb_app_abs]
        simp only [failsInCtx, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hf
        rcases hf with ⟨⟨hbf1, hbf2⟩, hsb⟩ | ⟨⟨hclosed, hbf2⟩, hfb⟩
        · unfold Sb_subst_abs_no_shift.substTop
          rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf]
          exact getTyp_subst_ne_of_substBreaks (γ := []) hbf2 he2 hbf1 hb hsb
        · have hclosed' : hasFreeVar 0 (stepSb e2) = false :=
            hasFreeVar_stepSb_of_bugFree hbf2 hclosed
          have he2' : getTyp ctx (stepSb e2) = some t :=
            getTyp_stepSb_of_bugFree hbf2 he2
          rw [Sb_substTop_eq_Sf_substTop (Or.inl hclosed'), Sf.getTyp_substTop_eq he2']
          exact ih (t :: ctx) b U (by omega) hb hfb
      · have hna : ∀ t b, e1 ≠ Abs t b := fun t b h => habs ⟨t, b, h⟩
        rw [failsInCtx_app_nonabs ctx hna, Bool.or_eq_true, Bool.and_eq_true,
            Bool.and_eq_true] at hf
        have hsz1 : sizeSTLC e1 ≤ k := by simp only [sizeSTLC] at hsz; omega
        have hsz2 : sizeSTLC e2 ≤ k := by simp only [sizeSTLC] at hsz; omega
        obtain ⟨A, hf1, ha⟩ := getTyp_app_some ht
        rw [stepSb_app_nonabs hna]
        rcases hf with ⟨hff, hba⟩ | ⟨hfa, hbf⟩
        · have hne := ih ctx e1 (TFun A T) hsz1 hf1 hff
          have hok := getTyp_stepSb_of_bugFree hba ha
          intro h
          obtain ⟨A', hf', ha'⟩ := getTyp_app_some h
          rw [hok] at ha'; injection ha' with hA; subst hA
          exact hne hf'
        · have hne := ih ctx e2 A hsz2 ha hfa
          have hok := getTyp_stepSb_of_bugFree hbf hf1
          intro h
          obtain ⟨A', hf', ha'⟩ := getTyp_app_some h
          rw [hok] at hf'; injection hf' with hfun; injection hfun with hA _; subst hA
          exact hne ha'

/-- **Bug soundness (BS)**: every valid input satisfying `member` violates `SinglePreserve` on
`Sb_subst_abs_no_shift`. -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have hne : getTyp [] (stepSb x.e) ≠ some T :=
    getTyp_stepSb_ne_of_failsInCtx [] x.e hT hm
  intro hp
  unfold P Holds SpecSb_subst_abs_no_shift.prop_SinglePreserve at hp
  simp only [hT] at hp
  have hmt : mtypeCheck (Sb_subst_abs_no_shift.pstep x.e) T = true := by
    cases h : mtypeCheck (Sb_subst_abs_no_shift.pstep x.e) T
    · rw [h] at hp; exact absurd rfl hp
    · rfl
  cases hs : Sb_subst_abs_no_shift.pstep x.e with
  | none =>
    apply hne; unfold stepSb; rw [hs]; exact hT
  | some e' =>
    have he' : getTyp [] e' = some T := mtypeCheck_eq_true_iff.mp hmt e' hs
    apply hne; unfold stepSb; rw [hs]; exact he'

/-- Non-vacuity witness for `b` (size 6): `λ:B. (λ:B. λ:B→B. #1) #0`. -/
def w_member : Input :=
  ⟨Abs TBool (App (Abs TBool (Abs (TFun TBool TBool) (Var 1))) (Var 0))⟩

theorem b_nonvacuous : Valid w_member ∧ member w_member = true := by
  unfold Valid; decide

/-! ## 3. Fix Correctness (FC) -/

/-- **Fix correctness (FC)**: `Sf` satisfies `SinglePreserve` on every valid `member` input
(in fact, on every input). -/
theorem fix_correct (x : Input) (_hv : Valid x) (_hm : member x = true) : Pf x :=
  STLC.SpecSf.prop_SinglePreserve_holds x.e

/-! ## 4. Fix Soundness (FS) — Refuted -/

/-- Minimal valid witness (size 6) refuting plain fix soundness: `λ:B. (λ:B. λ:B. #1) #0`.
Variable capture binds `#0` to the inner `λ:B` (same type `TBool`), so `P` holds and `member` is
false, while `Sb.pstep` yields `λ:B. λ:B. #0` and `Sf.pstep` yields `λ:B. λ:B. #1`. -/
def w_fix : Input :=
  ⟨Abs TBool (App (Abs TBool (Abs TBool (Var 1))) (Var 0))⟩

/-- **Fix soundness (FS) refuted**: `w_fix` is valid with `member w_fix = false`, yet
`Sb.pstep w_fix.e ≠ Sf.pstep w_fix.e`. -/
theorem fix_sound_refuted :
    Valid w_fix ∧ member w_fix = false ∧ Sb_pstep w_fix.e ≠ Sf_pstep w_fix.e := by
  unfold Valid; decide

/-! ## 5. FS Quantification: factoring, exact single-redex footprint, `bugFree`, and `F \ b` -/

/-- Projection `α`: the closed type of `pstep`'s output (or `none` if in normal form / ill-typed). -/
def alpha (o : Option Expr) : Option Typ :=
  match o with
  | none => none
  | some e' => getTyp [] e'

/-- Pure function of `(mt e, o.isSome, alpha o)` reproducing `prop_SinglePreserve`. -/
def singleFromAlpha (mt_e : Option Typ) (stepped : Bool) (ao : Option Typ) : Option Bool :=
  match mt_e with
  | none => none
  | some t =>
    if stepped then
      some (match ao with | some t' => decide (t = t') | none => false)
    else
      some true

theorem prop_SinglePreserve_Sb_factors (e : Expr) :
    SpecSb_subst_abs_no_shift.prop_SinglePreserve e =
      singleFromAlpha (SpecLib.mt e) (Sb_pstep e).isSome (alpha (Sb_pstep e)) := by
  unfold SpecSb_subst_abs_no_shift.prop_SinglePreserve singleFromAlpha alpha mtypeCheck typeCheck
    Sb_pstep
  cases SpecLib.mt e with
  | none => rfl
  | some t => cases Sb_subst_abs_no_shift.pstep e <;> rfl

theorem prop_SinglePreserve_Sf_factors (e : Expr) :
    SpecSf.prop_SinglePreserve e =
      singleFromAlpha (SpecLib.mt e) (Sf_pstep e).isSome (alpha (Sf_pstep e)) := by
  unfold SpecSf.prop_SinglePreserve singleFromAlpha alpha mtypeCheck typeCheck Sf_pstep
  cases SpecLib.mt e with
  | none => rfl
  | some t => cases Sf.pstep e <;> rfl

/-- Factoring projection `o.map (getTyp [])`: captures both whether `pstep` stepped and its
output's closed type. -/
def alphaOpt (o : Option Expr) : Option (Option Typ) := o.map (getTyp [])

theorem P_iff_Pf_of_alphaOpt_eq {x : Input}
    (h : alphaOpt (Sb_pstep x.e) = alphaOpt (Sf_pstep x.e)) : P x ↔ Pf x := by
  have his : (Sb_pstep x.e).isSome = (Sf_pstep x.e).isSome := by
    cases h1 : Sb_pstep x.e <;> cases h2 : Sf_pstep x.e <;> simp [alphaOpt, h1, h2] at h ⊢
  have hal : alpha (Sb_pstep x.e) = alpha (Sf_pstep x.e) := by
    cases h1 : Sb_pstep x.e <;> cases h2 : Sf_pstep x.e <;> simp [alphaOpt, alpha, h1, h2] at h ⊢
    exact h
  unfold P Pf
  rw [prop_SinglePreserve_Sb_factors, prop_SinglePreserve_Sf_factors, his, hal]

/-! ### Exact single-contraction footprint: `Sb.substTop s e = Sf.substTop s e` -/

theorem shiftGo_one_shiftGo_nat (d c : Nat) (e : Expr) :
    Sf.shiftGo 1 (c : Int) (Sf.shiftGo (d : Int) (c : Int) e) =
      Sf.shiftGo ((d + 1 : Nat) : Int) (c : Int) e := by
  induction e generalizing c with
  | Var m =>
    simp only [Sf.shiftGo, Int.toNat_natCast]
    by_cases hlt : m < c
    · simp only [hlt, ↓reduceIte, Sf.shiftGo, Int.toNat_natCast]
    · have h1 : ((m : Int) + (d : Int)).toNat = m + d := by omega
      have h2 : ¬ (m + d < c) := by omega
      have h3 : (((m + d : Nat) : Int) + 1).toNat = m + d + 1 := by omega
      have h4 : ((m : Int) + ((d + 1 : Nat) : Int)).toNat = m + d + 1 := by omega
      simp only [hlt, ↓reduceIte, h1, Sf.shiftGo, Int.toNat_natCast, h2, h3, h4]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.shiftGo]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut, ih (c + 1)]
  | App e1 e2 ih1 ih2 => simp [Sf.shiftGo, ih1 c, ih2 c]

theorem shift_one_shift_nat (d : Nat) (e : Expr) :
    Sf.shift 1 (Sf.shift (d : Int) e) = Sf.shift ((d + 1 : Nat) : Int) e :=
  shiftGo_one_shiftGo_nat d 0 e

theorem shiftGo_neg_shiftGo_one_ne {d δ : Nat} (hd : 1 ≤ d) {s : Expr}
    (hfree : hasFreeVar δ s = true) :
    Sf.shiftGo (-1) ((δ + d : Nat) : Int) (Sf.shiftGo 1 (δ : Int) s) ≠
      Sf.shiftGo (-1) ((δ + d : Nat) : Int) (Sf.shiftGo ((d + 1 : Nat) : Int) (δ : Int) s) := by
  induction s generalizing δ with
  | Var m =>
    simp only [hasFreeVar, decide_eq_true_eq] at hfree
    simp only [Sf.shiftGo, Int.toNat_natCast]
    have hnlt : ¬ (m < δ) := by omega
    have h1 : ((m : Int) + 1).toNat = m + 1 := by omega
    have h2 : ((m : Int) + ((d + 1 : Nat) : Int)).toNat = m + d + 1 := by omega
    have h3 : ¬ (m + d + 1 < δ + d) := by omega
    have h4 : (((m + d + 1 : Nat) : Int) + (-1)).toNat = m + d := by omega
    simp only [hnlt, ↓reduceIte, h1, h2, Sf.shiftGo, Int.toNat_natCast, h3, h4]
    split
    · rename_i hlt
      intro h; injection h with heq; omega
    · rename_i hge
      have h5 : (((m + 1 : Nat) : Int) + (-1)).toNat = m := by omega
      rw [h5]
      intro h; injection h with heq; omega
  | EBool _ => simp [hasFreeVar] at hfree
  | Abs t e ih =>
    simp only [Sf.shiftGo]
    have h1 : 1 + (δ : Int) = ((δ + 1 : Nat) : Int) := by omega
    have h2 : 1 + ((δ + d : Nat) : Int) = (((δ + 1) + d : Nat) : Int) := by omega
    rw [h1, h2]
    intro h; injection h with _ he; exact ih hfree he
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeVar, Bool.or_eq_true] at hfree
    simp only [Sf.shiftGo]
    intro h; injection h with h1 h2
    rcases hfree with hf1 | hf2
    · exact ih1 hf1 h1
    · exact ih2 hf2 h2

theorem shiftGo_neg_subst_ne_of_hasVar {d : Nat} (hd : 1 ≤ d) {s e : Expr}
    (hfree : hasFreeVar 0 s = true) (hvar : hasVar d e = true) :
    Sf.shiftGo (-1) (d : Int) (Sb_subst_abs_no_shift.subst d (Sf.shift 1 s) e) ≠
      Sf.shiftGo (-1) (d : Int) (Sf.subst d (Sf.shift ((d + 1 : Nat) : Int) s) e) := by
  induction e generalizing d with
  | Var m =>
    simp only [hasVar, beq_iff_eq] at hvar
    subst hvar
    simp only [Sb_subst_abs_no_shift.subst, Sf.subst, ↓reduceIte]
    simpa [Sf.shift] using shiftGo_neg_shiftGo_one_ne (δ := 0) hd hfree
  | EBool _ => simp [hasVar] at hvar
  | Abs t body ih =>
    simp only [Sb_subst_abs_no_shift.subst, Sf.subst, Sf.shiftGo]
    have h1 : 1 + (d : Int) = ((d + 1 : Nat) : Int) := by omega
    rw [h1, shift_one_shift_nat]
    intro h; injection h with _ hb; exact ih (by omega) hvar hb
  | App e1 e2 ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_true] at hvar
    simp only [Sb_subst_abs_no_shift.subst, Sf.subst, Sf.shiftGo]
    intro h; injection h with h1 h2
    rcases hvar with hv1 | hv2
    · exact ih1 hd hv1 h1
    · exact ih2 hd hv2 h2

theorem shiftGo_neg_subst_ne_of_hasBoundVar {d : Nat} {s e : Expr}
    (hfree : hasFreeVar 0 s = true) (hbound : hasBoundVar d e = true) :
    Sf.shiftGo (-1) (d : Int) (Sb_subst_abs_no_shift.subst d (Sf.shift 1 s) e) ≠
      Sf.shiftGo (-1) (d : Int) (Sf.subst d (Sf.shift ((d + 1 : Nat) : Int) s) e) := by
  induction e generalizing d with
  | Var _ => simp [hasBoundVar] at hbound
  | EBool _ => simp [hasBoundVar] at hbound
  | Abs t body _ =>
    simp only [Sb_subst_abs_no_shift.subst, Sf.subst, Sf.shiftGo]
    have h1 : 1 + (d : Int) = ((d + 1 : Nat) : Int) := by omega
    rw [h1, shift_one_shift_nat]
    intro h; injection h with _ hb
    exact shiftGo_neg_subst_ne_of_hasVar (d := d + 1) (by omega) hfree hbound hb
  | App e1 e2 ih1 ih2 =>
    simp only [hasBoundVar, Bool.or_eq_true] at hbound
    simp only [Sb_subst_abs_no_shift.subst, Sf.subst, Sf.shiftGo]
    intro h; injection h with h1 h2
    rcases hbound with hb1 | hb2
    · exact ih1 hb1 h1
    · exact ih2 hb2 h2

/-- Exact characterization of when `Sb.substTop` agrees with `Sf.substTop`: a single β-contraction
agrees iff the argument is closed or the parameter does not occur under any `Abs` in the body. -/
theorem Sb_substTop_eq_Sf_substTop_iff (s e : Expr) :
    Sb_subst_abs_no_shift.substTop s e = Sf.substTop s e ↔
      hasFreeVar 0 s = false ∨ hasBoundVar 0 e = false := by
  constructor
  · intro heq
    cases hf : hasFreeVar 0 s with
    | false => exact Or.inl rfl
    | true =>
      cases hb : hasBoundVar 0 e with
      | false => exact Or.inr rfl
      | true =>
        exfalso
        unfold Sb_subst_abs_no_shift.substTop Sf.substTop at heq
        rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf] at heq
        exact shiftGo_neg_subst_ne_of_hasBoundVar (d := 0) hf hb heq
  · exact Sb_substTop_eq_Sf_substTop

/-! ### Footprint vs `b`: pure sufficient condition, `b ⊆ F`, split of `F \ b`, impossibilities -/

/-- Pure-input sound footprint: `bugFree x.e = true` guarantees `Sb.pstep x.e = Sf.pstep x.e`
(even without `Valid x`). -/
theorem footprint_sound_bugFree (x : Input) (h : bugFree x.e = true) :
    Sb_pstep x.e = Sf_pstep x.e :=
  Sb_pstep_eq_Sf_pstep_of_bugFree h

/-- `b ⊆ F`: every valid input in `b` is changed by the fix. -/
theorem member_imp_pstep_ne (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_pstep x.e ≠ Sf_pstep x.e := by
  intro heq
  have hnb := bug_sound x hv hm
  have hfc := fix_correct x hv hm
  apply hnb
  unfold P
  rw [prop_SinglePreserve_Sb_factors, heq, ← prop_SinglePreserve_Sf_factors]
  exact hfc

/-- Predicate incompleteness witness (`B \ b`, size 9): `λ:B. (λ:B. λ:B→B. #1) ((λ:B. #0) #0)`.
In `capturedCtx [B→B] [B] = [B→B, B]`, `e2 = (λ:B. #0) #0` is ill-typed before reduction (`getTyp`
is `none`) and fails `staysIllTyped` (its redex body uses `#0`), so `member = false`. Yet `e2`
reduces in parallel to `#0 : B→B ≠ B`, so `SinglePreserve` fails on `Sb`. -/
def w_incomp : Input :=
  ⟨Abs TBool
    (App (Abs TBool (Abs (TFun TBool TBool) (Var 1)))
         (App (Abs TBool (Var 0)) (Var 0)))⟩

/-- `B \ b ≠ ∅`: `w_incomp` is valid and outside `b`, yet fails `P` (and `Sb ≠ Sf`). -/
theorem incompleteness_witness :
    Valid w_incomp ∧ member w_incomp = false ∧ ¬ P w_incomp ∧
      Sb_pstep w_incomp.e ≠ Sf_pstep w_incomp.e := by
  refine ⟨by unfold Valid; decide, by decide, ?_, by decide⟩
  unfold P Holds SpecSb_subst_abs_no_shift.prop_SinglePreserve
  decide

/-- `F \ B ≠ ∅` (true collateral change): `w_fix` is valid and outside `b`, `Sb ≠ Sf`, yet
`alphaOpt` agrees and `P` already holds on `Sb`. -/
theorem collateral_witness :
    Valid w_fix ∧ member w_fix = false ∧ P w_fix ∧
      alphaOpt (Sb_pstep w_fix.e) = alphaOpt (Sf_pstep w_fix.e) ∧
      Sb_pstep w_fix.e ≠ Sf_pstep w_fix.e := by
  refine ⟨by unfold Valid; decide, by decide, ?_, by decide, by decide⟩
  unfold P Holds SpecSb_subst_abs_no_shift.prop_SinglePreserve
  decide

/-- No projection `α` through which `SinglePreserve` factors can agree between `Sb` and `Sf` on
all valid `¬b` inputs (because `B \ b` is non-empty). -/
theorem no_projection_on_not_member {β : Type} (α : Option Expr → β)
    (hfactor : ∀ x, Valid x → α (Sb_pstep x.e) = α (Sf_pstep x.e) → (P x ↔ Pf x)) :
    ¬ (∀ x, Valid x → member x = false → α (Sb_pstep x.e) = α (Sf_pstep x.e)) := by
  intro hall
  obtain ⟨hv, hmem, hnp, _⟩ := incompleteness_witness
  have heq := hall w_incomp hv hmem
  have hpf : Pf w_incomp := STLC.SpecSf.prop_SinglePreserve_holds w_incomp.e
  exact hnp ((hfactor w_incomp hv heq).mpr hpf)

/-- No refinement function `r : Option Expr → Option Expr` satisfies `Sf = r ∘ Sb` on valid
inputs: `w_fix` and `w_fix_alt` produce the exact same `Sb` output (`λ:B. λ:B. #0`) but distinct
`Sf` outputs (`λ:B. λ:B. #1` vs `λ:B. λ:B. #0`). -/
def w_fix_alt : Input :=
  ⟨Abs TBool (App (Abs TBool (Abs TBool (Var 0))) (Var 0))⟩

theorem no_refinement :
    ¬ ∃ r : Option Expr → Option Expr, ∀ x, Valid x → Sf_pstep x.e = r (Sb_pstep x.e) := by
  rintro ⟨r, hr⟩
  have hv1 : Valid w_fix := by unfold Valid; decide
  have hv2 : Valid w_fix_alt := by unfold Valid; decide
  have hsb : Sb_pstep w_fix.e = Sb_pstep w_fix_alt.e := by decide
  have hsf : Sf_pstep w_fix.e ≠ Sf_pstep w_fix_alt.e := by decide
  apply hsf
  rw [hr w_fix hv1, hr w_fix_alt hv2, hsb]

/-- Erasure witness (size 9): `λ:B. (λ:B→B. true) ((λ:B. λ:B. #1) #0)`.
The inner redex triggers the bug (`bugFree = false`), yet the outer redex erases its argument, so
`Sb.pstep = Sf.pstep`. -/
def w_erasure : Input :=
  ⟨Abs TBool
    (App (Abs (TFun TBool TBool) (EBool true))
         (App (Abs TBool (Abs TBool (Var 1))) (Var 0)))⟩

theorem erasure_witness :
    Valid w_erasure ∧ bugFree w_erasure.e = false ∧ Sb_pstep w_erasure.e = Sf_pstep w_erasure.e := by
  unfold Valid; decide

/-- Double-bug cancellation witness (size 10): `λ:B. λ:B. (λ:B. (λ:B. λ:B. #1) #1) #1`.
BOTH the inner redex (`w_cancel_inner`: `Sb` gives `λ:B. #1`, `Sf` gives `λ:B. #2`) and the outer
redex trigger `subst_abs_no_shift`, yet the two shifts cancel and
`Sb.pstep = Sf.pstep = some (λ:B. λ:B. λ:B. #1)`.
Thus even "no executed redex fires the bug" is not an exact footprint across parallel steps. -/
def w_cancel_inner : Expr :=
  App (Abs TBool (Abs TBool (Var 1))) (Var 1)

def w_cancel : Input :=
  ⟨Abs TBool (Abs TBool (App (Abs TBool w_cancel_inner) (Var 1)))⟩

theorem double_bug_cancel_witness :
    Valid w_cancel ∧ bugFree w_cancel.e = false ∧
      Sb_pstep w_cancel_inner ≠ Sf_pstep w_cancel_inner ∧
      Sb_subst_abs_no_shift.substTop (Var 1) (stepSb w_cancel_inner) ≠
        Sf.substTop (Var 1) (stepSb w_cancel_inner) ∧
      Sb_pstep w_cancel.e = Sf_pstep w_cancel.e := by
  unfold Valid; decide

end STLC.Claims.subst_abs_no_shift
