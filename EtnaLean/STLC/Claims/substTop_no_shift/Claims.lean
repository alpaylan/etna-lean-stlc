import EtnaLean.STLC.Claims.substTop_no_shift.Pred
import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Lib.Sf
/-!
# Bug-quantification claims for STLC/substTop_no_shift

Claims for `STLC.Sb_substTop_no_shift.pstep` vs `STLC.Sf.pstep` under `Pred.member`:
1. **Bug soundness (BS)**: PROVED (`bug_sound`). Does not depend on `STLC.Lib.Sf`.
2. **Fix correctness (FC)**: PROVED (`fix_correct`). Follows from `STLC.SpecSf.prop_SinglePreserve_valid`.
3. **Fix soundness (FS)**: REFUTED (`fix_sound_refuted`), smallest witness `w_fix` (size 6).
4. **FS quantification**:
   - Projection `alpha := Option.map (getTyp [])` with factoring lemma (`prop_SinglePreserve_factors`,
     `P_iff_Pf_of_alpha_eq`). No projection factoring `P` can agree on all `Valid ∧ ¬member`
     (`no_projection_on_not_member`), because `member` is partial (`B \ b ≠ ∅`).
   - No refinement `Sf = r ∘ Sb` exists, even on `Valid ∧ ¬member` (`no_refinement`).
   - Exact syntactic footprint for the mutated helper `substTop` (`Sb_substTop_eq_Sf_substTop_iff`):
     `Sb.substTop s e = Sf.substTop s e ↔ hasOuterVar 0 e = false`.
   - Pure-input sound footprint `noOuterVarInRedex` for `pstep` (`footprint_sound_noOuterVarInRedex`),
     not exact due to dead arguments (`w_dead`) and nested-redex collisions (`w_collide`).
   - Pure-input α-safe fragment `safeAlpha` (`safeAlpha_P`, `safeAlpha_alpha_eq`), strictly wider
     than `noOuterVarInRedex` (covers collateral index shifts like `w_fix`).
   - Footprint `F = {Valid x | Sb x ≠ Sf x}` vs `b`: `b ⊆ F` (`footprint_b_in_F`), and `F \ b`
     splits into predicate incompleteness `B \ b` (`incompleteness_witness`, size 8) and true
     collateral `F \ B` (`collateral_witness`, size 6).
-/

namespace STLC.Claims.substTop_no_shift
open STLC Typ Expr STLC.SpecLib Etna

private abbrev Sb_pstep := STLC.Sb_substTop_no_shift.pstep
private abbrev Sf_pstep := STLC.Sf.pstep
private abbrev Sb_fm (e : Expr) : Expr := STLC.Sb_substTop_no_shift.fromMaybe e (Sb_pstep e)

/-! ## 1. Shared helpers for `Sb` and `getTyp` (no dependency on `Lib.Sf`) -/

private theorem lt_length_of_getElem?_eq_some {α : Type} {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : n < l.length :=
  Nat.lt_of_not_ge fun hge => by
    rw [List.getElem?_eq_none hge] at h
    contradiction

private theorem Sb_fm_abs (t : Typ) (e : Expr) :
    Sb_fm (Abs t e) = Abs t (Sb_fm e) := by
  simp only [Sb_fm, Sb_pstep, STLC.Sb_substTop_no_shift.pstep, Option.bind_eq_bind]
  cases STLC.Sb_substTop_no_shift.pstep e <;> rfl

private theorem Sb_fm_redex (t : Typ) (e1 e2 : Expr) :
    Sb_fm (App (Abs t e1) e2) = STLC.Sb_substTop_no_shift.subst 0 (Sb_fm e2) (Sb_fm e1) := rfl

private theorem Sb_fm_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb_fm (App e1 e2) = App (Sb_fm e1) (Sb_fm e2) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [Sb_fm, Sb_pstep, STLC.Sb_substTop_no_shift.pstep]
    cases STLC.Sb_substTop_no_shift.pstep (Var n) <;>
      cases STLC.Sb_substTop_no_shift.pstep e2 <;> rfl
  | EBool b =>
    simp only [Sb_fm, Sb_pstep, STLC.Sb_substTop_no_shift.pstep]
    cases STLC.Sb_substTop_no_shift.pstep (EBool b) <;>
      cases STLC.Sb_substTop_no_shift.pstep e2 <;> rfl
  | App f a =>
    simp only [Sb_fm, Sb_pstep, STLC.Sb_substTop_no_shift.pstep]
    cases STLC.Sb_substTop_no_shift.pstep (App f a) <;>
      cases STLC.Sb_substTop_no_shift.pstep e2 <;> rfl

private theorem getTyp_app_none_of_left {ctx : Ctx} {e1 e2 : Expr} (h : getTyp ctx e1 = none) :
    getTyp ctx (App e1 e2) = none := by
  rw [getTyp_app, h]; rfl

private theorem getTyp_app_none_of_right {ctx : Ctx} {e1 e2 : Expr} (h : getTyp ctx e2 = none) :
    getTyp ctx (App e1 e2) = none := by
  rw [getTyp_app, h]
  cases getTyp ctx e1 with
  | none => rfl
  | some t1 => cases t1 <;> rfl

private theorem getTyp_app_ne_of_left {ctx : Ctx} {f a : Expr} {A T : Typ}
    (hf : getTyp ctx f ≠ some (TFun A T)) (ha : getTyp ctx a = some A) :
    getTyp ctx (App f a) ≠ some T := by
  intro h
  obtain ⟨A', hf', ha'⟩ := getTyp_app_some h
  rw [ha] at ha'; injection ha' with hA; subst hA
  exact hf hf'

private theorem getTyp_app_ne_of_right {ctx : Ctx} {f a : Expr} {A T : Typ}
    (hf : getTyp ctx f = some (TFun A T)) (ha : getTyp ctx a ≠ some A) :
    getTyp ctx (App f a) ≠ some T := by
  intro h
  obtain ⟨A', hf', ha'⟩ := getTyp_app_some h
  rw [hf] at hf'; injection hf' with hfun; injection hfun with hA _; subst hA
  exact ha ha'

private theorem getTyp_abs_ne {ctx : Ctx} {t U : Typ} {body : Expr}
    (h : getTyp (t :: ctx) body ≠ some U) :
    getTyp ctx (Abs t body) ≠ some (TFun t U) := by
  intro heq
  obtain ⟨U', hfun, hu'⟩ := getTyp_abs_some heq
  injection hfun with _ hU; subst hU
  exact h hu'

private theorem getTyp_weaken {Δ Γ : Ctx} {e : Expr} {T : Typ}
    (h : getTyp Δ e = some T) : getTyp (Δ ++ Γ) e = some T := by
  induction e generalizing Δ T with
  | Var n =>
    simp only [getTyp_var] at h ⊢
    rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some h), h]
  | EBool _ => exact h
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some h
    rw [getTyp_abs]
    have h' : getTyp ((t :: Δ) ++ Γ) body = some U := ih hu
    rw [List.cons_append] at h'; rw [h']; rfl
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    exact getTyp_app_of_eq (ih1 h1) (ih2 h2)

private theorem Sb_getTyp_shiftGo_pos_eq (D G : Ctx) (A : Typ) (e : Expr) :
    getTyp (D ++ A :: G) (STLC.Sb_substTop_no_shift.shiftGo 1 (D.length : Int) e) =
      getTyp (D ++ G) e := by
  induction e generalizing D with
  | Var n =>
    simp only [STLC.Sb_substTop_no_shift.shiftGo, Int.toNat_natCast]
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
      rw [hsub]; rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [STLC.Sb_substTop_no_shift.shiftGo, getTyp_abs]
    have hlen : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]; omega
    rw [hlen]
    exact congrArg (Option.map (TFun t)) (ih (t :: D))
  | App e1 e2 ih1 ih2 =>
    simp only [STLC.Sb_substTop_no_shift.shiftGo, getTyp_app, ih1 D, ih2 D]

private theorem Sb_getTyp_shift_one_eq (ctx : Ctx) (A : Typ) (e : Expr) :
    getTyp (A :: ctx) (STLC.Sb_substTop_no_shift.shift 1 e) = getTyp ctx e :=
  Sb_getTyp_shiftGo_pos_eq [] ctx A e

private theorem Sb_subst_eq_self_of_getTyp {Δ : Ctx} {e : Expr} {T : Typ}
    (h : getTyp Δ e = some T) {n : Nat} (hn : Δ.length ≤ n) (s : Expr) :
    STLC.Sb_substTop_no_shift.subst n s e = e := by
  induction e generalizing Δ n s T with
  | Var m =>
    have hlt : m < Δ.length := lt_length_of_getElem?_eq_some h
    simp only [STLC.Sb_substTop_no_shift.subst]
    split
    · omega
    · rfl
  | EBool _ => rfl
  | Abs t body ih =>
    obtain ⟨U, _, hu⟩ := getTyp_abs_some h
    simp only [STLC.Sb_substTop_no_shift.subst]
    rw [ih hu (by simp; omega)]
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    simp only [STLC.Sb_substTop_no_shift.subst, ih1 h1 hn, ih2 h2 hn]

private theorem Sb_getTyp_subst_closed {Δ ctx : Ctx} {t T : Typ} {e s : Expr}
    (he : getTyp (Δ ++ [t]) e = some T) (hs : getTyp (Δ ++ ctx) s = some t) :
    getTyp (Δ ++ ctx) (STLC.Sb_substTop_no_shift.subst Δ.length s e) = some T := by
  induction e generalizing Δ s T with
  | Var m =>
    have hlt : m < (Δ ++ [t]).length := lt_length_of_getElem?_eq_some he
    simp only [List.length_append, List.length_singleton] at hlt
    simp only [STLC.Sb_substTop_no_shift.subst]
    split
    · rename_i heq
      subst heq
      simp only [getTyp_var] at he
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at he
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he; exact hs
    · rename_i hne
      have hmlt : m < Δ.length := by omega
      simp only [getTyp_var] at he ⊢
      rw [List.getElem?_append_left hmlt] at he ⊢
      exact he
  | EBool _ => exact he
  | Abs u body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    simp only [STLC.Sb_substTop_no_shift.subst, getTyp_abs]
    have hs' : getTyp ((u :: Δ) ++ ctx) (STLC.Sb_substTop_no_shift.shift 1 s) = some t := by
      rw [List.cons_append, Sb_getTyp_shift_one_eq, hs]
    have hih := ih (Δ := u :: Δ) hu hs'
    rw [List.cons_append] at hih
    have hlen : Δ.length + 1 = (u :: Δ).length := rfl
    rw [hlen, hih]; rfl
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some he
    simp only [STLC.Sb_substTop_no_shift.subst]
    exact getTyp_app_of_eq (ih1 h1 hs) (ih2 h2 hs)

/-! ## 2. Bug soundness (BS) -/

/-! ### 2a. Disjunct 1: `hasUnboundAfterStep` -/

private def HasOOB (k : Nat) : Expr → Prop
  | Var m => m ≥ k
  | EBool _ => False
  | Abs _ body => HasOOB (k + 1) body
  | App e1 e2 => HasOOB k e1 ∨ HasOOB k e2

private def HasHighVar (k low : Nat) : Expr → Prop
  | Var m => m ≥ k ∧ m > low
  | EBool _ => False
  | Abs _ body => HasHighVar (k + 1) (low + 1) body
  | App e1 e2 => HasHighVar k low e1 ∨ HasHighVar k low e2

private def HasFree (d : Nat) : Expr → Prop
  | Var m => m = d
  | EBool _ => False
  | Abs _ body => HasFree (d + 1) body
  | App e1 e2 => HasFree d e1 ∨ HasFree d e2

private theorem hasOOB_of_hasHighVar {k low : Nat} {e : Expr} (h : HasHighVar k low e) :
    HasOOB k e := by
  induction e generalizing k low with
  | Var _ => exact h.1
  | EBool _ => exact h
  | Abs _ _ ih => exact ih h
  | App _ _ ih1 ih2 => exact h.elim (Or.inl ∘ ih1) (Or.inr ∘ ih2)

private theorem getTyp_eq_none_of_hasOOB {ctx : Ctx} {e : Expr} (h : HasOOB ctx.length e) :
    getTyp ctx e = none := by
  induction e generalizing ctx with
  | Var _ => exact List.getElem?_eq_none h
  | EBool _ => exact False.elim h
  | Abs t body ih => rw [getTyp_abs, ih (ctx := t :: ctx) h]; rfl
  | App _ _ ih1 ih2 =>
    exact h.elim (getTyp_app_none_of_left ∘ ih1) (getTyp_app_none_of_right ∘ ih2)

private theorem hasOOB_shiftGo_pos {c k : Nat} {e : Expr} (hc : c ≤ k) (h : HasOOB k e) :
    HasOOB (k + 1) (STLC.Sb_substTop_no_shift.shiftGo 1 (c : Int) e) := by
  induction e generalizing c k with
  | Var m =>
    simp only [HasOOB] at h
    simp only [STLC.Sb_substTop_no_shift.shiftGo, Int.toNat_natCast]
    split
    · omega
    · simp only [HasOOB]; omega
  | EBool _ => exact False.elim h
  | Abs _ _ ih =>
    simp only [STLC.Sb_substTop_no_shift.shiftGo, HasOOB]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]; exact ih (by omega) h
  | App _ _ ih1 ih2 => exact h.elim (Or.inl ∘ ih1 hc) (Or.inr ∘ ih2 hc)

private theorem hasOOB_shift_one {k : Nat} {e : Expr} (h : HasOOB k e) :
    HasOOB (k + 1) (STLC.Sb_substTop_no_shift.shift 1 e) :=
  hasOOB_shiftGo_pos (Nat.zero_le k) h

private theorem hasHighVar_subst {k low n : Nat} {s e : Expr}
    (hn : n ≤ low) (h : HasHighVar k low e) :
    HasHighVar k low (STLC.Sb_substTop_no_shift.subst n s e) := by
  induction e generalizing k low n s with
  | Var _ =>
    simp only [HasHighVar] at h
    simp only [STLC.Sb_substTop_no_shift.subst]
    split
    · omega
    · exact h
  | EBool _ => exact False.elim h
  | Abs _ _ ih =>
    simp only [STLC.Sb_substTop_no_shift.subst, HasHighVar]
    exact ih (by omega) h
  | App _ _ ih1 ih2 => exact h.elim (Or.inl ∘ ih1 hn) (Or.inr ∘ ih2 hn)

private theorem hasHighVar_Sb_fm_of_hasHighVarInBody (k low : Nat) :
    ∀ e : Expr, hasHighVarInBody k low e = true → HasHighVar k low (Sb_fm e)
  | Var _, h => by
    simp only [hasHighVarInBody, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | EBool _, h => by simp [hasHighVarInBody] at h
  | Abs t body, h => by
    rw [Sb_fm_abs]
    exact hasHighVar_Sb_fm_of_hasHighVarInBody (k + 1) (low + 1) body h
  | App (Abs t b) e2, h => by
    rw [Sb_fm_redex]
    exact hasHighVar_subst (Nat.zero_le low) (hasHighVar_Sb_fm_of_hasHighVarInBody k low b h)
  | App (Var _) e2, h | App (EBool _) e2, h | App (App _ _) e2, h => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · exact Or.inl (hasHighVar_Sb_fm_of_hasHighVarInBody k low _ h1)
    · exact Or.inr (hasHighVar_Sb_fm_of_hasHighVarInBody k low e2 h2)

private theorem hasFree_Sb_fm_of_hasRigidVar (d : Nat) :
    ∀ e : Expr, hasRigidVar d e = true → HasFree d (Sb_fm e)
  | Var _, h => by simp only [hasRigidVar, beq_iff_eq] at h; exact h
  | EBool _, h => by simp [hasRigidVar] at h
  | Abs t body, h => by
    rw [Sb_fm_abs]
    exact hasFree_Sb_fm_of_hasRigidVar (d + 1) body h
  | App (Abs _ _) _, h => by simp [hasRigidVar] at h
  | App (Var _) e2, h | App (EBool _) e2, h | App (App _ _) e2, h => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · exact Or.inl (hasFree_Sb_fm_of_hasRigidVar d _ h1)
    · exact Or.inr (hasFree_Sb_fm_of_hasRigidVar d e2 h2)

private theorem hasOOB_subst_of_hasFree {d k : Nat} {s e : Expr}
    (hf : HasFree d e) (hs : HasOOB k s) :
    HasOOB k (STLC.Sb_substTop_no_shift.subst d s e) := by
  induction e generalizing d k s with
  | Var m =>
    simp only [HasFree] at hf; subst hf
    simp only [STLC.Sb_substTop_no_shift.subst, ↓reduceIte]; exact hs
  | EBool _ => exact False.elim hf
  | Abs _ _ ih =>
    simp only [STLC.Sb_substTop_no_shift.subst, HasOOB]
    exact ih hf (hasOOB_shift_one hs)
  | App _ _ ih1 ih2 =>
    exact hf.elim (fun h1 => Or.inl (ih1 h1 hs)) (fun h2 => Or.inr (ih2 h2 hs))

private theorem hasOOB_Sb_fm_of_hasUnboundAfterStep (k : Nat) :
    ∀ e : Expr, hasUnboundAfterStep k e = true → HasOOB k (Sb_fm e)
  | Var _, h => by simp [hasUnboundAfterStep] at h
  | EBool _, h => by simp [hasUnboundAfterStep] at h
  | Abs t body, h => by
    rw [Sb_fm_abs]
    exact hasOOB_Sb_fm_of_hasUnboundAfterStep (k + 1) body h
  | App (Abs t e1) e2, h => by
    rw [Sb_fm_redex]
    simp only [hasUnboundAfterStep, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hhigh | ⟨hrigid, harg⟩
    · exact hasOOB_of_hasHighVar
        (hasHighVar_subst (Nat.le_refl 0) (hasHighVar_Sb_fm_of_hasHighVarInBody k 0 e1 hhigh))
    · exact hasOOB_subst_of_hasFree
        (hasFree_Sb_fm_of_hasRigidVar 0 e1 hrigid)
        (hasOOB_Sb_fm_of_hasUnboundAfterStep k e2 harg)
  | App (Var _) e2, h | App (EBool _) e2, h | App (App _ _) e2, h => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · exact Or.inl (hasOOB_Sb_fm_of_hasUnboundAfterStep k _ h1)
    · exact Or.inr (hasOOB_Sb_fm_of_hasUnboundAfterStep k e2 h2)

/-! ### 2b. Disjunct 2: `hasSingleRedexTypeChange` -/

private theorem getTyp_Sb_fm_of_preservesType :
    ∀ (e : Expr) (ctx : Ctx) (T : Typ),
      preservesType e = true → getTyp ctx e = some T → getTyp ctx (Sb_fm e) = some T
  | Var _, _, _, _, h => h
  | EBool _, _, _, _, h => h
  | Abs t body, ctx, T, hp, h => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some h
    rw [Sb_fm_abs, getTyp_abs, getTyp_Sb_fm_of_preservesType body (t :: ctx) U hp hu]; rfl
  | App (Abs t e1) e2, ctx, T, hp, h => by
    simp only [preservesType, Bool.and_eq_true] at hp
    rcases hp with ⟨⟨hclosed, hp1⟩, hp2⟩
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    obtain ⟨U, hfun, he1⟩ := getTyp_abs_some h1
    injection hfun with hAt hUT; subst hAt; subst hUT
    obtain ⟨T1, hT1⟩ := isJust_eq_true_iff.mp hclosed
    have hweak : getTyp (A :: ctx) e1 = some T1 := getTyp_weaken (Δ := [A]) (Γ := ctx) hT1
    rw [he1] at hweak; injection hweak with hT; subst hT
    rw [Sb_fm_redex]
    exact Sb_getTyp_subst_closed (Δ := []) (ctx := ctx)
      (getTyp_Sb_fm_of_preservesType e1 [A] T hp1 hT1)
      (getTyp_Sb_fm_of_preservesType e2 ctx A hp2 h2)
  | App (Var _) e2, ctx, T, hp, h | App (EBool _) e2, ctx, T, hp, h
  | App (App _ _) e2, ctx, T, hp, h => by
    have hp' := Bool.and_eq_true _ _ |>.mp hp
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    exact getTyp_app_of_eq
      (getTyp_Sb_fm_of_preservesType _ ctx (TFun A T) hp'.1 h1)
      (getTyp_Sb_fm_of_preservesType e2 ctx A hp'.2 h2)

private theorem getTyp_subst_Sb_fm_of_closed_preserves
    {ctx Δ : Ctx} {t T : Typ} {s arg : Expr}
    (hcl : isJust (getTyp Δ s) = true) (hpres : preservesType s = true)
    (hs : getTyp (Δ ++ t :: ctx) s = some T) :
    getTyp (Δ ++ ctx) (STLC.Sb_substTop_no_shift.subst Δ.length arg (Sb_fm s)) = some T := by
  obtain ⟨Ts, hTs⟩ := isJust_eq_true_iff.mp hcl
  have hweak : getTyp (Δ ++ t :: ctx) s = some Ts := getTyp_weaken hTs
  rw [hs] at hweak; injection hweak with hT; subst hT
  have hs' : getTyp Δ (Sb_fm s) = some T := getTyp_Sb_fm_of_preservesType s Δ T hpres hTs
  rw [Sb_subst_eq_self_of_getTyp hs' (Nat.le_refl _) arg]
  exact getTyp_weaken hs'

private theorem getTyp_subst_Sb_fm_of_bodySibPreserves
    {ctx Δ : Ctx} {t T : Typ} {argOk : Bool} {s arg : Expr}
    (hsib : bodySibPreserves Δ t argOk s = true)
    (hs : getTyp (Δ ++ t :: ctx) s = some T)
    (harg : argOk = true → getTyp (Δ ++ ctx) arg = some t) :
    getTyp (Δ ++ ctx) (STLC.Sb_substTop_no_shift.subst Δ.length arg (Sb_fm s)) = some T := by
  simp only [bodySibPreserves, Bool.and_eq_true, Bool.or_eq_true] at hsib
  rcases hsib with ⟨hpres, hΔ | ⟨hargOk, hΔt⟩⟩
  · exact getTyp_subst_Sb_fm_of_closed_preserves hΔ hpres hs
  · obtain ⟨Ts, hTs⟩ := isJust_eq_true_iff.mp hΔt
    have hweak : getTyp ((Δ ++ [t]) ++ ctx) s = some Ts := getTyp_weaken hTs
    rw [List.append_assoc, List.singleton_append, hs] at hweak
    injection hweak with hT; subst hT
    exact Sb_getTyp_subst_closed
      (getTyp_Sb_fm_of_preservesType s (Δ ++ [t]) T hpres hTs) (harg hargOk)

private theorem getTyp_subst_Sb_fm_ne_of_bodyTypeMismatch (ctx : Ctx) (t : Typ) (argOk : Bool) :
    ∀ (e : Expr) (Δ : Ctx) (arg : Expr) (T : Typ),
      bodyTypeMismatch ctx t argOk Δ e = true →
      getTyp (Δ ++ t :: ctx) e = some T →
      (argOk = true → getTyp (Δ ++ ctx) arg = some t) →
      getTyp (Δ ++ ctx) (STLC.Sb_substTop_no_shift.subst Δ.length arg (Sb_fm e)) ≠ some T
  | Var m, Δ, arg, T, hm, he, _ => by
    simp only [bodyTypeMismatch] at hm
    split at hm
    · rename_i hgt
      simp only [bne_iff_ne] at hm
      simp only [Sb_fm, Sb_pstep, STLC.Sb_substTop_no_shift.pstep,
        STLC.Sb_substTop_no_shift.fromMaybe, STLC.Sb_substTop_no_shift.subst]
      have hne : m ≠ Δ.length := by omega
      simp only [hne, ↓reduceIte, getTyp_var]
      simp only [getTyp_var] at he
      rw [List.getElem?_append_right (by omega)] at he ⊢
      have hsub : m - Δ.length = (m - Δ.length - 1) + 1 := by omega
      rw [hsub] at he ⊢
      simp only [List.getElem?_cons_succ] at he
      rw [he] at hm; exact hm
    · contradiction
  | EBool _, _, _, _, hm, _, _ => by simp [bodyTypeMismatch] at hm
  | Abs s body, Δ, arg, T, hm, he, harg => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    rw [Sb_fm_abs]; simp only [STLC.Sb_substTop_no_shift.subst]
    have harg' : argOk = true →
        getTyp ((s :: Δ) ++ ctx) (STLC.Sb_substTop_no_shift.shift 1 arg) = some t := by
      intro ha; rw [List.cons_append, Sb_getTyp_shift_one_eq]; exact harg ha
    exact getTyp_abs_ne (getTyp_subst_Sb_fm_ne_of_bodyTypeMismatch ctx t argOk body (s :: Δ)
      (STLC.Sb_substTop_no_shift.shift 1 arg) U hm hu harg')
  | App (Abs _ _) _, _, _, _, hm, _, _ => by simp [bodyTypeMismatch] at hm
  | App (Var _) b, Δ, arg, T, hm, he, harg | App (EBool _) b, Δ, arg, T, hm, he, harg
  | App (App _ _) b, Δ, arg, T, hm, he, harg => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    simp only [STLC.Sb_substTop_no_shift.subst]
    obtain ⟨A, h1, h2⟩ := getTyp_app_some he
    rcases Bool.or_eq_true _ _ |>.mp hm with h | h
    · rcases Bool.and_eq_true _ _ |>.mp h with ⟨hma, hsb⟩
      exact getTyp_app_ne_of_left
        (getTyp_subst_Sb_fm_ne_of_bodyTypeMismatch ctx t argOk _ Δ arg (TFun A T) hma h1 harg)
        (getTyp_subst_Sb_fm_of_bodySibPreserves hsb h2 harg)
    · rcases Bool.and_eq_true _ _ |>.mp h with ⟨hmb, hsa⟩
      exact getTyp_app_ne_of_right
        (getTyp_subst_Sb_fm_of_bodySibPreserves hsa h1 harg)
        (getTyp_subst_Sb_fm_ne_of_bodyTypeMismatch ctx t argOk b Δ arg A hmb h2 harg)

private theorem getTyp_subst_Sb_fm_ne_of_hasCleanRigidVar (ctx : Ctx) (t : Typ) :
    ∀ (e : Expr) (Δ : Ctx) (arg : Expr) (T : Typ),
      hasCleanRigidVar Δ e = true →
      getTyp (Δ ++ t :: ctx) e = some T →
      getTyp (Δ ++ ctx) arg ≠ some t →
      getTyp (Δ ++ ctx) (STLC.Sb_substTop_no_shift.subst Δ.length arg (Sb_fm e)) ≠ some T
  | Var m, Δ, arg, T, hc, he, harg => by
    simp only [hasCleanRigidVar, beq_iff_eq] at hc; subst hc
    simp only [getTyp_var] at he
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
    simp only [Sb_fm, Sb_pstep, STLC.Sb_substTop_no_shift.pstep,
      STLC.Sb_substTop_no_shift.fromMaybe, STLC.Sb_substTop_no_shift.subst, ↓reduceIte]
    exact harg
  | EBool _, _, _, _, hc, _, _ => by simp [hasCleanRigidVar] at hc
  | Abs s body, Δ, arg, T, hc, he, harg => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    rw [Sb_fm_abs]; simp only [STLC.Sb_substTop_no_shift.subst]
    have harg' : getTyp ((s :: Δ) ++ ctx) (STLC.Sb_substTop_no_shift.shift 1 arg) ≠ some t := by
      rw [List.cons_append, Sb_getTyp_shift_one_eq]; exact harg
    exact getTyp_abs_ne (getTyp_subst_Sb_fm_ne_of_hasCleanRigidVar ctx t body (s :: Δ)
      (STLC.Sb_substTop_no_shift.shift 1 arg) U hc hu harg')
  | App (Abs _ _) _, _, _, _, hc, _, _ => by simp [hasCleanRigidVar] at hc
  | App (Var _) e2, Δ, arg, T, hc, he, harg | App (EBool _) e2, Δ, arg, T, hc, he, harg
  | App (App _ _) e2, Δ, arg, T, hc, he, harg => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    simp only [STLC.Sb_substTop_no_shift.subst]
    obtain ⟨A, h1, h2⟩ := getTyp_app_some he
    rcases Bool.or_eq_true _ _ |>.mp hc with h | h
    · rcases Bool.and_eq_true _ _ |>.mp h with ⟨h', hp2⟩
      rcases Bool.and_eq_true _ _ |>.mp h' with ⟨hc1, hcl2⟩
      exact getTyp_app_ne_of_left
        (getTyp_subst_Sb_fm_ne_of_hasCleanRigidVar ctx t _ Δ arg (TFun A T) hc1 h1 harg)
        (getTyp_subst_Sb_fm_of_closed_preserves hcl2 hp2 h2)
    · rcases Bool.and_eq_true _ _ |>.mp h with ⟨h', hp1⟩
      rcases Bool.and_eq_true _ _ |>.mp h' with ⟨hc2, hcl1⟩
      exact getTyp_app_ne_of_right
        (getTyp_subst_Sb_fm_of_closed_preserves hcl1 hp1 h1)
        (getTyp_subst_Sb_fm_ne_of_hasCleanRigidVar ctx t e2 Δ arg A hc2 h2 harg)

private theorem getTyp_Sb_fm_ne_of_hasSingleRedexTypeChange :
    ∀ (e : Expr) (ctx : Ctx) (T : Typ),
      hasSingleRedexTypeChange ctx e = true →
      getTyp ctx e = some T →
      getTyp ctx (Sb_fm e) ≠ some T
  | Var _, _, _, hm, _ => by simp [hasSingleRedexTypeChange] at hm
  | EBool _, _, _, hm, _ => by simp [hasSingleRedexTypeChange] at hm
  | Abs t body, ctx, T, hm, he => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    rw [Sb_fm_abs]
    exact getTyp_abs_ne (getTyp_Sb_fm_ne_of_hasSingleRedexTypeChange body (t :: ctx) U hm hu)
  | App (Abs t e1) e2, ctx, T, hm, he => by
    obtain ⟨A, h1, h2⟩ := getTyp_app_some he
    obtain ⟨U, hfun, he1⟩ := getTyp_abs_some h1
    injection hfun with hAt hUT; subst hAt; subst hUT
    rw [Sb_fm_redex]
    simp only [hasSingleRedexTypeChange, Bool.or_eq_true, Bool.and_eq_true] at hm
    rcases hm with hbm | ⟨hcr, harg⟩
    · exact getTyp_subst_Sb_fm_ne_of_bodyTypeMismatch ctx A (preservesType e2) e1 []
        (Sb_fm e2) T hbm he1 (fun hp => getTyp_Sb_fm_of_preservesType e2 ctx A hp h2)
    · exact getTyp_subst_Sb_fm_ne_of_hasCleanRigidVar ctx A e1 [] (Sb_fm e2) T hcr he1
        (getTyp_Sb_fm_ne_of_hasSingleRedexTypeChange e2 ctx A harg h2)
  | App (Var _) e2, ctx, T, hm, he | App (EBool _) e2, ctx, T, hm, he
  | App (App _ _) e2, ctx, T, hm, he => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    obtain ⟨A, h1, h2⟩ := getTyp_app_some he
    rcases Bool.or_eq_true _ _ |>.mp hm with h | h
    · rcases Bool.and_eq_true _ _ |>.mp h with ⟨hp2, htc1⟩
      exact getTyp_app_ne_of_left
        (getTyp_Sb_fm_ne_of_hasSingleRedexTypeChange _ ctx (TFun A T) htc1 h1)
        (getTyp_Sb_fm_of_preservesType e2 ctx A hp2 h2)
    · rcases Bool.and_eq_true _ _ |>.mp h with ⟨hp1, htc2⟩
      exact getTyp_app_ne_of_right
        (getTyp_Sb_fm_of_preservesType _ ctx (TFun A T) hp1 h1)
        (getTyp_Sb_fm_ne_of_hasSingleRedexTypeChange e2 ctx A htc2 h2)

/-! ### 2c. Main BS theorem and non-vacuity of `member` -/

private theorem not_P_of_getTyp_Sb_fm_ne {x : Input} {T : Typ}
    (ht : getTyp [] x.e = some T) (hne : getTyp [] (Sb_fm x.e) ≠ some T) : ¬ P x := by
  intro hp
  unfold P Holds STLC.SpecSb_substTop_no_shift.prop_SinglePreserve at hp
  change (match getTyp [] x.e with
    | none => none
    | some t' => some (mtypeCheck (Sb_pstep x.e) t')) ≠ some false at hp
  simp only [ht] at hp
  cases hstep : Sb_pstep x.e with
  | none =>
    simp only [Sb_fm, hstep, STLC.Sb_substTop_no_shift.fromMaybe] at hne
    exact hne ht
  | some e' =>
    rw [hstep] at hp
    simp only [Sb_fm, hstep, STLC.Sb_substTop_no_shift.fromMaybe] at hne
    have hmt : mtypeCheck (some e') T = true := by
      cases h : mtypeCheck (some e') T with
      | false => rw [h] at hp; exact absurd rfl hp
      | true => rfl
    exact hne (mtypeCheck_eq_true_iff.mp hmt e' rfl)

/-- **Bug soundness (BS)**: every valid input accepted by `member` violates `P`.
    Uses only `SpecLib` and `Lib.Typing` (no `Lib.Sf` lemmas). -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, ht⟩ := isJust_eq_true_iff.mp hv
  simp only [member, Bool.or_eq_true] at hm
  rcases hm with hunbound | htype
  · have hnone : getTyp [] (Sb_fm x.e) = none :=
      getTyp_eq_none_of_hasOOB (ctx := []) (hasOOB_Sb_fm_of_hasUnboundAfterStep 0 x.e hunbound)
    exact not_P_of_getTyp_Sb_fm_ne ht (by rw [hnone]; simp)
  · exact not_P_of_getTyp_Sb_fm_ne ht
      (getTyp_Sb_fm_ne_of_hasSingleRedexTypeChange x.e [] T htype ht)

/-- Smallest witness showing `member` is non-vacuous (size 5). -/
def w_bug : Input :=
  ⟨Abs TBool (App (Abs TBool (Var 1)) (EBool true))⟩

theorem member_nonvacuous : Valid w_bug ∧ member w_bug = true :=
  ⟨by unfold Valid; decide, by decide⟩

/-! ## 3. Fix correctness (FC) -/

/-- **Fix correctness (FC)**: every valid input (in particular every `member` input) satisfies `Pf`.
    Follows from `STLC.SpecSf.prop_SinglePreserve_valid`. -/
theorem fix_correct (x : Input) (hv : Valid x) (_hm : member x = true) : Pf x := by
  unfold Pf Holds
  rw [STLC.SpecSf.prop_SinglePreserve_valid hv]
  decide

/-! ## 4. Fix soundness (FS) — refuted -/

/-- Smallest valid witness refuting FS (size 6): both outer binders have type `TBool`, so
    `Sb` leaves `Var 1` unshifted while `Sf` shifts it to `Var 0`. Both outputs have type
    `TBool → TBool → TBool`, so `member = false` and `P` holds, yet `Sb ≠ Sf`. -/
def w_fix : Input :=
  ⟨Abs TBool (Abs TBool (App (Abs TBool (Var 1)) (EBool true)))⟩

/-- **Fix soundness (FS) is refuted**: `w_fix` is valid, has `member = false`, and `Sb ≠ Sf`. -/
theorem fix_sound_refuted :
    Valid w_fix ∧ member w_fix = false ∧ Sb_pstep w_fix.e ≠ Sf_pstep w_fix.e :=
  ⟨by unfold Valid; decide, by decide, by decide⟩

/-! ## 5. FS quantification -/

/-! ### 5a. Projection `α`, factoring lemma, no projection on `¬member`, no refinement -/

/-- Output projection `α`: the type of the stepped term (retaining `none` vs `some none`). -/
def alpha (o : Option Expr) : Option (Option Typ) := o.map (getTyp [])

/-- `prop_SinglePreserve` factored through `mt e` and `alpha (step e)`. -/
def P1 (mt_e : Option Typ) (a : Option (Option Typ)) : Option Bool :=
  match mt_e with
  | none => none
  | some t =>
    some (match a with
      | none => true
      | some (some t') => decide (t = t')
      | some none => false)

private theorem prop_SinglePreserve_factors_step (step : Expr → Option Expr) (e : Expr) :
    (match mt e with
      | none => none
      | some t' => some (mtypeCheck (step e) t')) = P1 (mt e) (alpha (step e)) := by
  unfold P1 alpha
  cases mt e with
  | none => rfl
  | some t =>
    cases step e with
    | none => rfl
    | some e' =>
      simp only [Option.map_some, mtypeCheck, typeCheck]
      cases getTyp [] e' <;> rfl

/-- **Factoring lemma**: `prop_SinglePreserve` reads `pstep` only through `alpha`, on both `Sb`
    and `Sf`. -/
theorem prop_SinglePreserve_factors (e : Expr) :
    STLC.SpecSb_substTop_no_shift.prop_SinglePreserve e = P1 (mt e) (alpha (Sb_pstep e)) ∧
    STLC.SpecSf.prop_SinglePreserve e = P1 (mt e) (alpha (Sf_pstep e)) :=
  ⟨prop_SinglePreserve_factors_step Sb_pstep e, prop_SinglePreserve_factors_step Sf_pstep e⟩

/-- Consequence of factoring: equal `alpha` implies `P x ↔ Pf x`. -/
theorem P_iff_Pf_of_alpha_eq {x : Input} (h : alpha (Sb_pstep x.e) = alpha (Sf_pstep x.e)) :
    P x ↔ Pf x := by
  unfold P Pf
  rw [(prop_SinglePreserve_factors x.e).1, (prop_SinglePreserve_factors x.e).2, h]

/-- Small witness (size 8) of predicate incompleteness (`B \ b`): an inner redex exposes `Var 1`
    from its argument into the outer redex body, where missing the down-shift leaves `Var 1` out
    of bounds. -/
def w_incomp : Input :=
  ⟨Abs TBool (App (Abs TBool (App (Abs TBool (Var 0)) (Var 1))) (EBool true))⟩

/-- **Predicate incompleteness (`B \ b ≠ ∅`)**: `w_incomp` is valid, `member = false`, yet `¬ P`
    (while `Pf` holds and `Sb ≠ Sf`). -/
theorem incompleteness_witness :
    Valid w_incomp ∧ member w_incomp = false ∧ ¬ P w_incomp ∧ Pf w_incomp ∧
      Sb_pstep w_incomp.e ≠ Sf_pstep w_incomp.e :=
  ⟨by unfold Valid; decide, by decide, by unfold P Holds; decide,
   by unfold Pf Holds; decide, by decide⟩

/-- **No projection on `¬member`**: no projection `β` through which `P` factors can satisfy
    `Valid x → member x = false → β (Sb x) = β (Sf x)`, because `member` is partial (`B \ b ≠ ∅`). -/
theorem no_projection_on_not_member {γ : Type} (β : Option Expr → γ)
    (hfactor : ∀ x, β (Sb_pstep x.e) = β (Sf_pstep x.e) → (P x ↔ Pf x)) :
    ¬ (∀ x, Valid x → member x = false → β (Sb_pstep x.e) = β (Sf_pstep x.e)) := by
  intro hall
  obtain ⟨hv, hmem, hnp, hpf, _⟩ := incompleteness_witness
  exact hnp ((hfactor w_incomp (hall w_incomp hv hmem)).mpr hpf)

/-- A second valid `¬member` input whose `Sb.pstep` output equals `Sb.pstep w_fix.e`, while its
    `Sf.pstep` output differs from `Sf.pstep w_fix.e`. -/
def w_same : Input :=
  ⟨Abs TBool (Abs TBool (App (Abs TBool (Var 0)) (Var 1)))⟩

/-- **No refinement**: no function `r : Option Expr → Option Expr` satisfies
    `Sf.pstep x.e = r (Sb.pstep x.e)` on `Valid ∧ ¬member`. -/
theorem no_refinement :
    ¬ ∃ r : Option Expr → Option Expr,
        ∀ x, Valid x → member x = false → Sf_pstep x.e = r (Sb_pstep x.e) := by
  rintro ⟨r, hr⟩
  have h1 : Sf_pstep w_fix.e = r (Sb_pstep w_fix.e) :=
    hr w_fix (by unfold Valid; decide) (by decide)
  have h2 : Sf_pstep w_same.e = r (Sb_pstep w_same.e) :=
    hr w_same (by unfold Valid; decide) (by decide)
  have hsb : Sb_pstep w_fix.e = Sb_pstep w_same.e := by decide
  have hsf : Sf_pstep w_fix.e ≠ Sf_pstep w_same.e := by decide
  rw [hsb] at h1
  exact hsf (h1.trans h2.symm)

/-! ### 5b. Exact syntactic footprint of `substTop` and pure-input sound footprint `noOuterVarInRedex` -/

/-- Whether `e` contains a free variable `Var m` with `m > d` (escaping `d + 1` local binders). -/
def hasOuterVar (d : Nat) : Expr → Bool
  | Var m => decide (d < m)
  | EBool _ => false
  | Abs _ b => hasOuterVar (d + 1) b
  | App e1 e2 => hasOuterVar d e1 || hasOuterVar d e2

/-- Pure-input structural predicate: no beta-redex `(λ _. e1) e2` in `e` has any variable in `e1`
    escaping the redex's own binder. -/
def noOuterVarInRedex : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ b => noOuterVarInRedex b
  | App (Abs _ e1) e2 => !hasOuterVar 0 e1 && noOuterVarInRedex e1 && noOuterVarInRedex e2
  | App e1 e2 => noOuterVarInRedex e1 && noOuterVarInRedex e2

private theorem Sb_shiftGo_eq_Sf_shiftGo (d c : Int) (e : Expr) :
    STLC.Sb_substTop_no_shift.shiftGo d c e = STLC.Sf.shiftGo d c e := by
  induction e generalizing c with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ _ ih => simp only [STLC.Sb_substTop_no_shift.shiftGo, STLC.Sf.shiftGo, ih]
  | App _ _ ih1 ih2 => simp only [STLC.Sb_substTop_no_shift.shiftGo, STLC.Sf.shiftGo, ih1, ih2]

private theorem Sb_shift_eq_Sf_shift (d : Int) (e : Expr) :
    STLC.Sb_substTop_no_shift.shift d e = STLC.Sf.shift d e :=
  Sb_shiftGo_eq_Sf_shiftGo d 0 e

private theorem shiftGo_neg_pos (k : Nat) (e : Expr) :
    STLC.Sf.shiftGo (-1) (k : Int) (STLC.Sf.shiftGo 1 (k : Int) e) = e := by
  induction e generalizing k with
  | Var n =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hlt, ↓reduceIte]
    · rename_i hge
      have hidx1 : ((n : Int) + 1).toNat = n + 1 := by omega
      rw [hidx1]
      have hnotlt : ¬ (n + 1 < k) := by omega
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hnotlt, ↓reduceIte]
      have hidx2 : (((n + 1 : Nat) : Int) + -1).toNat = n := by omega
      rw [hidx2]
  | EBool _ => rfl
  | Abs _ _ ih =>
    simp only [STLC.Sf.shiftGo]
    have hcut : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hcut, ih (k + 1)]
  | App _ _ ih1 ih2 => simp only [STLC.Sf.shiftGo, ih1 k, ih2 k]

private theorem shiftGo_pos_comm (c d : Nat) (e : Expr) :
    STLC.Sf.shiftGo 1 (c : Int) (STLC.Sf.shiftGo 1 ((c + d : Nat) : Int) e) =
      STLC.Sf.shiftGo 1 ((c + d + 1 : Nat) : Int) (STLC.Sf.shiftGo 1 (c : Int) e) := by
  induction e generalizing c d with
  | Var n =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    by_cases h1 : n < c
    · have h2 : n < c + d := by omega
      have h3 : n < c + d + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, STLC.Sf.shiftGo, Int.toNat_natCast]
    · by_cases h2 : n < c + d
      · have h3 : ((n : Int) + 1).toNat = n + 1 := by omega
        have h4 : n + 1 < c + d + 1 := by omega
        simp only [h1, h2, ↓reduceIte, STLC.Sf.shiftGo, Int.toNat_natCast, h3, h4]
      · have h3 : ((n : Int) + 1).toNat = n + 1 := by omega
        have h4 : ¬ (n + 1 < c) := by omega
        have h5 : ¬ (n + 1 < c + d + 1) := by omega
        simp only [h1, h2, ↓reduceIte, STLC.Sf.shiftGo, Int.toNat_natCast, h3, h4, h5]
  | EBool _ => rfl
  | Abs _ _ ih =>
    simp only [STLC.Sf.shiftGo]
    have hc1 : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    have hc2 : 1 + ((c + d : Nat) : Int) = ((c + 1 + d : Nat) : Int) := by omega
    have hc3 : 1 + ((c + d + 1 : Nat) : Int) = ((c + 1 + d + 1 : Nat) : Int) := by omega
    rw [hc1, hc2, hc3, ih (c + 1) d]
  | App _ _ ih1 ih2 => simp only [STLC.Sf.shiftGo, ih1 c d, ih2 c d]

private theorem Sb_subst_eq_Sf_shift_subst_iff (d : Nat) (s e : Expr) :
    STLC.Sb_substTop_no_shift.subst d s e =
        STLC.Sf.shiftGo (-1) (d : Int) (STLC.Sf.subst d (STLC.Sf.shiftGo 1 (d : Int) s) e) ↔
      hasOuterVar d e = false := by
  induction e generalizing d s with
  | Var m =>
    simp only [STLC.Sb_substTop_no_shift.subst, STLC.Sf.subst, hasOuterVar, decide_eq_false_iff_not,
      Nat.not_lt]
    by_cases heq : m = d
    · subst heq; simp only [↓reduceIte, shiftGo_neg_pos, Nat.le_refl]
    · simp only [heq, ↓reduceIte, STLC.Sf.shiftGo, Int.toNat_natCast]
      by_cases hlt : m < d
      · simp only [hlt, ↓reduceIte, true_iff]; exact Nat.le_of_lt hlt
      · simp only [hlt, ↓reduceIte, Var.injEq]
        have hidx : ((m : Int) + -1).toNat = m - 1 := by omega
        rw [hidx]; constructor <;> intro h <;> omega
  | EBool _ => simp [STLC.Sb_substTop_no_shift.subst, STLC.Sf.subst, STLC.Sf.shiftGo, hasOuterVar]
  | Abs t body ih =>
    simp only [STLC.Sb_substTop_no_shift.subst, STLC.Sf.subst, STLC.Sf.shiftGo, hasOuterVar,
      Abs.injEq, true_and]
    have hcut : 1 + (d : Int) = ((d + 1 : Nat) : Int) := by omega
    rw [hcut]
    have hcomm : STLC.Sf.shift 1 (STLC.Sf.shiftGo 1 (d : Int) s) =
        STLC.Sf.shiftGo 1 ((d + 1 : Nat) : Int) (STLC.Sf.shift 1 s) := by
      simpa [STLC.Sf.shift] using shiftGo_pos_comm 0 d s
    rw [hcomm, Sb_shift_eq_Sf_shift]
    exact ih (d + 1) (STLC.Sf.shift 1 s)
  | App e1 e2 ih1 ih2 =>
    simp only [STLC.Sb_substTop_no_shift.subst, STLC.Sf.subst, STLC.Sf.shiftGo, hasOuterVar,
      App.injEq, Bool.or_eq_false_iff]
    rw [ih1 d s, ih2 d s]

/-- **Exact per-redex footprint of the mutated helper `substTop`**: `Sb.substTop` and
    `Sf.substTop` agree on `(s, e)` if and only if `e` has no variable escaping `Var 0`. -/
theorem Sb_substTop_eq_Sf_substTop_iff (s e : Expr) :
    STLC.Sb_substTop_no_shift.substTop s e = STLC.Sf.substTop s e ↔ hasOuterVar 0 e = false :=
  Sb_subst_eq_Sf_shift_subst_iff 0 s e

private theorem hasOuterVar_mono {d1 d2 : Nat} {e : Expr}
    (hle : d1 ≤ d2) (h : hasOuterVar d1 e = false) : hasOuterVar d2 e = false := by
  induction e generalizing d1 d2 with
  | Var m => simp only [hasOuterVar, decide_eq_false_iff_not, Nat.not_lt] at h ⊢; omega
  | EBool _ => rfl
  | Abs _ _ ih => exact ih (by omega) h
  | App _ _ ih1 ih2 =>
    simp only [hasOuterVar, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih1 hle h.1, ih2 hle h.2⟩

private theorem hasOuterVar_shiftGo_pos {c d : Nat} {e : Expr}
    (hc : c ≤ d) (h : hasOuterVar d e = false) :
    hasOuterVar (d + 1) (STLC.Sb_substTop_no_shift.shiftGo 1 (c : Int) e) = false := by
  induction e generalizing c d with
  | Var m =>
    simp only [hasOuterVar, decide_eq_false_iff_not, Nat.not_lt] at h
    simp only [STLC.Sb_substTop_no_shift.shiftGo, Int.toNat_natCast]
    split <;> simp only [hasOuterVar, decide_eq_false_iff_not, Nat.not_lt] <;> omega
  | EBool _ => rfl
  | Abs _ _ ih =>
    simp only [STLC.Sb_substTop_no_shift.shiftGo, hasOuterVar]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]; exact ih (by omega) h
  | App _ _ ih1 ih2 =>
    simp only [hasOuterVar, Bool.or_eq_false_iff] at h
    simp only [STLC.Sb_substTop_no_shift.shiftGo, hasOuterVar, Bool.or_eq_false_iff]
    exact ⟨ih1 hc h.1, ih2 hc h.2⟩

private theorem hasOuterVar_subst {d n : Nat} {s e : Expr}
    (he : hasOuterVar d e = false) (hs : hasOuterVar d s = false) :
    hasOuterVar d (STLC.Sb_substTop_no_shift.subst n s e) = false := by
  induction e generalizing d n s with
  | Var m =>
    simp only [STLC.Sb_substTop_no_shift.subst]
    split
    · exact hs
    · exact he
  | EBool _ => rfl
  | Abs _ _ ih =>
    simp only [STLC.Sb_substTop_no_shift.subst, hasOuterVar]
    exact ih he (hasOuterVar_shiftGo_pos (Nat.zero_le d) hs)
  | App _ _ ih1 ih2 =>
    simp only [hasOuterVar, Bool.or_eq_false_iff] at he
    simp only [STLC.Sb_substTop_no_shift.subst, hasOuterVar, Bool.or_eq_false_iff]
    exact ⟨ih1 he.1 hs, ih2 he.2 hs⟩

private theorem hasOuterVar_Sb_fm :
    ∀ (e : Expr) (d : Nat),
      noOuterVarInRedex e = true → hasOuterVar d e = false → hasOuterVar d (Sb_fm e) = false
  | Var _, _, _, h => h
  | EBool _, _, _, h => h
  | Abs t body, d, hno, h => by
    rw [Sb_fm_abs]; exact hasOuterVar_Sb_fm body (d + 1) hno h
  | App (Abs t e1) e2, d, hno, h => by
    rw [Sb_fm_redex]
    simp only [noOuterVarInRedex, Bool.and_eq_true, Bool.not_eq_true'] at hno
    rcases hno with ⟨⟨h1out, hno1⟩, hno2⟩
    have h2 : hasOuterVar d e2 = false := (Bool.or_eq_false_iff.mp h).2
    exact hasOuterVar_subst
      (hasOuterVar_mono (Nat.zero_le d) (hasOuterVar_Sb_fm e1 0 hno1 h1out))
      (hasOuterVar_Sb_fm e2 d hno2 h2)
  | App (Var _) e2, d, hno, h | App (EBool _) e2, d, hno, h
  | App (App _ _) e2, d, hno, h => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    have hno' := Bool.and_eq_true _ _ |>.mp hno
    have h' := Bool.or_eq_false_iff.mp h
    exact Bool.or_eq_false_iff.mpr
      ⟨hasOuterVar_Sb_fm _ d hno'.1 h'.1, hasOuterVar_Sb_fm e2 d hno'.2 h'.2⟩

private theorem Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex :
    ∀ e : Expr, noOuterVarInRedex e = true → Sb_pstep e = Sf_pstep e
  | Var _, _ => rfl
  | EBool _, _ => rfl
  | Abs t body, hno => by
    have ih := Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex body hno
    change (do let e' ← Sb_pstep body; some (Abs t e')) =
           (do let e' ← Sf_pstep body; some (Abs t e'))
    rw [ih]
  | App (Abs t e1) e2, hno => by
    simp only [noOuterVarInRedex, Bool.and_eq_true, Bool.not_eq_true'] at hno
    rcases hno with ⟨⟨h1out, hno1⟩, hno2⟩
    have h1 := Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex e1 hno1
    have h2 := Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex e2 hno2
    have h1out' : hasOuterVar 0 (Sb_fm e1) = false := hasOuterVar_Sb_fm e1 0 hno1 h1out
    have hfm1 : STLC.Sf.fromMaybe e1 (Sf_pstep e1) = Sb_fm e1 := by
      dsimp only [Sb_fm]; rw [← h1]; cases Sb_pstep e1 <;> rfl
    have hfm2 : STLC.Sf.fromMaybe e2 (Sf_pstep e2) = Sb_fm e2 := by
      dsimp only [Sb_fm]; rw [← h2]; cases Sb_pstep e2 <;> rfl
    change some (STLC.Sb_substTop_no_shift.substTop (Sb_fm e2) (Sb_fm e1)) =
      some (STLC.Sf.substTop (STLC.Sf.fromMaybe e2 (Sf_pstep e2))
                              (STLC.Sf.fromMaybe e1 (Sf_pstep e1)))
    rw [hfm1, hfm2, (Sb_substTop_eq_Sf_substTop_iff (Sb_fm e2) (Sb_fm e1)).mpr h1out']
  | App (Var _) e2, hno | App (EBool _) e2, hno => by
    have hno2 := (Bool.and_eq_true _ _ |>.mp hno).2
    have h2 : STLC.Sb_substTop_no_shift.pstep e2 = STLC.Sf.pstep e2 :=
      Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex e2 hno2
    simp only [Sb_pstep, Sf_pstep, STLC.Sb_substTop_no_shift.pstep, STLC.Sf.pstep]
    rw [h2]; cases STLC.Sf.pstep e2 <;> rfl
  | App (App f a) e2, hno => by
    have hno' := Bool.and_eq_true _ _ |>.mp hno
    have h1 : STLC.Sb_substTop_no_shift.pstep (App f a) = STLC.Sf.pstep (App f a) :=
      Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex (App f a) hno'.1
    have h2 : STLC.Sb_substTop_no_shift.pstep e2 = STLC.Sf.pstep e2 :=
      Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex e2 hno'.2
    simp only [Sb_pstep, Sf_pstep, STLC.Sb_substTop_no_shift.pstep, STLC.Sf.pstep]
    rw [h1, h2]; cases STLC.Sf.pstep (App f a) <;> cases STLC.Sf.pstep e2 <;> rfl

/-- **Pure-input sound footprint for `pstep`**: when no beta-redex body has an escaping variable,
    `Sb.pstep` and `Sf.pstep` produce the exact same output (without even needing `Valid`). -/
theorem footprint_sound_noOuterVarInRedex (x : Input) (h : noOuterVarInRedex x.e = true) :
    Sb_pstep x.e = Sf_pstep x.e :=
  Sb_pstep_eq_Sf_pstep_of_noOuterVarInRedex x.e h

/-- Why `noOuterVarInRedex` is not exact (reason 1: dead argument): an inner redex with an escaping
    variable sits inside a dropped argument, so `Sb.pstep = Sf.pstep`. -/
def w_dead : Input :=
  ⟨Abs TBool (App (Abs TBool (EBool true)) (App (Abs TBool (Var 1)) (EBool true)))⟩

theorem noOuterVarInRedex_not_exact_dead :
    Valid w_dead ∧ noOuterVarInRedex w_dead.e = false ∧ Sb_pstep w_dead.e = Sf_pstep w_dead.e :=
  ⟨by unfold Valid; decide, by decide, by decide⟩

/-- Why `noOuterVarInRedex` is not exact (reason 2: nested-redex collision): an inner redex leaves
    `Var 1` unshifted in `Sb` while `Sf` shifts it to `Var 0` and the outer redex substitutes
    `Var 1` back for `Var 0`, so `Sb.pstep = Sf.pstep`. -/
def w_collide : Input :=
  ⟨Abs TBool (Abs TBool (App (Abs TBool (App (Abs TBool (Var 1)) (EBool true))) (Var 1)))⟩

theorem noOuterVarInRedex_not_exact_collide :
    Valid w_collide ∧ noOuterVarInRedex w_collide.e = false ∧
      Sb_pstep w_collide.e = Sf_pstep w_collide.e :=
  ⟨by unfold Valid; decide, by decide, by decide⟩

/-! ### 5c. Pure-input α-safe fragment `safeAlpha` (covers collateral index shifts like `w_fix`) -/

/-- Checks that every outer variable `Var m` (`m > d`) in `e` has the same type one binder further
    out in `ctx` (`ctx[m - d]? = ctx[m - d - 1]?`). -/
def bodyTypePreserves (ctx : Ctx) (d : Nat) : Expr → Bool
  | Var m =>
    if m > d then
      let i := m - d - 1
      ctx[i + 1]? == ctx[i]?
    else true
  | EBool _ => true
  | Abs _ body => bodyTypePreserves ctx (d + 1) body
  | App a b => bodyTypePreserves ctx d a && bodyTypePreserves ctx d b

/-- Pure-input sufficient condition for `alpha (Sb.pstep e) = alpha (Sf.pstep e)`: every redex body
    has no inner escaping redexes (`noOuterVarInRedex e1`) and every outer variable in `e1` keeps
    its type when left unshifted (`bodyTypePreserves ctx 0 e1`). Strictly wider than
    `noOuterVarInRedex` (covers `w_fix`). -/
def safeAlpha (ctx : Ctx) : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs t body => safeAlpha (t :: ctx) body
  | App (Abs _ e1) e2 =>
    noOuterVarInRedex e1 && bodyTypePreserves ctx 0 e1 && safeAlpha ctx e2
  | App e1 e2 => safeAlpha ctx e1 && safeAlpha ctx e2

private theorem bodyTypePreserves_shiftGo_pos {ctx : Ctx} {c d : Nat} {e : Expr}
    (hc : c ≤ d) (h : bodyTypePreserves ctx d e = true) :
    bodyTypePreserves ctx (d + 1) (STLC.Sb_substTop_no_shift.shiftGo 1 (c : Int) e) = true := by
  induction e generalizing c d with
  | Var m =>
    simp only [STLC.Sb_substTop_no_shift.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [bodyTypePreserves]
      have hnot : ¬ (m > d + 1) := by omega
      simp [hnot]
    · rename_i hge
      have hidx : ((m : Int) + 1).toNat = m + 1 := by omega
      rw [hidx]
      simp only [bodyTypePreserves] at h ⊢
      by_cases hgt : m > d
      · have hgt' : m + 1 > d + 1 := by omega
        simp only [hgt, ↓reduceIte] at h
        simp only [hgt', ↓reduceIte]
        have hsub : m + 1 - (d + 1) - 1 = m - d - 1 := by omega
        rw [hsub]; exact h
      · have hgt' : ¬ (m + 1 > d + 1) := by omega
        simp [hgt']
  | EBool _ => rfl
  | Abs _ _ ih =>
    simp only [STLC.Sb_substTop_no_shift.shiftGo, bodyTypePreserves]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]; exact ih (by omega) h
  | App _ _ ih1 ih2 =>
    simp only [bodyTypePreserves, Bool.and_eq_true] at h
    simp only [STLC.Sb_substTop_no_shift.shiftGo, bodyTypePreserves, Bool.and_eq_true]
    exact ⟨ih1 hc h.1, ih2 hc h.2⟩

private theorem bodyTypePreserves_subst {ctx : Ctx} {k d : Nat} {s e : Expr}
    (he : hasOuterVar k e = false) (hs : bodyTypePreserves ctx (k + d) s = true) :
    bodyTypePreserves ctx (k + d) (STLC.Sb_substTop_no_shift.subst k s e) = true := by
  induction e generalizing k s with
  | Var m =>
    simp only [hasOuterVar, decide_eq_false_iff_not, Nat.not_lt] at he
    simp only [STLC.Sb_substTop_no_shift.subst]
    split
    · exact hs
    · simp only [bodyTypePreserves]
      have hnot : ¬ (m > k + d) := by omega
      simp [hnot]
  | EBool _ => rfl
  | Abs _ _ ih =>
    simp only [STLC.Sb_substTop_no_shift.subst, bodyTypePreserves]
    have hsum : k + d + 1 = (k + 1) + d := by omega
    rw [hsum]
    have hs' : bodyTypePreserves ctx ((k + 1) + d) (STLC.Sb_substTop_no_shift.shift 1 s) = true := by
      rw [← hsum]
      exact bodyTypePreserves_shiftGo_pos (Nat.zero_le (k + d)) hs
    exact ih he hs'
  | App _ _ ih1 ih2 =>
    simp only [hasOuterVar, Bool.or_eq_false_iff] at he
    simp only [STLC.Sb_substTop_no_shift.subst, bodyTypePreserves, Bool.and_eq_true]
    exact ⟨ih1 he.1 hs, ih2 he.2 hs⟩

private theorem bodyTypePreserves_Sb_fm (ctx : Ctx) :
    ∀ (e : Expr) (d : Nat),
      noOuterVarInRedex e = true → bodyTypePreserves ctx d e = true →
      bodyTypePreserves ctx d (Sb_fm e) = true
  | Var _, _, _, h => h
  | EBool _, _, _, h => h
  | Abs _ body, d, hno, h => by
    rw [Sb_fm_abs]; exact bodyTypePreserves_Sb_fm ctx body (d + 1) hno h
  | App (Abs _ a) b, d, hno, h => by
    rw [Sb_fm_redex]
    simp only [noOuterVarInRedex, Bool.and_eq_true, Bool.not_eq_true'] at hno
    rcases hno with ⟨⟨haout, hnoa⟩, hnob⟩
    have hb : bodyTypePreserves ctx d b = true := (Bool.and_eq_true _ _ |>.mp h).2
    have ha' : hasOuterVar 0 (Sb_fm a) = false := hasOuterVar_Sb_fm a 0 hnoa haout
    have hb' : bodyTypePreserves ctx (0 + d) (Sb_fm b) = true := by
      simpa using bodyTypePreserves_Sb_fm ctx b d hnob hb
    simpa using bodyTypePreserves_subst ha' hb'
  | App (Var _) b, d, hno, h | App (EBool _) b, d, hno, h
  | App (App _ _) b, d, hno, h => by
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    have hno' := Bool.and_eq_true _ _ |>.mp hno
    have h' := Bool.and_eq_true _ _ |>.mp h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨bodyTypePreserves_Sb_fm ctx _ d hno'.1 h'.1, bodyTypePreserves_Sb_fm ctx b d hno'.2 h'.2⟩

private theorem getTyp_subst_of_bodyTypePreserves {ctx Δ : Ctx} {t : Typ} {arg e : Expr}
    (hbtp : bodyTypePreserves ctx Δ.length e = true)
    (harg : getTyp (Δ ++ ctx) arg = some t) :
    getTyp (Δ ++ ctx) (STLC.Sb_substTop_no_shift.subst Δ.length arg e) =
      getTyp (Δ ++ t :: ctx) e := by
  induction e generalizing Δ arg with
  | Var m =>
    simp only [STLC.Sb_substTop_no_shift.subst]
    split
    · rename_i heq; subst heq
      rw [harg, getTyp_var, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · rename_i hne
      simp only [getTyp_var]
      by_cases hlt : m < Δ.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hgt : m > Δ.length := by omega
        simp only [bodyTypePreserves, hgt, ↓reduceIte, beq_iff_eq] at hbtp
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hsub : m - Δ.length = (m - Δ.length - 1) + 1 := by omega
        rw [hsub]; simpa using hbtp
  | EBool _ => rfl
  | Abs u body ih =>
    simp only [STLC.Sb_substTop_no_shift.subst, getTyp_abs]
    have hlen : Δ.length + 1 = (u :: Δ).length := rfl
    rw [hlen]
    have harg' : getTyp ((u :: Δ) ++ ctx) (STLC.Sb_substTop_no_shift.shift 1 arg) = some t := by
      rw [List.cons_append, Sb_getTyp_shift_one_eq, harg]
    exact congrArg (Option.map (TFun u)) (ih hbtp harg')
  | App a b ih1 ih2 =>
    simp only [bodyTypePreserves, Bool.and_eq_true] at hbtp
    simp only [STLC.Sb_substTop_no_shift.subst, getTyp_app, ih1 hbtp.1 harg, ih2 hbtp.2 harg]

private theorem getTyp_strengthen_of_hasOuterVar {Δ Γ : Ctx} {t : Typ} {e : Expr} {T : Typ}
    (hout : hasOuterVar Δ.length e = false) (h : getTyp (Δ ++ t :: Γ) e = some T) :
    getTyp (Δ ++ [t]) e = some T := by
  induction e generalizing Δ T with
  | Var m =>
    simp only [hasOuterVar, decide_eq_false_iff_not, Nat.not_lt] at hout
    simp only [getTyp_var] at h ⊢
    by_cases hlt : m < Δ.length
    · rw [List.getElem?_append_left hlt] at h ⊢; exact h
    · have heq : m = Δ.length := by omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h ⊢; exact h
  | EBool _ => exact h
  | Abs u body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some h
    rw [getTyp_abs]
    have h' : getTyp ((u :: Δ) ++ [t]) body = some U := ih hout hu
    rw [List.cons_append] at h'; rw [h']; rfl
  | App a b ih1 ih2 =>
    simp only [hasOuterVar, Bool.or_eq_false_iff] at hout
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    exact getTyp_app_of_eq (ih1 hout.1 h1) (ih2 hout.2 h2)

private theorem getTyp_Sb_fm_of_noOuterVarInRedex :
    ∀ (e : Expr) (ctx : Ctx) (T : Typ),
      noOuterVarInRedex e = true → getTyp ctx e = some T → getTyp ctx (Sb_fm e) = some T
  | Var _, _, _, _, h => h
  | EBool _, _, _, _, h => h
  | Abs t body, ctx, T, hno, h => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some h
    rw [Sb_fm_abs, getTyp_abs, getTyp_Sb_fm_of_noOuterVarInRedex body (t :: ctx) U hno hu]; rfl
  | App (Abs t e1) e2, ctx, T, hno, h => by
    simp only [noOuterVarInRedex, Bool.and_eq_true, Bool.not_eq_true'] at hno
    rcases hno with ⟨⟨h1out, hno1⟩, hno2⟩
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    obtain ⟨U, hfun, he1⟩ := getTyp_abs_some h1
    injection hfun with hAt hUT; subst hAt; subst hUT
    have he1cl : getTyp [A] e1 = some T :=
      getTyp_strengthen_of_hasOuterVar (Δ := []) (Γ := ctx) h1out he1
    rw [Sb_fm_redex]
    exact Sb_getTyp_subst_closed (Δ := []) (ctx := ctx)
      (getTyp_Sb_fm_of_noOuterVarInRedex e1 [A] T hno1 he1cl)
      (getTyp_Sb_fm_of_noOuterVarInRedex e2 ctx A hno2 h2)
  | App (Var _) e2, ctx, T, hno, h | App (EBool _) e2, ctx, T, hno, h
  | App (App _ _) e2, ctx, T, hno, h => by
    have hno' := Bool.and_eq_true _ _ |>.mp hno
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    exact getTyp_app_of_eq
      (getTyp_Sb_fm_of_noOuterVarInRedex _ ctx (TFun A T) hno'.1 h1)
      (getTyp_Sb_fm_of_noOuterVarInRedex e2 ctx A hno'.2 h2)

private theorem getTyp_Sb_fm_of_safeAlpha :
    ∀ (e : Expr) (ctx : Ctx) (T : Typ),
      safeAlpha ctx e = true → getTyp ctx e = some T → getTyp ctx (Sb_fm e) = some T
  | Var _, _, _, _, h => h
  | EBool _, _, _, _, h => h
  | Abs t body, ctx, T, hs, h => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some h
    rw [Sb_fm_abs, getTyp_abs, getTyp_Sb_fm_of_safeAlpha body (t :: ctx) U hs hu]; rfl
  | App (Abs t e1) e2, ctx, T, hs, h => by
    simp only [safeAlpha, Bool.and_eq_true] at hs
    rcases hs with ⟨⟨hno1, hbtp1⟩, hs2⟩
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    obtain ⟨U, hfun, he1⟩ := getTyp_abs_some h1
    injection hfun with hAt hUT; subst hAt; subst hUT
    have he1' : getTyp (A :: ctx) (Sb_fm e1) = some T :=
      getTyp_Sb_fm_of_noOuterVarInRedex e1 (A :: ctx) T hno1 he1
    have hbtp1' : bodyTypePreserves ctx 0 (Sb_fm e1) = true :=
      bodyTypePreserves_Sb_fm ctx e1 0 hno1 hbtp1
    have he2' : getTyp ctx (Sb_fm e2) = some A :=
      getTyp_Sb_fm_of_safeAlpha e2 ctx A hs2 h2
    rw [Sb_fm_redex]
    exact (getTyp_subst_of_bodyTypePreserves (Δ := []) hbtp1' he2').trans he1'
  | App (Var _) e2, ctx, T, hs, h | App (EBool _) e2, ctx, T, hs, h
  | App (App _ _) e2, ctx, T, hs, h => by
    have hs' := Bool.and_eq_true _ _ |>.mp hs
    obtain ⟨A, h1, h2⟩ := getTyp_app_some h
    rw [Sb_fm_app_nonabs (fun _ _ => by simp)]
    exact getTyp_app_of_eq
      (getTyp_Sb_fm_of_safeAlpha _ ctx (TFun A T) hs'.1 h1)
      (getTyp_Sb_fm_of_safeAlpha e2 ctx A hs'.2 h2)

private theorem Sb_pstep_eq_none_iff_Sf_pstep_eq_none :
    ∀ e : Expr, Sb_pstep e = none ↔ Sf_pstep e = none
  | Var _ => Iff.rfl
  | EBool _ => Iff.rfl
  | Abs _ body => by
    simp only [Sb_pstep, Sf_pstep, STLC.Sb_substTop_no_shift.pstep, STLC.Sf.pstep,
      Option.bind_eq_bind]
    have ih := Sb_pstep_eq_none_iff_Sf_pstep_eq_none body
    cases hb : STLC.Sb_substTop_no_shift.pstep body <;>
      cases hf : STLC.Sf.pstep body <;> simp_all
  | App (Abs _ _) _ => by
    simp [Sb_pstep, Sf_pstep, STLC.Sb_substTop_no_shift.pstep, STLC.Sf.pstep]
  | App (Var _) e2 | App (EBool _) e2 => by
    simp only [Sb_pstep, Sf_pstep, STLC.Sb_substTop_no_shift.pstep, STLC.Sf.pstep]
    have ih2 := Sb_pstep_eq_none_iff_Sf_pstep_eq_none e2
    cases hb2 : STLC.Sb_substTop_no_shift.pstep e2 <;>
      cases hf2 : STLC.Sf.pstep e2 <;> simp_all
  | App (App f a) e2 => by
    simp only [Sb_pstep, Sf_pstep, STLC.Sb_substTop_no_shift.pstep, STLC.Sf.pstep]
    have ih1 := Sb_pstep_eq_none_iff_Sf_pstep_eq_none (App f a)
    have ih2 := Sb_pstep_eq_none_iff_Sf_pstep_eq_none e2
    cases hb1 : STLC.Sb_substTop_no_shift.pstep (App f a) <;>
      cases hf1 : STLC.Sf.pstep (App f a) <;>
      cases hb2 : STLC.Sb_substTop_no_shift.pstep e2 <;>
      cases hf2 : STLC.Sf.pstep e2 <;> simp_all

/-- On the pure-input fragment `safeAlpha`, `Sb` preserves `P` (without using `Lib.Sf`). -/
theorem safeAlpha_P (x : Input) (hv : Valid x) (hs : safeAlpha [] x.e = true) : P x := by
  obtain ⟨T, ht⟩ := isJust_eq_true_iff.mp hv
  have hfm := getTyp_Sb_fm_of_safeAlpha x.e [] T hs ht
  unfold P Holds STLC.SpecSb_substTop_no_shift.prop_SinglePreserve
  simp only [ht]
  cases hstep : Sb_pstep x.e with
  | none =>
    change some (mtypeCheck (Sb_pstep x.e) T) ≠ some false
    rw [hstep]; simp [mtypeCheck]
  | some e' =>
    simp only [Sb_fm, hstep, STLC.Sb_substTop_no_shift.fromMaybe] at hfm
    have hmt : mtypeCheck (some e') T = true := mtypeCheck_eq_true_iff.mpr (fun _ heq => by
      injection heq with h; subst h; exact hfm)
    change some (mtypeCheck (Sb_pstep x.e) T) ≠ some false
    rw [hstep, hmt]; decide

/-- On the pure-input fragment `safeAlpha`, `Sb` and `Sf` agree on the output type `alpha`.
    Uses `STLC.Sf.getTyp_pstep` from `Lib.Sf`. -/
theorem safeAlpha_alpha_eq (x : Input) (hv : Valid x) (hs : safeAlpha [] x.e = true) :
    alpha (Sb_pstep x.e) = alpha (Sf_pstep x.e) := by
  obtain ⟨T, ht⟩ := isJust_eq_true_iff.mp hv
  have hfm := getTyp_Sb_fm_of_safeAlpha x.e [] T hs ht
  have hiff := Sb_pstep_eq_none_iff_Sf_pstep_eq_none x.e
  unfold alpha
  cases hb : Sb_pstep x.e with
  | none => rw [hiff.mp hb]
  | some eb =>
    cases hf : Sf_pstep x.e with
    | none => exact absurd (hiff.mpr hf) (by rw [hb]; simp)
    | some ef =>
      simp only [Option.map_some]
      simp only [Sb_fm, hb, STLC.Sb_substTop_no_shift.fromMaybe] at hfm
      rw [hfm, STLC.Sf.getTyp_pstep ht hf]

/-- `safeAlpha` strictly extends `noOuterVarInRedex`: it covers `w_fix` (true collateral). -/
theorem safeAlpha_covers_w_fix :
    noOuterVarInRedex w_fix.e = false ∧ safeAlpha [] w_fix.e = true :=
  ⟨by decide, by decide⟩

/-! ### 5d. Footprint `F = {Valid x | Sb x ≠ Sf x}` vs `b` -/

/-- **`b ⊆ F`**: every valid `member` input has `Sb.pstep x.e ≠ Sf.pstep x.e`.
    Follows from `bug_sound` and `fix_correct` (uses `Lib.Sf` via `fix_correct`). -/
theorem footprint_b_in_F (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_pstep x.e ≠ Sf_pstep x.e := by
  intro heq
  have hnp := bug_sound x hv hm
  have hpf := fix_correct x hv hm
  have ha : alpha (Sb_pstep x.e) = alpha (Sf_pstep x.e) := congrArg alpha heq
  exact hnp ((P_iff_Pf_of_alpha_eq ha).mpr hpf)

/-- **True collateral (`F \ B ≠ ∅`)**: `w_fix` is valid, `member = false`, `P` and `Pf` both hold
    with the same `alpha`, yet `Sb ≠ Sf`. -/
theorem collateral_witness :
    Valid w_fix ∧ member w_fix = false ∧ P w_fix ∧ Pf w_fix ∧
      alpha (Sb_pstep w_fix.e) = alpha (Sf_pstep w_fix.e) ∧
      Sb_pstep w_fix.e ≠ Sf_pstep w_fix.e :=
  ⟨by unfold Valid; decide, by decide, by unfold P Holds; decide,
   by unfold Pf Holds; decide, by decide, by decide⟩

end STLC.Claims.substTop_no_shift
