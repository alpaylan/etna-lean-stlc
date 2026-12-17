import EtnaLean.STLC.Claims.shift_var_none.Pred
import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Lib.Sf
/-!
# STLC/shift_var_none: bug-quantification claims

Claims for mutant `shift_var_none` (`STLC.Sb_shift_var_none.pstep` vs `STLC.Sf.pstep`):
1. **Bug soundness (BS)**: PROVED (`bug_sound`). Uses only `STLC.Lib.Typing`, not `STLC.Lib.Sf`.
2. **Fix correctness (FC)**: PROVED (`fix_correct`). Immediate from `STLC.SpecSf.prop_SinglePreserve_holds`.
3. **Fix soundness (FS)**: REFUTED (`fix_sound_refuted`), with a minimum-size (6-node) witness.
4. **FS quantification**:
   - `P` and `Pf` factor through `alpha o := o.map (getTyp [])` (`P_factors_through_alpha`,
     `P_iff_Pf_of_alpha_eq`), yet no projection through which `P` factors can hold on all of `¬b`
     (`no_projection_on_not_member`) because `b` is partial (`incompleteness_witness`).
   - No refinement `Sf = r ∘ Sb` exists on valid inputs (`no_refinement`).
   - Footprint `F = {Valid x | Sb.pstep x.e ≠ Sf.pstep x.e}` satisfies `b ⊆ B ⊆ F`
     (`footprint_contains_bug`, `footprint_contains_member`), and `F \ b` splits into both
     predicate incompleteness `B \ b` (`incompleteness_witness`, 6 nodes) and collateral changes
     `F \ B` (`collateral_witness`, 6 nodes).
   - Pure-input sound footprint `safeRedexes`: `safeRedexes e = true → Sb.pstep e = Sf.pstep e`
     (`safeRedexes_sound`), exact on every input without nested redexes
     (`safeRedexes_exact_noNestedRedex`), with `b ⊆ ¬safeRedexes` (`member_implies_not_safeRedexes`)
     and concrete witnesses showing why nested redexes prevent exactness (`argDrop_witness` and
     `shiftCancel_witness`).
-/

namespace STLC.Claims.shift_var_none
open STLC Typ Expr STLC.SpecLib Etna

abbrev Sb := @STLC.Sb_shift_var_none.pstep
abbrev Sf := @STLC.Sf.pstep

/-! ## Basic equations for `Sb_shift_var_none` -/

private theorem sb_shiftGo_eq (d c : Int) (e : Expr) :
    STLC.Sb_shift_var_none.shiftGo d c e = e := by
  induction e generalizing c with
  | Var n => rfl
  | EBool b => rfl
  | Abs t body ih => simp [STLC.Sb_shift_var_none.shiftGo, ih]
  | App e1 e2 ih1 ih2 => simp [STLC.Sb_shift_var_none.shiftGo, ih1, ih2]

private theorem sb_shift_eq (d : Int) (e : Expr) :
    STLC.Sb_shift_var_none.shift d e = e :=
  sb_shiftGo_eq d 0 e

private theorem sb_substTop_eq (s e : Expr) :
    STLC.Sb_shift_var_none.substTop s e = STLC.Sb_shift_var_none.subst 0 s e := by
  simp [STLC.Sb_shift_var_none.substTop, sb_shift_eq]

private theorem sb_subst_abs (n : Nat) (s : Expr) (t : Typ) (body : Expr) :
    STLC.Sb_shift_var_none.subst n s (Abs t body) =
      Abs t (STLC.Sb_shift_var_none.subst (n + 1) s body) := by
  simp [STLC.Sb_shift_var_none.subst, sb_shift_eq]

private theorem sb_fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    STLC.Sb_shift_var_none.fromMaybe (Abs t e) (Sb (Abs t e)) =
      Abs t (STLC.Sb_shift_var_none.fromMaybe e (Sb e)) := by
  simp only [Sb, STLC.Sb_shift_var_none.pstep, Option.bind_eq_bind]
  cases STLC.Sb_shift_var_none.pstep e <;> rfl

private theorem sb_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb (App e1 e2) =
      match Sb e1, Sb e2 with
      | none, none => none
      | me1, me2 =>
        some (App (STLC.Sb_shift_var_none.fromMaybe e1 me1)
                  (STLC.Sb_shift_var_none.fromMaybe e2 me2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

private theorem sb_fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    STLC.Sb_shift_var_none.fromMaybe (App e1 e2) (Sb (App e1 e2)) =
      App (STLC.Sb_shift_var_none.fromMaybe e1 (Sb e1))
          (STLC.Sb_shift_var_none.fromMaybe e2 (Sb e2)) := by
  rw [sb_pstep_app_nonabs h]
  cases Sb e1 <;> cases Sb e2 <;> rfl

private theorem sb_pstep_app_abs (t : Typ) (body arg : Expr) :
    Sb (App (Abs t body) arg) =
      some (STLC.Sb_shift_var_none.subst 0
        (STLC.Sb_shift_var_none.fromMaybe arg (Sb arg))
        (STLC.Sb_shift_var_none.fromMaybe body (Sb body))) := by
  simp [Sb, STLC.Sb_shift_var_none.pstep, sb_substTop_eq]

/-! ## 1. Bug soundness (BS) -/

/-! ### Branch 1: `hasOobRedex` -/

/-- `u` contains a free variable `Var m` at binder depth `d` with `m ≥ d`. -/
private def hasFreeVarGe (d : Nat) : Expr → Prop
  | Var m => m ≥ d
  | EBool _ => False
  | Abs _ body => hasFreeVarGe (d + 1) body
  | App e1 e2 => hasFreeVarGe d e1 ∨ hasFreeVarGe d e2

private theorem hasFreeVarGe_mono {d1 d2 : Nat} {u : Expr} (hle : d1 ≤ d2)
    (h : hasFreeVarGe d2 u) : hasFreeVarGe d1 u := by
  induction u generalizing d1 d2 with
  | Var m => exact Nat.le_trans hle h
  | EBool _ => exact h
  | Abs _ body ih => exact ih (Nat.add_le_add_right hle 1) h
  | App e1 e2 ih1 ih2 =>
    cases h with
    | inl h1 => exact Or.inl (ih1 hle h1)
    | inr h2 => exact Or.inr (ih2 hle h2)

/-- `Var 0` appears in `u` at binder depth 0 (reached only through `App`). -/
private def hasVar0AtDepth0 : Expr → Prop
  | Var 0 => True
  | App e1 e2 => hasVar0AtDepth0 e1 ∨ hasVar0AtDepth0 e2
  | _ => False

private theorem hasFreeVarGe_sb_subst {n d : Nat} {s u : Expr} (hnd : n < d)
    (h : hasFreeVarGe d u) : hasFreeVarGe d (STLC.Sb_shift_var_none.subst n s u) := by
  induction u generalizing n d with
  | Var m =>
    simp only [hasFreeVarGe] at h
    have hne : m ≠ n := by omega
    simp [STLC.Sb_shift_var_none.subst, hne, hasFreeVarGe, h]
  | EBool _ => exact h
  | Abs t body ih =>
    rw [sb_subst_abs]
    exact ih (by omega) h
  | App e1 e2 ih1 ih2 =>
    cases h with
    | inl h1 => exact Or.inl (ih1 hnd h1)
    | inr h2 => exact Or.inr (ih2 hnd h2)

private theorem hasFreeVarGe_sb_subst_of_var0 {d : Nat} {s u : Expr}
    (h0 : hasVar0AtDepth0 u) (hs : hasFreeVarGe d s) :
    hasFreeVarGe d (STLC.Sb_shift_var_none.subst 0 s u) := by
  induction u with
  | Var m =>
    cases m with
    | zero => simpa [STLC.Sb_shift_var_none.subst] using hs
    | succ _ => exact False.elim h0
  | EBool _ => exact False.elim h0
  | Abs _ _ => exact False.elim h0
  | App e1 e2 ih1 ih2 =>
    cases h0 with
    | inl h1 => exact Or.inl (ih1 h1)
    | inr h2 => exact Or.inr (ih2 h2)

private theorem usesVar0Directly_implies_hasVar0AtDepth0 (e : Expr)
    (h : usesVar0Directly e = true) :
    hasVar0AtDepth0 (STLC.Sb_shift_var_none.fromMaybe e (Sb e)) := by
  induction e with
  | Var m =>
    cases m with
    | zero => trivial
    | succ _ => simp [usesVar0Directly] at h
  | EBool _ => simp [usesVar0Directly] at h
  | Abs _ _ => simp [usesVar0Directly] at h
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [usesVar0Directly] at h
    | Var _ =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [usesVar0Directly, Bool.or_eq_true] at h
      cases h with
      | inl h1 => exact Or.inl (ih1 h1)
      | inr h2 => exact Or.inr (ih2 h2)
    | EBool _ =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [usesVar0Directly, Bool.or_eq_true] at h
      cases h with
      | inl h1 => exact Or.inl (ih1 h1)
      | inr h2 => exact Or.inr (ih2 h2)
    | App _ _ =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [usesVar0Directly, Bool.or_eq_true] at h
      cases h with
      | inl h1 => exact Or.inl (ih1 h1)
      | inr h2 => exact Or.inr (ih2 h2)

private theorem hasEscapingVar_implies_hasFreeVarGe (e : Expr) :
    ∀ d, d ≥ 1 → hasEscapingVar d e = true →
      hasFreeVarGe d (STLC.Sb_shift_var_none.fromMaybe e (Sb e)) := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro d hd h
    cases e with
    | Var m =>
      simp only [hasEscapingVar, decide_eq_true_eq] at h
      exact h
    | EBool _ => simp [hasEscapingVar] at h
    | Abs t body =>
      rw [sb_fromMaybe_pstep_abs]
      exact ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (d + 1) (by omega) h
    | App e1 e2 =>
      cases e1 with
      | Abs t body =>
        rw [sb_pstep_app_abs]
        simp only [STLC.Sb_shift_var_none.fromMaybe]
        simp only [hasEscapingVar, Bool.or_eq_true, Bool.and_eq_true] at h
        cases h with
        | inl hbody =>
          have hb := ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl d hd hbody
          exact hasFreeVarGe_sb_subst (by omega) hb
        | inr harg =>
          have hv0 := usesVar0Directly_implies_hasVar0AtDepth0 body harg.1
          have ha := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd harg.2
          exact hasFreeVarGe_sb_subst_of_var0 hv0 ha
      | Var m =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasEscapingVar, Bool.or_eq_true] at h
        cases h with
        | inl h1 =>
          simp only [decide_eq_true_eq] at h1
          exact Or.inl h1
        | inr h2 =>
          exact Or.inr (ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd h2)
      | EBool b =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasEscapingVar, Bool.false_or] at h
        exact Or.inr (ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd h)
      | App f a =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasEscapingVar, Bool.or_eq_true] at h
        cases h with
        | inl h1 =>
          exact Or.inl (ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega)
            (App f a) rfl d hd h1)
        | inr h2 =>
          exact Or.inr (ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd h2)

private theorem hasOobRedex_implies_pstep_hasFreeVarGe (e : Expr) :
    ∀ d, hasOobRedex d e = true →
      ∃ e', Sb e = some e' ∧ hasFreeVarGe d e' := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro d h
    cases e with
    | Var _ => simp [hasOobRedex] at h
    | EBool _ => simp [hasOobRedex] at h
    | Abs t body =>
      obtain ⟨body', hstep, hfv⟩ :=
        ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (d + 1) h
      refine ⟨Abs t body', ?_, hfv⟩
      simp [Sb, STLC.Sb_shift_var_none.pstep, hstep]
    | App e1 e2 =>
      cases e1 with
      | Abs t body =>
        rw [sb_pstep_app_abs]
        refine ⟨_, rfl, ?_⟩
        simp only [hasOobRedex, Bool.or_eq_true, Bool.and_eq_true] at h
        cases h with
        | inl hbody =>
          have hb := hasEscapingVar_implies_hasFreeVarGe body (max d 1) (by omega) hbody
          exact hasFreeVarGe_mono (by omega) (hasFreeVarGe_sb_subst (by omega) hb)
        | inr harg =>
          have hv0 := usesVar0Directly_implies_hasVar0AtDepth0 body harg.1
          obtain ⟨arg', hstep, hfv⟩ :=
            ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d harg.2
          rw [hstep]
          exact hasFreeVarGe_sb_subst_of_var0 hv0 hfv
      | Var m =>
        rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasOobRedex, Bool.false_or] at h
        obtain ⟨e2', hstep2, hfv2⟩ :=
          ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d h
        rw [hstep2]
        exact ⟨_, rfl, Or.inr hfv2⟩
      | EBool b =>
        rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasOobRedex, Bool.false_or] at h
        obtain ⟨e2', hstep2, hfv2⟩ :=
          ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d h
        rw [hstep2]
        exact ⟨_, rfl, Or.inr hfv2⟩
      | App f a =>
        rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasOobRedex, Bool.or_eq_true] at h
        cases h with
        | inl h1 =>
          obtain ⟨e1', hstep1, hfv1⟩ :=
            ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega) (App f a) rfl d h1
          rw [hstep1]
          exact ⟨_, rfl, Or.inl hfv1⟩
        | inr h2 =>
          obtain ⟨e2', hstep2, hfv2⟩ :=
            ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d h2
          rw [hstep2]
          cases Sb (App f a) <;> exact ⟨_, rfl, Or.inr hfv2⟩

private theorem hasFreeVarGe_implies_getTyp_none {ctx : Ctx} {u : Expr}
    (h : hasFreeVarGe ctx.length u) : getTyp ctx u = none := by
  induction u generalizing ctx with
  | Var m =>
    simp only [hasFreeVarGe] at h
    rw [getTyp_var]
    exact List.getElem?_eq_none h
  | EBool _ => exact False.elim h
  | Abs t body ih =>
    rw [getTyp_abs]
    have h' : hasFreeVarGe (t :: ctx).length body := h
    rw [ih h']
    rfl
  | App e1 e2 ih1 ih2 =>
    rw [getTyp_app]
    cases h with
    | inl h1 => rw [ih1 h1]; rfl
    | inr h2 =>
      rw [ih2 h2]
      cases getTyp ctx e1 with
      | none => rfl
      | some t => cases t <;> rfl

/-! ### Branch 2: `hasTypeMismatchSpine` -/

private theorem hasRedex_false_implies_sb_pstep_none (e : Expr) (h : hasRedex e = false) :
    Sb e = none := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [hasRedex] at h
    simp [Sb, STLC.Sb_shift_var_none.pstep, ih h]
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [hasRedex] at h
    | Var _ =>
      rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [hasRedex, Bool.false_or] at h
      rw [ih2 h]; rfl
    | EBool _ =>
      rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [hasRedex, Bool.false_or] at h
      rw [ih2 h]; rfl
    | App _ _ =>
      rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [hasRedex, Bool.or_eq_false_iff] at h
      rw [ih1 h.1, ih2 h.2]

private theorem shiftedVarMismatch_sb_pstep_none {ctx : Ctx} {k : Nat} {body : Expr}
    (h : shiftedVarMismatch ctx k body = true) : Sb body = none := by
  induction body generalizing k with
  | Var _ => rfl
  | EBool _ => simp [shiftedVarMismatch] at h
  | Abs t b ih =>
    simp only [shiftedVarMismatch] at h
    simp [Sb, STLC.Sb_shift_var_none.pstep, ih h]
  | App _ _ => simp [shiftedVarMismatch] at h

private theorem shiftedVarMismatch_sb_subst_eq {ctx : Ctx} {k : Nat} {s body : Expr}
    (h : shiftedVarMismatch ctx k body = true) :
    STLC.Sb_shift_var_none.subst k s body = body := by
  induction body generalizing k with
  | Var m =>
    simp only [shiftedVarMismatch, Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : m ≠ k := by omega
    simp [STLC.Sb_shift_var_none.subst, hne]
  | EBool _ => simp [shiftedVarMismatch] at h
  | Abs t b ih =>
    rw [sb_subst_abs]
    simp only [shiftedVarMismatch] at h
    rw [ih h]
  | App _ _ => simp [shiftedVarMismatch] at h

private theorem shiftedVarMismatch_getTyp_ne {ctx : Ctx} {pre : Ctx} {tArg : Typ} {body : Expr}
    (h : shiftedVarMismatch ctx pre.length body = true) :
    getTyp (pre ++ ctx) body ≠ getTyp (pre ++ tArg :: ctx) body := by
  induction body generalizing pre with
  | Var m =>
    simp only [shiftedVarMismatch, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    obtain ⟨hgt, hne⟩ := h
    simp only [getTyp_var]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have hpos : m - pre.length = (m - pre.length - 1) + 1 := by omega
    rw [hpos]
    simp only [List.getElem?_cons_succ]
    rw [← hpos]
    exact Ne.symm hne
  | EBool _ => simp [shiftedVarMismatch] at h
  | Abs t b ih =>
    simp only [shiftedVarMismatch] at h
    have ih' := ih (pre := t :: pre) h
    intro heq
    rw [getTyp_abs, getTyp_abs] at heq
    apply ih'
    simp only [List.cons_append]
    cases h1 : getTyp (t :: (pre ++ ctx)) b <;> cases h2 : getTyp (t :: (pre ++ tArg :: ctx)) b
    · rfl
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
      rw [heq]
  | App _ _ => simp [shiftedVarMismatch] at h

private theorem hasTypeMismatchSpine_implies_pstep_ne (e : Expr) :
    ∀ ctx T, getTyp ctx e = some T → hasTypeMismatchSpine ctx e = true →
      ∃ e', Sb e = some e' ∧ getTyp ctx e' ≠ some T := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro ctx T hT h
    cases e with
    | Var _ => simp [hasTypeMismatchSpine] at h
    | EBool _ => simp [hasTypeMismatchSpine] at h
    | Abs t body =>
      obtain ⟨U, rfl, hU⟩ := getTyp_abs_some hT
      obtain ⟨body', hstep, hne⟩ :=
        ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (t :: ctx) U hU h
      refine ⟨Abs t body', ?_, ?_⟩
      · simp [Sb, STLC.Sb_shift_var_none.pstep, hstep]
      · intro heq
        obtain ⟨U', hfun, hU'⟩ := getTyp_abs_some heq
        injection hfun with _ hUU'
        subst hUU'
        exact hne hU'
    | App e1 e2 =>
      cases e1 with
      | Abs t body =>
        obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        obtain ⟨U, hfun, hbodyT⟩ := getTyp_abs_some h1
        injection hfun with ht hu
        subst ht; subst hu
        rw [sb_pstep_app_abs]
        refine ⟨_, rfl, ?_⟩
        simp only [hasTypeMismatchSpine, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        cases h with
        | inl hmis =>
          rw [shiftedVarMismatch_sb_pstep_none hmis]
          simp only [STLC.Sb_shift_var_none.fromMaybe]
          rw [shiftedVarMismatch_sb_subst_eq hmis]
          have hne := shiftedVarMismatch_getTyp_ne (pre := []) (tArg := A) hmis
          simp only [List.nil_append] at hne
          rw [hbodyT] at hne
          exact hne
        | inr hid =>
          obtain ⟨rfl, harg⟩ := hid
          simp only [getTyp_var, List.getElem?_cons_zero, Option.some.injEq] at hbodyT
          subst hbodyT
          obtain ⟨arg', hstep, hne⟩ :=
            ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl ctx A h2 harg
          rw [hstep]
          simpa [Sb, STLC.Sb_shift_var_none.pstep, STLC.Sb_shift_var_none.fromMaybe,
                 STLC.Sb_shift_var_none.subst] using hne
      | Var m =>
        obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasTypeMismatchSpine, hasRedex, Bool.not_false, Bool.true_and,
                   Bool.and_false, Bool.or_false] at h
        obtain ⟨e2', hs2, hne2⟩ :=
          ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl ctx A h2 h
        have hs1 : Sb (Var m) = none := rfl
        rw [hs1, hs2]
        refine ⟨_, rfl, ?_⟩
        intro heq
        simp only [STLC.Sb_shift_var_none.fromMaybe] at heq
        obtain ⟨A', h1', h2'⟩ := getTyp_app_some heq
        rw [h1] at h1'
        injection h1' with hfun
        injection hfun with hAA' _
        subst hAA'
        exact hne2 h2'
      | EBool b =>
        obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        simp [getTyp_bool] at h1
      | App f a =>
        obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [hasTypeMismatchSpine, Bool.or_eq_true, Bool.and_eq_true,
                   Bool.not_eq_true'] at h
        cases h with
        | inl hright =>
          have hs1 := hasRedex_false_implies_sb_pstep_none (App f a) hright.1
          obtain ⟨e2', hs2, hne2⟩ :=
            ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl ctx A h2 hright.2
          rw [hs1, hs2]
          refine ⟨_, rfl, ?_⟩
          intro heq
          simp only [STLC.Sb_shift_var_none.fromMaybe] at heq
          obtain ⟨A', h1', h2'⟩ := getTyp_app_some heq
          rw [h1] at h1'
          injection h1' with hfun
          injection hfun with hAA' _
          subst hAA'
          exact hne2 h2'
        | inr hleft =>
          have hs2 := hasRedex_false_implies_sb_pstep_none e2 hleft.1
          obtain ⟨e1', hs1, hne1⟩ :=
            ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega)
              (App f a) rfl ctx (TFun A T) h1 hleft.2
          rw [hs1, hs2]
          refine ⟨_, rfl, ?_⟩
          intro heq
          simp only [STLC.Sb_shift_var_none.fromMaybe] at heq
          obtain ⟨A', h1', h2'⟩ := getTyp_app_some heq
          rw [h2] at h2'
          injection h2' with hAA'
          subst hAA'
          exact hne1 h1'

/-- **Bug soundness (BS)**: every valid member input fails `SinglePreserve` on `Sb_shift_var_none`. -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  intro hP
  have hmc : mtypeCheck (Sb x.e) T = true := by
    unfold P Holds STLC.SpecSb_shift_var_none.prop_SinglePreserve at hP
    rw [hT] at hP
    cases h : mtypeCheck (Sb x.e) T
    · exact absurd (congrArg some h) hP
    · rfl
  have hpres := mtypeCheck_eq_true_iff.mp hmc
  simp only [member, Bool.or_eq_true] at hm
  cases hm with
  | inl hoob =>
    obtain ⟨e', hstep, hfv⟩ := hasOobRedex_implies_pstep_hasFreeVarGe x.e 0 hoob
    have hnone : getTyp [] e' = none := hasFreeVarGe_implies_getTyp_none (ctx := []) hfv
    have hsome := hpres e' hstep
    rw [hnone] at hsome
    contradiction
  | inr hmis =>
    obtain ⟨e', hstep, hne⟩ := hasTypeMismatchSpine_implies_pstep_ne x.e [] T hT hmis
    exact hne (hpres e' hstep)

/-- `b` is non-vacuous: `λ:Bool. (λ:Bool. Var 1) true` is valid and a member. -/
theorem member_nonvacuous :
    let w : Input := ⟨Abs TBool (App (Abs TBool (Var 1)) (EBool true))⟩
    Valid w ∧ member w = true := by
  dsimp only [Valid]
  decide

/-! ## 2. Fix correctness (FC) -/

/-- **Fix correctness (FC)**: `Sf` satisfies `SinglePreserve` on every valid member input
(in fact unconditionally, via `STLC.SpecSf.prop_SinglePreserve_holds`). -/
theorem fix_correct (x : Input) (_hv : Valid x) (_hm : member x = true) : Pf x :=
  STLC.SpecSf.prop_SinglePreserve_holds x.e

/-! ## 3. Fix soundness (FS): refutation and quantification -/

/-- Minimum-size (6-node) witness refuting plain FS:
`λ:Bool. λ:Bool. (λ:Bool. Var 1) true`.
`Sb` yields `λ:Bool. λ:Bool. Var 1` and `Sf` yields `λ:Bool. λ:Bool. Var 0`; both have the
same type `Bool → Bool → Bool`, so `member = false` and `P` holds, yet `Sb ≠ Sf`. -/
def collateralWitness : Input :=
  ⟨Abs TBool (Abs TBool (App (Abs TBool (Var 1)) (EBool true)))⟩

/-- **Fix soundness (FS) refuted**: there is a valid non-member on which `Sb` and `Sf` disagree. -/
theorem fix_sound_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧ Sb x.e ≠ Sf x.e := by
  refine ⟨collateralWitness, ?_⟩
  dsimp only [Valid]
  decide

/-! ### Projection `α` and factoring lemma -/

/-- Output projection: the type of the stepped term (if any). -/
def alpha (o : Option Expr) : Option (Option Typ) := o.map (getTyp [])

/-- `P` reads `Sb`'s output only through `alpha`. -/
theorem P_factors_through_alpha {x : Input} {T : Typ} (hT : mt x.e = some T) :
    P x ↔ match alpha (Sb x.e) with
          | none => True
          | some ot => ot = some T := by
  unfold P Holds STLC.SpecSb_shift_var_none.prop_SinglePreserve alpha
  rw [hT]
  change (some (mtypeCheck (Sb x.e) T) ≠ some false) ↔ _
  cases h : Sb x.e with
  | none =>
    simp [mtypeCheck]
  | some e' =>
    simp only [Option.map_some, mtypeCheck, ne_eq, Option.some.injEq]
    constructor
    · intro hne
      have ht : typeCheck [] e' T = true := by
        cases hc : typeCheck [] e' T
        · exact absurd hc hne
        · rfl
      exact typeCheck_eq_true_iff.mp ht
    · intro heq
      rw [typeCheck_eq_true_iff.mpr heq]
      decide

/-- `Pf` reads `Sf`'s output through the same `alpha`. -/
theorem Pf_factors_through_alpha {x : Input} {T : Typ} (hT : mt x.e = some T) :
    Pf x ↔ match alpha (Sf x.e) with
           | none => True
           | some ot => ot = some T := by
  unfold Pf Holds STLC.SpecSf.prop_SinglePreserve alpha
  rw [hT]
  change (some (mtypeCheck (Sf x.e) T) ≠ some false) ↔ _
  cases h : Sf x.e with
  | none =>
    simp [mtypeCheck]
  | some e' =>
    simp only [Option.map_some, mtypeCheck, ne_eq, Option.some.injEq]
    constructor
    · intro hne
      have ht : typeCheck [] e' T = true := by
        cases hc : typeCheck [] e' T
        · exact absurd hc hne
        · rfl
      exact typeCheck_eq_true_iff.mp ht
    · intro heq
      rw [typeCheck_eq_true_iff.mpr heq]
      decide

/-- Factoring corollary: equal `alpha`-projections preserve `P`. -/
theorem P_iff_Pf_of_alpha_eq {x : Input} (hv : Valid x) (h : alpha (Sb x.e) = alpha (Sf x.e)) :
    P x ↔ Pf x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  rw [P_factors_through_alpha hT, Pf_factors_through_alpha hT, h]

/-! ### Split of `F \ b` into `B \ b` (incompleteness) and `F \ B` (collateral) -/

/-- Minimum-size (6-node) witness in `B \ b` (predicate incompleteness):
`λ:(Bool→Bool). (λ:(Bool→Bool). λ:Bool. Var 1) (Var 0)`.
`Sb` substitutes `Var 0` unshifted under `λ:Bool`, capturing it as `Bool` instead of `Bool→Bool`. -/
def incompletenessWitness : Input :=
  ⟨Abs (TFun TBool TBool)
    (App (Abs (TFun TBool TBool) (Abs TBool (Var 1))) (Var 0))⟩

/-- `B \ b` is non-empty: `incompletenessWitness` is valid, not in `b`, fails `P`, and changes `α`. -/
theorem incompleteness_witness :
    Valid incompletenessWitness ∧
    member incompletenessWitness = false ∧
    ¬ P incompletenessWitness ∧
    Sb incompletenessWitness.e ≠ Sf incompletenessWitness.e ∧
    alpha (Sb incompletenessWitness.e) ≠ alpha (Sf incompletenessWitness.e) := by
  dsimp only [Valid, P, Holds]
  decide

/-- `F \ B` is non-empty: `collateralWitness` is valid, not in `b`, satisfies `P`, keeps `α`,
yet `Sb ≠ Sf`. -/
theorem collateral_witness :
    Valid collateralWitness ∧
    member collateralWitness = false ∧
    P collateralWitness ∧
    Sb collateralWitness.e ≠ Sf collateralWitness.e ∧
    alpha (Sb collateralWitness.e) = alpha (Sf collateralWitness.e) := by
  dsimp only [Valid, P, Holds]
  decide

/-- No projection through which `P` factors can hold on all of `¬b` (since `B \ b ≠ ∅`). -/
theorem no_projection_on_not_member {β : Type} (proj : Option Expr → β)
    (hfactor : ∀ x, Valid x → proj (Sb x.e) = proj (Sf x.e) → (P x ↔ Pf x)) :
    ¬ (∀ x, Valid x → member x = false → proj (Sb x.e) = proj (Sf x.e)) := by
  intro hall
  have hw := incompleteness_witness
  have heq := hall incompletenessWitness hw.1 hw.2.1
  have hiff := hfactor incompletenessWitness hw.1 heq
  have hPf : Pf incompletenessWitness := by dsimp only [Pf, Holds]; decide
  exact hw.2.2.1 (hiff.mpr hPf)

/-- No refinement `Sf = r ∘ Sb` exists on valid inputs: two valid inputs can share the same
`Sb` output while producing different `Sf` outputs. -/
theorem no_refinement :
    ¬ ∃ r : Option Expr → Option Expr, ∀ x, Valid x → Sf x.e = r (Sb x.e) := by
  rintro ⟨r, hr⟩
  let x1 : Input := collateralWitness
  let x2 : Input := ⟨Abs TBool (Abs TBool (App (Abs TBool (Var 0)) (Var 1)))⟩
  have h1 : Valid x1 := by dsimp only [Valid]; decide
  have h2 : Valid x2 := by dsimp only [Valid]; decide
  have hSb : Sb x1.e = Sb x2.e := by decide
  have hSf : Sf x1.e ≠ Sf x2.e := by decide
  exact hSf (by rw [hr x1 h1, hr x2 h2, hSb])

/-! ### Footprint inclusions `b ⊆ B ⊆ F` -/

/-- `B ⊆ F`: every valid input failing `P` has `Sb ≠ Sf`. (Uses `Sf` correctness.) -/
theorem footprint_contains_bug (x : Input) (hv : Valid x) (hnotP : ¬ P x) :
    Sb x.e ≠ Sf x.e := by
  intro heq
  have hPf : Pf x := STLC.SpecSf.prop_SinglePreserve_holds x.e
  apply hnotP
  exact (P_iff_Pf_of_alpha_eq hv (by rw [heq])).mpr hPf

/-- `b ⊆ F`: every valid member input has `Sb ≠ Sf`. (Uses `Sf` correctness via `B ⊆ F`.) -/
theorem footprint_contains_member (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb x.e ≠ Sf x.e :=
  footprint_contains_bug x hv (bug_sound x hv hm)

/-! ### Pure-input sound footprint `safeRedexes` (exact without nested redexes) -/

/-- True if every free variable in `e` has index `< k`. -/
def closedAt (k : Nat) : Expr → Bool
  | Var n => n < k
  | EBool _ => true
  | Abs _ body => closedAt (k + 1) body
  | App e1 e2 => closedAt k e1 && closedAt k e2

/-- For `k = 0`, true iff `Var 0` does not occur free under any `Abs`;
for `k > 0`, true iff `Var k` does not occur free anywhere in `e`. -/
def noSubstUnderAbs (k : Nat) : Expr → Bool
  | Var m => !(k > 0 && m == k)
  | EBool _ => true
  | Abs _ body => noSubstUnderAbs (k + 1) body
  | App e1 e2 => noSubstUnderAbs k e1 && noSubstUnderAbs k e2

/-- Pure-input sufficient condition for `Sb.pstep e = Sf.pstep e`: at every beta-redex
`App (Abs _ body) arg`, `body` has no free variables other than `Var 0` (`closedAt 1 body`) and
either `arg` is closed (`closedAt 0 arg`) or `Var 0` never occurs under `Abs` in `body`. -/
def safeRedexes : Expr → Bool
  | Abs _ body => safeRedexes body
  | App (Abs _ body) arg =>
    closedAt 1 body && (closedAt 0 arg || noSubstUnderAbs 0 body) &&
    safeRedexes body && safeRedexes arg
  | App e1 e2 => safeRedexes e1 && safeRedexes e2
  | _ => true

/-- True if no beta-redex appears inside the body or argument of another beta-redex. -/
def noNestedRedex : Expr → Bool
  | Abs _ body => noNestedRedex body
  | App (Abs _ body) arg => !hasRedex body && !hasRedex arg
  | App e1 e2 => noNestedRedex e1 && noNestedRedex e2
  | _ => true

private theorem sf_shiftGo_add (d : Nat) (c : Nat) (e : Expr) :
    STLC.Sf.shiftGo 1 (c : Int) (STLC.Sf.shiftGo (d : Int) (c : Int) e) =
      STLC.Sf.shiftGo ((d + 1 : Nat) : Int) (c : Int) e := by
  induction e generalizing c with
  | Var n =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp [STLC.Sf.shiftGo, Int.toNat_natCast, hlt]
    · rename_i hge
      have h1 : ((n : Int) + (d : Int)).toNat = n + d := by omega
      rw [h1]
      have hge' : ¬ n + d < c := by omega
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hge', ↓reduceIte, Expr.Var.injEq]
      omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [STLC.Sf.shiftGo]
    have hc : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hc, ih (c + 1)]
  | App e1 e2 ih1 ih2 =>
    simp only [STLC.Sf.shiftGo, ih1 c, ih2 c]

private theorem sf_shiftGo_neg_cancel (k c : Nat) (e : Expr) :
    STLC.Sf.shiftGo (-1) ((k + c : Nat) : Int)
      (STLC.Sf.shiftGo ((k + 1 : Nat) : Int) (c : Int) e) =
    STLC.Sf.shiftGo (k : Int) (c : Int) e := by
  induction e generalizing c with
  | Var n =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      have hlt' : n < k + c := by omega
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hlt', ↓reduceIte]
    · rename_i hge
      have h1 : ((n : Int) + ((k + 1 : Nat) : Int)).toNat = n + k + 1 := by omega
      rw [h1]
      have hge' : ¬ n + k + 1 < k + c := by omega
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hge', ↓reduceIte, Expr.Var.injEq]
      omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [STLC.Sf.shiftGo]
    have hc1 : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    have hc2 : 1 + ((k + c : Nat) : Int) = ((k + (c + 1) : Nat) : Int) := by omega
    rw [hc1, hc2, ih (c + 1)]
  | App e1 e2 ih1 ih2 =>
    simp only [STLC.Sf.shiftGo, ih1 c, ih2 c]

private theorem sf_shiftGo_zero (c : Nat) (e : Expr) :
    STLC.Sf.shiftGo 0 (c : Int) e = e := by
  induction e generalizing c with
  | Var n =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    split
    · rfl
    · simp
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [STLC.Sf.shiftGo]
    have hc : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hc, ih (c + 1)]
  | App e1 e2 ih1 ih2 =>
    simp only [STLC.Sf.shiftGo, ih1 c, ih2 c]

private theorem sf_shiftGo_eq_self_iff_closedAt {k : Nat} (hk : k ≥ 1) (c : Nat) (e : Expr) :
    STLC.Sf.shiftGo (k : Int) (c : Int) e = e ↔ closedAt c e = true := by
  induction e generalizing c with
  | Var n =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast, closedAt, decide_eq_true_eq]
    split
    · rename_i hlt; simp [hlt]
    · rename_i hge
      simp only [Expr.Var.injEq]
      constructor
      · intro heq; omega
      · intro hlt; exact absurd hlt hge
  | EBool _ => simp [STLC.Sf.shiftGo, closedAt]
  | Abs t body ih =>
    simp only [STLC.Sf.shiftGo, closedAt, Expr.Abs.injEq, true_and]
    have hc : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hc]
    exact ih (c + 1)
  | App e1 e2 ih1 ih2 =>
    simp only [STLC.Sf.shiftGo, closedAt, Expr.App.injEq, Bool.and_eq_true, ih1 c, ih2 c]

private theorem sb_subst_eq_sf_shiftGo_neg_subst_iff (k : Nat) (s u : Expr) :
    STLC.Sb_shift_var_none.subst k s u =
      STLC.Sf.shiftGo (-1) (k : Int)
        (STLC.Sf.subst k (STLC.Sf.shiftGo ((k + 1 : Nat) : Int) 0 s) u) ↔
    closedAt (k + 1) u = true ∧ (closedAt 0 s = true ∨ noSubstUnderAbs k u = true) := by
  induction u generalizing k with
  | Var m =>
    by_cases hmk : m = k
    · subst hmk
      simp only [STLC.Sb_shift_var_none.subst, STLC.Sf.subst, ↓reduceIte, closedAt,
                 decide_eq_true_eq, noSubstUnderAbs]
      have hcancel := sf_shiftGo_neg_cancel m 0 s
      simp only [Nat.add_zero, Int.ofNat_zero] at hcancel
      rw [hcancel]
      cases m with
      | zero =>
        have hz := sf_shiftGo_zero 0 s
        simp only [Int.ofNat_zero] at hz ⊢
        rw [hz]
        simp
      | succ m' =>
        have hself := sf_shiftGo_eq_self_iff_closedAt (k := m' + 1) (by omega) 0 s
        simp only [Int.ofNat_zero] at hself
        rw [eq_comm, hself]
        simp
    · simp only [STLC.Sb_shift_var_none.subst, STLC.Sf.subst, hmk, ↓reduceIte,
                 STLC.Sf.shiftGo, Int.toNat_natCast, closedAt, decide_eq_true_eq,
                 noSubstUnderAbs]
      split
      · rename_i hlt
        have hlt1 : m < k + 1 := by omega
        simp [hlt1, hmk]
      · rename_i hge
        have hgt : m > k := by omega
        have hnlt : ¬ m < k + 1 := by omega
        have hne : m ≠ ((m : Int) + (-1)).toNat := by omega
        simp [hnlt, hne]
  | EBool _ =>
    simp [STLC.Sb_shift_var_none.subst, STLC.Sf.subst, STLC.Sf.shiftGo, closedAt, noSubstUnderAbs]
  | Abs t body ih =>
    rw [sb_subst_abs]
    simp only [STLC.Sf.subst, STLC.Sf.shiftGo, STLC.Sf.shift, Expr.Abs.injEq, true_and,
               closedAt, noSubstUnderAbs]
    have hc : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    have hadd := sf_shiftGo_add (k + 1) 0 s
    simp only [Int.ofNat_zero] at hadd
    rw [hc, hadd]
    exact ih (k + 1)
  | App u1 u2 ih1 ih2 =>
    simp only [STLC.Sb_shift_var_none.subst, STLC.Sf.subst, STLC.Sf.shiftGo, Expr.App.injEq,
               closedAt, noSubstUnderAbs, Bool.and_eq_true, ih1 k, ih2 k]
    constructor
    · rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
      refine ⟨⟨ha1, ha2⟩, ?_⟩
      cases hb1 with
      | inl hc => exact Or.inl hc
      | inr h1 =>
        cases hb2 with
        | inl hc => exact Or.inl hc
        | inr h2 => exact Or.inr ⟨h1, h2⟩
    · rintro ⟨⟨ha1, ha2⟩, hb⟩
      cases hb with
      | inl hc => exact ⟨⟨ha1, Or.inl hc⟩, ⟨ha2, Or.inl hc⟩⟩
      | inr h12 => exact ⟨⟨ha1, Or.inr h12.1⟩, ⟨ha2, Or.inr h12.2⟩⟩

/-- Exact characterization of when a single beta-contraction `substTop` agrees on `Sb` and `Sf`. -/
theorem sb_substTop_eq_sf_substTop_iff (s u : Expr) :
    STLC.Sb_shift_var_none.substTop s u = STLC.Sf.substTop s u ↔
      closedAt 1 u = true ∧ (closedAt 0 s = true ∨ noSubstUnderAbs 0 u = true) := by
  rw [sb_substTop_eq]
  exact sb_subst_eq_sf_shiftGo_neg_subst_iff 0 s u

private theorem closedAt_mono {k1 k2 : Nat} {e : Expr} (hle : k1 ≤ k2)
    (h : closedAt k1 e = true) : closedAt k2 e = true := by
  induction e generalizing k1 k2 with
  | Var n =>
    simp only [closedAt, decide_eq_true_eq] at h ⊢
    omega
  | EBool _ => rfl
  | Abs _ body ih => exact ih (Nat.add_le_add_right hle 1) h
  | App e1 e2 ih1 ih2 =>
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 hle h.1, ih2 hle h.2⟩

private theorem noSubstUnderAbs_of_closedAt {c m : Nat} {e : Expr}
    (hcm : c ≤ m) (hm : m ≥ 1) (h : closedAt c e = true) :
    noSubstUnderAbs m e = true := by
  induction e generalizing c m with
  | Var n =>
    simp only [closedAt, decide_eq_true_eq] at h
    simp only [noSubstUnderAbs, Bool.not_eq_true', Bool.and_eq_false_iff,
               decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact Or.inr (by omega)
  | EBool _ => rfl
  | Abs _ body ih => exact ih (by omega) (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [closedAt, Bool.and_eq_true] at h
    simp only [noSubstUnderAbs, Bool.and_eq_true]
    exact ⟨ih1 hcm hm h.1, ih2 hcm hm h.2⟩

private theorem noSubstUnderAbs_zero_of_closedAt_zero {e : Expr}
    (h : closedAt 0 e = true) : noSubstUnderAbs 0 e = true := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ body _ =>
    simp only [closedAt] at h
    exact noSubstUnderAbs_of_closedAt (c := 1) (m := 1) (Nat.le_refl 1) (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [closedAt, Bool.and_eq_true] at h
    simp only [noSubstUnderAbs, Bool.and_eq_true]
    exact ⟨ih1 h.1, ih2 h.2⟩

private theorem sb_subst_eq_self_of_noSubstUnderAbs {j : Nat} (hj : j ≥ 1) {s u : Expr}
    (h : noSubstUnderAbs j u = true) : STLC.Sb_shift_var_none.subst j s u = u := by
  induction u generalizing j with
  | Var m =>
    simp only [noSubstUnderAbs, Bool.not_eq_true', Bool.and_eq_false_iff,
               decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    have hne : m ≠ j := by
      cases h with
      | inl h0 => omega
      | inr hne => exact hne
    simp [STLC.Sb_shift_var_none.subst, hne]
  | EBool _ => rfl
  | Abs t body ih =>
    rw [sb_subst_abs, ih (by omega) h]
  | App e1 e2 ih1 ih2 =>
    simp only [noSubstUnderAbs, Bool.and_eq_true] at h
    simp only [STLC.Sb_shift_var_none.subst, ih1 hj h.1, ih2 hj h.2]

private theorem closedAt_sb_subst {j k : Nat} {s u : Expr}
    (hu : closedAt (j + 1) u = true) (hs : closedAt k s = true) :
    closedAt (k + j) (STLC.Sb_shift_var_none.subst j s u) = true := by
  induction u generalizing j with
  | Var m =>
    simp only [closedAt, decide_eq_true_eq] at hu
    simp only [STLC.Sb_shift_var_none.subst]
    split
    · exact closedAt_mono (by omega) hs
    · simp only [closedAt, decide_eq_true_eq]; omega
  | EBool _ => rfl
  | Abs t body ih =>
    rw [sb_subst_abs]
    exact ih hu
  | App e1 e2 ih1 ih2 =>
    simp only [closedAt, Bool.and_eq_true] at hu
    simp only [STLC.Sb_shift_var_none.subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 hu.1, ih2 hu.2⟩

private theorem noSubstUnderAbs_sb_subst_of_closed_arg {j k : Nat} {s u : Expr}
    (hkj : k + j ≥ 1) (hu : closedAt (j + 1) u = true) (hs : closedAt 0 s = true) :
    noSubstUnderAbs (k + j) (STLC.Sb_shift_var_none.subst j s u) = true := by
  induction u generalizing j with
  | Var m =>
    simp only [closedAt, decide_eq_true_eq] at hu
    simp only [STLC.Sb_shift_var_none.subst]
    split
    · exact noSubstUnderAbs_of_closedAt (Nat.zero_le _) hkj hs
    · rename_i hne
      simp only [noSubstUnderAbs, Bool.not_eq_true', Bool.and_eq_false_iff,
                 decide_eq_false_iff_not, beq_eq_false_iff_ne]
      exact Or.inr (by omega)
  | EBool _ => rfl
  | Abs t body ih =>
    rw [sb_subst_abs]
    have hstep : k + (j + 1) = (k + j) + 1 := by omega
    simpa [noSubstUnderAbs, hstep] using ih (by omega) hu
  | App e1 e2 ih1 ih2 =>
    simp only [closedAt, Bool.and_eq_true] at hu
    simp only [STLC.Sb_shift_var_none.subst, noSubstUnderAbs, Bool.and_eq_true]
    exact ⟨ih1 hkj hu.1, ih2 hkj hu.2⟩

private theorem noSubstUnderAbs_zero_sb_subst_of_closed_arg {s u : Expr}
    (hu : closedAt 1 u = true) (hs : closedAt 0 s = true) :
    noSubstUnderAbs 0 (STLC.Sb_shift_var_none.subst 0 s u) = true := by
  induction u with
  | Var m =>
    simp only [STLC.Sb_shift_var_none.subst]
    split
    · exact noSubstUnderAbs_zero_of_closedAt_zero hs
    · rfl
  | EBool _ => rfl
  | Abs t body _ =>
    rw [sb_subst_abs]
    simpa [noSubstUnderAbs] using
      noSubstUnderAbs_sb_subst_of_closed_arg (j := 1) (k := 0) (by omega) hu hs
  | App e1 e2 ih1 ih2 =>
    simp only [closedAt, Bool.and_eq_true] at hu
    simp only [STLC.Sb_shift_var_none.subst, noSubstUnderAbs, Bool.and_eq_true]
    exact ⟨ih1 hu.1, ih2 hu.2⟩

private theorem noSubstUnderAbs_sb_subst_of_body {k : Nat} {s u : Expr}
    (hu : closedAt 1 u = true) (hno : noSubstUnderAbs 0 u = true)
    (hs : noSubstUnderAbs k s = true) :
    noSubstUnderAbs k (STLC.Sb_shift_var_none.subst 0 s u) = true := by
  induction u with
  | Var m =>
    simp only [closedAt, decide_eq_true_eq] at hu
    have hm : m = 0 := by omega
    subst hm
    simpa [STLC.Sb_shift_var_none.subst] using hs
  | EBool _ => rfl
  | Abs t body _ =>
    rw [sb_subst_abs]
    simp only [noSubstUnderAbs] at hno
    simp only [closedAt] at hu
    rw [sb_subst_eq_self_of_noSubstUnderAbs (j := 1) (by omega) hno]
    cases k with
    | zero => exact hno
    | succ k' => exact noSubstUnderAbs_of_closedAt (c := 2) (m := k' + 2) (by omega) (by omega) hu
  | App e1 e2 ih1 ih2 =>
    simp only [closedAt, Bool.and_eq_true] at hu
    simp only [noSubstUnderAbs, Bool.and_eq_true] at hno
    simp only [STLC.Sb_shift_var_none.subst, noSubstUnderAbs, Bool.and_eq_true]
    exact ⟨ih1 hu.1 hno.1, ih2 hu.2 hno.2⟩

private theorem closedAt_sb_fromMaybe_pstep (e : Expr) :
    ∀ k, safeRedexes e = true → closedAt k e = true →
      closedAt k (STLC.Sb_shift_var_none.fromMaybe e (Sb e)) = true := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro k hsafe hcl
    cases e with
    | Var _ => exact hcl
    | EBool _ => exact hcl
    | Abs t body =>
      rw [sb_fromMaybe_pstep_abs]
      exact ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (k + 1) hsafe hcl
    | App e1 e2 =>
      cases e1 with
      | Abs t body =>
        rw [sb_pstep_app_abs]
        change closedAt k (STLC.Sb_shift_var_none.subst 0
          (STLC.Sb_shift_var_none.fromMaybe e2 (Sb e2))
          (STLC.Sb_shift_var_none.fromMaybe body (Sb body))) = true
        simp only [safeRedexes, Bool.and_eq_true] at hsafe
        simp only [closedAt, Bool.and_eq_true] at hcl
        have hb := ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl 1
          hsafe.1.2 hsafe.1.1.1
        have ha := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k
          hsafe.2 hcl.2
        have hres := closedAt_sb_subst (j := 0) hb ha
        simpa [Nat.add_zero] using hres
      | Var m =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [safeRedexes, Bool.true_and] at hsafe
        simp only [closedAt, Bool.and_eq_true] at hcl ⊢
        exact ⟨hcl.1, ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k hsafe hcl.2⟩
      | EBool b =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [safeRedexes, Bool.true_and] at hsafe
        simp only [closedAt, Bool.true_and] at hcl ⊢
        exact ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k hsafe hcl
      | App f a =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        have hsafe' : safeRedexes (App f a) = true ∧ safeRedexes e2 = true := by
          simpa [safeRedexes, Bool.and_eq_true] using hsafe
        have hcl' : closedAt k (App f a) = true ∧ closedAt k e2 = true := by
          simpa [closedAt, Bool.and_eq_true] using hcl
        simp only [closedAt, Bool.and_eq_true]
        exact ⟨ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega)
                 (App f a) rfl k hsafe'.1 hcl'.1,
               ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k hsafe'.2 hcl'.2⟩

private theorem noSubstUnderAbs_sb_fromMaybe_pstep (e : Expr) :
    ∀ k, safeRedexes e = true → noSubstUnderAbs k e = true →
      noSubstUnderAbs k (STLC.Sb_shift_var_none.fromMaybe e (Sb e)) = true := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro k hsafe hno
    cases e with
    | Var _ => exact hno
    | EBool _ => exact hno
    | Abs t body =>
      rw [sb_fromMaybe_pstep_abs]
      exact ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (k + 1) hsafe hno
    | App e1 e2 =>
      cases e1 with
      | Abs t body =>
        rw [sb_pstep_app_abs]
        change noSubstUnderAbs k (STLC.Sb_shift_var_none.subst 0
          (STLC.Sb_shift_var_none.fromMaybe e2 (Sb e2))
          (STLC.Sb_shift_var_none.fromMaybe body (Sb body))) = true
        simp only [safeRedexes, Bool.and_eq_true, Bool.or_eq_true] at hsafe
        simp only [noSubstUnderAbs, Bool.and_eq_true] at hno
        have hbcl := closedAt_sb_fromMaybe_pstep body 1 hsafe.1.2 hsafe.1.1.1
        cases hsafe.1.1.2 with
        | inl hargcl =>
          have hacl := closedAt_sb_fromMaybe_pstep e2 0 hsafe.2 hargcl
          cases k with
          | zero => exact noSubstUnderAbs_zero_sb_subst_of_closed_arg hbcl hacl
          | succ k' =>
            have hres := noSubstUnderAbs_sb_subst_of_closed_arg (j := 0) (k := k' + 1)
              (by omega) hbcl hacl
            simpa [Nat.add_zero] using hres
        | inr hbodyno =>
          have hbno := ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl 0
            hsafe.1.2 hbodyno
          have hano := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k
            hsafe.2 hno.2
          exact noSubstUnderAbs_sb_subst_of_body hbcl hbno hano
      | Var m =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [safeRedexes, Bool.true_and] at hsafe
        simp only [noSubstUnderAbs, Bool.and_eq_true] at hno ⊢
        exact ⟨hno.1, ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k hsafe hno.2⟩
      | EBool b =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp only [safeRedexes, Bool.true_and] at hsafe
        simp only [noSubstUnderAbs, Bool.true_and] at hno ⊢
        exact ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k hsafe hno
      | App f a =>
        rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        have hsafe' : safeRedexes (App f a) = true ∧ safeRedexes e2 = true := by
          simpa [safeRedexes, Bool.and_eq_true] using hsafe
        have hno' : noSubstUnderAbs k (App f a) = true ∧ noSubstUnderAbs k e2 = true := by
          simpa [noSubstUnderAbs, Bool.and_eq_true] using hno
        simp only [noSubstUnderAbs, Bool.and_eq_true]
        exact ⟨ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega)
                 (App f a) rfl k hsafe'.1 hno'.1,
               ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl k hsafe'.2 hno'.2⟩

private theorem sf_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sf (App e1 e2) =
      match Sf e1, Sf e2 with
      | none, none => none
      | me1, me2 =>
        some (App (STLC.Sf.fromMaybe e1 me1)
                  (STLC.Sf.fromMaybe e2 me2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

private theorem fromMaybe_eq {α : Type} (a : α) (o : Option α) :
    STLC.Sb_shift_var_none.fromMaybe a o = STLC.Sf.fromMaybe a o := by
  cases o <;> rfl

/-- **Pure-input sound footprint**: whenever `safeRedexes e = true`, `Sb` and `Sf` produce the
exact same parallel step (unconditionally, without even assuming `Valid`). -/
theorem safeRedexes_sound (e : Expr) : safeRedexes e = true → Sb e = Sf e := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro h
    cases e with
    | Var _ => rfl
    | EBool _ => rfl
    | Abs t body =>
      have hbody : STLC.Sb_shift_var_none.pstep body = STLC.Sf.pstep body :=
        ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl h
      simp only [Sb, Sf, STLC.Sb_shift_var_none.pstep, STLC.Sf.pstep]
      rw [hbody]
    | App e1 e2 =>
      cases e1 with
      | Abs t body =>
        simp only [safeRedexes, Bool.and_eq_true, Bool.or_eq_true] at h
        have hbody : STLC.Sb_shift_var_none.pstep body = STLC.Sf.pstep body :=
          ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl h.1.2
        have harg : STLC.Sb_shift_var_none.pstep e2 = STLC.Sf.pstep e2 :=
          ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl h.2
        simp only [Sb, Sf, STLC.Sb_shift_var_none.pstep, STLC.Sf.pstep]
        rw [← hbody, ← harg, ← fromMaybe_eq, ← fromMaybe_eq]
        congr 1
        rw [sb_substTop_eq_sf_substTop_iff]
        refine ⟨closedAt_sb_fromMaybe_pstep body 1 h.1.2 h.1.1.1, ?_⟩
        cases h.1.1.2 with
        | inl hargcl => exact Or.inl (closedAt_sb_fromMaybe_pstep e2 0 h.2 hargcl)
        | inr hbodyno => exact Or.inr (noSubstUnderAbs_sb_fromMaybe_pstep body 0 h.1.2 hbodyno)
      | Var m =>
        simp only [safeRedexes, Bool.true_and] at h
        rw [sb_pstep_app_nonabs (fun _ _ => by simp), sf_pstep_app_nonabs (fun _ _ => by simp)]
        rw [ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl h]
        have hsb1 : Sb (Var m) = none := rfl
        have hsf1 : Sf (Var m) = none := rfl
        rw [hsb1, hsf1]
        cases Sf e2 <;> simp [fromMaybe_eq]
      | EBool b =>
        simp only [safeRedexes, Bool.true_and] at h
        rw [sb_pstep_app_nonabs (fun _ _ => by simp), sf_pstep_app_nonabs (fun _ _ => by simp)]
        rw [ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl h]
        have hsb1 : Sb (EBool b) = none := rfl
        have hsf1 : Sf (EBool b) = none := rfl
        rw [hsb1, hsf1]
        cases Sf e2 <;> simp [fromMaybe_eq]
      | App f a =>
        have h' : safeRedexes (App f a) = true ∧ safeRedexes e2 = true := by
          simpa [safeRedexes, Bool.and_eq_true] using h
        rw [sb_pstep_app_nonabs (fun _ _ => by simp), sf_pstep_app_nonabs (fun _ _ => by simp)]
        rw [ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega) (App f a) rfl h'.1,
            ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl h'.2]
        cases Sf (App f a) <;> cases Sf e2 <;> simp [fromMaybe_eq]

private theorem hasRedex_false_implies_safeRedexes (e : Expr) (h : hasRedex e = false) :
    safeRedexes e = true := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ body ih => exact ih h
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [hasRedex] at h
    | Var _ =>
      simp only [hasRedex, Bool.false_or] at h
      simp [safeRedexes, ih2 h]
    | EBool _ =>
      simp only [hasRedex, Bool.false_or] at h
      simp [safeRedexes, ih2 h]
    | App _ _ =>
      simp only [hasRedex, Bool.or_eq_false_iff] at h
      simp [safeRedexes, ih1 h.1, ih2 h.2]

private theorem sb_pstep_none_iff_hasRedex_false (e : Expr) :
    Sb e = none ↔ hasRedex e = false := by
  induction e with
  | Var _ => simp [Sb, STLC.Sb_shift_var_none.pstep, hasRedex]
  | EBool _ => simp [Sb, STLC.Sb_shift_var_none.pstep, hasRedex]
  | Abs t body ih =>
    simp only [Sb, STLC.Sb_shift_var_none.pstep, hasRedex, Option.bind_eq_bind]
    cases h : STLC.Sb_shift_var_none.pstep body with
    | none => simpa [Sb, h] using ih
    | some b' =>
      have : hasRedex body ≠ false := fun hf => by
        have := ih.mpr hf; simp [Sb, h] at this
      simp [this]
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sb, STLC.Sb_shift_var_none.pstep, hasRedex]
    | Var m =>
      rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
      have h1 : Sb (Var m) = none := rfl
      rw [h1]
      simp only [hasRedex, Bool.false_or]
      cases h2 : Sb e2 <;> simp [← ih2, h2]
    | EBool b =>
      rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
      have h1 : Sb (EBool b) = none := rfl
      rw [h1]
      simp only [hasRedex, Bool.false_or]
      cases h2 : Sb e2 <;> simp [← ih2, h2]
    | App f a =>
      rw [sb_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [hasRedex, Bool.or_eq_false_iff]
      cases h1 : Sb (App f a) <;> cases h2 : Sb e2 <;> simp [← ih1, ← ih2, h1, h2]

private theorem sf_pstep_none_iff_hasRedex_false (e : Expr) :
    Sf e = none ↔ hasRedex e = false := by
  induction e with
  | Var _ => simp [Sf, STLC.Sf.pstep, hasRedex]
  | EBool _ => simp [Sf, STLC.Sf.pstep, hasRedex]
  | Abs t body ih =>
    simp only [Sf, STLC.Sf.pstep, hasRedex, Option.bind_eq_bind]
    cases h : STLC.Sf.pstep body with
    | none => simpa [Sf, h] using ih
    | some b' =>
      have : hasRedex body ≠ false := fun hf => by
        have := ih.mpr hf; simp [Sf, h] at this
      simp [this]
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sf, STLC.Sf.pstep, hasRedex]
    | Var m =>
      rw [sf_pstep_app_nonabs (fun _ _ => by simp)]
      have h1 : Sf (Var m) = none := rfl
      rw [h1]
      simp only [hasRedex, Bool.false_or]
      cases h2 : Sf e2 <;> simp [← ih2, h2]
    | EBool b =>
      rw [sf_pstep_app_nonabs (fun _ _ => by simp)]
      have h1 : Sf (EBool b) = none := rfl
      rw [h1]
      simp only [hasRedex, Bool.false_or]
      cases h2 : Sf e2 <;> simp [← ih2, h2]
    | App f a =>
      rw [sf_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [hasRedex, Bool.or_eq_false_iff]
      cases h1 : Sf (App f a) <;> cases h2 : Sf e2 <;> simp [← ih1, ← ih2, h1, h2]

private theorem pstep_app_nonabs_eq_iff {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb (App e1 e2) = Sf (App e1 e2) ↔ Sb e1 = Sf e1 ∧ Sb e2 = Sf e2 := by
  rw [sb_pstep_app_nonabs h, sf_pstep_app_nonabs h]
  have h1none : Sb e1 = none ↔ Sf e1 = none := by
    rw [sb_pstep_none_iff_hasRedex_false, sf_pstep_none_iff_hasRedex_false]
  have h2none : Sb e2 = none ↔ Sf e2 = none := by
    rw [sb_pstep_none_iff_hasRedex_false, sf_pstep_none_iff_hasRedex_false]
  cases hb1 : Sb e1 <;> cases hf1 : Sf e1 <;> cases hb2 : Sb e2 <;> cases hf2 : Sf e2 <;>
    simp_all [STLC.Sb_shift_var_none.fromMaybe, STLC.Sf.fromMaybe]

/-- On every term without nested redexes, `safeRedexes` is an **exact** pure-input footprint. -/
theorem safeRedexes_exact_noNestedRedex (e : Expr) (h : noNestedRedex e = true) :
    safeRedexes e = true ↔ Sb e = Sf e := by
  constructor
  · exact safeRedexes_sound e
  · revert h
    induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
    | ind n ih =>
      intro h heq
      cases e with
      | Var _ => rfl
      | EBool _ => rfl
      | Abs t body =>
        have hbody : Sb body = Sf body := by
          simp only [Sb, Sf, STLC.Sb_shift_var_none.pstep, STLC.Sf.pstep,
                     Option.bind_eq_bind] at heq
          cases hb : STLC.Sb_shift_var_none.pstep body <;>
            cases hf : STLC.Sf.pstep body <;> simp_all
        exact ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl h hbody
      | App e1 e2 =>
        cases e1 with
        | Abs t body =>
          simp only [noNestedRedex, Bool.and_eq_true, Bool.not_eq_true'] at h
          have hb_sb : STLC.Sb_shift_var_none.pstep body = none :=
            (sb_pstep_none_iff_hasRedex_false body).mpr h.1
          have hb_sf : STLC.Sf.pstep body = none :=
            (sf_pstep_none_iff_hasRedex_false body).mpr h.1
          have ha_sb : STLC.Sb_shift_var_none.pstep e2 = none :=
            (sb_pstep_none_iff_hasRedex_false e2).mpr h.2
          have ha_sf : STLC.Sf.pstep e2 = none :=
            (sf_pstep_none_iff_hasRedex_false e2).mpr h.2
          simp only [Sb, Sf, STLC.Sb_shift_var_none.pstep, STLC.Sf.pstep] at heq
          rw [hb_sb, hb_sf, ha_sb, ha_sf] at heq
          simp only [STLC.Sb_shift_var_none.fromMaybe, STLC.Sf.fromMaybe,
                     Option.some.injEq] at heq
          have hcond := (sb_substTop_eq_sf_substTop_iff e2 body).mp heq
          simp only [safeRedexes, Bool.and_eq_true, Bool.or_eq_true]
          exact ⟨⟨⟨hcond.1, hcond.2⟩, hasRedex_false_implies_safeRedexes body h.1⟩,
                 hasRedex_false_implies_safeRedexes e2 h.2⟩
        | Var _ =>
          simp only [noNestedRedex, Bool.true_and] at h
          have ⟨_, h2⟩ := (pstep_app_nonabs_eq_iff (fun _ _ => by simp)).mp heq
          simp only [safeRedexes, Bool.true_and]
          exact ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl h h2
        | EBool _ =>
          simp only [noNestedRedex, Bool.true_and] at h
          have ⟨_, h2⟩ := (pstep_app_nonabs_eq_iff (fun _ _ => by simp)).mp heq
          simp only [safeRedexes, Bool.true_and]
          exact ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl h h2
        | App f a =>
          have h' : noNestedRedex (App f a) = true ∧ noNestedRedex e2 = true := by
            simpa [noNestedRedex, Bool.and_eq_true] using h
          have ⟨h1, h2⟩ := (pstep_app_nonabs_eq_iff (fun _ _ => by simp)).mp heq
          simp only [safeRedexes, Bool.and_eq_true]
          exact ⟨ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega)
                   (App f a) rfl h'.1 h1,
                 ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl h'.2 h2⟩

private theorem hasEscapingVar_not_closedAt (e : Expr) :
    ∀ d, d ≥ 1 → safeRedexes e = true → hasEscapingVar d e = true → closedAt d e = false := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro d hd hsafe hesc
    cases e with
    | Var m =>
      simp only [hasEscapingVar, decide_eq_true_eq] at hesc
      simp only [closedAt, decide_eq_false_iff_not]
      omega
    | EBool _ => simp [hasEscapingVar] at hesc
    | Abs _ body =>
      exact ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (d + 1) (by omega)
        hsafe hesc
    | App e1 e2 =>
      cases e1 with
      | Abs _ body =>
        simp only [safeRedexes, Bool.and_eq_true] at hsafe
        simp only [hasEscapingVar, Bool.or_eq_true, Bool.and_eq_true] at hesc
        cases hesc with
        | inl hbody =>
          have hcl : closedAt d body = true := closedAt_mono hd hsafe.1.1.1
          have hfl := ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl d hd
            hsafe.1.2 hbody
          rw [hcl] at hfl; contradiction
        | inr harg =>
          have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd
            hsafe.2 harg.2
          simp [closedAt, hfl]
      | Var m =>
        simp only [safeRedexes, Bool.true_and] at hsafe
        simp only [hasEscapingVar, Bool.or_eq_true] at hesc
        cases hesc with
        | inl h1 =>
          simp only [decide_eq_true_eq] at h1
          simp [closedAt, Nat.not_lt.mpr h1]
        | inr h2 =>
          have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd hsafe h2
          simp [closedAt, hfl]
      | EBool _ =>
        simp only [safeRedexes, Bool.true_and] at hsafe
        simp only [hasEscapingVar, Bool.false_or] at hesc
        have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd hsafe hesc
        simp [closedAt, hfl]
      | App f a =>
        have hsafe' : safeRedexes (App f a) = true ∧ safeRedexes e2 = true := by
          simpa [safeRedexes, Bool.and_eq_true] using hsafe
        simp only [hasEscapingVar, Bool.or_eq_true] at hesc
        cases hesc with
        | inl h1 =>
          have hfl := ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega) (App f a) rfl
            d hd hsafe'.1 h1
          change (closedAt d (App f a) && closedAt d e2) = false
          rw [hfl]; rfl
        | inr h2 =>
          have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hd hsafe'.2 h2
          simp [closedAt, hfl]

private theorem hasOobRedex_not_safeRedexes (e : Expr) :
    ∀ d, hasOobRedex d e = true → safeRedexes e = false := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro d hoob
    cases e with
    | Var _ => simp [hasOobRedex] at hoob
    | EBool _ => simp [hasOobRedex] at hoob
    | Abs _ body =>
      exact ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (d + 1) hoob
    | App e1 e2 =>
      cases e1 with
      | Abs _ body =>
        cases hsafe : safeRedexes (App (Abs _ body) e2) with
        | false => rfl
        | true =>
          simp only [safeRedexes, Bool.and_eq_true] at hsafe
          simp only [hasOobRedex, Bool.or_eq_true, Bool.and_eq_true] at hoob
          cases hoob with
          | inl hbody =>
            have hcl : closedAt (max d 1) body = true := closedAt_mono (by omega) hsafe.1.1.1
            have hfl := hasEscapingVar_not_closedAt body (max d 1) (by omega) hsafe.1.2 hbody
            rw [hcl] at hfl; contradiction
          | inr harg =>
            have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d harg.2
            rw [hsafe.2] at hfl; contradiction
      | Var _ =>
        simp only [hasOobRedex, Bool.false_or] at hoob
        simp [safeRedexes, ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hoob]
      | EBool _ =>
        simp only [hasOobRedex, Bool.false_or] at hoob
        simp [safeRedexes, ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d hoob]
      | App f a =>
        simp only [hasOobRedex, Bool.or_eq_true] at hoob
        cases hoob with
        | inl h1 =>
          have hfl := ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega) (App f a) rfl d h1
          simp [safeRedexes, hfl]
        | inr h2 =>
          have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl d h2
          simp [safeRedexes, hfl]

private theorem shiftedVarMismatch_not_closedAt {ctx : Ctx} {k : Nat} {body : Expr}
    (h : shiftedVarMismatch ctx k body = true) : closedAt (k + 1) body = false := by
  induction body generalizing k with
  | Var m =>
    simp only [shiftedVarMismatch, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [closedAt, decide_eq_false_iff_not]
    omega
  | EBool _ => simp [shiftedVarMismatch] at h
  | Abs _ b ih => exact ih h
  | App _ _ => simp [shiftedVarMismatch] at h

private theorem hasTypeMismatchSpine_not_safeRedexes (e : Expr) :
    ∀ ctx, hasTypeMismatchSpine ctx e = true → safeRedexes e = false := by
  induction hn : sizeSTLC e using Nat.strongRecOn generalizing e with
  | ind n ih =>
    intro ctx hmis
    cases e with
    | Var _ => simp [hasTypeMismatchSpine] at hmis
    | EBool _ => simp [hasTypeMismatchSpine] at hmis
    | Abs t body =>
      exact ih (sizeSTLC body) (by simp [sizeSTLC] at hn; omega) body rfl (t :: ctx) hmis
    | App e1 e2 =>
      cases e1 with
      | Abs _ body =>
        simp only [hasTypeMismatchSpine, Bool.or_eq_true, Bool.and_eq_true] at hmis
        cases hmis with
        | inl hsh =>
          have hfl := shiftedVarMismatch_not_closedAt hsh
          simp [safeRedexes, hfl]
        | inr harg =>
          have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl ctx harg.2
          simp [safeRedexes, hfl]
      | Var _ =>
        simp only [hasTypeMismatchSpine, hasRedex, Bool.not_false, Bool.true_and,
                   Bool.and_false, Bool.or_false] at hmis
        simp [safeRedexes, ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl ctx hmis]
      | EBool _ =>
        simp only [hasTypeMismatchSpine, hasRedex, Bool.not_false, Bool.true_and,
                   Bool.and_false, Bool.or_false] at hmis
        simp [safeRedexes, ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl ctx hmis]
      | App f a =>
        simp only [hasTypeMismatchSpine, Bool.or_eq_true, Bool.and_eq_true] at hmis
        cases hmis with
        | inl h2 =>
          have hfl := ih (sizeSTLC e2) (by simp [sizeSTLC] at hn; omega) e2 rfl ctx h2.2
          simp [safeRedexes, hfl]
        | inr h1 =>
          have hfl := ih (sizeSTLC (App f a)) (by simp [sizeSTLC] at hn ⊢; omega) (App f a) rfl
            ctx h1.2
          simp [safeRedexes, hfl]

/-- `b ⊆ ¬safeRedexes` (syntactically, even without `Valid` or `Sf` correctness):
every member fails `safeRedexes`. -/
theorem member_implies_not_safeRedexes (x : Input) (hm : member x = true) :
    safeRedexes x.e = false := by
  simp only [member, Bool.or_eq_true] at hm
  cases hm with
  | inl hoob => exact hasOobRedex_not_safeRedexes x.e 0 hoob
  | inr hmis => exact hasTypeMismatchSpine_not_safeRedexes x.e [] hmis

/-- Witness 1 that `safeRedexes` is not exact on nested redexes (argument discarding):
an outer redex drops an argument whose inner redex diverges between `Sb` and `Sf`. -/
def argDropWitness : Input :=
  ⟨App (Abs (TFun TBool (TFun TBool TBool)) (EBool true)) collateralWitness.e⟩

theorem argDrop_witness :
    Valid argDropWitness ∧
    safeRedexes argDropWitness.e = false ∧
    Sb argDropWitness.e = Sf argDropWitness.e := by
  dsimp only [Valid]
  decide

/-- Witness 2 that `safeRedexes` is not exact on nested redexes (shift cancellation):
an inner redex misses an upshift `+1` (`Var 2` vs `Var 3`), and the outer redex misses a
downshift `-1` (`Var 2` vs `Var 2`), so both `Sb` and `Sf` produce the exact same term despite
diverging on the inner redex. -/
def shiftCancelWitness : Input :=
  ⟨Abs TBool (Abs TBool
    (App (Abs TBool (App (Abs TBool (Abs TBool (Var 1))) (Var 2))) (EBool true)))⟩

theorem shiftCancel_witness :
    Valid shiftCancelWitness ∧
    safeRedexes shiftCancelWitness.e = false ∧
    Sb shiftCancelWitness.e = Sf shiftCancelWitness.e := by
  dsimp only [Valid]
  decide

end STLC.Claims.shift_var_none
