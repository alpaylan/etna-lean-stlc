import EtnaLean.STLC.Claims.subst_abs_no_incr.Pred
import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Lib.Sf
/-!
# Bug-quantification claims for STLC / `subst_abs_no_incr`

- `S` is `pstep`: `Sb = STLC.Sb_subst_abs_no_incr.pstep`, `Sf = STLC.Sf.pstep`.
- `Valid x` is `isJust (mt x.e) = true`.
- `P x` is `Holds (SpecSb_subst_abs_no_incr.prop_SinglePreserve x.e)`.
- `Pf x` is `Holds (SpecSf.prop_SinglePreserve x.e)`.
- `b` is `member` from `Pred.lean` (imported verbatim; do not edit).

Results:
1. **BS (`bug_sound`)**: PROVED.
2. **FC (`fix_correct`)**: PROVED (via `SpecSf.prop_SinglePreserve_holds`).
3. **FS (`fix_sound_refuted`)**: REFUTED (smallest witness, size 5).
4. **FS quantified**:
   - `P` factors through `alpha o := o.map (getTyp [])` (`single_factors`, `P_iff_Pf_of_alpha_eq`),
     and `alpha` agrees on the pure structural safe subset `isSafe` (`alpha_eq_of_isSafe`).
   - No factoring projection agrees on all of `¬member` (`no_factoring_projection_on_not_member`),
     because `member` is partial (`B \ b ≠ ∅`).
   - Footprint decomposition `b ⊆ B ⊆ F` (`footprint_B_in_F`, `footprint_b_in_F`) with witnesses for
     both parts of `F \ b`: predicate incompleteness `B \ b` (`incompleteness_witness`, size 8) and
     collateral change `F \ B` (`collateral_witness`, size 5).
   - Pure-input sufficient footprint on all terms (`Sb_pstep_eq_Sf_pstep_of_flatVars`), pure-input
     exact footprint `agreeFlat` on terms with no redex inside a redex body
     (`Sb_pstep_eq_Sf_pstep_iff_agreeFlat`, `footprint_flat_sound`, `footprint_flat_exact`), and a
     double-bug cancellation witness (`double_bug_cancel_witness`, size 8) showing why nested
     redexes defeat compositional structural footprints.
-/

namespace STLC.Claims.subst_abs_no_incr
open STLC Typ Expr STLC.SpecLib Etna

/-! ## 1. Basic `Sb` / `Sf` bridges and `hasRedex` -/

private theorem Sb_shiftGo_eq_Sf (d c : Int) (e : Expr) :
    STLC.Sb_subst_abs_no_incr.shiftGo d c e = STLC.Sf.shiftGo d c e := by
  induction e generalizing c with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t body ih => simp only [STLC.Sb_subst_abs_no_incr.shiftGo, STLC.Sf.shiftGo, ih]
  | App f a ih1 ih2 => simp only [STLC.Sb_subst_abs_no_incr.shiftGo, STLC.Sf.shiftGo, ih1, ih2]

private theorem Sb_shift_eq_Sf (d : Int) (e : Expr) :
    STLC.Sb_subst_abs_no_incr.shift d e = STLC.Sf.shift d e :=
  Sb_shiftGo_eq_Sf d 0 e

private theorem Sb_fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    STLC.Sb_subst_abs_no_incr.fromMaybe (Abs t e) (STLC.Sb_subst_abs_no_incr.pstep (Abs t e)) =
      Abs t (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)) := by
  simp only [STLC.Sb_subst_abs_no_incr.pstep, Option.bind_eq_bind]
  cases STLC.Sb_subst_abs_no_incr.pstep e <;> rfl

private theorem Sb_fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    STLC.Sb_subst_abs_no_incr.fromMaybe (App e1 e2) (STLC.Sb_subst_abs_no_incr.pstep (App e1 e2)) =
      App (STLC.Sb_subst_abs_no_incr.fromMaybe e1 (STLC.Sb_subst_abs_no_incr.pstep e1))
          (STLC.Sb_subst_abs_no_incr.fromMaybe e2 (STLC.Sb_subst_abs_no_incr.pstep e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [STLC.Sb_subst_abs_no_incr.pstep]
    cases STLC.Sb_subst_abs_no_incr.pstep e2 <;> rfl
  | EBool b =>
    simp only [STLC.Sb_subst_abs_no_incr.pstep]
    cases STLC.Sb_subst_abs_no_incr.pstep e2 <;> rfl
  | App f a =>
    simp only [STLC.Sb_subst_abs_no_incr.pstep]
    cases STLC.Sb_subst_abs_no_incr.pstep (App f a) <;>
      cases STLC.Sb_subst_abs_no_incr.pstep e2 <;> rfl

private theorem Sb_pstep_eq_none_iff_hasRedex (e : Expr) :
    STLC.Sb_subst_abs_no_incr.pstep e = none ↔ hasRedex e = false := by
  induction e with
  | Var _ => simp [STLC.Sb_subst_abs_no_incr.pstep, hasRedex]
  | EBool _ => simp [STLC.Sb_subst_abs_no_incr.pstep, hasRedex]
  | Abs t body ih =>
    simp only [STLC.Sb_subst_abs_no_incr.pstep, hasRedex, Option.bind_eq_bind]
    cases h : STLC.Sb_subst_abs_no_incr.pstep body with
    | none => simp [← ih, h]
    | some _ => simp [← ih, h]
  | App f a ih1 ih2 =>
    cases f with
    | Abs t b => simp [STLC.Sb_subst_abs_no_incr.pstep, hasRedex]
    | Var n =>
      simp only [STLC.Sb_subst_abs_no_incr.pstep, hasRedex] at ih2 ⊢
      cases h2 : STLC.Sb_subst_abs_no_incr.pstep a <;> simp [← ih2, h2]
    | EBool b =>
      simp only [STLC.Sb_subst_abs_no_incr.pstep, hasRedex] at ih2 ⊢
      cases h2 : STLC.Sb_subst_abs_no_incr.pstep a <;> simp [← ih2, h2]
    | App g c =>
      simp only [STLC.Sb_subst_abs_no_incr.pstep, hasRedex] at ih1 ih2 ⊢
      cases h1 : STLC.Sb_subst_abs_no_incr.pstep (App g c) <;>
        cases h2 : STLC.Sb_subst_abs_no_incr.pstep a <;>
        simp [← ih1, ← ih2, h1, h2]

private theorem Sb_fromMaybe_pstep_of_hasRedex_false {e : Expr} (h : hasRedex e = false) :
    STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e) = e := by
  rw [(Sb_pstep_eq_none_iff_hasRedex e).mpr h]; rfl

/-! ## 2. Structural preservation: `hasVar`, `flatVars`, `substClean`, `bodyPreserved`, `isSafe` -/

private theorem shiftGo_of_hasVar_false {e : Expr} (h : hasVar e = false) (d c : Int) :
    STLC.Sf.shiftGo d c e = e := by
  induction e generalizing c with
  | Var _ => simp [hasVar] at h
  | EBool _ => rfl
  | Abs _ body ih => simp only [STLC.Sf.shiftGo, ih h]
  | App f a ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp only [STLC.Sf.shiftGo, ih1 h.1, ih2 h.2]

private theorem Sb_subst_of_hasVar_false {e : Expr} (h : hasVar e = false) (n : Nat) (s : Expr) :
    STLC.Sb_subst_abs_no_incr.subst n s e = e := by
  induction e generalizing s with
  | Var _ => simp [hasVar] at h
  | EBool _ => rfl
  | Abs _ body ih => simp only [STLC.Sb_subst_abs_no_incr.subst, ih h]
  | App f a ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp only [STLC.Sb_subst_abs_no_incr.subst, ih1 h.1, ih2 h.2]

private theorem getTyp_of_hasVar_false {e : Expr} (h : hasVar e = false) (ctx1 ctx2 : Ctx) :
    getTyp ctx1 e = getTyp ctx2 e := by
  induction e generalizing ctx1 ctx2 with
  | Var _ => simp [hasVar] at h
  | EBool _ => rfl
  | Abs t body ih => simp only [getTyp_abs, ih h (t :: ctx1) (t :: ctx2)]
  | App f a ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp only [getTyp_app, ih1 h.1 ctx1 ctx2, ih2 h.2 ctx1 ctx2]

private theorem substClean_of_hasVar_false {e : Expr} (h : hasVar e = false)
    (tArg : Typ) (d : Nat) (tOuter tInner : Typ) :
    substClean tArg d tOuter tInner e = true := by
  induction e generalizing d tOuter tInner with
  | Var _ => simp [hasVar] at h
  | EBool _ => rfl
  | Abs _ body ih => simp only [substClean]; exact ih h _ _ _
  | App f a ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp only [substClean, ih1 h.1, ih2 h.2, Bool.and_self]

private theorem hasVar_and_getTyp_fromMaybe_Sb_pstep {e : Expr} (hv : hasVar e = false) :
    hasVar (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)) = false ∧
      ∀ ctx T, getTyp ctx e = some T →
        getTyp ctx (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)) = some T := by
  induction e with
  | Var _ => simp [hasVar] at hv
  | EBool _ => exact ⟨rfl, fun _ _ h => h⟩
  | Abs t body ih =>
    obtain ⟨ihv, iht⟩ := ih hv
    refine ⟨?_, ?_⟩
    · rw [Sb_fromMaybe_pstep_abs]; exact ihv
    · intro ctx T h
      obtain ⟨U, rfl, hbody⟩ := getTyp_abs_some h
      rw [Sb_fromMaybe_pstep_abs, getTyp_abs, iht (t :: ctx) U hbody]
      rfl
  | App f a ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at hv
    obtain ⟨ihv1, iht1⟩ := ih1 hv.1
    obtain ⟨ihv2, iht2⟩ := ih2 hv.2
    cases f with
    | Abs t b =>
      have hbv : hasVar (STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b)) = false := by
        rw [Sb_fromMaybe_pstep_abs] at ihv1; exact ihv1
      have hstep :
          STLC.Sb_subst_abs_no_incr.fromMaybe (App (Abs t b) a)
            (STLC.Sb_subst_abs_no_incr.pstep (App (Abs t b) a)) =
          STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b) := by
        change STLC.Sb_subst_abs_no_incr.substTop
            (STLC.Sb_subst_abs_no_incr.fromMaybe a (STLC.Sb_subst_abs_no_incr.pstep a))
            (STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b)) = _
        unfold STLC.Sb_subst_abs_no_incr.substTop
        rw [Sb_shift_eq_Sf, Sb_subst_of_hasVar_false hbv, STLC.Sf.shift,
          shiftGo_of_hasVar_false hbv]
      refine ⟨?_, ?_⟩
      · rw [hstep]; exact hbv
      · intro ctx T h
        rw [hstep]
        obtain ⟨A, hf, _⟩ := getTyp_app_some h
        obtain ⟨U, hfun, _⟩ := getTyp_abs_some hf
        injection hfun with ht hu; subst hu
        have hf' := iht1 ctx (TFun A T) hf
        rw [Sb_fromMaybe_pstep_abs] at hf'
        obtain ⟨U', hfun', hb'⟩ := getTyp_abs_some hf'
        injection hfun' with _ hu'; subst hu'
        rw [getTyp_of_hasVar_false hbv ctx (t :: ctx)]
        exact hb'
    | Var _ => simp [hasVar] at hv
    | EBool _ =>
      refine ⟨?_, ?_⟩
      · rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp [hasVar, ihv1, ihv2]
      · intro ctx T h
        obtain ⟨A, hf, ha⟩ := getTyp_app_some h
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact getTyp_app_of_eq (iht1 ctx _ hf) (iht2 ctx _ ha)
    | App _ _ =>
      refine ⟨?_, ?_⟩
      · rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp [hasVar, ihv1, ihv2]
      · intro ctx T h
        obtain ⟨A, hf, ha⟩ := getTyp_app_some h
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact getTyp_app_of_eq (iht1 ctx _ hf) (iht2 ctx _ ha)

private def noVarUnderAbs : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ body => !hasVar body
  | App f a => noVarUnderAbs f && noVarUnderAbs a

private theorem noVarUnderAbs_shiftGo {e : Expr} (h : noVarUnderAbs e = true) (d c : Int) :
    noVarUnderAbs (STLC.Sf.shiftGo d c e) = true := by
  induction e generalizing c with
  | Var _ => simp only [STLC.Sf.shiftGo]; split <;> rfl
  | EBool _ => rfl
  | Abs t body _ =>
    simp only [noVarUnderAbs, Bool.not_eq_true'] at h
    simp only [STLC.Sf.shiftGo, noVarUnderAbs, Bool.not_eq_true']
    rw [shiftGo_of_hasVar_false h]; exact h
  | App f a ih1 ih2 =>
    simp only [noVarUnderAbs, Bool.and_eq_true] at h
    simp only [STLC.Sf.shiftGo, noVarUnderAbs, Bool.and_eq_true]
    exact ⟨ih1 h.1 c, ih2 h.2 c⟩

private theorem noVarUnderAbs_Sb_subst {e s : Expr}
    (he : noVarUnderAbs e = true) (hs : noVarUnderAbs s = true) (n : Nat) :
    noVarUnderAbs (STLC.Sb_subst_abs_no_incr.subst n s e) = true := by
  induction e generalizing s with
  | Var _ =>
    simp only [STLC.Sb_subst_abs_no_incr.subst]
    split
    · exact hs
    · rfl
  | EBool _ => rfl
  | Abs t body _ =>
    simp only [noVarUnderAbs, Bool.not_eq_true'] at he
    simp only [STLC.Sb_subst_abs_no_incr.subst, noVarUnderAbs, Bool.not_eq_true']
    rw [Sb_subst_of_hasVar_false he]; exact he
  | App f a ih1 ih2 =>
    simp only [noVarUnderAbs, Bool.and_eq_true] at he
    simp only [STLC.Sb_subst_abs_no_incr.subst, noVarUnderAbs, Bool.and_eq_true]
    exact ⟨ih1 he.1 hs, ih2 he.2 hs⟩

private theorem substClean_of_noVarUnderAbs {e : Expr} (h : noVarUnderAbs e = true)
    (tArg : Typ) :
    substClean tArg 0 tArg tArg e = true := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t body _ =>
    simp only [noVarUnderAbs, Bool.not_eq_true'] at h
    simp only [substClean]
    exact substClean_of_hasVar_false h tArg 1 t t
  | App f a ih1 ih2 =>
    simp only [noVarUnderAbs, Bool.and_eq_true] at h
    simp only [substClean, ih1 h.1, ih2 h.2, Bool.and_self]

/-- Context invariant linking `D` to the outermost/innermost binder types tracked by `substClean`
and `bodyFail`. -/
private def CtxMatch (D : Ctx) (tOuter tInner : Typ) : Prop :=
  (D ≠ [] → D[0]? = some tInner) ∧ (D ≠ [] → D[D.length - 1]? = some tOuter)

private theorem CtxMatch_nil (t : Typ) : CtxMatch [] t t :=
  ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

private theorem CtxMatch_cons {D : Ctx} {tOuter tInner : Typ}
    (h : CtxMatch D tOuter tInner) (t : Typ) :
    CtxMatch (t :: D) (if D.length == 0 then t else tOuter) t := by
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  cases D with
  | nil => rfl
  | cons d D' =>
    have hne : d :: D' ≠ [] := List.cons_ne_nil d D'
    have h2 := h.2 hne
    have hbe : ((d :: D').length == 0) = false := beq_false_of_ne (by simp)
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    simpa [List.length_cons] using h2

private theorem length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-- Generalized typing preservation for `substClean` under `D.length` lambdas. -/
private theorem getTyp_subst_shift_of_substClean
    {D G : Ctx} {tArg tOuter tInner : Typ} {s' e : Expr}
    (hcm : CtxMatch D tOuter tInner)
    (hclean : substClean tArg D.length tOuter tInner e = true)
    (hs : (NoOcc D.length s' ∧ getTyp (D ++ tArg :: G) s' = some tArg) ∨ hasVar0 e = false) :
    getTyp (D ++ G)
        (STLC.Sf.shiftGo (-1) (D.length : Int) (STLC.Sb_subst_abs_no_incr.subst 0 s' e)) =
      getTyp (D ++ tArg :: G) e := by
  induction e generalizing D tOuter tInner s' with
  | Var m =>
    simp only [STLC.Sb_subst_abs_no_incr.subst]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ite_true]
      rcases hs with ⟨hno, hst⟩ | hv0
      · rw [STLC.Sf.getTyp_shiftGo_neg_eq D G tArg hno, hst, getTyp_var]
        cases D with
        | nil => rfl
        | cons d D' =>
          have hne : d :: D' ≠ [] := List.cons_ne_nil d D'
          have hd0 : (d :: D')[0]? = some tInner := hcm.1 hne
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hd0
          simp only [substClean, List.length_cons] at hclean
          have hbe : (D'.length + 1 == 0) = false := beq_false_of_ne (by omega)
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at hclean
          subst hd0; subst hclean
          rfl
      · simp [hasVar0] at hv0
    · simp only [hm0, ↓reduceIte, STLC.Sf.shiftGo, Int.toNat_natCast]
      split
      · rename_i hlt
        simp only [getTyp_var, List.getElem?_append_left hlt]
      · rename_i hge
        have hle : D.length ≤ m := Nat.le_of_not_lt hge
        have hidx : ((m : Int) + (-1)).toNat = m - 1 := by omega
        rw [hidx]
        by_cases hmd : m = D.length
        · subst hmd
          have hne : D ≠ [] := by intro hd; subst hd; exact hm0 rfl
          have hpos : 0 < D.length := length_pos_of_ne_nil hne
          simp only [substClean] at hclean
          have hb0 : (D.length == 0) = false := beq_false_of_ne (by omega)
          simp only [hb0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at hclean
          simp only [getTyp_var]
          rw [List.getElem?_append_left (by omega), hcm.2 hne, hclean,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        · have hgt : D.length < m := by omega
          simp only [getTyp_var]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have hsub : m - D.length = (m - 1 - D.length) + 1 := by omega
          rw [hsub]
          rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.shiftGo, getTyp_abs]
    have hlen : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]; omega
    rw [hlen, Sb_shift_eq_Sf]
    have hcm' := CtxMatch_cons hcm t
    have hclean' : substClean tArg (t :: D).length
        (if D.length == 0 then t else tOuter) t body = true := by
      simpa [substClean, List.length_cons] using hclean
    have hs' : (NoOcc (t :: D).length (STLC.Sf.shift 1 s') ∧
        getTyp ((t :: D) ++ tArg :: G) (STLC.Sf.shift 1 s') = some tArg) ∨
        hasVar0 body = false := by
      rcases hs with ⟨hno, hst⟩ | hv0
      · left
        refine ⟨STLC.Sf.noOcc_shiftGo_one_of_le s' (Nat.zero_le D.length) hno, ?_⟩
        simpa [List.cons_append] using (STLC.Sf.getTyp_shift_one_eq (D ++ tArg :: G) t s').trans hst
      · right; exact hv0
    exact congrArg (Option.map (TFun t)) (ih hcm' hclean' hs')
  | App f a ih1 ih2 =>
    simp only [substClean, Bool.and_eq_true] at hclean
    simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.shiftGo, getTyp_app]
    have hsf : (NoOcc D.length s' ∧ getTyp (D ++ tArg :: G) s' = some tArg) ∨ hasVar0 f = false := by
      rcases hs with h | hv0
      · exact Or.inl h
      · simp only [hasVar0, Bool.or_eq_false_iff] at hv0; exact Or.inr hv0.1
    have hsa : (NoOcc D.length s' ∧ getTyp (D ++ tArg :: G) s' = some tArg) ∨ hasVar0 a = false := by
      rcases hs with h | hv0
      · exact Or.inl h
      · simp only [hasVar0, Bool.or_eq_false_iff] at hv0; exact Or.inr hv0.2
    rw [ih1 hcm hclean.1 hsf, ih2 hcm hclean.2 hsa]

private theorem getTyp_Sb_substTop_of_substClean {G : Ctx} {tArg T : Typ} {e1 e2 : Expr}
    (hclean : substClean tArg 0 tArg tArg e1 = true)
    (he1 : getTyp (tArg :: G) e1 = some T)
    (he2 : getTyp G e2 = some tArg) :
    getTyp G (STLC.Sb_subst_abs_no_incr.substTop e2 e1) = some T := by
  unfold STLC.Sb_subst_abs_no_incr.substTop
  rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf, STLC.Sf.shift]
  have h := getTyp_subst_shift_of_substClean (D := []) (G := G) (tArg := tArg)
    (tOuter := tArg) (tInner := tArg) (s' := STLC.Sf.shift 1 e2) (e := e1)
    (CtxMatch_nil tArg) hclean
    (Or.inl ⟨STLC.Sf.noOcc_shiftGo_one_cut e2 0, STLC.Sf.getTyp_shift_one he2⟩)
  simpa [he1] using h

private theorem noVarUnderAbs_and_getTyp_of_flatVars :
    ∀ e : Expr, flatVars e = true →
      noVarUnderAbs (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)) = true ∧
        ∀ ctx T, getTyp ctx e = some T →
          getTyp ctx (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)) = some T
  | Var _, _ => ⟨rfl, fun _ _ h => h⟩
  | EBool _, _ => ⟨rfl, fun _ _ h => h⟩
  | Abs t body, hf => by
    simp only [flatVars, Bool.not_eq_true'] at hf
    obtain ⟨hbv, hbt⟩ := hasVar_and_getTyp_fromMaybe_Sb_pstep hf
    refine ⟨?_, ?_⟩
    · rw [Sb_fromMaybe_pstep_abs]; simp [noVarUnderAbs, hbv]
    · intro ctx T h
      obtain ⟨U, rfl, hb⟩ := getTyp_abs_some h
      rw [Sb_fromMaybe_pstep_abs, getTyp_abs, hbt (t :: ctx) U hb]
      rfl
  | App (Abs t b) a, hf => by
    simp only [flatVars, Bool.and_eq_true] at hf
    obtain ⟨hbn, hbt⟩ := noVarUnderAbs_and_getTyp_of_flatVars b hf.1
    obtain ⟨han, hat⟩ := noVarUnderAbs_and_getTyp_of_flatVars a hf.2
    have hstep :
        STLC.Sb_subst_abs_no_incr.fromMaybe (App (Abs t b) a)
          (STLC.Sb_subst_abs_no_incr.pstep (App (Abs t b) a)) =
        STLC.Sb_subst_abs_no_incr.substTop
          (STLC.Sb_subst_abs_no_incr.fromMaybe a (STLC.Sb_subst_abs_no_incr.pstep a))
          (STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b)) := rfl
    rw [hstep]
    refine ⟨?_, ?_⟩
    · unfold STLC.Sb_subst_abs_no_incr.substTop
      rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf, STLC.Sf.shift, STLC.Sf.shift]
      exact noVarUnderAbs_shiftGo
        (noVarUnderAbs_Sb_subst hbn (noVarUnderAbs_shiftGo han 1 0) 0) (-1) 0
    · intro ctx T h
      obtain ⟨A, hf', ha'⟩ := getTyp_app_some h
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some hf'
      injection hfun with ht hu; subst ht; subst hu
      exact getTyp_Sb_substTop_of_substClean (substClean_of_noVarUnderAbs hbn A)
        (hbt (A :: ctx) T hb) (hat ctx A ha')
  | App (Var n) a, hf => by
    simp only [flatVars, Bool.true_and] at hf
    obtain ⟨h2n, h2t⟩ := noVarUnderAbs_and_getTyp_of_flatVars a hf
    refine ⟨?_, ?_⟩
    · rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simpa [noVarUnderAbs, STLC.Sb_subst_abs_no_incr.pstep, STLC.Sb_subst_abs_no_incr.fromMaybe] using h2n
    · intro ctx T h
      obtain ⟨A, hf', ha'⟩ := getTyp_app_some h
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq hf' (h2t ctx _ ha')
  | App (EBool c) a, hf => by
    simp only [flatVars, Bool.true_and] at hf
    obtain ⟨h2n, h2t⟩ := noVarUnderAbs_and_getTyp_of_flatVars a hf
    refine ⟨?_, ?_⟩
    · rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simpa [noVarUnderAbs, STLC.Sb_subst_abs_no_incr.pstep, STLC.Sb_subst_abs_no_incr.fromMaybe] using h2n
    · intro ctx T h
      obtain ⟨A, hf', ha'⟩ := getTyp_app_some h
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq hf' (h2t ctx _ ha')
  | App (App g c) a, hf => by
    have hfl : flatVars (App g c) = true ∧ flatVars a = true := by
      simpa only [flatVars, Bool.and_eq_true] using hf
    obtain ⟨h1n, h1t⟩ := noVarUnderAbs_and_getTyp_of_flatVars (App g c) hfl.1
    obtain ⟨h2n, h2t⟩ := noVarUnderAbs_and_getTyp_of_flatVars a hfl.2
    refine ⟨?_, ?_⟩
    · rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp [noVarUnderAbs, h1n, h2n]
    · intro ctx T h
      obtain ⟨A, hf', ha'⟩ := getTyp_app_some h
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (h1t ctx _ hf') (h2t ctx _ ha')

private theorem getTyp_fromMaybe_Sb_pstep_of_isSafe :
    ∀ e : Expr, isSafe e = true →
      ∀ ctx T, getTyp ctx e = some T →
        getTyp ctx (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)) = some T
  | Var _, _, _, _, h => h
  | EBool _, _, _, _, h => h
  | Abs t body, hs, ctx, T, h => by
    obtain ⟨U, rfl, hb⟩ := getTyp_abs_some h
    rw [Sb_fromMaybe_pstep_abs, getTyp_abs,
      getTyp_fromMaybe_Sb_pstep_of_isSafe body hs (t :: ctx) U hb]
    rfl
  | App (Abs tArg e1) e2, hs, ctx, T, h => by
    obtain ⟨A, hf, ha⟩ := getTyp_app_some h
    obtain ⟨U, hfun, he1⟩ := getTyp_abs_some hf
    injection hfun with ht hu; subst hu
    have hstep :
        STLC.Sb_subst_abs_no_incr.fromMaybe (App (Abs tArg e1) e2)
          (STLC.Sb_subst_abs_no_incr.pstep (App (Abs tArg e1) e2)) =
        STLC.Sb_subst_abs_no_incr.substTop
          (STLC.Sb_subst_abs_no_incr.fromMaybe e2 (STLC.Sb_subst_abs_no_incr.pstep e2))
          (STLC.Sb_subst_abs_no_incr.fromMaybe e1 (STLC.Sb_subst_abs_no_incr.pstep e1)) := rfl
    rw [hstep]
    simp only [isSafe, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hs
    rcases hs with (hv | ⟨hfl, hs2⟩) | ⟨⟨hnr, hcl⟩, hs2⟩
    · obtain ⟨hv1', ht1'⟩ := hasVar_and_getTyp_fromMaybe_Sb_pstep hv
      unfold STLC.Sb_subst_abs_no_incr.substTop
      rw [Sb_shift_eq_Sf, Sb_subst_of_hasVar_false hv1', STLC.Sf.shift,
        shiftGo_of_hasVar_false hv1', getTyp_of_hasVar_false hv1' ctx (tArg :: ctx)]
      exact ht1' (tArg :: ctx) T he1
    · obtain ⟨hn1', ht1'⟩ := noVarUnderAbs_and_getTyp_of_flatVars e1 hfl
      subst ht
      have ht2' := getTyp_fromMaybe_Sb_pstep_of_isSafe e2 hs2 ctx A ha
      exact getTyp_Sb_substTop_of_substClean (substClean_of_noVarUnderAbs hn1' A)
        (ht1' (A :: ctx) T he1) ht2'
    · rw [Sb_fromMaybe_pstep_of_hasRedex_false hnr]
      subst ht
      have ht2' := getTyp_fromMaybe_Sb_pstep_of_isSafe e2 hs2 ctx A ha
      exact getTyp_Sb_substTop_of_substClean hcl he1 ht2'
  | App (Var _) a, hs, ctx, T, h => by
    simp only [isSafe, Bool.true_and] at hs
    obtain ⟨A, hf, ha⟩ := getTyp_app_some h
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    exact getTyp_app_of_eq hf (getTyp_fromMaybe_Sb_pstep_of_isSafe a hs ctx _ ha)
  | App (EBool _) a, hs, ctx, T, h => by
    simp only [isSafe, Bool.true_and] at hs
    obtain ⟨A, hf, ha⟩ := getTyp_app_some h
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    exact getTyp_app_of_eq hf (getTyp_fromMaybe_Sb_pstep_of_isSafe a hs ctx _ ha)
  | App (App g c) a, hs, ctx, T, h => by
    have hsp : isSafe (App g c) = true ∧ isSafe a = true := by
      simpa only [isSafe, Bool.and_eq_true] using hs
    obtain ⟨A, hf, ha⟩ := getTyp_app_some h
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    exact getTyp_app_of_eq
      (getTyp_fromMaybe_Sb_pstep_of_isSafe (App g c) hsp.1 ctx _ hf)
      (getTyp_fromMaybe_Sb_pstep_of_isSafe a hsp.2 ctx _ ha)

private theorem getTyp_subst_shift_of_bodyPreserved
    {D G : Ctx} {tArg tOuter tInner T : Typ} {argSafe : Bool} {s' e : Expr}
    (hcm : CtxMatch D tOuter tInner)
    (hno : NoOcc D.length s')
    (hsafe : argSafe = true → getTyp (D ++ tArg :: G) s' = some tArg)
    (hbp : bodyPreserved tArg argSafe D.length tOuter tInner e = true)
    (he : getTyp (D ++ tArg :: G) e = some T) :
    getTyp (D ++ G)
        (STLC.Sf.shiftGo (-1) (D.length : Int)
          (STLC.Sb_subst_abs_no_incr.subst 0 s'
            (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)))) =
      some T := by
  simp only [bodyPreserved, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbp
  rcases hbp with hv | ⟨⟨hnr, hcl⟩, harg⟩
  · obtain ⟨hv', ht'⟩ := hasVar_and_getTyp_fromMaybe_Sb_pstep hv
    rw [Sb_subst_of_hasVar_false hv', shiftGo_of_hasVar_false hv',
      getTyp_of_hasVar_false hv' (D ++ G) (D ++ tArg :: G)]
    exact ht' (D ++ tArg :: G) T he
  · rw [Sb_fromMaybe_pstep_of_hasRedex_false hnr]
    have hs : (NoOcc D.length s' ∧ getTyp (D ++ tArg :: G) s' = some tArg) ∨ hasVar0 e = false := by
      rcases harg with ha | hv0
      · exact Or.inl ⟨hno, hsafe ha⟩
      · exact Or.inr hv0
    rw [getTyp_subst_shift_of_substClean hcm hcl hs, he]

/-! ## 3. Failure levels, `bodyFail`/`exprFail` soundness, and Claim 1: BS (`bug_sound`) -/

private theorem FailLevel.beq_eq_true_iff (a b : FailLevel) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> (simp [BEq.beq]; try rfl)

private theorem FailLevel.bne_eq_true_iff (a b : FailLevel) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> (simp [bne, BEq.beq]; try rfl)

private def FailLevel.Holds (fl : FailLevel) (orig : Typ) (res : Option Typ) : Prop :=
  match fl with
  | .unknown => True
  | .wrongType => res ≠ some orig
  | .wrongRet =>
      res ≠ some orig ∧ ∀ A B, orig = TFun A B → ∀ A', res ≠ some (TFun A' B)
  | .illTyped => res = none

private theorem FailLevel.ne_some_of_ne_unknown {fl : FailLevel} {orig : Typ} {res : Option Typ}
    (hne : fl ≠ .unknown) (hh : fl.Holds orig res) : res ≠ some orig := by
  cases fl with
  | unknown => exact absurd rfl hne
  | wrongType => exact hh
  | wrongRet => exact hh.1
  | illTyped => rw [hh]; simp

private theorem FailLevel.Holds_abs {fl : FailLevel} {t U : Typ} {res : Option Typ} :
    fl.Holds U res →
    FailLevel.Holds
      (match fl with | .illTyped => .illTyped | .unknown => .unknown | _ => .wrongRet)
      (TFun t U) (res.map (TFun t)) := by
  intro hh
  cases fl with
  | unknown => trivial
  | illTyped => simp only [FailLevel.Holds] at hh ⊢; rw [hh]; rfl
  | wrongType =>
    refine ⟨?_, ?_⟩
    · intro h
      cases res with
      | none => simp at h
      | some V => simp at h; exact hh (congrArg some h)
    · intro A B hfun A' h
      injection hfun with _ hu; subst hu
      cases res with
      | none => simp at h
      | some V => simp at h; exact hh (congrArg some h.2)
  | wrongRet =>
    refine ⟨?_, ?_⟩
    · intro h
      cases res with
      | none => simp at h
      | some V => simp at h; exact hh.1 (congrArg some h)
    · intro A B hfun A' h
      injection hfun with _ hu; subst hu
      cases res with
      | none => simp at h
      | some V => simp at h; exact hh.1 (congrArg some h.2)

private def typSize : Typ → Nat
  | TBool => 1
  | TFun a b => 1 + typSize a + typSize b

private theorem appT_swap_none {A B C : Typ} (h : A = TFun B C) :
    appT (some B) (some A) = none := by
  cases B with
  | TBool => rfl
  | TFun b1 b2 =>
    simp only [appT]
    split
    · rename_i heq
      subst heq
      have hs1 : typSize b1 = typSize (TFun (TFun b1 b2) C) := congrArg typSize h
      simp only [typSize] at hs1
      omega
    · rfl

private theorem appT_none_right (o : Option Typ) : appT o none = none := by
  cases o with
  | none => rfl
  | some t => cases t <;> rfl

private theorem appT_ne_some_of_wrongRet {A T : Typ} {rf ra : Option Typ}
    (hf : FailLevel.wrongRet.Holds (TFun A T) rf) :
    appT rf ra ≠ some T := by
  intro h
  cases rf with
  | none => simp [appT] at h
  | some tf =>
    cases tf with
    | TBool => simp [appT] at h
    | TFun a' b' =>
      cases ra with
      | none => simp [appT] at h
      | some ta =>
        simp only [appT] at h
        split at h
        · injection h with hb; subst hb
          exact hf.2 A b' rfl a' rfl
        · contradiction

private theorem appT_none_of_arg_ne {A T : Typ} {ra : Option Typ} (h : ra ≠ some A) :
    appT (some (TFun A T)) ra = none := by
  cases ra with
  | none => rfl
  | some ta =>
    simp only [appT]
    split
    · rename_i heq; subst heq; exact absurd rfl h
    · rfl

private theorem appT_ne_some_of_fun_ne {A T : Typ} {rf : Option Typ}
    (h : rf ≠ some (TFun A T)) :
    appT rf (some A) ≠ some T := by
  intro heq
  cases rf with
  | none => simp [appT] at heq
  | some tf =>
    cases tf with
    | TBool => simp [appT] at heq
    | TFun a' b' =>
      simp only [appT] at heq
      split at heq
      · rename_i ha; subst ha
        injection heq with hb; subst hb
        exact h rfl
      · contradiction

/-- Shared proof of the non-redex `App f a` case in `bodyFail_sound`. -/
private theorem bodyFail_sound_app_nonabs
    {D G : Ctx} {tArg tOuter tInner T : Typ} {argSafe : Bool} {argFail : FailLevel}
    {s' f a : Expr}
    (hnonabs : ∀ t b, f ≠ Abs t b)
    (hcm : CtxMatch D tOuter tInner)
    (hno : NoOcc D.length s')
    (hsafe : argSafe = true → getTyp (D ++ tArg :: G) s' = some tArg)
    (he : getTyp (D ++ tArg :: G) (App f a) = some T)
    (hihf : ∀ A, getTyp (D ++ tArg :: G) f = some (TFun A T) →
      (bodyFail tArg argSafe argFail D.length tOuter tInner f).Holds (TFun A T)
        (getTyp (D ++ G)
          (STLC.Sf.shiftGo (-1) (D.length : Int)
            (STLC.Sb_subst_abs_no_incr.subst 0 s'
              (STLC.Sb_subst_abs_no_incr.fromMaybe f (STLC.Sb_subst_abs_no_incr.pstep f))))))
    (hiha : ∀ A, getTyp (D ++ tArg :: G) a = some A →
      (bodyFail tArg argSafe argFail D.length tOuter tInner a).Holds A
        (getTyp (D ++ G)
          (STLC.Sf.shiftGo (-1) (D.length : Int)
            (STLC.Sb_subst_abs_no_incr.subst 0 s'
              (STLC.Sb_subst_abs_no_incr.fromMaybe a (STLC.Sb_subst_abs_no_incr.pstep a)))))) :
    (bodyFail tArg argSafe argFail D.length tOuter tInner (App f a)).Holds T
      (getTyp (D ++ G)
        (STLC.Sf.shiftGo (-1) (D.length : Int)
          (STLC.Sb_subst_abs_no_incr.subst 0 s'
            (STLC.Sb_subst_abs_no_incr.fromMaybe (App f a)
              (STLC.Sb_subst_abs_no_incr.pstep (App f a)))))) := by
  obtain ⟨A, hf, ha⟩ := getTyp_app_some he
  rw [Sb_fromMaybe_pstep_app_nonabs hnonabs]
  simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.shiftGo, getTyp_app]
  have hrf_ih := hihf A hf
  have hra_ih := hiha A ha
  have hbf : bodyFail tArg argSafe argFail D.length tOuter tInner (App f a) =
      let fs := bodyFail tArg argSafe argFail D.length tOuter tInner f
      let as_ := bodyFail tArg argSafe argFail D.length tOuter tInner a
      if fs == .illTyped || as_ == .illTyped then .illTyped
      else if D.length > 0 && f == Var 0 && argSafe && tArg == TBool then .illTyped
      else if D.length > 0 && f == Var D.length && tOuter == TBool then .illTyped
      else if D.length == 1 && argSafe &&
          ((f == Var 1 && a == Var 0) || (f == Var 0 && a == Var 1)) then .illTyped
      else if fs == .wrongRet then .wrongType
      else if as_ != .unknown && bodyPreserved tArg argSafe D.length tOuter tInner f then .illTyped
      else if fs != .unknown && bodyPreserved tArg argSafe D.length tOuter tInner a then .wrongType
      else .unknown := by
    cases f with
    | Abs t b => exact absurd rfl (hnonabs t b)
    | Var _ => rfl
    | EBool _ => rfl
    | App _ _ => rfl
  rw [hbf]
  dsimp only
  split
  · rename_i hc
    simp only [Bool.or_eq_true, FailLevel.beq_eq_true_iff] at hc
    rcases hc with hfs | has
    · rw [hfs] at hrf_ih; simp only [FailLevel.Holds] at hrf_ih ⊢; rw [hrf_ih]; rfl
    · rw [has] at hra_ih; simp only [FailLevel.Holds] at hra_ih ⊢; rw [hra_ih]; exact appT_none_right _
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨_, hf0⟩, has⟩, htb⟩ := hc
      subst hf0; subst htb
      have hrf : getTyp (D ++ G)
          (STLC.Sf.shiftGo (-1) (D.length : Int)
            (STLC.Sb_subst_abs_no_incr.subst 0 s'
              (STLC.Sb_subst_abs_no_incr.fromMaybe (Var 0)
                (STLC.Sb_subst_abs_no_incr.pstep (Var 0))))) = some TBool := by
        change getTyp (D ++ G) (STLC.Sf.shiftGo (-1) (D.length : Int) s') = some TBool
        rw [STLC.Sf.getTyp_shiftGo_neg_eq D G TBool hno, hsafe has]
      simp only [FailLevel.Holds, hrf, appT]
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨hdpos, hfd⟩, htb⟩ := hc
        subst hfd; subst htb
        have hne : D ≠ [] := fun h => by simp [h] at hdpos
        have hd0 : D.length ≠ 0 := by omega
        have hrf : getTyp (D ++ G)
            (STLC.Sf.shiftGo (-1) (D.length : Int)
              (STLC.Sb_subst_abs_no_incr.subst 0 s'
                (STLC.Sb_subst_abs_no_incr.fromMaybe (Var D.length)
                  (STLC.Sb_subst_abs_no_incr.pstep (Var D.length))))) = some TBool := by
          have hfm : STLC.Sb_subst_abs_no_incr.fromMaybe (Var D.length)
              (STLC.Sb_subst_abs_no_incr.pstep (Var D.length)) = Var D.length := rfl
          rw [hfm]
          simp only [STLC.Sb_subst_abs_no_incr.subst, hd0, ↓reduceIte,
            STLC.Sf.shiftGo, Int.toNat_natCast, Nat.lt_irrefl]
          have hidx : ((D.length : Int) + (-1)).toNat = D.length - 1 := by omega
          rw [hidx, getTyp_var, List.getElem?_append_left (by omega), hcm.2 hne]
        simp only [FailLevel.Holds, hrf, appT]
      · split
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨hd1, has⟩, ⟨hf1, ha0⟩ | ⟨hf0, ha1⟩⟩ := hc
          · subst hf1; subst ha0
            cases D with
            | nil => simp at hd1
            | cons t1 D' =>
              cases D' with
              | cons _ _ => simp at hd1
              | nil =>
                simp only [List.length_singleton, List.singleton_append] at hf ha hno hsafe ⊢
                simp only [getTyp_var, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hf ha
                have hrf : getTyp (t1 :: G)
                    (STLC.Sf.shiftGo (-1) ((1 : Nat) : Int)
                      (STLC.Sb_subst_abs_no_incr.subst 0 s'
                        (STLC.Sb_subst_abs_no_incr.fromMaybe (Var 1)
                          (STLC.Sb_subst_abs_no_incr.pstep (Var 1))))) = some t1 := rfl
                have hra : getTyp (t1 :: G)
                    (STLC.Sf.shiftGo (-1) ((1 : Nat) : Int)
                      (STLC.Sb_subst_abs_no_incr.subst 0 s'
                        (STLC.Sb_subst_abs_no_incr.fromMaybe (Var 0)
                          (STLC.Sb_subst_abs_no_incr.pstep (Var 0))))) = some tArg := by
                  change getTyp (t1 :: G) (STLC.Sf.shiftGo (-1) ((1 : Nat) : Int) s') = some tArg
                  have hneg := STLC.Sf.getTyp_shiftGo_neg_eq [t1] G tArg hno
                  simpa [hsafe has] using hneg
                simp only [FailLevel.Holds]
                rw [hrf, hra]
                exact appT_swap_none (ha ▸ hf)
          · subst hf0; subst ha1
            cases D with
            | nil => simp at hd1
            | cons t1 D' =>
              cases D' with
              | cons _ _ => simp at hd1
              | nil =>
                simp only [List.length_singleton, List.singleton_append] at hf ha hno hsafe ⊢
                simp only [getTyp_var, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hf ha
                have hrf : getTyp (t1 :: G)
                    (STLC.Sf.shiftGo (-1) ((1 : Nat) : Int)
                      (STLC.Sb_subst_abs_no_incr.subst 0 s'
                        (STLC.Sb_subst_abs_no_incr.fromMaybe (Var 0)
                          (STLC.Sb_subst_abs_no_incr.pstep (Var 0))))) = some tArg := by
                  change getTyp (t1 :: G) (STLC.Sf.shiftGo (-1) ((1 : Nat) : Int) s') = some tArg
                  have hneg := STLC.Sf.getTyp_shiftGo_neg_eq [t1] G tArg hno
                  simpa [hsafe has] using hneg
                have hra : getTyp (t1 :: G)
                    (STLC.Sf.shiftGo (-1) ((1 : Nat) : Int)
                      (STLC.Sb_subst_abs_no_incr.subst 0 s'
                        (STLC.Sb_subst_abs_no_incr.fromMaybe (Var 1)
                          (STLC.Sb_subst_abs_no_incr.pstep (Var 1))))) = some t1 := rfl
                simp only [FailLevel.Holds]
                rw [hrf, hra]
                exact appT_swap_none (ha ▸ hf)
        · split
          · rename_i hc
            rw [FailLevel.beq_eq_true_iff] at hc
            rw [hc] at hrf_ih
            exact appT_ne_some_of_wrongRet hrf_ih
          · split
            · rename_i hc
              simp only [Bool.and_eq_true, FailLevel.bne_eq_true_iff] at hc
              have hrf := getTyp_subst_shift_of_bodyPreserved hcm hno hsafe hc.2 hf
              have hra := FailLevel.ne_some_of_ne_unknown hc.1 hra_ih
              simp only [FailLevel.Holds, hrf]
              exact appT_none_of_arg_ne hra
            · split
              · rename_i hc
                simp only [Bool.and_eq_true, FailLevel.bne_eq_true_iff] at hc
                have hra := getTyp_subst_shift_of_bodyPreserved hcm hno hsafe hc.2 ha
                have hrf := FailLevel.ne_some_of_ne_unknown hc.1 hrf_ih
                simp only [FailLevel.Holds, hra]
                exact appT_ne_some_of_fun_ne hrf
              · trivial

private theorem bodyFail_sound :
    ∀ (e : Expr) {D G : Ctx} {tArg tOuter tInner T : Typ}
      {argSafe : Bool} {argFail : FailLevel} {s' : Expr},
      CtxMatch D tOuter tInner →
      NoOcc D.length s' →
      (argSafe = true → getTyp (D ++ tArg :: G) s' = some tArg) →
      argFail.Holds tArg (getTyp (D ++ tArg :: G) s') →
      getTyp (D ++ tArg :: G) e = some T →
      (bodyFail tArg argSafe argFail D.length tOuter tInner e).Holds T
        (getTyp (D ++ G)
          (STLC.Sf.shiftGo (-1) (D.length : Int)
            (STLC.Sb_subst_abs_no_incr.subst 0 s'
              (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)))))
  | Var m, D, G, tArg, tOuter, tInner, T, argSafe, argFail, s', hcm, hno, hsafe, harg, he => by
    have hfm : STLC.Sb_subst_abs_no_incr.fromMaybe (Var m) (STLC.Sb_subst_abs_no_incr.pstep (Var m)) = Var m := rfl
    rw [hfm]
    simp only [bodyFail]
    by_cases hd0 : D.length = 0
    · have hD : D = [] := List.eq_nil_of_length_eq_zero hd0
      subst hD
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte, List.nil_append] at he hno harg ⊢
      by_cases hm0 : m = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte, STLC.Sb_subst_abs_no_incr.subst]
        simp only [getTyp_var, List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        have hneg := STLC.Sf.getTyp_shiftGo_neg_eq [] G tArg hno
        simpa using hneg.symm ▸ harg
      · have hbm : (m == 0) = false := beq_false_of_ne hm0
        simp [hbm, FailLevel.Holds]
    · have hne : D ≠ [] := fun h => hd0 (by simp [h])
      have hbd : (D.length == 0) = false := beq_false_of_ne hd0
      simp only [hbd, Bool.false_eq_true, ↓reduceIte]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte, STLC.Sb_subst_abs_no_incr.subst]
        have hneg := STLC.Sf.getTyp_shiftGo_neg_eq D G tArg hno
        rw [hneg]
        have hpos : 0 < D.length := length_pos_of_ne_nil hne
        have hT : T = tInner := by
          simp only [getTyp_var] at he
          rw [List.getElem?_append_left hpos, hcm.1 hne] at he
          exact (Option.some.inj he).symm
        subst hT
        split
        · rename_i hill
          rw [FailLevel.beq_eq_true_iff] at hill
          rw [hill] at harg
          exact harg
        · split
          · rename_i hcond
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond
            simp only [FailLevel.Holds, hsafe hcond.1]
            intro heq
            exact hcond.2 (Option.some.inj heq).symm
          · trivial
      · have hbm0 : (m == 0) = false := beq_false_of_ne hm0
        simp only [hbm0, Bool.false_eq_true, ↓reduceIte]
        by_cases hmd : m = D.length
        · subst hmd
          simp only [beq_self_eq_true, ↓reduceIte]
          split
          · rename_i hne_out
            simp only [bne_iff_ne] at hne_out
            have hT : T = tArg := by
              simp only [getTyp_var] at he
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at he
              exact (Option.some.inj he).symm
            subst hT
            have hpos : 0 < D.length := length_pos_of_ne_nil hne
            simp only [STLC.Sb_subst_abs_no_incr.subst, hm0, ↓reduceIte,
              STLC.Sf.shiftGo, Int.toNat_natCast, Nat.lt_irrefl]
            have hidx : ((D.length : Int) + (-1)).toNat = D.length - 1 := by omega
            rw [hidx, getTyp_var, List.getElem?_append_left (by omega), hcm.2 hne]
            simp only [FailLevel.Holds]
            intro heq
            exact hne_out (Option.some.inj heq)
          · trivial
        · have hbmd : (m == D.length) = false := beq_false_of_ne hmd
          simp [hbmd, FailLevel.Holds]
  | EBool _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | Abs t body, D, G, tArg, tOuter, tInner, T, argSafe, argFail, s', hcm, hno, hsafe, harg, he => by
    obtain ⟨U, rfl, hbody⟩ := getTyp_abs_some he
    rw [Sb_fromMaybe_pstep_abs]
    simp only [bodyFail, STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.shiftGo, getTyp_abs]
    have hlen : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]; omega
    rw [hlen, Sb_shift_eq_Sf]
    have hst : getTyp ((t :: D) ++ tArg :: G) (STLC.Sf.shift 1 s') = getTyp (D ++ tArg :: G) s' := by
      simpa [List.cons_append] using STLC.Sf.getTyp_shift_one_eq (D ++ tArg :: G) t s'
    have hih := bodyFail_sound body (D := t :: D) (G := G) (tArg := tArg)
      (tOuter := if D.length == 0 then t else tOuter) (tInner := t) (T := U)
      (argSafe := argSafe) (argFail := argFail) (s' := STLC.Sf.shift 1 s')
      (CtxMatch_cons hcm t)
      (STLC.Sf.noOcc_shiftGo_one_of_le s' (Nat.zero_le D.length) hno)
      (fun h => hst.trans (hsafe h))
      (hst.symm ▸ harg)
      hbody
    have hih' :
        (bodyFail tArg argSafe argFail (D.length + 1) (if D.length == 0 then t else tOuter) t body).Holds U
          (getTyp (t :: (D ++ G))
            (STLC.Sf.shiftGo (-1) ((t :: D).length : Int)
              (STLC.Sb_subst_abs_no_incr.subst 0 (STLC.Sf.shift 1 s')
                (STLC.Sb_subst_abs_no_incr.fromMaybe body (STLC.Sb_subst_abs_no_incr.pstep body))))) := by
      simpa only [List.length_cons, List.cons_append] using hih
    exact FailLevel.Holds_abs (t := t) hih'
  | App (Abs _ _) _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | App (Var n) a, D, G, tArg, tOuter, tInner, T, argSafe, argFail, s', hcm, hno, hsafe, harg, he =>
    bodyFail_sound_app_nonabs (fun _ _ => by simp) hcm hno hsafe he
      (fun _ hf => bodyFail_sound (Var n) hcm hno hsafe harg hf)
      (fun _ ha => bodyFail_sound a hcm hno hsafe harg ha)
  | App (EBool c) a, D, G, tArg, tOuter, tInner, T, argSafe, argFail, s', hcm, hno, hsafe, harg, he =>
    bodyFail_sound_app_nonabs (fun _ _ => by simp) hcm hno hsafe he
      (fun _ hf => bodyFail_sound (EBool c) hcm hno hsafe harg hf)
      (fun _ ha => bodyFail_sound a hcm hno hsafe harg ha)
  | App (App g c) a, D, G, tArg, tOuter, tInner, T, argSafe, argFail, s', hcm, hno, hsafe, harg, he =>
    bodyFail_sound_app_nonabs (fun _ _ => by simp) hcm hno hsafe he
      (fun _ hf => bodyFail_sound (App g c) hcm hno hsafe harg hf)
      (fun _ ha => bodyFail_sound a hcm hno hsafe harg ha)

/-- Shared proof of the non-redex `App f a` case in `exprFail_sound`. -/
private theorem exprFail_sound_app_nonabs {G : Ctx} {T : Typ} {f a : Expr}
    (hnonabs : ∀ t b, f ≠ Abs t b)
    (he : getTyp G (App f a) = some T)
    (hihf : ∀ A, getTyp G f = some (TFun A T) →
      (exprFail f).Holds (TFun A T)
        (getTyp G (STLC.Sb_subst_abs_no_incr.fromMaybe f (STLC.Sb_subst_abs_no_incr.pstep f))))
    (hiha : ∀ A, getTyp G a = some A →
      (exprFail a).Holds A
        (getTyp G (STLC.Sb_subst_abs_no_incr.fromMaybe a (STLC.Sb_subst_abs_no_incr.pstep a)))) :
    (exprFail (App f a)).Holds T
      (getTyp G (STLC.Sb_subst_abs_no_incr.fromMaybe (App f a)
        (STLC.Sb_subst_abs_no_incr.pstep (App f a)))) := by
  obtain ⟨A, hf, ha⟩ := getTyp_app_some he
  rw [Sb_fromMaybe_pstep_app_nonabs hnonabs, getTyp_app]
  have hrf_ih := hihf A hf
  have hra_ih := hiha A ha
  have hef : exprFail (App f a) =
      let fs := exprFail f
      let as_ := exprFail a
      if fs == .illTyped || as_ == .illTyped then .illTyped
      else if fs == .wrongRet then .wrongType
      else if as_ != .unknown && isSafe f then .illTyped
      else if fs != .unknown && isSafe a then .wrongType
      else .unknown := by
    cases f with
    | Abs t b => exact absurd rfl (hnonabs t b)
    | Var _ => rfl
    | EBool _ => rfl
    | App _ _ => rfl
  rw [hef]
  dsimp only
  split
  · rename_i hc
    simp only [Bool.or_eq_true, FailLevel.beq_eq_true_iff] at hc
    rcases hc with hfs | has
    · rw [hfs] at hrf_ih; simp only [FailLevel.Holds] at hrf_ih ⊢; rw [hrf_ih]; rfl
    · rw [has] at hra_ih; simp only [FailLevel.Holds] at hra_ih ⊢; rw [hra_ih]; exact appT_none_right _
  · split
    · rename_i hc
      rw [FailLevel.beq_eq_true_iff] at hc
      rw [hc] at hrf_ih
      exact appT_ne_some_of_wrongRet hrf_ih
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, FailLevel.bne_eq_true_iff] at hc
        have hrf := getTyp_fromMaybe_Sb_pstep_of_isSafe f hc.2 G _ hf
        have hra := FailLevel.ne_some_of_ne_unknown hc.1 hra_ih
        simp only [FailLevel.Holds, hrf]
        exact appT_none_of_arg_ne hra
      · split
        · rename_i hc
          simp only [Bool.and_eq_true, FailLevel.bne_eq_true_iff] at hc
          have hra := getTyp_fromMaybe_Sb_pstep_of_isSafe a hc.2 G _ ha
          have hrf := FailLevel.ne_some_of_ne_unknown hc.1 hrf_ih
          simp only [FailLevel.Holds, hra]
          exact appT_ne_some_of_fun_ne hrf
        · trivial

private theorem exprFail_sound :
    ∀ (e : Expr) {G : Ctx} {T : Typ},
      getTyp G e = some T →
      (exprFail e).Holds T
        (getTyp G (STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e)))
  | Var _, _, _, _ => trivial
  | EBool _, _, _, _ => trivial
  | Abs t body, G, T, he => by
    obtain ⟨U, rfl, hbody⟩ := getTyp_abs_some he
    rw [Sb_fromMaybe_pstep_abs]
    simp only [exprFail, getTyp_abs]
    exact FailLevel.Holds_abs (exprFail_sound body hbody)
  | App (Abs tArg e1) e2, G, T, he => by
    obtain ⟨A, hf, ha⟩ := getTyp_app_some he
    obtain ⟨U, hfun, he1⟩ := getTyp_abs_some hf
    injection hfun with ht hu; subst ht; subst hu
    have hstep :
        STLC.Sb_subst_abs_no_incr.fromMaybe (App (Abs A e1) e2)
          (STLC.Sb_subst_abs_no_incr.pstep (App (Abs A e1) e2)) =
        STLC.Sb_subst_abs_no_incr.substTop
          (STLC.Sb_subst_abs_no_incr.fromMaybe e2 (STLC.Sb_subst_abs_no_incr.pstep e2))
          (STLC.Sb_subst_abs_no_incr.fromMaybe e1 (STLC.Sb_subst_abs_no_incr.pstep e1)) := rfl
    rw [hstep]
    unfold STLC.Sb_subst_abs_no_incr.substTop
    rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf, STLC.Sf.shift]
    simp only [exprFail]
    have hih2 := exprFail_sound e2 ha
    have hst :
        getTyp (A :: G) (STLC.Sf.shift 1
          (STLC.Sb_subst_abs_no_incr.fromMaybe e2 (STLC.Sb_subst_abs_no_incr.pstep e2))) =
        getTyp G (STLC.Sb_subst_abs_no_incr.fromMaybe e2 (STLC.Sb_subst_abs_no_incr.pstep e2)) :=
      STLC.Sf.getTyp_shift_one_eq G A _
    have hbf := bodyFail_sound e1 (D := []) (G := G) (tArg := A)
      (tOuter := A) (tInner := A) (T := T)
      (argSafe := isSafe e2) (argFail := exprFail e2)
      (s' := STLC.Sf.shift 1
        (STLC.Sb_subst_abs_no_incr.fromMaybe e2 (STLC.Sb_subst_abs_no_incr.pstep e2)))
      (CtxMatch_nil A)
      (STLC.Sf.noOcc_shiftGo_one_cut _ 0)
      (fun hs => hst.trans (getTyp_fromMaybe_Sb_pstep_of_isSafe e2 hs G A ha))
      (hst.symm ▸ hih2)
      he1
    simpa using hbf
  | App (Var n) a, _, _, he =>
    exprFail_sound_app_nonabs (fun _ _ => by simp) he
      (fun _ hf => exprFail_sound (Var n) hf) (fun _ ha => exprFail_sound a ha)
  | App (EBool c) a, _, _, he =>
    exprFail_sound_app_nonabs (fun _ _ => by simp) he
      (fun _ hf => exprFail_sound (EBool c) hf) (fun _ ha => exprFail_sound a ha)
  | App (App g c) a, _, _, he =>
    exprFail_sound_app_nonabs (fun _ _ => by simp) he
      (fun _ hf => exprFail_sound (App g c) hf) (fun _ ha => exprFail_sound a ha)

private theorem hasRedex_of_exprFail_ne_unknown_app_nonabs {f a : Expr}
    (hnonabs : ∀ t b, f ≠ Abs t b)
    (h : exprFail (App f a) ≠ .unknown)
    (ih1 : exprFail f ≠ .unknown → hasRedex f = true)
    (ih2 : exprFail a ≠ .unknown → hasRedex a = true) :
    hasRedex (App f a) = true := by
  have hhr : hasRedex (App f a) = (hasRedex f || hasRedex a) := by
    cases f with
    | Abs t b => exact absurd rfl (hnonabs t b)
    | Var _ => rfl
    | EBool _ => rfl
    | App _ _ => rfl
  have hef : exprFail (App f a) =
      let fs := exprFail f
      let as_ := exprFail a
      if fs == .illTyped || as_ == .illTyped then .illTyped
      else if fs == .wrongRet then .wrongType
      else if as_ != .unknown && isSafe f then .illTyped
      else if fs != .unknown && isSafe a then .wrongType
      else .unknown := by
    cases f with
    | Abs t b => exact absurd rfl (hnonabs t b)
    | Var _ => rfl
    | EBool _ => rfl
    | App _ _ => rfl
  rw [hef] at h
  rw [hhr, Bool.or_eq_true]
  by_cases hf : exprFail f = .unknown
  · by_cases ha : exprFail a = .unknown
    · exfalso; apply h
      simp only [hf, ha]
      have h1 : (FailLevel.unknown == FailLevel.illTyped) = false := rfl
      have h2 : (FailLevel.unknown == FailLevel.wrongRet) = false := rfl
      have h3 : (FailLevel.unknown != FailLevel.unknown) = false := rfl
      simp [h1, h2, h3]
    · exact Or.inr (ih2 ha)
  · exact Or.inl (ih1 hf)

private theorem hasRedex_of_exprFail_ne_unknown :
    ∀ e : Expr, exprFail e ≠ .unknown → hasRedex e = true
  | Var _, h => absurd rfl h
  | EBool _, h => absurd rfl h
  | Abs _ body, h => by
    simp only [exprFail] at h
    have hb : exprFail body ≠ .unknown := fun heq => by simp [heq] at h
    exact hasRedex_of_exprFail_ne_unknown body hb
  | App (Abs _ _) _, _ => rfl
  | App (Var n) a, h =>
    hasRedex_of_exprFail_ne_unknown_app_nonabs (fun _ _ => by simp) h
      (hasRedex_of_exprFail_ne_unknown (Var n)) (hasRedex_of_exprFail_ne_unknown a)
  | App (EBool c) a, h =>
    hasRedex_of_exprFail_ne_unknown_app_nonabs (fun _ _ => by simp) h
      (hasRedex_of_exprFail_ne_unknown (EBool c)) (hasRedex_of_exprFail_ne_unknown a)
  | App (App g c) a, h =>
    hasRedex_of_exprFail_ne_unknown_app_nonabs (fun _ _ => by simp) h
      (hasRedex_of_exprFail_ne_unknown (App g c)) (hasRedex_of_exprFail_ne_unknown a)

/-- **Claim 1 (Bug Soundness, PROVED)**: every valid `member` input fails `P` (`SinglePreserve` on `Sb`). -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have hne : exprFail x.e ≠ .unknown := (FailLevel.bne_eq_true_iff _ _).mp hm
  have hred : hasRedex x.e = true := hasRedex_of_exprFail_ne_unknown x.e hne
  have hs : ∃ e', STLC.Sb_subst_abs_no_incr.pstep x.e = some e' := by
    cases h : STLC.Sb_subst_abs_no_incr.pstep x.e with
    | none =>
      have := (Sb_pstep_eq_none_iff_hasRedex x.e).mp h
      rw [hred] at this; contradiction
    | some e' => exact ⟨e', rfl⟩
  obtain ⟨e', he'⟩ := hs
  have hfl := exprFail_sound x.e hT
  rw [he'] at hfl
  have hneT : getTyp [] e' ≠ some T := FailLevel.ne_some_of_ne_unknown hne hfl
  intro hp
  apply hp
  simp only [STLC.SpecSb_subst_abs_no_incr.prop_SinglePreserve, hT, he', mtypeCheck]
  have htc : typeCheck [] e' T = false := by
    cases h : typeCheck [] e' T with
    | false => rfl
    | true => exact absurd (typeCheck_eq_true_iff.mp h) hneT
  rw [htc]

/-! ## 4. Claim 2: Fix Correctness (FC) and non-vacuity of `b` -/

/-- **Claim 2 (Fix Correctness, PROVED)**: `Pf` holds on every valid `member` input (indeed on every input). -/
theorem fix_correct (x : Input) (_hv : Valid x) (_hm : member x = true) : Pf x :=
  STLC.SpecSf.prop_SinglePreserve_holds x.e

/-- `b` is not vacuous: a closed well-typed `member` input of size 5. -/
def w_member : Input :=
  ⟨App (Abs TBool (Abs (TFun TBool TBool) (Var 0))) (EBool true)⟩

theorem member_nonvacuous : Valid w_member ∧ member w_member = true := by
  unfold Valid
  decide

/-! ## 5. Claim 3: Fix Soundness (FS) — REFUTED -/

/-- Minimum-size FS witness (size 5): `App (Abs TBool (Abs TBool (Var 0))) (EBool true)`.
`Sb.pstep` yields `some (Abs TBool (EBool true))` while `Sf.pstep` yields `some (Abs TBool (Var 0))`. -/
def w_fix : Input :=
  ⟨App (Abs TBool (Abs TBool (Var 0))) (EBool true)⟩

/-- **Claim 3 (Fix Soundness, REFUTED)**: `member = false` does not imply `Sb x = Sf x`. -/
theorem fix_sound_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧
      STLC.Sb_subst_abs_no_incr.pstep x.e ≠ STLC.Sf.pstep x.e := by
  refine ⟨w_fix, ?_, by decide, by decide⟩
  unfold Valid; decide

/-! ## 6. FS Quantification -/

private theorem Sf_pstep_eq_none_iff_hasRedex (e : Expr) :
    STLC.Sf.pstep e = none ↔ hasRedex e = false := by
  induction e with
  | Var _ => simp [STLC.Sf.pstep, hasRedex]
  | EBool _ => simp [STLC.Sf.pstep, hasRedex]
  | Abs t body ih =>
    simp only [STLC.Sf.pstep, hasRedex, Option.bind_eq_bind]
    cases h : STLC.Sf.pstep body with
    | none => simp [← ih, h]
    | some _ => simp [← ih, h]
  | App f a ih1 ih2 =>
    cases f with
    | Abs t b => simp [STLC.Sf.pstep, hasRedex]
    | Var n =>
      simp only [STLC.Sf.pstep, hasRedex] at ih2 ⊢
      cases h2 : STLC.Sf.pstep a <;> simp [← ih2, h2]
    | EBool b =>
      simp only [STLC.Sf.pstep, hasRedex] at ih2 ⊢
      cases h2 : STLC.Sf.pstep a <;> simp [← ih2, h2]
    | App g c =>
      simp only [STLC.Sf.pstep, hasRedex] at ih1 ih2 ⊢
      cases h1 : STLC.Sf.pstep (App g c) <;> cases h2 : STLC.Sf.pstep a <;>
        simp [← ih1, ← ih2, h1, h2]

private theorem Sf_fromMaybe_pstep_of_hasRedex_false {e : Expr} (h : hasRedex e = false) :
    STLC.Sf.fromMaybe e (STLC.Sf.pstep e) = e := by
  rw [(Sf_pstep_eq_none_iff_hasRedex e).mpr h]; rfl

private theorem Sb_pstep_eq_Sf_iff_fromMaybe (e : Expr) :
    STLC.Sb_subst_abs_no_incr.pstep e = STLC.Sf.pstep e ↔
      STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e) =
        STLC.Sf.fromMaybe e (STLC.Sf.pstep e) := by
  cases hb : STLC.Sb_subst_abs_no_incr.pstep e with
  | none =>
    have hf : STLC.Sf.pstep e = none :=
      (Sf_pstep_eq_none_iff_hasRedex e).mpr ((Sb_pstep_eq_none_iff_hasRedex e).mp hb)
    simp [hf, STLC.Sb_subst_abs_no_incr.fromMaybe, STLC.Sf.fromMaybe]
  | some eb =>
    have hr : hasRedex e ≠ false := fun h => by
      rw [(Sb_pstep_eq_none_iff_hasRedex e).mpr h] at hb; contradiction
    cases hf : STLC.Sf.pstep e with
    | none => exact absurd ((Sf_pstep_eq_none_iff_hasRedex e).mp hf) hr
    | some ef => simp [STLC.Sb_subst_abs_no_incr.fromMaybe, STLC.Sf.fromMaybe]

private theorem Sf_subst_of_hasVar_false {e : Expr} (h : hasVar e = false) (n : Nat) (s : Expr) :
    STLC.Sf.subst n s e = e := by
  induction e generalizing n s with
  | Var _ => simp [hasVar] at h
  | EBool _ => rfl
  | Abs _ body ih => simp only [STLC.Sf.subst, ih h]
  | App f a ih1 ih2 =>
    simp only [hasVar, Bool.or_eq_false_iff] at h
    simp only [STLC.Sf.subst, ih1 h.1, ih2 h.2]

/-! ### 6a. Projection `alpha` and factoring -/

/-- Type projection of a step result. -/
def alpha (o : Option Expr) : Option (Option Typ) :=
  o.map (getTyp [])

/-- Pure verdict function showing `prop_SinglePreserve` reads the step output only through `alpha`. -/
def verdictSingle : Option Typ → Option (Option Typ) → Option Bool
  | none, _ => none
  | some _, none => some true
  | some t, some (some t') => some (decide (t = t'))
  | some _, some none => some false

private theorem prop_SinglePreserve_eq_verdict (step : Expr → Option Expr) (e : Expr) :
    (match mt e with | none => none | some t => some (mtypeCheck (step e) t)) =
      verdictSingle (mt e) (alpha (step e)) := by
  cases mt e with
  | none => rfl
  | some t =>
    cases step e with
    | none => rfl
    | some e' =>
      simp only [mtypeCheck, typeCheck, alpha, Option.map, verdictSingle]
      cases getTyp [] e' <;> rfl

/-- **Factoring lemma**: both `SpecSb.prop_SinglePreserve` and `SpecSf.prop_SinglePreserve` read
the output of `pstep` only through `alpha`. -/
theorem single_factors (x : Input) :
    STLC.SpecSb_subst_abs_no_incr.prop_SinglePreserve x.e =
        verdictSingle (mt x.e) (alpha (STLC.Sb_subst_abs_no_incr.pstep x.e)) ∧
      STLC.SpecSf.prop_SinglePreserve x.e =
        verdictSingle (mt x.e) (alpha (STLC.Sf.pstep x.e)) :=
  ⟨prop_SinglePreserve_eq_verdict STLC.Sb_subst_abs_no_incr.pstep x.e,
   prop_SinglePreserve_eq_verdict STLC.Sf.pstep x.e⟩

theorem P_iff_Pf_of_alpha_eq {x : Input}
    (h : alpha (STLC.Sb_subst_abs_no_incr.pstep x.e) = alpha (STLC.Sf.pstep x.e)) :
    P x ↔ Pf x := by
  unfold P Pf
  rw [(single_factors x).1, (single_factors x).2, h]

/-- Projection agreement on the structural safe subset `isSafe` (pure input condition). -/
theorem alpha_eq_of_isSafe (x : Input) (hv : Valid x) (hs : isSafe x.e = true) :
    alpha (STLC.Sb_subst_abs_no_incr.pstep x.e) = alpha (STLC.Sf.pstep x.e) := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  cases hb : STLC.Sb_subst_abs_no_incr.pstep x.e with
  | none =>
    have hf : STLC.Sf.pstep x.e = none :=
      (Sf_pstep_eq_none_iff_hasRedex x.e).mpr ((Sb_pstep_eq_none_iff_hasRedex x.e).mp hb)
    rw [hf]
  | some eb =>
    have hr : hasRedex x.e ≠ false := fun h => by
      rw [(Sb_pstep_eq_none_iff_hasRedex x.e).mpr h] at hb; contradiction
    cases hf : STLC.Sf.pstep x.e with
    | none => exact absurd ((Sf_pstep_eq_none_iff_hasRedex x.e).mp hf) hr
    | some ef =>
      have htb : getTyp [] eb = some T := by
        have hfm := getTyp_fromMaybe_Sb_pstep_of_isSafe x.e hs [] T hT
        simpa [hb, STLC.Sb_subst_abs_no_incr.fromMaybe] using hfm
      have htf : getTyp [] ef = some T := STLC.Sf.getTyp_pstep hT hf
      simp [alpha, htb, htf]

/-- Every valid `isSafe` input lies outside `member` (and satisfies `P`). -/
theorem member_eq_false_of_isSafe (x : Input) (hv : Valid x) (hs : isSafe x.e = true) :
    member x = false := by
  cases hm : member x with
  | false => rfl
  | true =>
    have hnp := bug_sound x hv hm
    have hp := (P_iff_Pf_of_alpha_eq (alpha_eq_of_isSafe x hv hs)).mpr
      (STLC.SpecSf.prop_SinglePreserve_holds x.e)
    exact absurd hp hnp

/-! ### 6b. Footprint decomposition `b ⊆ B ⊆ F` and split of `F \ b` -/

/-- Every truly failing valid input lies in the fix's footprint `F` (`B ⊆ F`). -/
theorem footprint_B_in_F (x : Input) (_hv : Valid x) (hnp : ¬ P x) :
    STLC.Sb_subst_abs_no_incr.pstep x.e ≠ STLC.Sf.pstep x.e := by
  intro heq
  apply hnp
  exact (P_iff_Pf_of_alpha_eq (congrArg alpha heq)).mpr (STLC.SpecSf.prop_SinglePreserve_holds x.e)

/-- Every valid `member` input lies in the fix's footprint `F` (`b ⊆ F`). -/
theorem footprint_b_in_F (x : Input) (hv : Valid x) (hm : member x = true) :
    STLC.Sb_subst_abs_no_incr.pstep x.e ≠ STLC.Sf.pstep x.e :=
  footprint_B_in_F x hv (bug_sound x hv hm)

/-- Predicate-incompleteness witness (`B \ b`, size 8): an inner redex inside the outer redex body
creates `Var 0` under `Abs (TFun TBool TBool)`, which `member` does not simulate. -/
def w_incompleteness : Input :=
  ⟨App (Abs TBool (Abs (TFun TBool TBool) (App (Abs TBool (Var 1)) (EBool true)))) (EBool true)⟩

theorem incompleteness_witness :
    Valid w_incompleteness ∧ member w_incompleteness = false ∧
      ¬ P w_incompleteness ∧
      STLC.Sb_subst_abs_no_incr.pstep w_incompleteness.e ≠ STLC.Sf.pstep w_incompleteness.e := by
  unfold Valid P Holds
  decide

/-- Collateral-change witness (`F \ B`, size 5): same as `w_fix`; outputs differ, yet `P` still holds
because both outputs have the same type `TFun TBool TBool`. -/
theorem collateral_witness :
    Valid w_fix ∧ member w_fix = false ∧ P w_fix ∧
      STLC.Sb_subst_abs_no_incr.pstep w_fix.e ≠ STLC.Sf.pstep w_fix.e ∧
      alpha (STLC.Sb_subst_abs_no_incr.pstep w_fix.e) = alpha (STLC.Sf.pstep w_fix.e) := by
  unfold Valid P Holds
  decide

/-- Because `B \ b ≠ ∅`, no projection through which `P` factors can agree on all of `¬member`. -/
theorem no_factoring_projection_on_not_member
    {β : Type} (proj : Option Expr → β)
    (hfac : ∀ x, Valid x →
      proj (STLC.Sb_subst_abs_no_incr.pstep x.e) = proj (STLC.Sf.pstep x.e) → (P x ↔ Pf x)) :
    ¬ ∀ x, Valid x → member x = false →
      proj (STLC.Sb_subst_abs_no_incr.pstep x.e) = proj (STLC.Sf.pstep x.e) := by
  intro hall
  obtain ⟨hv, hm, hnp, _⟩ := incompleteness_witness
  have heq := hall w_incompleteness hv hm
  exact hnp ((hfac w_incompleteness hv heq).mpr (STLC.SpecSf.prop_SinglePreserve_holds _))

/-! ### 6c. Pure-input footprint: sufficient on all terms (`flatVars`) and exact on `noNestedRedex` -/

private theorem Sb_subst_eq_Sf_of_noVarUnderAbs {e : Expr} (he : noVarUnderAbs e = true)
    (n : Nat) (s : Expr) :
    STLC.Sb_subst_abs_no_incr.subst n s e = STLC.Sf.subst n s e := by
  induction e generalizing n s with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t body _ =>
    simp only [noVarUnderAbs, Bool.not_eq_true'] at he
    simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst]
    rw [Sb_subst_of_hasVar_false he, Sf_subst_of_hasVar_false he]
  | App f a ih1 ih2 =>
    simp only [noVarUnderAbs, Bool.and_eq_true] at he
    simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, ih1 he.1, ih2 he.2]

private theorem Sb_substTop_eq_Sf_of_noVarUnderAbs {s e : Expr} (he : noVarUnderAbs e = true) :
    STLC.Sb_subst_abs_no_incr.substTop s e = STLC.Sf.substTop s e := by
  unfold STLC.Sb_subst_abs_no_incr.substTop STLC.Sf.substTop
  rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf, Sb_subst_eq_Sf_of_noVarUnderAbs he]

private theorem Sb_fromMaybe_pstep_eq_Sf_of_hasVar_false :
    ∀ e : Expr, hasVar e = false →
      STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e) =
        STLC.Sf.fromMaybe e (STLC.Sf.pstep e)
  | Var _, hv => by simp [hasVar] at hv
  | EBool _, _ => rfl
  | Abs t body, hv => by
    rw [Sb_fromMaybe_pstep_abs, STLC.Sf.fromMaybe_pstep_abs,
      Sb_fromMaybe_pstep_eq_Sf_of_hasVar_false body hv]
  | App (Abs t b) a, hv => by
    simp only [hasVar, Bool.or_eq_false_iff] at hv
    have hb := Sb_fromMaybe_pstep_eq_Sf_of_hasVar_false b hv.1
    have hbv : hasVar (STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b)) = false :=
      (hasVar_and_getTyp_fromMaybe_Sb_pstep hv.1).1
    change STLC.Sb_subst_abs_no_incr.substTop
        (STLC.Sb_subst_abs_no_incr.fromMaybe a (STLC.Sb_subst_abs_no_incr.pstep a))
        (STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b)) =
      STLC.Sf.substTop (STLC.Sf.fromMaybe a (STLC.Sf.pstep a)) (STLC.Sf.fromMaybe b (STLC.Sf.pstep b))
    rw [← hb]
    unfold STLC.Sb_subst_abs_no_incr.substTop STLC.Sf.substTop
    rw [Sb_shift_eq_Sf, Sb_subst_of_hasVar_false hbv, Sf_subst_of_hasVar_false hbv,
      STLC.Sf.shift, shiftGo_of_hasVar_false hbv]
  | App (Var _) _, hv => by simp [hasVar] at hv
  | App (EBool _) a, hv => by
    simp only [hasVar, Bool.false_or] at hv
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sb_fromMaybe_pstep_eq_Sf_of_hasVar_false a hv]
    rfl
  | App (App g c) a, hv => by
    have hsp : hasVar (App g c) = false ∧ hasVar a = false := by
      simpa only [hasVar, Bool.or_eq_false_iff] using hv
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sb_fromMaybe_pstep_eq_Sf_of_hasVar_false (App g c) hsp.1,
      Sb_fromMaybe_pstep_eq_Sf_of_hasVar_false a hsp.2]

private theorem Sb_fromMaybe_pstep_eq_Sf_of_flatVars :
    ∀ e : Expr, flatVars e = true →
      STLC.Sb_subst_abs_no_incr.fromMaybe e (STLC.Sb_subst_abs_no_incr.pstep e) =
        STLC.Sf.fromMaybe e (STLC.Sf.pstep e)
  | Var _, _ => rfl
  | EBool _, _ => rfl
  | Abs t body, hf => by
    simp only [flatVars, Bool.not_eq_true'] at hf
    rw [Sb_fromMaybe_pstep_abs, STLC.Sf.fromMaybe_pstep_abs,
      Sb_fromMaybe_pstep_eq_Sf_of_hasVar_false body hf]
  | App (Abs t b) a, hf => by
    simp only [flatVars, Bool.and_eq_true] at hf
    have hb := Sb_fromMaybe_pstep_eq_Sf_of_flatVars b hf.1
    have ha := Sb_fromMaybe_pstep_eq_Sf_of_flatVars a hf.2
    have hbn : noVarUnderAbs
        (STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b)) = true :=
      (noVarUnderAbs_and_getTyp_of_flatVars b hf.1).1
    change STLC.Sb_subst_abs_no_incr.substTop
        (STLC.Sb_subst_abs_no_incr.fromMaybe a (STLC.Sb_subst_abs_no_incr.pstep a))
        (STLC.Sb_subst_abs_no_incr.fromMaybe b (STLC.Sb_subst_abs_no_incr.pstep b)) =
      STLC.Sf.substTop (STLC.Sf.fromMaybe a (STLC.Sf.pstep a)) (STLC.Sf.fromMaybe b (STLC.Sf.pstep b))
    rw [← hb, ← ha]
    exact Sb_substTop_eq_Sf_of_noVarUnderAbs hbn
  | App (Var _) a, hf => by
    simp only [flatVars, Bool.true_and] at hf
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sb_fromMaybe_pstep_eq_Sf_of_flatVars a hf]
    rfl
  | App (EBool _) a, hf => by
    simp only [flatVars, Bool.true_and] at hf
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sb_fromMaybe_pstep_eq_Sf_of_flatVars a hf]
    rfl
  | App (App g c) a, hf => by
    have hsp : flatVars (App g c) = true ∧ flatVars a = true := by
      simpa only [flatVars, Bool.and_eq_true] using hf
    rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      Sb_fromMaybe_pstep_eq_Sf_of_flatVars (App g c) hsp.1,
      Sb_fromMaybe_pstep_eq_Sf_of_flatVars a hsp.2]

/-- Pure-input sufficient condition for exact output equality on all terms (including nested redexes). -/
theorem Sb_pstep_eq_Sf_pstep_of_flatVars (x : Input) (hf : flatVars x.e = true) :
    STLC.Sb_subst_abs_no_incr.pstep x.e = STLC.Sf.pstep x.e :=
  (Sb_pstep_eq_Sf_iff_fromMaybe x.e).mpr (Sb_fromMaybe_pstep_eq_Sf_of_flatVars x.e hf)

/-- True if `e` contains no beta-redex inside the body of an enclosing beta-redex. -/
def noNestedRedex : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ body => noNestedRedex body
  | App (Abs _ e1) e2 => !hasRedex e1 && noNestedRedex e2
  | App f a => noNestedRedex f && noNestedRedex a

/-- True if `e` contains neither `Var 0` nor `Var d` at any nested-`Abs` depth `d ≥ 1`. -/
def noBadVar (d : Nat) : Expr → Bool
  | Var m => if d == 0 then true else m != 0 && m != d
  | EBool _ => true
  | Abs _ body => noBadVar (d + 1) body
  | App f a => noBadVar d f && noBadVar d a

/-- True if `Var 0` occurs at top-level depth `0` (outside every `Abs`). -/
def hasTopVar0 : Expr → Bool
  | Var 0 => true
  | Var _ => false
  | EBool _ => false
  | Abs _ _ => false
  | App f a => hasTopVar0 f || hasTopVar0 a

/-- Pure-input exact footprint predicate on terms without redexes inside redex bodies. -/
def agreeFlat : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ body => agreeFlat body
  | App (Abs _ e1) e2 => noBadVar 0 e1 && (!hasTopVar0 e1 || agreeFlat e2)
  | App f a => agreeFlat f && agreeFlat a

private def TopVarGe (k : Nat) : Expr → Prop
  | Var n => k ≤ n
  | _ => True

private theorem TopVarGe_zero (e : Expr) : TopVarGe 0 e := by
  cases e <;> simp [TopVarGe]

private theorem TopVarGe_shift_one {k : Nat} {e : Expr} (h : TopVarGe k e) :
    TopVarGe (k + 1) (STLC.Sf.shift 1 e) := by
  cases e with
  | Var n =>
    simp only [TopVarGe, STLC.Sf.shift, STLC.Sf.shiftGo, Int.toNat_zero, Nat.not_lt_zero, ↓reduceIte] at h ⊢
    omega
  | EBool _ => trivial
  | Abs _ _ => trivial
  | App _ _ => trivial

private theorem TopVarGe_shiftGo_neg {d : Nat} {e : Expr} (h : TopVarGe (d + 1) e) :
    TopVarGe d (STLC.Sf.shiftGo (-1) (d : Int) e) := by
  cases e with
  | Var n =>
    simp only [TopVarGe] at h
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    have hnl : ¬ n < d := by omega
    simp only [hnl, ↓reduceIte, TopVarGe]
    omega
  | EBool _ => trivial
  | Abs _ _ => trivial
  | App _ _ => trivial

private theorem ne_var_of_TopVarGe {d j : Nat} {e : Expr} (h : TopVarGe d e) (hlt : j < d) :
    e ≠ Var j := by
  intro heq; subst heq; simp only [TopVarGe] at h; omega

private theorem shiftGo_neg_shiftGo_pos (c : Nat) (e : Expr) :
    STLC.Sf.shiftGo (-1) (c : Int) (STLC.Sf.shiftGo 1 (c : Int) e) = e := by
  induction e generalizing c with
  | Var n =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hlt, ↓reduceIte]
    · rename_i hge
      have hidx : ((n : Int) + 1).toNat = n + 1 := by omega
      rw [hidx]
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
      have hge' : ¬ (n + 1 < c) := by omega
      simp only [hge', ↓reduceIte]
      have hback : (((n + 1 : Nat) : Int) + (-1)).toNat = n := by omega
      rw [hback]
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [STLC.Sf.shiftGo]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut, ih (c + 1)]
  | App f a ih1 ih2 =>
    simp only [STLC.Sf.shiftGo, ih1 c, ih2 c]

private theorem Sb_subst_shift_eq_Sf_iff
    {d : Nat} {s1 s2 e : Expr}
    (hs1 : TopVarGe (d + 1) s1) (hs2 : TopVarGe (d + 1) s2) :
    STLC.Sf.shiftGo (-1) (d : Int) (STLC.Sb_subst_abs_no_incr.subst 0 s1 e) =
        STLC.Sf.shiftGo (-1) (d : Int) (STLC.Sf.subst d s2 e) ↔
      noBadVar d e = true ∧
        (d = 0 → hasTopVar0 e = true →
          STLC.Sf.shiftGo (-1) 0 s1 = STLC.Sf.shiftGo (-1) 0 s2) := by
  induction e generalizing d s1 s2 with
  | Var m =>
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hm0 : m = 0
      · subst hm0
        simp [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, noBadVar, hasTopVar0]
      · simp [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, noBadVar, hasTopVar0, hm0]
    · have hbd : (d == 0) = false := beq_false_of_ne hd0
      by_cases hm0 : m = 0
      · subst hm0
        simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, (Ne.symm hd0), ↓reduceIte,
          STLC.Sf.shiftGo, Int.toNat_natCast, noBadVar, hbd, Bool.false_eq_true,
          bne_self_eq_false, Bool.false_and, false_and, iff_false]
        have hlt : 0 < d := by omega
        simp only [hlt, ↓reduceIte]
        exact ne_var_of_TopVarGe (TopVarGe_shiftGo_neg hs1) hlt
      · by_cases hmd : m = d
        · subst hmd
          simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, hm0, ↓reduceIte,
            STLC.Sf.shiftGo, Int.toNat_natCast, Nat.lt_irrefl, noBadVar, hbd, Bool.false_eq_true,
            bne_self_eq_false, Bool.and_false, false_and, iff_false]
          have hidx : ((m : Int) + (-1)).toNat = m - 1 := by omega
          rw [hidx]
          exact Ne.symm (ne_var_of_TopVarGe (TopVarGe_shiftGo_neg hs2) (by omega))
        · simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, hm0, hmd, ↓reduceIte,
            noBadVar, hbd, Bool.false_eq_true, Bool.and_eq_true, bne_iff_ne, true_iff]
          exact ⟨⟨hm0, hmd⟩, fun h => absurd h hd0⟩
  | EBool _ =>
    simp [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, STLC.Sf.shiftGo, noBadVar, hasTopVar0]
  | Abs t body ih =>
    simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, STLC.Sf.shiftGo,
      Sb_shift_eq_Sf, Expr.Abs.injEq, true_and, noBadVar, hasTopVar0]
    have hcut : 1 + (d : Int) = ((d + 1 : Nat) : Int) := by omega
    rw [hcut]
    have h := ih (TopVarGe_shift_one hs1) (TopVarGe_shift_one hs2)
    simpa using h
  | App f a ih1 ih2 =>
    simp only [STLC.Sb_subst_abs_no_incr.subst, STLC.Sf.subst, STLC.Sf.shiftGo,
      Expr.App.injEq, noBadVar, hasTopVar0, Bool.and_eq_true, Bool.or_eq_true]
    rw [ih1 hs1 hs2, ih2 hs1 hs2]
    constructor
    · rintro ⟨⟨hf1, hf2⟩, ⟨ha1, ha2⟩⟩
      refine ⟨⟨hf1, ha1⟩, fun hd hor => ?_⟩
      rcases hor with hf | ha
      · exact hf2 hd hf
      · exact ha2 hd ha
    · rintro ⟨⟨hf1, ha1⟩, himp⟩
      exact ⟨⟨hf1, fun hd hf => himp hd (Or.inl hf)⟩, ⟨ha1, fun hd ha => himp hd (Or.inr ha)⟩⟩

private theorem Sb_substTop_eq_Sf_iff (s1 s2 e : Expr) :
    STLC.Sb_subst_abs_no_incr.substTop s1 e = STLC.Sf.substTop s2 e ↔
      noBadVar 0 e = true ∧ (hasTopVar0 e = true → s1 = s2) := by
  unfold STLC.Sb_subst_abs_no_incr.substTop STLC.Sf.substTop
  rw [Sb_shift_eq_Sf, Sb_shift_eq_Sf]
  change STLC.Sf.shiftGo (-1) 0 (STLC.Sb_subst_abs_no_incr.subst 0 (STLC.Sf.shift 1 s1) e) =
      STLC.Sf.shiftGo (-1) 0 (STLC.Sf.subst 0 (STLC.Sf.shift 1 s2) e) ↔ _
  have h := Sb_subst_shift_eq_Sf_iff (d := 0) (s1 := STLC.Sf.shift 1 s1)
    (s2 := STLC.Sf.shift 1 s2) (e := e)
    (TopVarGe_shift_one (TopVarGe_zero s1)) (TopVarGe_shift_one (TopVarGe_zero s2))
  simp only [Int.ofNat_zero, true_implies] at h
  have h1 : STLC.Sf.shiftGo (-1) 0 (STLC.Sf.shift 1 s1) = s1 := shiftGo_neg_shiftGo_pos 0 s1
  have h2 : STLC.Sf.shiftGo (-1) 0 (STLC.Sf.shift 1 s2) = s2 := shiftGo_neg_shiftGo_pos 0 s2
  rw [h, h1, h2]

private theorem Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux :
    ∀ e : Expr, noNestedRedex e = true →
      (STLC.Sb_subst_abs_no_incr.pstep e = STLC.Sf.pstep e ↔ agreeFlat e = true)
  | Var _, _ => by simp [STLC.Sb_subst_abs_no_incr.pstep, STLC.Sf.pstep, agreeFlat]
  | EBool _, _ => by simp [STLC.Sb_subst_abs_no_incr.pstep, STLC.Sf.pstep, agreeFlat]
  | Abs t body, hnr => by
    rw [Sb_pstep_eq_Sf_iff_fromMaybe, Sb_fromMaybe_pstep_abs, STLC.Sf.fromMaybe_pstep_abs]
    simp only [Expr.Abs.injEq, true_and, agreeFlat, ← Sb_pstep_eq_Sf_iff_fromMaybe]
    exact Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux body hnr
  | App (Abs t e1) e2, hnr => by
    simp only [noNestedRedex, Bool.and_eq_true, Bool.not_eq_true'] at hnr
    rw [Sb_pstep_eq_Sf_iff_fromMaybe]
    change STLC.Sb_subst_abs_no_incr.substTop
          (STLC.Sb_subst_abs_no_incr.fromMaybe e2 (STLC.Sb_subst_abs_no_incr.pstep e2))
          (STLC.Sb_subst_abs_no_incr.fromMaybe e1 (STLC.Sb_subst_abs_no_incr.pstep e1)) =
        STLC.Sf.substTop (STLC.Sf.fromMaybe e2 (STLC.Sf.pstep e2))
          (STLC.Sf.fromMaybe e1 (STLC.Sf.pstep e1)) ↔ _
    rw [Sb_fromMaybe_pstep_of_hasRedex_false hnr.1, Sf_fromMaybe_pstep_of_hasRedex_false hnr.1,
      Sb_substTop_eq_Sf_iff, ← Sb_pstep_eq_Sf_iff_fromMaybe,
      Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux e2 hnr.2]
    simp only [agreeFlat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨hnb, himp⟩
      refine ⟨hnb, ?_⟩
      cases ht0 : hasTopVar0 e1 with
      | false => exact Or.inl rfl
      | true => exact Or.inr (himp ht0)
    · rintro ⟨hnb, hdisj⟩
      refine ⟨hnb, fun ht0 => ?_⟩
      rcases hdisj with hfalse | hag
      · rw [ht0] at hfalse; contradiction
      · exact hag
  | App (Var n) a, hnr => by
    simp only [noNestedRedex, Bool.true_and] at hnr
    rw [Sb_pstep_eq_Sf_iff_fromMaybe,
      Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    simp only [Expr.App.injEq, agreeFlat, Bool.true_and, ← Sb_pstep_eq_Sf_iff_fromMaybe]
    have hv : STLC.Sb_subst_abs_no_incr.pstep (Var n) = STLC.Sf.pstep (Var n) := rfl
    simp only [hv, true_and]
    exact Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux a hnr
  | App (EBool c) a, hnr => by
    simp only [noNestedRedex, Bool.true_and] at hnr
    rw [Sb_pstep_eq_Sf_iff_fromMaybe,
      Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    simp only [Expr.App.injEq, agreeFlat, Bool.true_and, ← Sb_pstep_eq_Sf_iff_fromMaybe]
    have hv : STLC.Sb_subst_abs_no_incr.pstep (EBool c) = STLC.Sf.pstep (EBool c) := rfl
    simp only [hv, true_and]
    exact Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux a hnr
  | App (App g c) a, hnr => by
    have hsp : noNestedRedex (App g c) = true ∧ noNestedRedex a = true := by
      simpa only [noNestedRedex, Bool.and_eq_true] using hnr
    rw [Sb_pstep_eq_Sf_iff_fromMaybe,
      Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
      STLC.Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
    simp only [Expr.App.injEq, agreeFlat, Bool.and_eq_true, ← Sb_pstep_eq_Sf_iff_fromMaybe]
    rw [Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux (App g c) hsp.1,
      Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux a hsp.2]

/-- **Exact pure-input footprint on non-nested redexes**: when no beta-redex sits inside another
beta-redex's body, `Sb.pstep x.e = Sf.pstep x.e ↔ agreeFlat x.e = true` (no simulation). -/
theorem Sb_pstep_eq_Sf_pstep_iff_agreeFlat (x : Input) (hnr : noNestedRedex x.e = true) :
    STLC.Sb_subst_abs_no_incr.pstep x.e = STLC.Sf.pstep x.e ↔ agreeFlat x.e = true :=
  Sb_pstep_eq_Sf_pstep_iff_agreeFlat_aux x.e hnr

theorem footprint_flat_sound (x : Input) (hnr : noNestedRedex x.e = true)
    (h : agreeFlat x.e = true) : STLC.Sb_subst_abs_no_incr.pstep x.e = STLC.Sf.pstep x.e :=
  (Sb_pstep_eq_Sf_pstep_iff_agreeFlat x hnr).mpr h

theorem footprint_flat_exact (x : Input) (hnr : noNestedRedex x.e = true)
    (h : agreeFlat x.e = false) : STLC.Sb_subst_abs_no_incr.pstep x.e ≠ STLC.Sf.pstep x.e := by
  intro heq
  have := (Sb_pstep_eq_Sf_pstep_iff_agreeFlat x hnr).mp heq
  rw [h] at this; contradiction

/-- On `noNestedRedex`, `b ⊆ ¬agreeFlat`. -/
theorem agreeFlat_eq_false_of_member (x : Input) (hv : Valid x)
    (hnr : noNestedRedex x.e = true) (hm : member x = true) :
    agreeFlat x.e = false := by
  cases hag : agreeFlat x.e with
  | false => rfl
  | true => exact absurd (footprint_flat_sound x hnr hag) (footprint_b_in_F x hv hm)

/-- Flat predicate-incompleteness witness (`B \ b` with `noNestedRedex = true`, size 9):
double mismatch in `App (Var 2) (Var 0)` at `d = 2` (gap kind 2 of `OUTCOME.md`), showing that
even on `noNestedRedex`, `¬agreeFlat \ b` contains both predicate incompleteness (`B \ b`) and
collateral change (`F \ B`, witnessed by `w_fix`). -/
def w_incompleteness_flat : Input :=
  ⟨App (Abs (TFun (TFun TBool TBool) TBool)
    (Abs (TFun TBool TBool) (Abs (TFun TBool TBool) (App (Var 2) (Var 0)))))
    (Abs (TFun TBool TBool) (EBool true))⟩

theorem incompleteness_flat_witness :
    Valid w_incompleteness_flat ∧ noNestedRedex w_incompleteness_flat.e = true ∧
      agreeFlat w_incompleteness_flat.e = false ∧ member w_incompleteness_flat = false ∧
      ¬ P w_incompleteness_flat ∧
      STLC.Sb_subst_abs_no_incr.pstep w_incompleteness_flat.e ≠
        STLC.Sf.pstep w_incompleteness_flat.e := by
  unfold Valid P Holds
  decide

/-- Double-bug cancellation witness (size 8): an inner `subst_abs_no_incr` bug leaves `Var 1` as
`Var 0` under `Abs TBool` (so `noBadVar 0 e1_b = false` and `Sb ≠ Sf` on the inner redex), and the
outer `subst_abs_no_incr` bug then substitutes `Var 0` with `EBool true` — recovering `Sf`'s exact
output `some (Abs TBool (EBool true))`. -/
def w_cancel : Input :=
  ⟨App (Abs TBool (App (Abs TBool (Abs TBool (Var 1))) (EBool true))) (EBool true)⟩

theorem double_bug_cancel_witness :
    let inner := App (Abs TBool (Abs TBool (Var 1))) (EBool true)
    Valid w_cancel ∧ noNestedRedex w_cancel.e = false ∧
      noBadVar 0 (STLC.Sb_subst_abs_no_incr.fromMaybe inner
        (STLC.Sb_subst_abs_no_incr.pstep inner)) = false ∧
      STLC.Sb_subst_abs_no_incr.pstep w_cancel.e = STLC.Sf.pstep w_cancel.e ∧
      STLC.Sb_subst_abs_no_incr.pstep inner ≠ STLC.Sf.pstep inner := by
  unfold Valid
  decide

end STLC.Claims.subst_abs_no_incr
