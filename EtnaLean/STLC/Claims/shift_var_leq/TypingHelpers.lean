import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Claims.shift_var_leq.Pred
/-!
# Typing sensitivity helpers for STLC/shift_var_leq

1. Equivalence between `hasFreeVar d e = false` and `NoOcc d e`, and context-invariance of
   `getTyp` at unused indices.
2. Unique sensitivity of STLC typing to a single free variable's type
   (`getTyp_ne_of_ctx_diff_at`): if `Γ₁` and `Γ₂` differ only at index `j` (`t0 ≠ tk`) and
   `hasFreeVar j e = true`, then `getTyp Γ₁ e = some τ → getTyp Γ₂ e ≠ some τ`.
-/

namespace STLC.Claims.shift_var_leq
open STLC Typ Expr STLC.SpecLib

theorem hasFreeVar_eq_false_iff_noOcc (d : Nat) (e : Expr) :
    hasFreeVar d e = false ↔ NoOcc d e := by
  induction e generalizing d with
  | Var m =>
    simp [hasFreeVar, NoOcc]
  | EBool _ =>
    simp [hasFreeVar, NoOcc]
  | Abs _ body ih =>
    simpa [hasFreeVar, NoOcc] using ih (d + 1)
  | App e1 e2 ih1 ih2 =>
    simp [hasFreeVar, NoOcc, ih1 d, ih2 d]

theorem hasFreeVarUnderAbs_true_eq (d : Nat) (e : Expr) :
    hasFreeVarUnderAbs true d e = hasFreeVar d e := by
  induction e generalizing d with
  | Var m => simp [hasFreeVarUnderAbs, hasFreeVar]
  | EBool _ => rfl
  | Abs _ body ih => simpa [hasFreeVarUnderAbs, hasFreeVar] using ih (d + 1)
  | App e1 e2 ih1 ih2 => simp [hasFreeVarUnderAbs, hasFreeVar, ih1 d, ih2 d]

theorem getTyp_eq_of_noOcc_diff (D G : Ctx) (t1 t2 : Typ) {e : Expr}
    (h : NoOcc D.length e) :
    getTyp (D ++ t1 :: G) e = getTyp (D ++ t2 :: G) e := by
  induction e generalizing D with
  | Var m =>
    simp only [NoOcc] at h
    simp only [getTyp_var]
    by_cases hlt : m < D.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have hgt : D.length < m := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have hsub : m - D.length = (m - D.length - 1) + 1 := by omega
      rw [hsub]
      rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [NoOcc] at h
    simp only [getTyp_abs]
    exact congrArg (Option.map (TFun t)) (ih (t :: D) h)
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at h
    simp only [getTyp_app, ih1 D h.1, ih2 D h.2]

/-! ## Unique sensitivity of STLC typing to a single free variable -/

/-- Size of a simple type, strictly decreasing to proper sub-types. -/
def typSize : Typ → Nat
  | TBool => 1
  | TFun a b => 1 + typSize a + typSize b

/-- Prefix a list of arrow domains onto a return type. -/
def mkFuns : List Typ → Typ → Typ
  | [], r => r
  | t :: ts, r => TFun t (mkFuns ts r)

theorem mkFuns_inj {ts : List Typ} {r1 r2 : Typ} (h : mkFuns ts r1 = mkFuns ts r2) :
    r1 = r2 := by
  induction ts with
  | nil => exact h
  | cons t ts ih =>
    simp only [mkFuns] at h
    injection h with _ h'
    exact ih h'

theorem typSize_le_mkFuns (ts : List Typ) (r : Typ) :
    typSize r ≤ typSize (mkFuns ts r) := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [mkFuns, typSize]
    omega

/-- `(v1, v2)` is obtained from `(u1, u2)` by peeling equal-domain arrows along the right spine. -/
inductive EqDomSuffix : Typ → Typ → Typ → Typ → Prop where
  | refl (u1 u2 : Typ) : EqDomSuffix u1 u2 u1 u2
  | step {A B1 B2 v1 v2 : Typ} :
      EqDomSuffix B1 B2 v1 v2 → EqDomSuffix (TFun A B1) (TFun A B2) v1 v2

theorem EqDomSuffix.trans {a1 a2 b1 b2 c1 c2 : Typ}
    (h1 : EqDomSuffix a1 a2 b1 b2) (h2 : EqDomSuffix b1 b2 c1 c2) :
    EqDomSuffix a1 a2 c1 c2 := by
  induction h1 with
  | refl => exact h2
  | step _ ih => exact EqDomSuffix.step (ih h2)

theorem EqDomSuffix.snoc {u1 u2 A B1 B2 : Typ}
    (h : EqDomSuffix u1 u2 (TFun A B1) (TFun A B2)) :
    EqDomSuffix u1 u2 B1 B2 :=
  h.trans (.step (.refl B1 B2))

theorem EqDomSuffix.size_le {u1 u2 v1 v2 : Typ} (h : EqDomSuffix u1 u2 v1 v2) :
    typSize v1 ≤ typSize u1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [typSize]
    omega

/-- Once an `EqDomSuffix` pair reaches distinct domains `A1 ≠ A2`, it cannot be peeled further,
    so every `EqDomSuffix` pair of `(u1, u2)` has first component at least as large. -/
theorem EqDomSuffix.size_le_of_dom_ne {u1 u2 A1 B1 A2 B2 q1 q2 : Typ}
    (h1 : EqDomSuffix u1 u2 (TFun A1 B1) (TFun A2 B2))
    (hne : A1 ≠ A2)
    (h2 : EqDomSuffix u1 u2 q1 q2) :
    typSize (TFun A1 B1) ≤ typSize q1 := by
  induction h2 with
  | refl => exact h1.size_le
  | step _ ih =>
    cases h1 with
    | refl => exact absurd rfl hne
    | step h1' => exact ih h1'

/-- Invariant linking the types `(τ1, τ2)` of any term mentioning `Var j` in contexts differing
    only at `j` (`t0` vs `tk`). -/
def TypDiff (t0 tk τ1 τ2 : Typ) : Prop :=
  ∃ ts r1 r2, EqDomSuffix t0 tk r1 r2 ∧ r1 ≠ r2 ∧ τ1 = mkFuns ts r1 ∧ τ2 = mkFuns ts r2

theorem TypDiff.ne {t0 tk τ1 τ2 : Typ} (h : TypDiff t0 tk τ1 τ2) : τ1 ≠ τ2 := by
  rcases h with ⟨ts, r1, r2, _, hne, rfl, rfl⟩
  intro heq
  exact hne (mkFuns_inj heq)

theorem typDiff_of_ctx_diff_at (D G : Ctx) {t0 tk : Typ} (hne : t0 ≠ tk)
    {e : Expr} {τ1 τ2 : Typ}
    (hfree : hasFreeVar D.length e = true)
    (h1 : getTyp (D ++ t0 :: G) e = some τ1)
    (h2 : getTyp (D ++ tk :: G) e = some τ2) :
    TypDiff t0 tk τ1 τ2 := by
  induction e generalizing D τ1 τ2 with
  | Var m =>
    simp only [hasFreeVar, beq_iff_eq] at hfree
    subst hfree
    simp only [getTyp_var, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨[], t0, tk, EqDomSuffix.refl t0 tk, hne, rfl, rfl⟩
  | EBool _ =>
    simp [hasFreeVar] at hfree
  | Abs t body ih =>
    simp only [hasFreeVar] at hfree
    obtain ⟨U1, rfl, hb1⟩ := getTyp_abs_some h1
    obtain ⟨U2, rfl, hb2⟩ := getTyp_abs_some h2
    have hlen : (t :: D).length = D.length + 1 := rfl
    rcases ih (t :: D) (hlen ▸ hfree) hb1 hb2 with ⟨ts, r1, r2, hsuf, hrne, rfl, rfl⟩
    exact ⟨t :: ts, r1, r2, hsuf, hrne, rfl, rfl⟩
  | App f a ihf iha =>
    obtain ⟨A1, hf1, ha1⟩ := getTyp_app_some h1
    obtain ⟨A2, hf2, ha2⟩ := getTyp_app_some h2
    simp only [hasFreeVar, Bool.or_eq_true] at hfree
    cases hff : hasFreeVar D.length f with
    | false =>
      have hfa : hasFreeVar D.length a = true := by
        rcases hfree with hf | ha
        · rw [hff] at hf; contradiction
        · exact ha
      have hno : NoOcc D.length f := (hasFreeVar_eq_false_iff_noOcc D.length f).mp hff
      have hfeq : getTyp (D ++ t0 :: G) f = getTyp (D ++ tk :: G) f :=
        getTyp_eq_of_noOcc_diff D G t0 tk hno
      rw [hf1, hf2] at hfeq
      injection hfeq with hfun
      injection hfun with hA _
      have hda := iha D hfa ha1 ha2
      exact absurd hA hda.ne
    | true =>
      have hdf := ihf D hff hf1 hf2
      cases hfa : hasFreeVar D.length a with
      | false =>
        have hno : NoOcc D.length a := (hasFreeVar_eq_false_iff_noOcc D.length a).mp hfa
        have haeq : getTyp (D ++ t0 :: G) a = getTyp (D ++ tk :: G) a :=
          getTyp_eq_of_noOcc_diff D G t0 tk hno
        rw [ha1, ha2] at haeq
        injection haeq with hA
        subst hA
        rcases hdf with ⟨ts, r1, r2, hsuf, hrne, hmk1, hmk2⟩
        cases ts with
        | nil =>
          simp only [mkFuns] at hmk1 hmk2
          subst hmk1; subst hmk2
          have hτne : τ1 ≠ τ2 := by
            intro heq; subst heq; exact hrne rfl
          exact ⟨[], τ1, τ2, hsuf.snoc, hτne, rfl, rfl⟩
        | cons T ts' =>
          simp only [mkFuns] at hmk1 hmk2
          injection hmk1 with _ hτ1
          injection hmk2 with _ hτ2
          exact ⟨ts', r1, r2, hsuf, hrne, hτ1, hτ2⟩
      | true =>
        have hda := iha D hfa ha1 ha2
        have hAne : A1 ≠ A2 := hda.ne
        rcases hdf with ⟨tsf, r1, r2, hsuff, _, hmkf1, hmkf2⟩
        rcases hda with ⟨tsa, q1, q2, hsufa, _, hmka1, _⟩
        cases tsf with
        | cons T tsf' =>
          simp only [mkFuns] at hmkf1 hmkf2
          injection hmkf1 with hA1 _
          injection hmkf2 with hA2 _
          exact absurd (hA1.trans hA2.symm) hAne
        | nil =>
          simp only [mkFuns] at hmkf1 hmkf2
          subst hmkf1; subst hmkf2
          have hle1 : typSize (TFun A1 τ1) ≤ typSize q1 :=
            hsuff.size_le_of_dom_ne hAne hsufa
          have hle2 : typSize q1 ≤ typSize A1 := by
            rw [hmka1]
            exact typSize_le_mkFuns tsa q1
          simp only [typSize] at hle1
          omega

/-- Changing a single used variable's type in a context strictly changes or breaks typing. -/
theorem getTyp_ne_of_ctx_diff_at (D G : Ctx) {t0 tk : Typ} (hne : t0 ≠ tk)
    {e : Expr} {τ : Typ}
    (hfree : hasFreeVar D.length e = true)
    (h1 : getTyp (D ++ t0 :: G) e = some τ) :
    getTyp (D ++ tk :: G) e ≠ some τ := by
  intro h2
  exact (typDiff_of_ctx_diff_at D G hne hfree h1 h2).ne rfl

end STLC.Claims.shift_var_leq
