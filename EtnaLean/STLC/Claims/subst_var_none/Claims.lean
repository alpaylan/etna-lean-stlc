import EtnaLean.STLC.Claims.subst_var_none.Pred
import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Lib.Sf
/-!
# STLC/subst_var_none: bug-quantification claims

Mutant `subst_var_none` replaces `subst`'s `Var` arm with `Var m` (ignoring `s`), so
`Sb.subst n s e = e` and `Sb.substTop s e = Sb.shift (-1) e`.

Claims (S = `pstep`, P = `SinglePreserve`, b = `member`):
- **BS (`bug_sound`)**: PROVED unconditionally (`Valid x → member x = true → ¬ P x`).
  Proved directly from `SpecLib` / `Lib.Typing` without using any `Lib.Sf` theorem.
- **FC (`fix_correct`)**: PROVED unconditionally (`Valid x → member x = true → Pf x`),
  from `SpecSf.prop_SinglePreserve_holds`.
- **FS (`fix_sound_refuted`)**: REFUTED by minimal size-5 witness `fsWitness`.
- **FS quantified**:
  - Projection `alpha o := o.map SpecLib.mt` with factoring lemmas (`prop_SinglePreserve_factors_Sb`,
    `prop_SinglePreserve_factors_Sf`, `P_iff_alpha_eq`); `no_projection_on_not_member` shows no
    projection through which `P` factors can hold on all of `¬member` (because `member` is
    partial).
  - `no_refinement`: no function `r` satisfies `Sf x = r (Sb x)` on valid inputs.
  - Relationship between `b` and the semantic footprint `F = { x | Valid x ∧ Sb x ≠ Sf x }`:
    `b ⊆ F` (`Sb_ne_Sf_of_member`), while `F ∖ b` splits into predicate incompleteness `B ∖ b`
    (`incompleteness_witness`, size 8) and collateral term changes `F ∖ B`
    (`collateral_witness`, size 5).
  - Pure-input footprints (no simulation):
    1. Sound on all inputs: `!hasUsedRedex x.e → Sb x = Sf x` (`fix_sound_of_no_used_redex`).
    2. Exact `substTop` characterization (`Sb_substTop_eq_Sf_substTop_iff`) and exact pure-input
       footprint `cleanAgree` on non-nested-redex inputs (`Sb_pstep_eq_Sf_pstep_iff_cleanAgree`).
    3. `nested_collision_witness` illustrates why nesting allows clamping collisions across
       redexes (`Sb.pstep e = Sf.pstep e` despite `Sb.pstep e1 ≠ Sf.pstep e1`).
-/

namespace STLC.Claims.subst_var_none
open STLC Typ Expr STLC.SpecLib Etna

/-! ## Shared basic helpers for `Sb` and `Sf` -/

theorem Sb_subst_eq (n : Nat) (s e : Expr) :
    Sb_subst_var_none.subst n s e = e := by
  induction e generalizing n s with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_subst_var_none.subst, ih]
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_subst_var_none.subst, ih1, ih2]

theorem Sb_substTop_eq (s e : Expr) :
    Sb_subst_var_none.substTop s e = Sb_subst_var_none.shiftGo (-1) 0 e := by
  simp only [Sb_subst_var_none.substTop, Sb_subst_var_none.shift, Sb_subst_eq]

theorem Sb_fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    Sb_subst_var_none.fromMaybe (Abs t e) (Sb_subst_var_none.pstep (Abs t e)) =
      Abs t (Sb_subst_var_none.fromMaybe e (Sb_subst_var_none.pstep e)) := by
  simp only [Sb_subst_var_none.pstep, Option.bind_eq_bind]
  cases Sb_subst_var_none.pstep e <;> rfl

theorem Sb_fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb_subst_var_none.fromMaybe (App e1 e2) (Sb_subst_var_none.pstep (App e1 e2)) =
      App (Sb_subst_var_none.fromMaybe e1 (Sb_subst_var_none.pstep e1))
          (Sb_subst_var_none.fromMaybe e2 (Sb_subst_var_none.pstep e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [Sb_subst_var_none.pstep]
    cases Sb_subst_var_none.pstep (Var n) <;> cases Sb_subst_var_none.pstep e2 <;> rfl
  | EBool b =>
    simp only [Sb_subst_var_none.pstep]
    cases Sb_subst_var_none.pstep (EBool b) <;> cases Sb_subst_var_none.pstep e2 <;> rfl
  | App f a =>
    simp only [Sb_subst_var_none.pstep]
    cases Sb_subst_var_none.pstep (App f a) <;> cases Sb_subst_var_none.pstep e2 <;> rfl

theorem Sb_pstep_eq_none_iff_hasRedex_false (e : Expr) :
    Sb_subst_var_none.pstep e = none ↔ hasRedex e = false := by
  induction e with
  | Var _ => simp [Sb_subst_var_none.pstep, hasRedex]
  | EBool _ => simp [Sb_subst_var_none.pstep, hasRedex]
  | Abs t e ih =>
    simp only [Sb_subst_var_none.pstep, hasRedex, Option.bind_eq_bind]
    cases h : Sb_subst_var_none.pstep e <;> simpa [h] using ih
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sb_subst_var_none.pstep, hasRedex]
    | Var _ | EBool _ | App _ _ =>
      simp only [Sb_subst_var_none.pstep, hasRedex, Bool.or_eq_false_iff]
      cases h1 : Sb_subst_var_none.pstep _ <;> cases h2 : Sb_subst_var_none.pstep e2 <;>
        simp_all

theorem Sb_pstep_isSome_iff_hasRedex (e : Expr) :
    (∃ e', Sb_subst_var_none.pstep e = some e') ↔ hasRedex e = true := by
  cases h : Sb_subst_var_none.pstep e with
  | none =>
    have hf := (Sb_pstep_eq_none_iff_hasRedex_false e).mp h
    simp [hf]
  | some e' =>
    have ht : hasRedex e ≠ false := fun hf => by
      have hn := (Sb_pstep_eq_none_iff_hasRedex_false e).mpr hf
      rw [h] at hn
      cases hn
    cases hr : hasRedex e with
    | false => exact absurd hr ht
    | true => simp

theorem usesVar_eq_false_iff_noOcc (c : Nat) (e : Expr) :
    usesVar c e = false ↔ NoOcc c e := by
  induction e generalizing c with
  | Var n =>
    simp only [usesVar, NoOcc, beq_eq_false_iff_ne]
  | EBool _ =>
    simp [usesVar, NoOcc]
  | Abs _ e ih =>
    exact ih (c + 1)
  | App e1 e2 ih1 ih2 =>
    simp only [usesVar, NoOcc, Bool.or_eq_false_iff, ih1 c, ih2 c]

theorem P_iff_of_mt {x : Input} {T : Typ} (h : SpecLib.mt x.e = some T) :
    P x ↔ ∀ e', Sb_subst_var_none.pstep x.e = some e' → getTyp [] e' = some T := by
  unfold P Holds SpecSb_subst_var_none.prop_SinglePreserve
  rw [h]
  dsimp only
  cases hm : mtypeCheck (Sb_subst_var_none.pstep x.e) T with
  | true =>
    constructor
    · intro _; exact mtypeCheck_eq_true_iff.mp hm
    · intro _; decide
  | false =>
    constructor
    · intro hne; exact absurd rfl hne
    · intro hall
      have ht := mtypeCheck_eq_true_iff.mpr hall
      rw [hm] at ht
      cases ht

/-! ## 1. Bug Soundness (BS): `Valid x → member x = true → ¬ P x`

Proved unconditionally without using any theorem from `STLC.Lib.Sf`. -/

/-! ### 1a. Clause 1: `hasUnboundSurvivingVar` -/

/-- `e` has a variable outside every `Abs` (including inside `App` arguments). -/
def hasTopVar : Expr → Bool
  | Var _ => true
  | EBool _ => false
  | Abs _ _ => false
  | App e1 e2 => hasTopVar e1 || hasTopVar e2

theorem hasTopVar_shiftGo (d c : Int) (e : Expr) :
    hasTopVar (Sb_subst_var_none.shiftGo d c e) = hasTopVar e := by
  induction e generalizing c with
  | Var _ =>
    simp only [Sb_subst_var_none.shiftGo]
    split <;> rfl
  | EBool _ => rfl
  | Abs _ _ => rfl
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_subst_var_none.shiftGo, hasTopVar, ih1, ih2]

theorem getTyp_nil_eq_none_of_hasTopVar {e : Expr} (h : hasTopVar e = true) :
    getTyp [] e = none := by
  induction e with
  | Var _ => rfl
  | EBool _ => simp [hasTopVar] at h
  | Abs _ _ => simp [hasTopVar] at h
  | App e1 e2 ih1 ih2 =>
    simp only [hasTopVar, Bool.or_eq_true] at h
    rw [getTyp_app]
    cases h with
    | inl h1 =>
      rw [ih1 h1]
      rfl
    | inr h2 =>
      rw [ih2 h2]
      cases getTyp [] e1 with
      | none => rfl
      | some t1 => cases t1 <;> rfl

theorem hasRedex_of_hasUnboundSurvivingVar :
    ∀ {e : Expr} {T : Typ},
      getTyp [] e = some T → hasUnboundSurvivingVar e = true → hasRedex e = true
  | Var _, _, ht, _ => by simp [getTyp] at ht
  | EBool _, _, _, hu => by simp [hasUnboundSurvivingVar] at hu
  | Abs _ _, _, _, hu => by simp [hasUnboundSurvivingVar] at hu
  | App (Abs _ _) _, _, _, _ => rfl
  | App (Var n) e2, _, ht, hu => by
    obtain ⟨_, h1, _⟩ := getTyp_app_some ht
    simp [getTyp] at h1
  | App (EBool b) e2, _, ht, hu => by
    obtain ⟨_, h1, _⟩ := getTyp_app_some ht
    simp [getTyp] at h1
  | App (App f a) e2, _, ht, hu => by
    obtain ⟨_, h1, h2⟩ := getTyp_app_some ht
    simp only [hasUnboundSurvivingVar, Bool.or_eq_true] at hu
    simp only [hasRedex, Bool.or_eq_true]
    cases hu with
    | inl hu1 => exact Or.inl (hasRedex_of_hasUnboundSurvivingVar h1 hu1)
    | inr hu2 => exact Or.inr (hasRedex_of_hasUnboundSurvivingVar h2 hu2)

theorem hasTopVar_fromMaybe_pstep_of_hasUnboundSurvivingVar :
    ∀ {e : Expr}, hasUnboundSurvivingVar e = true →
      hasTopVar (Sb_subst_var_none.fromMaybe e (Sb_subst_var_none.pstep e)) = true
  | Var _, _ => rfl
  | EBool _, hu => by simp [hasUnboundSurvivingVar] at hu
  | Abs _ _, hu => by simp [hasUnboundSurvivingVar] at hu
  | App (Abs _ b) _, hu => by
    simp only [hasUnboundSurvivingVar] at hu
    simp only [Sb_subst_var_none.pstep, Sb_subst_var_none.fromMaybe, Sb_substTop_eq,
      hasTopVar_shiftGo]
    exact hasTopVar_fromMaybe_pstep_of_hasUnboundSurvivingVar hu
  | App (Var n) e2, _ => by
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    rfl
  | App (EBool b) e2, hu => by
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    simp only [hasUnboundSurvivingVar, Bool.false_or] at hu
    simp only [hasTopVar, Bool.or_eq_true]
    exact Or.inr (hasTopVar_fromMaybe_pstep_of_hasUnboundSurvivingVar hu)
  | App (App f a) e2, hu => by
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    simp only [hasUnboundSurvivingVar, Bool.or_eq_true] at hu
    simp only [hasTopVar, Bool.or_eq_true]
    cases hu with
    | inl hu1 => exact Or.inl (hasTopVar_fromMaybe_pstep_of_hasUnboundSurvivingVar hu1)
    | inr hu2 => exact Or.inr (hasTopVar_fromMaybe_pstep_of_hasUnboundSurvivingVar hu2)

theorem not_P_of_hasUnboundSurvivingVar {x : Input} (hv : Valid x)
    (hu : hasUnboundSurvivingVar x.e = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have hr := hasRedex_of_hasUnboundSurvivingVar hT hu
  obtain ⟨e', he'⟩ := (Sb_pstep_isSome_iff_hasRedex x.e).mpr hr
  have htop := hasTopVar_fromMaybe_pstep_of_hasUnboundSurvivingVar hu
  rw [he'] at htop
  simp only [Sb_subst_var_none.fromMaybe] at htop
  have hnone := getTyp_nil_eq_none_of_hasTopVar htop
  intro hp
  have heq := (P_iff_of_mt hT).mp hp e' he'
  rw [hnone] at heq
  cases heq

/-! ### 1b. Sibling preservation when `hasUsedRedex e = false` -/

theorem getTyp_Sb_shiftGo_neg_eq (D G : Ctx) (A : Typ) {e : Expr} (h : NoOcc D.length e) :
    getTyp (D ++ G) (Sb_subst_var_none.shiftGo (-1) (D.length : Int) e) =
      getTyp (D ++ A :: G) e := by
  induction e generalizing D with
  | Var n =>
    simp only [NoOcc] at h
    simp only [Sb_subst_var_none.shiftGo, Int.toNat_natCast]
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
    simp only [Sb_subst_var_none.shiftGo, getTyp_abs]
    have hlen : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]
      omega
    rw [hlen]
    exact congrArg (Option.map (TFun t)) (ih (t :: D) h)
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at h
    simp only [Sb_subst_var_none.shiftGo, getTyp_app, ih1 D h.1, ih2 D h.2]

theorem noOcc_Sb_shiftGo_neg (e : Expr) (c k : Nat)
    (hk : k = 0 → NoOcc 0 e) (hc : NoOcc (c + 1 + k) e) :
    NoOcc (c + k) (Sb_subst_var_none.shiftGo (-1) (k : Int) e) := by
  induction e generalizing k with
  | Var n =>
    simp only [NoOcc] at hc
    simp only [Sb_subst_var_none.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [NoOcc]
      omega
    · rename_i hge
      have hpos : 1 ≤ n := by
        cases k with
        | zero =>
          have h0 : n ≠ 0 := hk rfl
          omega
        | succ _ => omega
      simp only [NoOcc]
      omega
  | EBool _ => trivial
  | Abs t e ih =>
    simp only [NoOcc] at hc
    simp only [Sb_subst_var_none.shiftGo, NoOcc]
    have hcut : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hcut]
    have h1 : c + 1 + k + 1 = c + 1 + (k + 1) := by omega
    have h2 : c + k + 1 = c + (k + 1) := by omega
    rw [h2]
    exact ih (k + 1) (fun h => by omega) (by rwa [← h1])
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at hc
    exact ⟨ih1 k (fun h => (hk h).1) hc.1, ih2 k (fun h => (hk h).2) hc.2⟩

theorem noOcc_fromMaybe_Sb_pstep :
    ∀ {e : Expr}, hasUsedRedex e = false →
      ∀ {c : Nat}, NoOcc c e →
        NoOcc c (Sb_subst_var_none.fromMaybe e (Sb_subst_var_none.pstep e))
  | Var _, _, _, h => h
  | EBool _, _, _, _ => trivial
  | Abs t e, hnu, _, h => by
    rw [Sb_fromMaybe_pstep_abs]
    exact noOcc_fromMaybe_Sb_pstep (e := e) hnu h
  | App (Abs _ b) _, hnu, c, h => by
    simp only [hasUsedRedex, Bool.or_eq_false_iff] at hnu
    simp only [NoOcc] at h
    dsimp only [Sb_subst_var_none.pstep, Sb_subst_var_none.fromMaybe]
    rw [Sb_substTop_eq]
    have h0 : NoOcc 0 (Sb_subst_var_none.fromMaybe b (Sb_subst_var_none.pstep b)) :=
      noOcc_fromMaybe_Sb_pstep (e := b) hnu.2 ((usesVar_eq_false_iff_noOcc 0 b).mp hnu.1)
    have hc : NoOcc (c + 1) (Sb_subst_var_none.fromMaybe b (Sb_subst_var_none.pstep b)) :=
      noOcc_fromMaybe_Sb_pstep (e := b) hnu.2 h.1
    exact noOcc_Sb_shiftGo_neg _ c 0 (fun _ => h0) hc
  | App (Var n) e2, hnu, _, h => by
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    simp only [hasUsedRedex, Bool.false_or] at hnu
    simp only [NoOcc] at h
    exact ⟨h.1, noOcc_fromMaybe_Sb_pstep (e := e2) hnu h.2⟩
  | App (EBool b) e2, hnu, _, h => by
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    simp only [hasUsedRedex, Bool.false_or] at hnu
    simp only [NoOcc] at h
    exact ⟨trivial, noOcc_fromMaybe_Sb_pstep (e := e2) hnu h.2⟩
  | App (App f a) e2, hnu, _, h => by
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    simp only [hasUsedRedex, Bool.or_eq_false_iff] at hnu
    simp only [NoOcc] at h
    exact ⟨noOcc_fromMaybe_Sb_pstep (e := App f a) hnu.1 h.1,
           noOcc_fromMaybe_Sb_pstep (e := e2) hnu.2 h.2⟩

theorem getTyp_fromMaybe_Sb_pstep_of_noUsedRedex :
    ∀ {e : Expr} {ctx : Ctx} {T : Typ},
      getTyp ctx e = some T → hasUsedRedex e = false →
        getTyp ctx (Sb_subst_var_none.fromMaybe e (Sb_subst_var_none.pstep e)) = some T
  | Var _, _, _, h, _ => h
  | EBool _, _, _, h, _ => h
  | Abs t e, _, _, h, hnu => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some h
    rw [Sb_fromMaybe_pstep_abs, getTyp_abs,
      getTyp_fromMaybe_Sb_pstep_of_noUsedRedex (e := e) hu hnu]
    rfl
  | App (Abs t b) _, ctx, _, h, hnu => by
    obtain ⟨A, h1, _⟩ := getTyp_app_some h
    obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
    injection hfun with ht hu
    subst ht; subst hu
    simp only [hasUsedRedex, Bool.or_eq_false_iff] at hnu
    dsimp only [Sb_subst_var_none.pstep, Sb_subst_var_none.fromMaybe]
    rw [Sb_substTop_eq]
    have hb' := getTyp_fromMaybe_Sb_pstep_of_noUsedRedex (e := b) hb hnu.2
    have hno : NoOcc ([] : Ctx).length
        (Sb_subst_var_none.fromMaybe b (Sb_subst_var_none.pstep b)) :=
      noOcc_fromMaybe_Sb_pstep (e := b) hnu.2 ((usesVar_eq_false_iff_noOcc 0 b).mp hnu.1)
    exact (getTyp_Sb_shiftGo_neg_eq [] ctx A hno).trans hb'
  | App (Var n) e2, _, _, h, hnu => by
    obtain ⟨_, h1, h2⟩ := getTyp_app_some h
    simp only [hasUsedRedex, Bool.false_or] at hnu
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    exact getTyp_app_of_eq h1 (getTyp_fromMaybe_Sb_pstep_of_noUsedRedex (e := e2) h2 hnu)
  | App (EBool b) e2, _, _, h, _ => by
    obtain ⟨_, h1, _⟩ := getTyp_app_some h
    simp [getTyp] at h1
  | App (App f a) e2, _, _, h, hnu => by
    obtain ⟨_, h1, h2⟩ := getTyp_app_some h
    simp only [hasUsedRedex, Bool.or_eq_false_iff] at hnu
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    exact getTyp_app_of_eq
      (getTyp_fromMaybe_Sb_pstep_of_noUsedRedex (e := App f a) h1 hnu.1)
      (getTyp_fromMaybe_Sb_pstep_of_noUsedRedex (e := e2) h2 hnu.2)

/-! ### 1c. Single-shift non-preservation for redex-free bodies -/

/-- Size of a simple type (used for strict subtype contradictions). -/
def typSize : Typ → Nat
  | TBool => 1
  | TFun a b => 1 + typSize a + typSize b

/-- Right-associated iterated function arrow `d₁ → d₂ → ... → r`. -/
def arrows : List Typ → Typ → Typ
  | [], r => r
  | d :: ds, r => TFun d (arrows ds r)

theorem arrows_append (ds1 ds2 : List Typ) (r : Typ) :
    arrows (ds1 ++ ds2) r = arrows ds1 (arrows ds2 r) := by
  induction ds1 with
  | nil => rfl
  | cons d ds1 ih => simp [arrows, ih]

theorem typSize_le_arrows (ds : List Typ) (r : Typ) :
    typSize r ≤ typSize (arrows ds r) := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    simp only [arrows, typSize]
    omega

theorem typSize_lt_arrows_of_getElem? {ds : List Typ} {r x : Typ} {i : Nat}
    (h : ds[i]? = some x) : typSize x < typSize (arrows ds r) := by
  induction ds generalizing i with
  | nil => simp at h
  | cons d ds ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [arrows, typSize]
      omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have hlt := ih h
      simp only [arrows, typSize]
      omega

theorem arrows_eq_of_length_le {ds1 ds2 : List Typ} {r1 r2 : Typ}
    (heq : arrows ds1 r1 = arrows ds2 r2) (hle : ds2.length ≤ ds1.length) :
    r2 = arrows (ds1.drop ds2.length) r1 := by
  induction ds2 generalizing ds1 with
  | nil =>
    simpa [arrows] using heq.symm
  | cons d2 ds2 ih =>
    cases ds1 with
    | nil => simp at hle
    | cons d1 ds1 =>
      simp only [arrows, TFun.injEq] at heq
      simp only [List.length_cons, List.drop_succ_cons]
      exact ih heq.2 (by simpa using hle)

theorem arrows_eq_getElem?_of_length_lt {ds1 ds2 : List Typ} {X Y r2 : Typ}
    (heq : arrows ds1 (TFun X Y) = arrows ds2 r2) (hlt : ds1.length < ds2.length) :
    ds2[ds1.length]? = some X := by
  induction ds1 generalizing ds2 with
  | nil =>
    cases ds2 with
    | nil => simp at hlt
    | cons d2 ds2 =>
      simp only [arrows, TFun.injEq] at heq
      simp [heq.1]
  | cons d1 ds1 ih =>
    cases ds2 with
    | nil => simp at hlt
    | cons d2 ds2 =>
      simp only [arrows, TFun.injEq] at heq
      simp only [List.length_cons, List.getElem?_cons_succ]
      exact ih heq.2 (by simpa using hlt)

theorem getLast?_eq_getElem?_sub_one (l : List Typ) (hne : l ≠ []) :
    l[l.length - 1]? = l.getLast? := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l' =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.getElem?_cons_succ,
        List.getLast?_cons_cons]
      have hne' : b :: l' ≠ [] := by simp
      simpa [List.length_cons] using ih hne'

theorem orElse_getLast?_cons (a : Typ) (l us : List Typ) (o : Option Typ) :
    ((a :: l).getLast? <|> us.head? <|> o) = (l.getLast? <|> (a :: us).head? <|> o) := by
  cases l with
  | nil => rfl
  | cons b l' =>
    rw [List.getLast?_cons_cons]
    have hne : (b :: l').getLast?.isSome = true := by simp
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hne
    rw [hx]
    rfl

theorem hasRedex_app_eq_false {a b : Expr} (h : hasRedex (App a b) = false) :
    (∀ ty body, a ≠ Abs ty body) ∧ hasRedex a = false ∧ hasRedex b = false := by
  cases a with
  | Abs ty body => simp [hasRedex] at h
  | Var _ =>
    simp only [hasRedex, Bool.false_or] at h
    exact ⟨(by intro _ _ hc; cases hc), rfl, h⟩
  | EBool _ =>
    simp only [hasRedex, Bool.false_or] at h
    exact ⟨(by intro _ _ hc; cases hc), rfl, h⟩
  | App _ _ =>
    simp only [hasRedex, Bool.or_eq_false_iff] at h
    exact ⟨(by intro _ _ hc; cases hc), h.1, h.2⟩

/-- Core single-shift invariant on redex-free terms:
1. Any type change `T ≠ T'` arises from stripping the same argument types `Ds` off `t` and its
   replacement type `tr`, then wrapping both in the same `Abs` prefix `Us`.
2. Any flagged mismatched occurrence (`usesVarWithMismatch = true`) forces `T ≠ T'`. -/
theorem shiftGo_neg_redexFree {u : Expr} (hnr : hasRedex u = false) :
    ∀ (inner ctx : Ctx) (t T T' : Typ),
      getTyp (inner ++ t :: ctx) u = some T →
      getTyp (inner ++ ctx) (Sb_subst_var_none.shiftGo (-1) (inner.length : Int) u) = some T' →
      (T ≠ T' →
        ∃ (Us Ds : List Typ) (Rt Rtr tr : Typ),
          ((∀ ty b, u ≠ Abs ty b) → Us = []) ∧
          t = arrows Ds Rt ∧
          T = arrows Us Rt ∧
          tr = arrows Ds Rtr ∧
          T' = arrows Us Rtr ∧
          some tr = (inner.getLast? <|> Us.head? <|> ctx[0]?)) ∧
      (usesVarWithMismatch t ctx[0]? inner.length inner.getLast? u = true → T ≠ T') := by
  induction u with
  | Var n =>
    intro inner ctx t T T' h1 h2
    simp only [Sb_subst_var_none.shiftGo, Int.toNat_natCast] at h2
    by_cases hlt : n < inner.length
    · simp only [hlt, ↓reduceIte, getTyp_var, List.getElem?_append_left hlt] at h2
      simp only [getTyp_var, List.getElem?_append_left hlt] at h1
      rw [h1] at h2
      injection h2 with heq
      have hne : (n == inner.length) = false := beq_false_of_ne (by omega)
      refine ⟨fun h => absurd heq h, fun hm => by simp [usesVarWithMismatch, hne] at hm⟩
    · by_cases heq_n : n = inner.length
      · subst heq_n
        simp only [getTyp_var, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        simp only [hlt, ↓reduceIte, getTyp_var] at h2
        cases inner with
        | nil =>
          have h0 : ((0 : Int) + (-1)).toNat = 0 := rfl
          simp only [List.length_nil, List.nil_append, Int.ofNat_zero, h0] at h2
          constructor
          · intro _
            refine ⟨[], [], t, T', T', fun _ => rfl, rfl, rfl, rfl, rfl, ?_⟩
            simpa using h2.symm
          · intro hm
            simp only [usesVarWithMismatch, beq_self_eq_true, ↓reduceIte, List.getLast?_nil,
              h2, bne_iff_ne, ne_eq, Option.some.injEq] at hm
            exact Ne.symm hm
        | cons a l =>
          have hidx : (((a :: l).length : Int) + (-1)).toNat = (a :: l).length - 1 := by
            simp only [List.length_cons]; omega
          rw [hidx, List.getElem?_append_left (by simp only [List.length_cons]; omega),
              getLast?_eq_getElem?_sub_one (a :: l) (by simp)] at h2
          constructor
          · intro _
            refine ⟨[], [], t, T', T', fun _ => rfl, rfl, rfl, rfl, rfl, ?_⟩
            simp [h2]
          · intro hm
            simp only [usesVarWithMismatch, beq_self_eq_true, ↓reduceIte, h2, bne_iff_ne,
              ne_eq, Option.some.injEq] at hm
            exact Ne.symm hm
      · have hgt : inner.length < n := by omega
        have hidx : ((n : Int) + (-1)).toNat = n - 1 := by omega
        simp only [hlt, ↓reduceIte, hidx, getTyp_var] at h2
        rw [List.getElem?_append_right (by omega)] at h2
        simp only [getTyp_var] at h1
        rw [List.getElem?_append_right (by omega)] at h1
        have hsub : n - inner.length = (n - 1 - inner.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at h1
        rw [h1] at h2
        injection h2 with heq
        have hne : (n == inner.length) = false := beq_false_of_ne heq_n
        refine ⟨fun h => absurd heq h, fun hm => by simp [usesVarWithMismatch, hne] at hm⟩
  | EBool b =>
    intro inner ctx t T T' h1 h2
    simp only [getTyp_bool, Option.some.injEq] at h1
    simp only [Sb_subst_var_none.shiftGo, getTyp_bool, Option.some.injEq] at h2
    have heq : T = T' := h1.symm.trans h2
    exact ⟨fun h => absurd heq h, fun hm => by simp [usesVarWithMismatch] at hm⟩
  | Abs ty e ih =>
    intro inner ctx t T T' h1 h2
    obtain ⟨U, rfl, hu1⟩ := getTyp_abs_some h1
    simp only [Sb_subst_var_none.shiftGo] at h2
    obtain ⟨U', rfl, hu2⟩ := getTyp_abs_some h2
    have hlen : 1 + (inner.length : Int) = ((ty :: inner).length : Int) := by
      simp only [List.length_cons]; omega
    rw [hlen] at hu2
    have ⟨ihA, ihB⟩ := ih hnr (ty :: inner) ctx t U U' hu1 hu2
    constructor
    · intro hne
      have hneU : U ≠ U' := fun h => hne (by rw [h])
      obtain ⟨Us, Ds, Rt, Rtr, tr, _, ht, hU, htr, hU', htr_eq⟩ := ihA hneU
      refine ⟨ty :: Us, Ds, Rt, Rtr, tr,
        fun hna => absurd rfl (hna ty e), ht, ?_, htr, ?_, ?_⟩
      · simp [arrows, hU]
      · simp [arrows, hU']
      · rwa [orElse_getLast?_cons] at htr_eq
    · intro hm
      have hm' : usesVarWithMismatch t ctx[0]? (ty :: inner).length (ty :: inner).getLast? e = true := by
        cases inner with
        | nil => exact hm
        | cons b l' =>
          simp only [usesVarWithMismatch, List.length_cons, List.getLast?_cons_cons] at hm ⊢
          have hne : (b :: l').getLast?.isSome = true := by simp
          obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hne
          rw [hg] at hm ⊢
          exact hm
      have hneU : U ≠ U' := ihB hm'
      intro heq
      injection heq with _ hUeq
      exact hneU hUeq
  | App a b iha ihb =>
    intro inner ctx t T T' h1 h2
    obtain ⟨hna, hnra, hnrb⟩ := hasRedex_app_eq_false hnr
    obtain ⟨X, ha1, hb1⟩ := getTyp_app_some h1
    simp only [Sb_subst_var_none.shiftGo] at h2
    obtain ⟨X', ha2, hb2⟩ := getTyp_app_some h2
    have ⟨ihaA, ihaB⟩ := iha hnra inner ctx t (TFun X T) (TFun X' T') ha1 ha2
    have ⟨ihbA, ihbB⟩ := ihb hnrb inner ctx t X X' hb1 hb2
    have hXeq : X = X' := by
      by_cases hX : X = X'
      · exact hX
      · exfalso
        have ha_ne : TFun X T ≠ TFun X' T' := fun h => hX (TFun.inj h).1
        obtain ⟨Usa, Dsa, Rta, Rtra, tra, hUsa_nil, hta, hTa, htra, hTa', htra_eq⟩ := ihaA ha_ne
        obtain ⟨Usb, Dsb, Rtb, Rtrb, trb, _, htb, hXb, htrb, hXb', htrb_eq⟩ := ihbA hX
        have hUsa : Usa = [] := hUsa_nil hna
        subst hUsa
        simp only [arrows] at hTa hTa'
        subst hTa; subst hTa'
        have ht_eq : arrows Dsa (TFun X T) = arrows Dsb Rtb := hta.symm.trans htb
        by_cases hle : Dsb.length ≤ Dsa.length
        · have hRtb := arrows_eq_of_length_le ht_eq hle
          have h1s : typSize (TFun X T) ≤ typSize Rtb := by
            rw [hRtb]; exact typSize_le_arrows _ _
          have h2s : typSize Rtb ≤ typSize X := by
            rw [hXb]; exact typSize_le_arrows _ _
          simp only [typSize] at h1s
          omega
        · have hlt : Dsa.length < Dsb.length := Nat.lt_of_not_ge hle
          have hgetX : Dsb[Dsa.length]? = some X := arrows_eq_getElem?_of_length_lt ht_eq hlt
          cases inner with
          | nil =>
            cases Usb with
            | nil =>
              have htr_same : tra = trb := Option.some.inj (htra_eq.trans htrb_eq.symm)
              have htr_eq : arrows Dsa (TFun X' T') = arrows Dsb Rtrb := by
                rw [← htra, htr_same, htrb]
              have hgetX' := arrows_eq_getElem?_of_length_lt htr_eq hlt
              rw [hgetX] at hgetX'
              exact hX (Option.some.inj hgetX')
            | cons U1 Us' =>
              have htrb_U1 : trb = U1 := by
                simp only [List.getLast?_nil, List.head?_cons] at htrb_eq
                exact Option.some.inj htrb_eq
              have hlt1 : typSize X < typSize U1 := by
                rw [← htrb_U1, htrb]
                exact typSize_lt_arrows_of_getElem? hgetX
              have hlt2 : typSize U1 < typSize X := by
                rw [hXb]
                simp only [arrows, typSize]
                omega
              omega
          | cons u0 ul =>
            have htr_same : tra = trb := by
              have hne_l : (u0 :: ul).getLast?.isSome = true := by simp
              obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hne_l
              rw [hg] at htra_eq htrb_eq
              exact Option.some.inj (htra_eq.trans htrb_eq.symm)
            have htr_eq : arrows Dsa (TFun X' T') = arrows Dsb Rtrb := by
              rw [← htra, htr_same, htrb]
            have hgetX' := arrows_eq_getElem?_of_length_lt htr_eq hlt
            rw [hgetX] at hgetX'
            exact hX (Option.some.inj hgetX')
    subst hXeq
    constructor
    · intro hTne
      have ha_ne : TFun X T ≠ TFun X T' := fun h => hTne (TFun.inj h).2
      obtain ⟨Usa, Dsa, Rta, Rtra, tra, hUsa_nil, hta, hTa, htra, hTa', htra_eq⟩ := ihaA ha_ne
      have hUsa : Usa = [] := hUsa_nil hna
      subst hUsa
      simp only [arrows] at hTa hTa'
      subst hTa; subst hTa'
      refine ⟨[], Dsa ++ [X], T, T', tra, fun _ => rfl, ?_, rfl, ?_, rfl, htra_eq⟩
      · rw [arrows_append]; exact hta
      · rw [arrows_append]; exact htra
    · intro hm
      simp only [usesVarWithMismatch, Bool.or_eq_true] at hm
      cases hm with
      | inl hma =>
        have ha_ne := ihaB hma
        intro hTeq
        exact ha_ne (by rw [hTeq])
      | inr hmb =>
        exact absurd rfl (ihbB hmb)

/-! ### 1d. Clause 2 (`hasIsolatedMismatchedRedex`) and full BS theorem -/

theorem hasRedex_of_hasIsolatedMismatchedRedex :
    ∀ {e : Expr} {o : Option Typ}, hasIsolatedMismatchedRedex o e = true → hasRedex e = true
  | Var _, _, h => by simp [hasIsolatedMismatchedRedex] at h
  | EBool _, _, h => by simp [hasIsolatedMismatchedRedex] at h
  | Abs _ e, _, h => hasRedex_of_hasIsolatedMismatchedRedex (e := e) h
  | App (Abs _ _) _, _, _ => rfl
  | App (Var _) e2, _, h => by
    simp only [hasIsolatedMismatchedRedex, Bool.and_false, Bool.false_or, Bool.and_eq_true] at h
    simp only [hasRedex, Bool.false_or]
    exact hasRedex_of_hasIsolatedMismatchedRedex (e := e2) h.2
  | App (EBool _) e2, _, h => by
    simp only [hasIsolatedMismatchedRedex, Bool.and_false, Bool.false_or, Bool.and_eq_true] at h
    simp only [hasRedex, Bool.false_or]
    exact hasRedex_of_hasIsolatedMismatchedRedex (e := e2) h.2
  | App (App f a) e2, _, h => by
    simp only [hasIsolatedMismatchedRedex, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [hasRedex, Bool.or_eq_true]
    cases h with
    | inl h1 => exact Or.inl (hasRedex_of_hasIsolatedMismatchedRedex (e := App f a) h1.2)
    | inr h2 => exact Or.inr (hasRedex_of_hasIsolatedMismatchedRedex (e := e2) h2.2)

theorem getTyp_fromMaybe_Sb_pstep_ne_of_hasIsolatedMismatchedRedex :
    ∀ {e : Expr} {ctx : Ctx} {T : Typ},
      getTyp ctx e = some T → hasIsolatedMismatchedRedex ctx[0]? e = true →
        getTyp ctx (Sb_subst_var_none.fromMaybe e (Sb_subst_var_none.pstep e)) ≠ some T
  | Var _, _, _, _, hm => by simp [hasIsolatedMismatchedRedex] at hm
  | EBool _, _, _, _, hm => by simp [hasIsolatedMismatchedRedex] at hm
  | Abs _ e, _, _, ht, hm => by
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [Sb_fromMaybe_pstep_abs]
    intro heq
    obtain ⟨U', hfun, hu'⟩ := getTyp_abs_some heq
    injection hfun with _ hU
    subst hU
    exact getTyp_fromMaybe_Sb_pstep_ne_of_hasIsolatedMismatchedRedex (e := e) hu hm hu'
  | App (Abs t b) _, ctx, T, ht, hm => by
    obtain ⟨A, h1, _⟩ := getTyp_app_some ht
    obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
    injection hfun with hta hU
    subst hta; subst hU
    simp only [hasIsolatedMismatchedRedex, Bool.and_eq_true, Bool.not_eq_true'] at hm
    have hnone : Sb_subst_var_none.pstep b = none :=
      (Sb_pstep_eq_none_iff_hasRedex_false b).mpr hm.1
    simp only [Sb_subst_var_none.pstep, Sb_subst_var_none.fromMaybe, hnone, Sb_substTop_eq]
    intro hshift
    have hne := (shiftGo_neg_redexFree hm.1 [] ctx A T T hb hshift).2 hm.2
    exact hne rfl
  | App (Var n) e2, _, _, ht, hm => by
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    intro heq
    obtain ⟨A', h1', h2'⟩ := getTyp_app_some heq
    simp only [hasIsolatedMismatchedRedex, Bool.and_false, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true'] at hm
    dsimp only [Sb_subst_var_none.pstep, Sb_subst_var_none.fromMaybe] at h1'
    rw [h1] at h1'
    injection h1' with hfun
    have hA := (TFun.inj hfun).1
    subst hA
    exact getTyp_fromMaybe_Sb_pstep_ne_of_hasIsolatedMismatchedRedex (e := e2) h2 hm.2 h2'
  | App (EBool _) _, _, _, ht, _ => by
    obtain ⟨_, h1, _⟩ := getTyp_app_some ht
    simp [getTyp] at h1
  | App (App f a) e2, _, _, ht, hm => by
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    rw [Sb_fromMaybe_pstep_app_nonabs (by intro _ _ hc; cases hc)]
    intro heq
    obtain ⟨A', h1', h2'⟩ := getTyp_app_some heq
    simp only [hasIsolatedMismatchedRedex, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at hm
    cases hm with
    | inl hm1 =>
      have hpres := getTyp_fromMaybe_Sb_pstep_of_noUsedRedex (e := e2) h2 hm1.1
      rw [hpres] at h2'
      injection h2' with hA
      subst hA
      exact getTyp_fromMaybe_Sb_pstep_ne_of_hasIsolatedMismatchedRedex (e := App f a) h1 hm1.2 h1'
    | inr hm2 =>
      have hpres := getTyp_fromMaybe_Sb_pstep_of_noUsedRedex (e := App f a) h1 hm2.1
      rw [hpres] at h1'
      injection h1' with hfun
      have hA := (TFun.inj hfun).1
      subst hA
      exact getTyp_fromMaybe_Sb_pstep_ne_of_hasIsolatedMismatchedRedex (e := e2) h2 hm2.2 h2'

theorem not_P_of_hasIsolatedMismatchedRedex {x : Input} (hv : Valid x)
    (hm : hasIsolatedMismatchedRedex none x.e = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have hr := hasRedex_of_hasIsolatedMismatchedRedex hm
  obtain ⟨e', he'⟩ := (Sb_pstep_isSome_iff_hasRedex x.e).mpr hr
  have hne := getTyp_fromMaybe_Sb_pstep_ne_of_hasIsolatedMismatchedRedex (ctx := []) hT hm
  rw [he'] at hne
  intro hp
  exact hne ((P_iff_of_mt hT).mp hp e' he')

/-- **Bug soundness (BS)**: every valid input in `member` violates `P` on `Sb`. -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  simp only [member, Bool.or_eq_true] at hm
  cases hm with
  | inl hu => exact not_P_of_hasUnboundSurvivingVar hv hu
  | inr hi => exact not_P_of_hasIsolatedMismatchedRedex hv hi

/-! ## 2. Fix Correctness (FC): `Valid x → member x = true → Pf x` -/

/-- **Fix correctness (FC)**: `Sf` satisfies `P` on every valid `member` input (in fact on every
input). -/
theorem fix_correct (x : Input) (_hv : Valid x) (_hm : member x = true) : Pf x :=
  SpecSf.prop_SinglePreserve_holds x.e

/-! ## 3. Fix Soundness (FS): REFUTED -/

/-- Smallest valid non-member where `Sb.pstep ≠ Sf.pstep` (size 5).
`Sb` returns `Abs TBool (Var 0)`, while `Sf` returns `Abs TBool (EBool true)`. -/
def fsWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (Var 0)) (EBool true))⟩

/-- **Fix soundness (FS) refuted**: `Valid fsWitness ∧ member fsWitness = false ∧ Sb ≠ Sf`. -/
theorem fix_sound_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_subst_var_none.pstep fsWitness.e ≠ Sf.pstep fsWitness.e := by
  unfold Valid
  decide

/-! ## 4. Quantifying FS -/

/-! ### 4a. Projection `alpha` and factoring lemma -/

/-- Type-of-output projection `α(o) = o.map SpecLib.mt`. -/
def alpha (o : Option Expr) : Option (Option Typ) := o.map SpecLib.mt

/-- `SinglePreserve` factored through `(SpecLib.mt e, alpha (pstep e))`. -/
def P_alpha : Option Typ → Option (Option Typ) → Option Bool
  | none, _ => none
  | some _, none => some true
  | some t, some (some t') => some (decide (t = t'))
  | some _, some none => some false

theorem prop_SinglePreserve_factors_Sb (e : Expr) :
    SpecSb_subst_var_none.prop_SinglePreserve e =
      P_alpha (SpecLib.mt e) (alpha (Sb_subst_var_none.pstep e)) := by
  unfold SpecSb_subst_var_none.prop_SinglePreserve alpha P_alpha
  cases SpecLib.mt e with
  | none => rfl
  | some t =>
    cases Sb_subst_var_none.pstep e with
    | none => rfl
    | some e' =>
      simp only [Option.map_some, mtypeCheck, typeCheck, SpecLib.mt]
      cases getTyp [] e' <;> rfl

theorem prop_SinglePreserve_factors_Sf (e : Expr) :
    SpecSf.prop_SinglePreserve e =
      P_alpha (SpecLib.mt e) (alpha (Sf.pstep e)) := by
  unfold SpecSf.prop_SinglePreserve alpha P_alpha
  cases SpecLib.mt e with
  | none => rfl
  | some t =>
    cases Sf.pstep e with
    | none => rfl
    | some e' =>
      simp only [Option.map_some, mtypeCheck, typeCheck, SpecLib.mt]
      cases getTyp [] e' <;> rfl

theorem Sf_pstep_eq_none_iff_hasRedex_false (e : Expr) :
    Sf.pstep e = none ↔ hasRedex e = false := by
  induction e with
  | Var _ => simp [Sf.pstep, hasRedex]
  | EBool _ => simp [Sf.pstep, hasRedex]
  | Abs t e ih =>
    simp only [Sf.pstep, hasRedex, Option.bind_eq_bind]
    cases h : Sf.pstep e <;> simpa [h] using ih
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sf.pstep, hasRedex]
    | Var _ | EBool _ | App _ _ =>
      simp only [Sf.pstep, hasRedex, Bool.or_eq_false_iff]
      cases h1 : Sf.pstep _ <;> cases h2 : Sf.pstep e2 <;> simp_all

/-- On valid inputs, `P x` holds iff `Sb` and `Sf` agree on the type projection `alpha`. -/
theorem P_iff_alpha_eq {x : Input} (hv : Valid x) :
    P x ↔ alpha (Sb_subst_var_none.pstep x.e) = alpha (Sf.pstep x.e) := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  rw [P_iff_of_mt hT]
  unfold alpha
  cases hb : Sb_subst_var_none.pstep x.e with
  | none =>
    have hf : Sf.pstep x.e = none :=
      (Sf_pstep_eq_none_iff_hasRedex_false x.e).mpr
        ((Sb_pstep_eq_none_iff_hasRedex_false x.e).mp hb)
    simp [hf]
  | some eb =>
    have hnf : hasRedex x.e ≠ false := fun h => by
      have hn := (Sb_pstep_eq_none_iff_hasRedex_false x.e).mpr h
      rw [hb] at hn
      cases hn
    cases hf : Sf.pstep x.e with
    | none =>
      exact absurd ((Sf_pstep_eq_none_iff_hasRedex_false x.e).mp hf) hnf
    | some ef =>
      have htf : getTyp [] ef = some T := Sf.getTyp_pstep hT hf
      simp [SpecLib.mt, htf]

/-! ### 4b. Semantic footprint `F` vs `b`: `b ⊆ F`, and `F ∖ b` split into `B ∖ b` and `F ∖ B` -/

/-- `b ⊆ F`: on every valid member input, `Sb.pstep` and `Sf.pstep` disagree. -/
theorem Sb_ne_Sf_of_member {x : Input} (hv : Valid x) (hm : member x = true) :
    Sb_subst_var_none.pstep x.e ≠ Sf.pstep x.e := by
  intro heq
  have hnp := bug_sound x hv hm
  have hpf := fix_correct x hv hm
  apply hnp
  unfold P SpecSb_subst_var_none.prop_SinglePreserve
  rw [heq]
  exact hpf

/-- Smallest nested-redex miss of `b` (`B ∖ b`, predicate incompleteness, size 8). -/
def incompWitness : Input :=
  ⟨Abs (TFun TBool TBool)
    (App (Abs TBool (App (Abs TBool (Var 0)) (EBool true))) (EBool true))⟩

/-- `B ∖ b` is non-empty: valid non-member where `P` fails on `Sb`. -/
theorem incompleteness_witness :
    Valid incompWitness ∧ member incompWitness = false ∧ ¬ P incompWitness ∧
      Sb_subst_var_none.pstep incompWitness.e ≠ Sf.pstep incompWitness.e := by
  unfold Valid P Holds SpecSb_subst_var_none.prop_SinglePreserve
  decide

/-- `F ∖ B` is non-empty: valid non-member where `Sb ≠ Sf` yet `P` holds and `α(Sb) = α(Sf)`. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ P fsWitness ∧
      Sb_subst_var_none.pstep fsWitness.e ≠ Sf.pstep fsWitness.e ∧
      alpha (Sb_subst_var_none.pstep fsWitness.e) = alpha (Sf.pstep fsWitness.e) := by
  unfold Valid P Holds SpecSb_subst_var_none.prop_SinglePreserve
  decide

/-- No projection `β` through which `P` factors can satisfy `β(Sb x) = β(Sf x)` on all of
`¬member` (because `incompWitness ∈ B ∖ b`). -/
theorem no_projection_on_not_member {γ : Type} (β : Option Expr → γ)
    (hfac : ∀ x, Valid x → β (Sb_subst_var_none.pstep x.e) = β (Sf.pstep x.e) → (P x ↔ Pf x)) :
    ¬ (∀ x, Valid x → member x = false → β (Sb_subst_var_none.pstep x.e) = β (Sf.pstep x.e)) := by
  intro hall
  obtain ⟨hv, hnm, hnp, _⟩ := incompleteness_witness
  have heq := hall incompWitness hv hnm
  have hpf : Pf incompWitness := by
    unfold Pf Holds SpecSf.prop_SinglePreserve
    decide
  exact hnp ((hfac incompWitness hv heq).mpr hpf)

/-- No refinement `r` satisfies `Sf.pstep x.e = r (Sb.pstep x.e)` on all valid inputs,
since `Sb` discards the beta-redex argument. -/
theorem no_refinement :
    ¬ ∃ r : Option Expr → Option Expr,
        ∀ x, Valid x → Sf.pstep x.e = r (Sb_subst_var_none.pstep x.e) := by
  rintro ⟨r, hr⟩
  let x1 : Input := ⟨App (Abs TBool (Var 0)) (EBool true)⟩
  let x2 : Input := ⟨App (Abs TBool (Var 0)) (EBool false)⟩
  have hv1 : Valid x1 := by unfold Valid; decide
  have hv2 : Valid x2 := by unfold Valid; decide
  have hsb : Sb_subst_var_none.pstep x1.e = Sb_subst_var_none.pstep x2.e := by decide
  have h1 := hr x1 hv1
  have h2 := hr x2 hv2
  rw [hsb, ← h2] at h1
  have hne : Sf.pstep x1.e ≠ Sf.pstep x2.e := by decide
  exact hne h1

/-! ### 4c. Pure-input footprints (no simulation) -/

theorem Sb_shiftGo_eq_Sf_shiftGo (d c : Int) (e : Expr) :
    Sb_subst_var_none.shiftGo d c e = Sf.shiftGo d c e := by
  induction e generalizing c with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t e ih => simp only [Sb_subst_var_none.shiftGo, Sf.shiftGo, ih]
  | App e1 e2 ih1 ih2 => simp only [Sb_subst_var_none.shiftGo, Sf.shiftGo, ih1, ih2]

theorem Sf_subst_of_noOcc {n : Nat} {s e : Expr} (h : NoOcc n e) :
    Sf.subst n s e = e := by
  induction e generalizing n s with
  | Var m =>
    simp only [NoOcc] at h
    simp [Sf.subst, h]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [NoOcc] at h
    simp [Sf.subst, ih h]
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at h
    simp [Sf.subst, ih1 h.1, ih2 h.2]

theorem Sb_pstep_eq_Sf_pstep_of_noUsedRedex :
    ∀ {e : Expr}, hasUsedRedex e = false → Sb_subst_var_none.pstep e = Sf.pstep e
  | Var _, _ => rfl
  | EBool _, _ => rfl
  | Abs _ e, h => by
    simp only [Sb_subst_var_none.pstep, Sf.pstep, Sb_pstep_eq_Sf_pstep_of_noUsedRedex (e := e) h]
  | App (Abs _ b) _, h => by
    simp only [hasUsedRedex, Bool.or_eq_false_iff] at h
    have hstep := Sb_pstep_eq_Sf_pstep_of_noUsedRedex h.2
    have hfm : Sb_subst_var_none.fromMaybe b (Sb_subst_var_none.pstep b) =
        Sf.fromMaybe b (Sf.pstep b) := by
      rw [hstep]
      cases Sf.pstep b <;> rfl
    have hno : NoOcc 0 (Sf.fromMaybe b (Sf.pstep b)) := by
      rw [← hfm]
      exact noOcc_fromMaybe_Sb_pstep h.2 ((usesVar_eq_false_iff_noOcc 0 b).mp h.1)
    simp only [Sb_subst_var_none.pstep, Sf.pstep, Sb_substTop_eq, Sf.substTop, Sf.shift,
      Sf_subst_of_noOcc hno, hfm, Sb_shiftGo_eq_Sf_shiftGo]
  | App (Var _) e2, h => by
    simp only [hasUsedRedex, Bool.false_or] at h
    have h2 := Sb_pstep_eq_Sf_pstep_of_noUsedRedex h
    simp only [Sb_subst_var_none.pstep, Sf.pstep, h2]
    cases Sf.pstep e2 <;> rfl
  | App (EBool _) e2, h => by
    simp only [hasUsedRedex, Bool.false_or] at h
    have h2 := Sb_pstep_eq_Sf_pstep_of_noUsedRedex h
    simp only [Sb_subst_var_none.pstep, Sf.pstep, h2]
    cases Sf.pstep e2 <;> rfl
  | App (App f a) e2, h => by
    simp only [hasUsedRedex, Bool.or_eq_false_iff] at h
    have h1 := Sb_pstep_eq_Sf_pstep_of_noUsedRedex h.1
    have h2 := Sb_pstep_eq_Sf_pstep_of_noUsedRedex h.2
    simp only [Sb_subst_var_none.pstep, Sf.pstep, h1, h2]
    cases Sf.pstep (App f a) <;> cases Sf.pstep e2 <;> rfl

/-- Pure-input sound footprint on all inputs: when no surviving redex uses its own bound
variable (`hasUsedRedex x.e = false`), `Sb.pstep` and `Sf.pstep` agree identically. -/
theorem fix_sound_of_no_used_redex (x : Input) (h : hasUsedRedex x.e = false) :
    Sb_subst_var_none.pstep x.e = Sf.pstep x.e :=
  Sb_pstep_eq_Sf_pstep_of_noUsedRedex h

/-- `hasUsedRedex = false` is sound but not exact: `App (Abs TBool (Var 0)) (Var 0)` under a
binder uses `Var 0`, yet `Sb` and `Sf` both produce `Abs TBool (Var 0)`. -/
def usedAgreeWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (Var 0)) (Var 0))⟩

theorem used_agree_witness :
    Valid usedAgreeWitness ∧ hasUsedRedex usedAgreeWitness.e = true ∧
      Sb_subst_var_none.pstep usedAgreeWitness.e = Sf.pstep usedAgreeWitness.e := by
  unfold Valid
  decide

/-- Whether the top-level bound variable (`Var 0`) occurs free inside at least one `Abs` of `e`. -/
def usesVarInAbs : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs _ e => usesVar 1 e
  | App e1 e2 => usesVarInAbs e1 || usesVarInAbs e2

theorem usesVarInAbs_eq_false_of_usesVar_zero {e : Expr} (h : usesVar 0 e = false) :
    usesVarInAbs e = false := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ _ => exact h
  | App e1 e2 ih1 ih2 =>
    simp only [usesVar, Bool.or_eq_false_iff] at h
    simp [usesVarInAbs, ih1 h.1, ih2 h.2]

theorem Sf_shiftGo_one_comp (n c : Nat) (s : Expr) :
    Sf.shiftGo 1 (c : Int) (Sf.shiftGo (n : Int) (c : Int) s) =
      Sf.shiftGo ((n + 1 : Nat) : Int) (c : Int) s := by
  induction s generalizing c with
  | Var m =>
    simp only [Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp [Sf.shiftGo, hlt]
    · rename_i hge
      have h1 : ((m : Int) + (n : Int)).toNat = m + n := by omega
      have h2 : ¬ (m + n < c) := by omega
      simp only [Sf.shiftGo, Int.toNat_natCast, h1, h2, ↓reduceIte, Var.injEq]
      omega
  | EBool _ => rfl
  | Abs t s ih =>
    simp only [Sf.shiftGo]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact congrArg (Abs t) (ih (c + 1))
  | App s1 s2 ih1 ih2 =>
    simp only [Sf.shiftGo, ih1, ih2]

theorem Sf_shiftGo_neg_succ_ne_shift (k : Nat) (s : Expr) :
    Sf.shiftGo (-1) ((k + 1 : Nat) : Int) (Var (k + 1)) ≠
      Sf.shiftGo (-1) ((k + 1 : Nat) : Int) (Sf.shiftGo ((k + 2 : Nat) : Int) 0 s) := by
  have hlhs : Sf.shiftGo (-1) ((k + 1 : Nat) : Int) (Var (k + 1)) = Var k := by
    simp only [Sf.shiftGo, Int.toNat_natCast, Nat.lt_irrefl, ↓reduceIte]
    congr 1; omega
  rw [hlhs]
  cases s with
  | Var m =>
    have hinner : Sf.shiftGo ((k + 2 : Nat) : Int) 0 (Var m) = Var (m + k + 2) := by
      simp only [Sf.shiftGo, Int.toNat_zero, Nat.not_lt_zero, ↓reduceIte, Var.injEq]
      omega
    rw [hinner]
    have houter : Sf.shiftGo (-1) ((k + 1 : Nat) : Int) (Var (m + k + 2)) = Var (m + k + 1) := by
      have h2 : ¬ (m + k + 2 < k + 1) := by omega
      simp only [Sf.shiftGo, Int.toNat_natCast, h2, ↓reduceIte, Var.injEq]
      omega
    rw [houter]
    intro heq
    injection heq with hnat
    omega
  | EBool _ => simp [Sf.shiftGo]
  | Abs _ _ => simp [Sf.shiftGo]
  | App _ _ => simp [Sf.shiftGo]

theorem Sf_shiftGo_neg_zero_eq_var_zero_iff (s : Expr) :
    Var 0 = Sf.shiftGo (-1) 0 (Sf.shiftGo 1 0 s) ↔ s = Var 0 := by
  cases s with
  | Var m =>
    simp only [Sf.shiftGo, Int.toNat_zero, Nat.not_lt_zero, ↓reduceIte, Var.injEq]
    have h1 : ((m : Int) + 1).toNat = m + 1 := by omega
    have h2 : (((m + 1 : Nat) : Int) + (-1)).toNat = m := by omega
    rw [h1, h2]
    exact eq_comm
  | EBool _ => simp [Sf.shiftGo]
  | Abs _ _ => simp [Sf.shiftGo]
  | App _ _ => simp [Sf.shiftGo]

theorem Sf_shiftGo_neg_subst_succ_iff (s e : Expr) :
    ∀ k : Nat,
      Sf.shiftGo (-1) ((k + 1 : Nat) : Int) e =
        Sf.shiftGo (-1) ((k + 1 : Nat) : Int)
          (Sf.subst (k + 1) (Sf.shiftGo ((k + 2 : Nat) : Int) 0 s) e) ↔
      usesVar (k + 1) e = false := by
  induction e with
  | Var m =>
    intro k
    simp only [Sf.subst, usesVar]
    by_cases hm : m = k + 1
    · subst hm
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_eq_false, iff_false]
      exact Sf_shiftGo_neg_succ_ne_shift k s
    · simp [hm, beq_false_of_ne hm]
  | EBool _ =>
    intro k
    simp [Sf.subst, Sf.shiftGo, usesVar]
  | Abs t e ih =>
    intro k
    simp only [Sf.subst, Sf.shiftGo, Sf.shift, usesVar, Abs.injEq, true_and]
    have hcut : 1 + ((k + 1 : Nat) : Int) = ((k + 2 : Nat) : Int) := by omega
    have hcomp : Sf.shiftGo 1 0 (Sf.shiftGo ((k + 2 : Nat) : Int) 0 s) =
        Sf.shiftGo ((k + 3 : Nat) : Int) 0 s :=
      Sf_shiftGo_one_comp (k + 2) 0 s
    rw [hcut, hcomp]
    exact ih (k + 1)
  | App e1 e2 ih1 ih2 =>
    intro k
    simp only [Sf.subst, Sf.shiftGo, usesVar, App.injEq, Bool.or_eq_false_iff, ih1 k, ih2 k]

/-- Exact characterization of when `Sb.substTop` and `Sf.substTop` agree on a single redex. -/
theorem Sb_substTop_eq_Sf_substTop_iff (s e : Expr) :
    Sb_subst_var_none.substTop s e = Sf.substTop s e ↔
      usesVar 0 e = false ∨ (s = Var 0 ∧ usesVarInAbs e = false) := by
  rw [Sb_substTop_eq, Sb_shiftGo_eq_Sf_shiftGo]
  unfold Sf.substTop Sf.shift
  induction e with
  | Var m =>
    simp only [Sf.subst, usesVar, usesVarInAbs]
    cases m with
    | zero =>
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_eq_false, and_true, false_or]
      have hlhs : Sf.shiftGo (-1) 0 (Var 0) = Var 0 := rfl
      rw [hlhs]
      exact Sf_shiftGo_neg_zero_eq_var_zero_iff s
    | succ m' =>
      simp
  | EBool _ =>
    simp [Sf.subst, Sf.shiftGo, usesVar]
  | Abs t e _ =>
    simp only [Sf.subst, Sf.shiftGo, Sf.shift, usesVar, usesVarInAbs, Abs.injEq, true_and]
    have hcut : (1 : Int) + 0 = ((1 : Nat) : Int) := rfl
    rw [hcut]
    have hcomp : Sf.shiftGo 1 0 (Sf.shiftGo 1 0 s) = Sf.shiftGo ((2 : Nat) : Int) 0 s :=
      Sf_shiftGo_one_comp 1 0 s
    rw [hcomp, Sf_shiftGo_neg_subst_succ_iff s e 0]
    constructor
    · intro h; exact Or.inl h
    · intro h; cases h with | inl h1 => exact h1 | inr h2 => exact h2.2
  | App e1 e2 ih1 ih2 =>
    simp only [Sf.subst, Sf.shiftGo, usesVar, usesVarInAbs, App.injEq,
      Bool.or_eq_false_iff, ih1, ih2]
    constructor
    · rintro ⟨h1, h2⟩
      cases h1 with
      | inl h1 =>
        cases h2 with
        | inl h2 => exact Or.inl ⟨h1, h2⟩
        | inr h2 => exact Or.inr ⟨h2.1, usesVarInAbs_eq_false_of_usesVar_zero h1, h2.2⟩
      | inr h1 =>
        cases h2 with
        | inl h2 => exact Or.inr ⟨h1.1, h1.2, usesVarInAbs_eq_false_of_usesVar_zero h2⟩
        | inr h2 => exact Or.inr ⟨h1.1, h1.2, h2.2⟩
    · intro h
      cases h with
      | inl h => exact ⟨Or.inl h.1, Or.inl h.2⟩
      | inr h => exact ⟨Or.inr ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.2⟩⟩

/-- No redex sits inside the body or argument of another redex. -/
def noNestedRedex : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => noNestedRedex e
  | App (Abs _ e1) e2 => !hasRedex e1 && !hasRedex e2
  | App e1 e2 => noNestedRedex e1 && noNestedRedex e2

/-- Pure-input exact footprint on non-nested-redex terms: every redex either ignores its
bound variable, or substitutes `Var 0` where `Var 0` occurs only outside inner `Abs`es. -/
def cleanAgree : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => cleanAgree e
  | App (Abs _ e1) e2 => !usesVar 0 e1 || (e2 == Var 0 && !usesVarInAbs e1)
  | App e1 e2 => cleanAgree e1 && cleanAgree e2

/-- On non-nested-redex terms, `cleanAgree` is an exact pure-input footprint (no validity
needed). -/
theorem Sb_pstep_eq_Sf_pstep_iff_cleanAgree :
    ∀ {e : Expr}, noNestedRedex e = true →
      (Sb_subst_var_none.pstep e = Sf.pstep e ↔ cleanAgree e = true)
  | Var _, _ => by simp [Sb_subst_var_none.pstep, Sf.pstep, cleanAgree]
  | EBool _, _ => by simp [Sb_subst_var_none.pstep, Sf.pstep, cleanAgree]
  | Abs _ e, hn => by
    simp only [noNestedRedex] at hn
    simp only [Sb_subst_var_none.pstep, Sf.pstep, cleanAgree, Option.bind_eq_bind]
    rw [← Sb_pstep_eq_Sf_pstep_iff_cleanAgree hn]
    cases Sb_subst_var_none.pstep e <;> cases Sf.pstep e <;> simp
  | App (Abs _ b) e2, hn => by
    simp only [noNestedRedex, Bool.and_eq_true, Bool.not_eq_true'] at hn
    have hsb1 := (Sb_pstep_eq_none_iff_hasRedex_false b).mpr hn.1
    have hsb2 := (Sb_pstep_eq_none_iff_hasRedex_false e2).mpr hn.2
    have hsf1 := (Sf_pstep_eq_none_iff_hasRedex_false b).mpr hn.1
    have hsf2 := (Sf_pstep_eq_none_iff_hasRedex_false e2).mpr hn.2
    simp only [Sb_subst_var_none.pstep, Sf.pstep, hsb1, hsb2, hsf1, hsf2,
      Sb_subst_var_none.fromMaybe, Sf.fromMaybe, Option.some.injEq, cleanAgree,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    exact Sb_substTop_eq_Sf_substTop_iff e2 b
  | App (Var _) e2, hn => by
    simp only [noNestedRedex, Bool.true_and] at hn
    simp only [cleanAgree, Bool.true_and, ← Sb_pstep_eq_Sf_pstep_iff_cleanAgree hn]
    simp only [Sb_subst_var_none.pstep, Sf.pstep]
    cases Sb_subst_var_none.pstep e2 <;> cases Sf.pstep e2 <;>
      simp [Sb_subst_var_none.fromMaybe, Sf.fromMaybe]
  | App (EBool _) e2, hn => by
    simp only [noNestedRedex, Bool.true_and] at hn
    simp only [cleanAgree, Bool.true_and, ← Sb_pstep_eq_Sf_pstep_iff_cleanAgree hn]
    simp only [Sb_subst_var_none.pstep, Sf.pstep]
    cases Sb_subst_var_none.pstep e2 <;> cases Sf.pstep e2 <;>
      simp [Sb_subst_var_none.fromMaybe, Sf.fromMaybe]
  | App (App f a) e2, hn => by
    simp only [noNestedRedex, Bool.and_eq_true] at hn
    simp only [cleanAgree, Bool.and_eq_true,
      ← Sb_pstep_eq_Sf_pstep_iff_cleanAgree hn.1, ← Sb_pstep_eq_Sf_pstep_iff_cleanAgree hn.2]
    have h1_iff : Sb_subst_var_none.pstep (App f a) = none ↔ Sf.pstep (App f a) = none :=
      (Sb_pstep_eq_none_iff_hasRedex_false (App f a)).trans
        (Sf_pstep_eq_none_iff_hasRedex_false (App f a)).symm
    have h2_iff : Sb_subst_var_none.pstep e2 = none ↔ Sf.pstep e2 = none :=
      (Sb_pstep_eq_none_iff_hasRedex_false e2).trans
        (Sf_pstep_eq_none_iff_hasRedex_false e2).symm
    simp only [Sb_subst_var_none.pstep, Sf.pstep]
    cases hsb1 : Sb_subst_var_none.pstep (App f a) <;> cases hsf1 : Sf.pstep (App f a) <;>
      cases hsb2 : Sb_subst_var_none.pstep e2 <;> cases hsf2 : Sf.pstep e2 <;>
      simp_all [Sb_subst_var_none.fromMaybe, Sf.fromMaybe]

theorem footprint_clean_sound {x : Input} (hn : noNestedRedex x.e = true)
    (hr : cleanAgree x.e = true) :
    Sb_subst_var_none.pstep x.e = Sf.pstep x.e :=
  (Sb_pstep_eq_Sf_pstep_iff_cleanAgree hn).mpr hr

theorem footprint_clean_exact {x : Input} (hn : noNestedRedex x.e = true)
    (hr : cleanAgree x.e = false) :
    Sb_subst_var_none.pstep x.e ≠ Sf.pstep x.e := by
  intro heq
  have ht := (Sb_pstep_eq_Sf_pstep_iff_cleanAgree hn).mp heq
  rw [hr] at ht
  cases ht

/-- Nested-redex clamping collision: the inner redex produces `Var 0` on `Sb` vs `Var 1` on `Sf`,
and the outer `shift (-1)` collapses both to `Var 0`, so `Sb.pstep = Sf.pstep` even though the
inner subterm disagrees. -/
def nestedCollisionWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (App (Abs TBool (Var 0)) (Var 1))) (EBool true))⟩

theorem nested_collision_witness :
    Valid nestedCollisionWitness ∧
      noNestedRedex nestedCollisionWitness.e = false ∧
      Sb_subst_var_none.pstep (App (Abs TBool (Var 0)) (Var 1)) ≠
        Sf.pstep (App (Abs TBool (Var 0)) (Var 1)) ∧
      Sb_subst_var_none.pstep nestedCollisionWitness.e = Sf.pstep nestedCollisionWitness.e := by
  unfold Valid
  decide

/-! ## Non-vacuity of `member` (both clauses) -/

example :
    Valid ⟨App (Abs TBool (Var 0)) (EBool true)⟩ ∧
      member ⟨App (Abs TBool (Var 0)) (EBool true)⟩ = true := by
  unfold Valid
  decide

example :
    Valid ⟨Abs (TFun TBool TBool) (App (Abs TBool (Var 0)) (EBool true))⟩ ∧
      member ⟨Abs (TFun TBool TBool) (App (Abs TBool (Var 0)) (EBool true))⟩ = true := by
  unfold Valid
  decide

end STLC.Claims.subst_var_none
