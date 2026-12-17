import EtnaLean.STLC.Claims.shift_abs_no_incr.Pred
import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Lib.Sf
/-!
# STLC/shift_abs_no_incr: bug-quantification claims

1. **Bug soundness (BS)**: `bug_soundness` — PROVED (`Valid x → member x = true → ¬ P x`).
2. **Fix correctness (FC)**: `fix_correctness` — PROVED (`Valid x → member x = true → Pf x`).
3. **Fix soundness (FS)**: `fix_soundness_refuted` — REFUTED (size-6 witness `fsWitness`).
4. **FS quantification**:
   - Projection `alpha := Option.map (getTyp [])` with factoring lemma (`single_factors_Sb`,
     `single_factors_Sf`, `P_iff_Pf_of_alpha_eq`), plus impossibility of any projection on all
     of `¬member` (`no_projection_on_not_member`, witnessed by `incompleteness_witness`).
   - Impossibility of any refinement `Sf x = r (Sb x)` (`no_refinement`).
   - Pure-input exact footprint for `substTop` (`substTop_eq_iff`) and for `pstep` on flat-redex
     terms (`flatAgree_iff`, `footprint_flat_sound`, `footprint_flat_exact`).
   - Footprint relation on all valid inputs: `b ⊆ F` (`footprint_b_sub_F`), `F ∖ b` split into
     predicate incompleteness (`incompleteness_witness`) and collateral change
     (`collateral_witness`), plus `drop_witness` and `cancel_witness` showing why nested redexes
     prevent a naive "changed branch reached" footprint from being exact.
-/

namespace STLC.Claims.shift_abs_no_incr
open STLC Typ Expr STLC.SpecLib Etna

/-! ## 1. Shared algebra for `Sb_shift_abs_no_incr` -/

theorem appT_none_right (o : Option Typ) : appT o none = none := by
  cases o with
  | none => rfl
  | some t => cases t <;> rfl

theorem sb_fromMaybe_some {α : Type} (a v : α) :
    Sb_shift_abs_no_incr.fromMaybe a (some v) = v := rfl

theorem sb_fromMaybe_none {α : Type} (a : α) :
    Sb_shift_abs_no_incr.fromMaybe a none = a := rfl

theorem sb_shift_var (d : Int) (n : Nat) :
    Sb_shift_abs_no_incr.shift d (Var n) = Var ((n : Int) + d).toNat := by
  simp [Sb_shift_abs_no_incr.shift, Sb_shift_abs_no_incr.shiftGo]

theorem sb_shift_bool (d : Int) (b : Bool) :
    Sb_shift_abs_no_incr.shift d (EBool b) = EBool b := rfl

theorem sb_shift_abs (d : Int) (t : Typ) (e : Expr) :
    Sb_shift_abs_no_incr.shift d (Abs t e) = Abs t (Sb_shift_abs_no_incr.shift d e) := rfl

theorem sb_shift_app (d : Int) (f a : Expr) :
    Sb_shift_abs_no_incr.shift d (App f a) =
      App (Sb_shift_abs_no_incr.shift d f) (Sb_shift_abs_no_incr.shift d a) := rfl

theorem sb_shift_nat_var (k n : Nat) :
    Sb_shift_abs_no_incr.shift (k : Int) (Var n) = Var (n + k) := by
  rw [sb_shift_var]
  have h : ((n : Int) + (k : Int)).toNat = n + k := by omega
  rw [h]

theorem sb_shift_neg1_var (n : Nat) :
    Sb_shift_abs_no_incr.shift (-1) (Var n) = Var (n - 1) := by
  rw [sb_shift_var]
  have h : ((n : Int) + (-1)).toNat = n - 1 := by omega
  rw [h]

theorem sb_shift_one_nat (k : Nat) (e : Expr) :
    Sb_shift_abs_no_incr.shift 1 (Sb_shift_abs_no_incr.shift (k : Int) e) =
      Sb_shift_abs_no_incr.shift ((k + 1 : Nat) : Int) e := by
  induction e with
  | Var n =>
    rw [sb_shift_nat_var, sb_shift_var, sb_shift_nat_var]
    have h : (((n + k : Nat) : Int) + 1).toNat = n + (k + 1) := by omega
    rw [h]
  | EBool _ => rfl
  | Abs t e ih => simp only [sb_shift_abs, ih]
  | App f a ihf iha => simp only [sb_shift_app, ihf, iha]

theorem sb_shift_neg1_nat_succ (k : Nat) (e : Expr) :
    Sb_shift_abs_no_incr.shift (-1) (Sb_shift_abs_no_incr.shift ((k + 1 : Nat) : Int) e) =
      Sb_shift_abs_no_incr.shift (k : Int) e := by
  induction e with
  | Var n =>
    rw [sb_shift_nat_var, sb_shift_neg1_var, sb_shift_nat_var]
    have h : n + (k + 1) - 1 = n + k := by omega
    rw [h]
  | EBool _ => rfl
  | Abs t e ih => simp only [sb_shift_abs, ih]
  | App f a ihf iha => simp only [sb_shift_app, ihf, iha]

/-- Closed form of `Sb.shift (-1) (Sb.subst k (Sb.shift (k + 1) s) e)`. -/
def sbSubstDown (k : Nat) (s : Expr) : Expr → Expr
  | Var m => if m = k then Sb_shift_abs_no_incr.shift (k : Int) s else Var (m - 1)
  | EBool b => EBool b
  | Abs t e => Abs t (sbSubstDown (k + 1) s e)
  | App f a => App (sbSubstDown k s f) (sbSubstDown k s a)

theorem sb_shift_neg1_subst (k : Nat) (s e : Expr) :
    Sb_shift_abs_no_incr.shift (-1)
      (Sb_shift_abs_no_incr.subst k (Sb_shift_abs_no_incr.shift ((k + 1 : Nat) : Int) s) e) =
    sbSubstDown k s e := by
  induction e generalizing k with
  | Var m =>
    simp only [Sb_shift_abs_no_incr.subst, sbSubstDown]
    split
    · exact sb_shift_neg1_nat_succ k s
    · exact sb_shift_neg1_var m
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_shift_abs_no_incr.subst, sb_shift_abs, sbSubstDown]
    rw [sb_shift_one_nat (k + 1) s]
    exact congrArg (Abs t) (ih (k + 1))
  | App f a ihf iha =>
    simp only [Sb_shift_abs_no_incr.subst, sb_shift_app, sbSubstDown, ihf k, iha k]

theorem sb_substTop_eq (s e : Expr) :
    Sb_shift_abs_no_incr.substTop s e = sbSubstDown 0 s e :=
  sb_shift_neg1_subst 0 s e

theorem sb_fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    Sb_shift_abs_no_incr.fromMaybe (Abs t e) (Sb_shift_abs_no_incr.pstep (Abs t e)) =
      Abs t (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e)) := by
  simp only [Sb_shift_abs_no_incr.pstep, Option.bind_eq_bind]
  cases Sb_shift_abs_no_incr.pstep e <;> rfl

theorem sb_fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb_shift_abs_no_incr.fromMaybe (App e1 e2) (Sb_shift_abs_no_incr.pstep (App e1 e2)) =
      App (Sb_shift_abs_no_incr.fromMaybe e1 (Sb_shift_abs_no_incr.pstep e1))
          (Sb_shift_abs_no_incr.fromMaybe e2 (Sb_shift_abs_no_incr.pstep e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [Sb_shift_abs_no_incr.pstep]
    cases Sb_shift_abs_no_incr.pstep (Var n) <;> cases Sb_shift_abs_no_incr.pstep e2 <;> rfl
  | EBool b =>
    simp only [Sb_shift_abs_no_incr.pstep]
    cases Sb_shift_abs_no_incr.pstep (EBool b) <;> cases Sb_shift_abs_no_incr.pstep e2 <;> rfl
  | App f a =>
    simp only [Sb_shift_abs_no_incr.pstep]
    cases Sb_shift_abs_no_incr.pstep (App f a) <;> cases Sb_shift_abs_no_incr.pstep e2 <;> rfl

theorem sb_pstep_app_nonabs_some {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b)
    (hs : (∃ e1', Sb_shift_abs_no_incr.pstep e1 = some e1') ∨
          (∃ e2', Sb_shift_abs_no_incr.pstep e2 = some e2')) :
    Sb_shift_abs_no_incr.pstep (App e1 e2) =
      some (App (Sb_shift_abs_no_incr.fromMaybe e1 (Sb_shift_abs_no_incr.pstep e1))
                (Sb_shift_abs_no_incr.fromMaybe e2 (Sb_shift_abs_no_incr.pstep e2))) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    rcases hs with ⟨_, h1⟩ | ⟨e2', h2⟩
    · simp [Sb_shift_abs_no_incr.pstep] at h1
    · simp [Sb_shift_abs_no_incr.pstep, h2, sb_fromMaybe_some, sb_fromMaybe_none]
  | EBool b =>
    rcases hs with ⟨_, h1⟩ | ⟨e2', h2⟩
    · simp [Sb_shift_abs_no_incr.pstep] at h1
    · simp [Sb_shift_abs_no_incr.pstep, h2, sb_fromMaybe_some, sb_fromMaybe_none]
  | App f a =>
    rcases hs with ⟨e1', h1⟩ | ⟨e2', h2⟩
    · simp only [Sb_shift_abs_no_incr.pstep, h1]
    · simp only [Sb_shift_abs_no_incr.pstep, h2]
      cases Sb_shift_abs_no_incr.pstep (App f a) <;> rfl

/-! ## 2. Bug soundness (BS) -/

theorem sb_shift_of_noVar (d : Int) {e : Expr} (h : noVar e = true) :
    Sb_shift_abs_no_incr.shift d e = e := by
  induction e with
  | Var _ => simp [noVar] at h
  | EBool _ => rfl
  | Abs t e ih => exact congrArg (Abs t) (ih h)
  | App f a ihf iha =>
    simp only [noVar, Bool.and_eq_true] at h
    rw [sb_shift_app, ihf h.1, iha h.2]

theorem sbSubstDown_of_noVar (k : Nat) (s : Expr) {e : Expr} (h : noVar e = true) :
    sbSubstDown k s e = e := by
  induction e generalizing k with
  | Var _ => simp [noVar] at h
  | EBool _ => rfl
  | Abs t e ih => exact congrArg (Abs t) (ih (k + 1) h)
  | App f a ihf iha =>
    simp only [noVar, Bool.and_eq_true] at h
    simp only [sbSubstDown, ihf k h.1, iha k h.2]

theorem getTyp_of_noVar {e : Expr} (ctx1 ctx2 : Ctx) (h : noVar e = true) :
    getTyp ctx1 e = getTyp ctx2 e := by
  induction e generalizing ctx1 ctx2 with
  | Var _ => simp [noVar] at h
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [getTyp_abs]
    exact congrArg (Option.map (TFun t)) (ih (t :: ctx1) (t :: ctx2) h)
  | App f a ihf iha =>
    simp only [noVar, Bool.and_eq_true] at h
    simp only [getTyp_app, ihf ctx1 ctx2 h.1, iha ctx1 ctx2 h.2]

theorem noVar_fromMaybe_pstep {e : Expr} (h : noVar e = true) :
    noVar (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e)) = true := by
  induction e with
  | Var _ => simp [noVar] at h
  | EBool _ => rfl
  | Abs t e ih =>
    rw [sb_fromMaybe_pstep_abs]
    exact ih h
  | App e1 e2 ih1 ih2 =>
    simp only [noVar, Bool.and_eq_true] at h
    cases e1 with
    | Abs t b =>
      simp only [Sb_shift_abs_no_incr.pstep, sb_fromMaybe_some, sb_substTop_eq]
      have hb' := ih1 h.1
      rw [sb_fromMaybe_pstep_abs] at hb'
      simp only [noVar] at hb'
      rw [sbSubstDown_of_noVar 0 _ hb']
      exact hb'
    | Var _ => simp [noVar] at h
    | EBool _ =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [noVar, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
    | App _ _ =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [noVar, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩

theorem getTyp_fromMaybe_pstep_of_noVar {ctx : Ctx} {e : Expr} {T : Typ}
    (h : noVar e = true) (ht : getTyp ctx e = some T) :
    getTyp ctx (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e)) = some T := by
  induction e generalizing ctx T with
  | Var _ => simp [noVar] at h
  | EBool _ => exact ht
  | Abs t e ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [sb_fromMaybe_pstep_abs, getTyp_abs, ih h hu]
    rfl
  | App e1 e2 ih1 ih2 =>
    simp only [noVar, Bool.and_eq_true] at h
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    have h1' := ih1 h.1 h1
    have h2' := ih2 h.2 h2
    cases e1 with
    | Abs t b =>
      simp only [Sb_shift_abs_no_incr.pstep, sb_fromMaybe_some, sb_substTop_eq]
      rw [sb_fromMaybe_pstep_abs] at h1'
      obtain ⟨U, hfun, hb'⟩ := getTyp_abs_some h1'
      injection hfun with _ hu
      subst hu
      have hnb' : noVar (Sb_shift_abs_no_incr.fromMaybe b (Sb_shift_abs_no_incr.pstep b)) = true :=
        noVar_fromMaybe_pstep h.1
      rw [sbSubstDown_of_noVar 0 _ hnb', getTyp_of_noVar ctx (t :: ctx) hnb']
      exact hb'
    | Var _ => simp [noVar] at h
    | EBool _ =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq h1' h2'
    | App _ _ =>
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq h1' h2'

theorem sb_pstep_of_noRedex {e : Expr} (h : noRedex e = true) :
    Sb_shift_abs_no_incr.pstep e = none := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_shift_abs_no_incr.pstep, ih h]
    rfl
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [noRedex] at h
    | Var _ =>
      simp only [noRedex, Bool.and_eq_true] at h
      simp [Sb_shift_abs_no_incr.pstep, ih2 h.2]
    | EBool _ =>
      simp only [noRedex, Bool.and_eq_true] at h
      simp [Sb_shift_abs_no_incr.pstep, ih2 h.2]
    | App _ _ =>
      simp only [noRedex, Bool.and_eq_true] at h
      simp [Sb_shift_abs_no_incr.pstep, ih1 h.1, ih2 h.2]

theorem getTyp_fromMaybe_pstep_of_preservesType {ctx : Ctx} {e : Expr} {T : Typ}
    (hp : preservesType e = true) (ht : getTyp ctx e = some T) :
    getTyp ctx (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e)) = some T := by
  simp only [preservesType, Bool.or_eq_true] at hp
  rcases hp with hnr | hnv
  · rw [sb_pstep_of_noRedex hnr]
    exact ht
  · exact getTyp_fromMaybe_pstep_of_noVar hnv ht

theorem getTyp_safeDown {inner ctx : Ctx} {A T : Typ} {s e : Expr}
    (hs : safeDown inner.length e = true) (ht : getTyp (inner ++ A :: ctx) e = some T) :
    getTyp (inner ++ ctx)
      (sbSubstDown inner.length s
        (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e))) = some T := by
  induction e generalizing inner T with
  | Var m =>
    simp only [safeDown, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hs
    simp only [Sb_shift_abs_no_incr.pstep, sb_fromMaybe_none, sbSubstDown]
    have hne : m ≠ inner.length := by omega
    simp only [hne, ↓reduceIte, getTyp_var] at ht ⊢
    rcases hs with hgt | ⟨rfl, hpos⟩
    · rw [List.getElem?_append_right (by omega)] at ht ⊢
      have hidx : m - inner.length = (m - 1 - inner.length) + 1 := by omega
      rw [hidx] at ht
      exact ht
    · rw [List.getElem?_append_left hpos] at ht
      rw [List.getElem?_append_left (by omega)]
      exact ht
  | EBool _ => exact ht
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [sb_fromMaybe_pstep_abs]
    simp only [sbSubstDown, getTyp_abs]
    have hbody := ih (inner := t :: inner) hs hu
    simp only [List.cons_append, List.length_cons] at hbody
    rw [hbody]
    rfl
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t b =>
      simp only [safeDown, Bool.and_eq_true] at hs
      have hnv : noVar (App (Abs t b) e2) = true := by
        simp [noVar, hs.1, hs.2]
      have hstep := getTyp_fromMaybe_pstep_of_noVar hnv ht
      have hnv' := noVar_fromMaybe_pstep hnv
      rw [sbSubstDown_of_noVar inner.length s hnv',
        getTyp_of_noVar (inner ++ ctx) (inner ++ A :: ctx) hnv']
      exact hstep
    | EBool _ =>
      obtain ⟨_, h1, _⟩ := getTyp_app_some ht
      simp [getTyp_bool] at h1
    | Var _ =>
      simp only [safeDown, Bool.and_eq_true] at hs
      obtain ⟨U, h1, h2⟩ := getTyp_app_some ht
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (ih1 hs.1 h1) (ih2 hs.2 h2)
    | App _ _ =>
      simp only [safeDown, Bool.and_eq_true] at hs
      obtain ⟨U, h1, h2⟩ := getTyp_app_some ht
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (ih1 hs.1 h1) (ih2 hs.2 h2)

theorem getTyp_safeUp {loc inner ctx : Ctx} {T : Typ} {e : Expr}
    (hs : safeUp loc.length e = true) (ht : getTyp (loc ++ ctx) e = some T) :
    getTyp (loc ++ inner ++ ctx)
      (Sb_shift_abs_no_incr.shift (inner.length : Int)
        (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e))) = some T := by
  induction e generalizing loc T with
  | Var v =>
    simp only [safeUp, decide_eq_true_eq] at hs
    simp only [Sb_shift_abs_no_incr.pstep, sb_fromMaybe_none, sb_shift_nat_var]
    simp only [getTyp_var] at ht ⊢
    rw [List.getElem?_append_right hs] at ht
    rw [List.getElem?_append_right (by simp; omega)]
    have hidx : v + inner.length - (loc ++ inner).length = v - loc.length := by simp; omega
    rw [hidx]
    exact ht
  | EBool _ => exact ht
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [sb_fromMaybe_pstep_abs, sb_shift_abs, getTyp_abs]
    have hbody := ih (loc := t :: loc) hs hu
    simp only [List.cons_append] at hbody
    rw [hbody]
    rfl
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t b =>
      simp only [safeUp, Bool.and_eq_true] at hs
      have hnv : noVar (App (Abs t b) e2) = true := by
        simp [noVar, hs.1, hs.2]
      have hstep := getTyp_fromMaybe_pstep_of_noVar hnv ht
      have hnv' := noVar_fromMaybe_pstep hnv
      rw [sb_shift_of_noVar _ hnv', getTyp_of_noVar (loc ++ inner ++ ctx) (loc ++ ctx) hnv']
      exact hstep
    | EBool _ =>
      obtain ⟨_, h1, _⟩ := getTyp_app_some ht
      simp [getTyp_bool] at h1
    | Var _ =>
      simp only [safeUp, Bool.and_eq_true] at hs
      obtain ⟨U, h1, h2⟩ := getTyp_app_some ht
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp), sb_shift_app]
      exact getTyp_app_of_eq (ih1 hs.1 h1) (ih2 hs.2 h2)
    | App _ _ =>
      simp only [safeUp, Bool.and_eq_true] at hs
      obtain ⟨U, h1, h2⟩ := getTyp_app_some ht
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp), sb_shift_app]
      exact getTyp_app_of_eq (ih1 hs.1 h1) (ih2 hs.2 h2)

/-- Agreement of two types after peeling `apps` function arrows. -/
def SameAfterApps : Nat → Typ → Option Typ → Prop
  | 0, T, o => o = some T
  | n + 1, TFun _ B, some (TFun _ B') => SameAfterApps n B (some B')
  | _ + 1, _, _ => False

theorem not_sameAfterApps_none (apps : Nat) (T : Typ) : ¬ SameAfterApps apps T none := by
  cases apps with
  | zero => simp [SameAfterApps]
  | succ n => cases T <;> simp [SameAfterApps]

theorem sameAfterApps_abs {apps : Nat} {t B : Typ} {o : Option Typ}
    (h : SameAfterApps apps (TFun t B) (o.map (TFun t))) :
    SameAfterApps (apps - 1) B o := by
  cases apps with
  | zero =>
    cases o with
    | none => simp [SameAfterApps] at h
    | some B' =>
      simp only [SameAfterApps, Option.map_some, Option.some.injEq, TFun.injEq] at h ⊢
      exact congrArg some h.2
  | succ n =>
    cases o with
    | none => simp [SameAfterApps] at h
    | some B' => exact h

theorem absSpineVar_props {acc bs : Ctx} {m : Nat} {e : Expr}
    (h : absSpineVar acc e = some (bs, m)) :
    noRedex e = true ∧ acc.length ≤ bs.length := by
  induction e generalizing acc with
  | Var n =>
    simp only [absSpineVar, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, Nat.le_refl _⟩
  | EBool _ => simp [absSpineVar] at h
  | Abs t body ih =>
    obtain ⟨hnr, hle⟩ := ih h
    exact ⟨hnr, by simp only [List.length_cons] at hle; omega⟩
  | App _ _ => simp [absSpineVar] at h

theorem absSpineVar_substDown_not_same {inner bs ctx : Ctx} {A T : Typ} {m apps : Nat} {s e : Expr}
    (hsp : absSpineVar inner e = some (bs, m))
    (hpos : 0 < m) (hlt : m < bs.length) (happs : apps + inner.length ≤ bs.length)
    (hne : bs[m]? ≠ bs[m - 1]?)
    (ht : getTyp (inner ++ A :: ctx) e = some T) :
    ¬ SameAfterApps apps T (getTyp (inner ++ ctx) (sbSubstDown inner.length s e)) := by
  induction e generalizing inner apps T with
  | Var n =>
    simp only [absSpineVar, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    have ha0 : apps = 0 := by omega
    subst ha0
    have hne_len : n ≠ inner.length := Nat.ne_of_lt hlt
    simp only [sbSubstDown, hne_len, ↓reduceIte, SameAfterApps, getTyp_var]
    simp only [getTyp_var, List.getElem?_append_left hlt] at ht
    rw [List.getElem?_append_left (by omega : n - 1 < inner.length), ← ht]
    exact fun heq => hne heq.symm
  | EBool _ => simp [absSpineVar] at hsp
  | Abs t body ih =>
    simp only [absSpineVar] at hsp
    obtain ⟨B, rfl, hb⟩ := getTyp_abs_some ht
    obtain ⟨_, hlen⟩ := absSpineVar_props hsp
    simp only [sbSubstDown, getTyp_abs]
    have happs' : (apps - 1) + (t :: inner).length ≤ bs.length := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hih := ih hsp happs' hb
    simp only [List.cons_append, List.length_cons] at hih
    intro hs
    exact hih (sameAfterApps_abs hs)
  | App _ _ => simp [absSpineVar] at hsp

theorem absSpineVar_shiftUp_not_same {loc inner bs ctx : Ctx} {T : Typ} {v apps : Nat} {e : Expr}
    (hsp : absSpineVar loc e = some (bs, v))
    (hlt : v < bs.length) (happs : apps + loc.length ≤ bs.length)
    (hne : bs[v]? ≠ (bs ++ inner)[v + inner.length]?)
    (ht : getTyp (loc ++ ctx) e = some T) :
    ¬ SameAfterApps apps T
        (getTyp (loc ++ inner ++ ctx) (Sb_shift_abs_no_incr.shift (inner.length : Int) e)) := by
  induction e generalizing loc apps T with
  | Var n =>
    simp only [absSpineVar, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    have ha0 : apps = 0 := by omega
    subst ha0
    simp only [sb_shift_nat_var, SameAfterApps, getTyp_var]
    simp only [getTyp_var, List.getElem?_append_left hlt] at ht
    have hv' : n + inner.length < (loc ++ inner).length := by simp; omega
    rw [List.getElem?_append_left hv', ← ht]
    exact fun heq => hne heq.symm
  | EBool _ => simp [absSpineVar] at hsp
  | Abs t body ih =>
    simp only [absSpineVar] at hsp
    obtain ⟨B, rfl, hb⟩ := getTyp_abs_some ht
    obtain ⟨_, hlen⟩ := absSpineVar_props hsp
    simp only [sb_shift_abs, getTyp_abs]
    have happs' : (apps - 1) + (t :: loc).length ≤ bs.length := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hih := ih hsp happs' hb
    simp only [List.cons_append] at hih
    intro hs
    exact hih (sameAfterApps_abs hs)
  | App _ _ => simp [absSpineVar] at hsp

theorem absSpineVar_substSpine_not_same {inner bs1 ctx : Ctx} {A T : Typ}
    {m apps d2 : Nat} {e2 e1 : Expr}
    (hsp : absSpineVar inner e1 = some (bs1, m))
    (hm : m = bs1.length) (happs : apps + inner.length ≤ bs1.length + d2)
    (ht1 : getTyp (inner ++ A :: ctx) e1 = some T)
    (he2 : ∀ apps', apps' ≤ d2 →
      ¬ SameAfterApps apps' A
          (getTyp (bs1 ++ ctx) (Sb_shift_abs_no_incr.shift (bs1.length : Int) e2))) :
    ¬ SameAfterApps apps T (getTyp (inner ++ ctx) (sbSubstDown inner.length e2 e1)) := by
  induction e1 generalizing inner apps T with
  | Var n =>
    simp only [absSpineVar, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    subst hm
    simp only [getTyp_var] at ht1
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ht1
    injection ht1 with hAT
    subst hAT
    simp only [sbSubstDown, ↓reduceIte]
    exact he2 apps (by omega)
  | EBool _ => simp [absSpineVar] at hsp
  | Abs t body ih =>
    simp only [absSpineVar] at hsp
    obtain ⟨B, rfl, hb⟩ := getTyp_abs_some ht1
    obtain ⟨_, hlen⟩ := absSpineVar_props hsp
    simp only [sbSubstDown, getTyp_abs]
    have happs' : (apps - 1) + (t :: inner).length ≤ bs1.length + d2 := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hih := ih hsp happs' hb
    simp only [List.cons_append, List.length_cons] at hih
    intro hs
    exact hih (sameAfterApps_abs hs)
  | App _ _ => simp [absSpineVar] at hsp

theorem changedSpineDown_not_same {inner ctx : Ctx} {A T : Typ} {apps : Nat} {s e : Expr}
    (hc : changedSpineDown inner apps e = true)
    (ht : getTyp (inner ++ A :: ctx) e = some T) :
    ¬ SameAfterApps apps T
        (getTyp (inner ++ ctx)
          (sbSubstDown inner.length s
            (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e)))) := by
  unfold changedSpineDown at hc
  cases hsp : absSpineVar inner e with
  | none => simp [hsp] at hc
  | some p =>
    rcases p with ⟨bs, m⟩
    simp only [hsp, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
    obtain ⟨⟨⟨hpos, hlt⟩, happs⟩, hne⟩ := hc
    have hnr := (absSpineVar_props hsp).1
    rw [sb_pstep_of_noRedex hnr]
    exact absSpineVar_substDown_not_same hsp hpos hlt happs hne ht

theorem changedSpineUp_zero_not_same {loc inner ctx : Ctx} {T : Typ} {e : Expr}
    (hc : changedSpineUp loc inner 0 e = true)
    (ht : getTyp (loc ++ ctx) e = some T) :
    getTyp (loc ++ inner ++ ctx)
      (Sb_shift_abs_no_incr.shift (inner.length : Int)
        (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e))) ≠ some T := by
  unfold changedSpineUp at hc
  simp only [Bool.and_eq_true] at hc
  cases hsp : absSpineVar loc e with
  | none => simp [hsp] at hc
  | some p =>
    rcases p with ⟨bs, v⟩
    simp only [hsp, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
    obtain ⟨_, ⟨hlt, _⟩, hne⟩ := hc
    obtain ⟨hnr, hlen⟩ := absSpineVar_props hsp
    rw [sb_pstep_of_noRedex hnr]
    exact absSpineVar_shiftUp_not_same (apps := 0) hsp hlt (by omega) hne ht

theorem changedSubstSpine_not_same {inner ctx : Ctx} {A T : Typ} {apps : Nat} {e2 e1 : Expr}
    (hinner : inner = [] ∨ apps = 0)
    (hc : changedSubstSpine inner apps e2 e1 = true)
    (ht1 : getTyp (inner ++ A :: ctx) e1 = some T)
    (ht2 : getTyp ctx e2 = some A) :
    ¬ SameAfterApps apps T
        (getTyp (inner ++ ctx)
          (sbSubstDown inner.length
            (Sb_shift_abs_no_incr.fromMaybe e2 (Sb_shift_abs_no_incr.pstep e2))
            (Sb_shift_abs_no_incr.fromMaybe e1 (Sb_shift_abs_no_incr.pstep e1)))) := by
  unfold changedSubstSpine at hc
  cases hsp1 : absSpineVar inner e1 with
  | none => simp [hsp1] at hc
  | some p1 =>
    rcases p1 with ⟨bs1, m⟩
    simp only [hsp1, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨hm, hc2⟩
    unfold changedSpineUp at hc2
    simp only [Bool.and_eq_true] at hc2
    cases hsp2 : absSpineVar [] e2 with
    | none => simp [hsp2] at hc2
    | some p2 =>
      rcases p2 with ⟨bs2, v⟩
      simp only [hsp2, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.length_nil,
        Nat.add_zero] at hc2
      obtain ⟨_, ⟨hv, happs2⟩, hne⟩ := hc2
      obtain ⟨hnr1, hlen1⟩ := absSpineVar_props hsp1
      obtain ⟨hnr2, _⟩ := absSpineVar_props hsp2
      rw [sb_pstep_of_noRedex hnr1, sb_pstep_of_noRedex hnr2]
      have happs1 : apps + inner.length ≤ bs1.length + bs2.length := by
        rcases hinner with rfl | rfl
        · simp; omega
        · omega
      exact absSpineVar_substSpine_not_same hsp1 hm happs1 ht1
        (fun apps' ha' =>
          absSpineVar_shiftUp_not_same (loc := []) hsp2 hv (by simpa using ha') hne ht2)

theorem appT_none_of_appHeadMismatch {orig shifted argT : Option Typ} {A T : Typ} {argSafe : Bool}
    (horig : orig = some (TFun A T))
    (hmis : appHeadMismatch orig shifted argSafe = true)
    (harg : argSafe = true → argT = some A) :
    appT shifted argT = none := by
  subst horig
  cases shifted with
  | none => rfl
  | some s =>
    cases s with
    | TBool => rfl
    | TFun t1' t2' =>
      simp only [appHeadMismatch, Bool.and_eq_true, bne_iff_ne] at hmis
      rw [harg hmis.2]
      simp [appT, Ne.symm hmis.1]

theorem illAfterShiftUp_app_nonabs {loc inner : Ctx} {f a : Expr} (h : ∀ t b, f ≠ Abs t b) :
    illAfterShiftUp loc inner (App f a) =
      (illAfterShiftUp loc inner f ||
       illAfterShiftUp loc inner a ||
       (safeUp loc.length f && changedSpineUp loc inner 0 a) ||
       match f with
       | Var v =>
         !inner.isEmpty && v < loc.length &&
         appHeadMismatch loc[v]? (loc ++ inner)[v + inner.length]? (safeUp loc.length a)
       | _ => false) := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

theorem getTyp_illAfterShiftUp {loc inner ctx : Ctx} {e : Expr} {T : Typ}
    (hill : illAfterShiftUp loc inner e = true)
    (ht : getTyp (loc ++ ctx) e = some T) :
    getTyp (loc ++ inner ++ ctx)
      (Sb_shift_abs_no_incr.shift (inner.length : Int)
        (Sb_shift_abs_no_incr.fromMaybe e (Sb_shift_abs_no_incr.pstep e))) = none := by
  induction e generalizing loc T with
  | Var _ => simp [illAfterShiftUp] at hill
  | EBool _ => simp [illAfterShiftUp] at hill
  | Abs w body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [sb_fromMaybe_pstep_abs, sb_shift_abs, getTyp_abs]
    have hbody := ih (loc := w :: loc) hill hu
    simp only [List.cons_append] at hbody
    rw [hbody]
    rfl
  | App f a ihf iha =>
    by_cases habs : ∃ t b, f = Abs t b
    · rcases habs with ⟨t, b, rfl⟩
      simp [illAfterShiftUp] at hill
    · have hnonabs : ∀ t b, f ≠ Abs t b := fun t b heq => habs ⟨t, b, heq⟩
      obtain ⟨A, hf, ha⟩ := getTyp_app_some ht
      rw [sb_fromMaybe_pstep_app_nonabs hnonabs, sb_shift_app, getTyp_app]
      rw [illAfterShiftUp_app_nonabs hnonabs] at hill
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hill
      rcases hill with ((hillf | hilla) | ⟨hsf, hca⟩) | hhead
      · rw [ihf hillf hf]; rfl
      · rw [iha hilla ha]; exact appT_none_right _
      · rw [getTyp_safeUp hsf hf]
        have hne := changedSpineUp_zero_not_same hca ha
        cases hta : getTyp _ _ with
        | none => rfl
        | some A' =>
          simp only [appT]
          have hne' : A ≠ A' := fun heq => hne (by rw [hta, heq])
          simp [hne']
      · cases f with
        | Var v =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
          rcases hhead with ⟨⟨_, hlt⟩, hmis⟩
          simp only [Sb_shift_abs_no_incr.pstep, sb_fromMaybe_none, sb_shift_nat_var, getTyp_var]
          simp only [getTyp_var, List.getElem?_append_left hlt] at hf
          have hv' : v + inner.length < (loc ++ inner).length := by simp; omega
          rw [List.getElem?_append_left hv']
          exact appT_none_of_appHeadMismatch hf hmis (fun hs => getTyp_safeUp hs ha)
        | EBool _ => simp at hhead
        | Abs t b => exact absurd rfl (hnonabs t b)
        | App _ _ => simp at hhead

theorem illAfterSubstDown_app_nonabs {inner : Ctx} {e2 f a : Expr} (h : ∀ t b, f ≠ Abs t b) :
    illAfterSubstDown inner e2 (App f a) =
      (illAfterSubstDown inner e2 f ||
       illAfterSubstDown inner e2 a ||
       (safeDown inner.length f && (changedSpineDown inner 0 a || changedSubstSpine inner 0 e2 a)) ||
       match f with
       | Var m =>
         0 < m && m < inner.length &&
         appHeadMismatch inner[m]? inner[m - 1]? (safeDown inner.length a)
       | _ => false) := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

theorem getTyp_illAfterSubstDown {inner ctx : Ctx} {A T : Typ} {e2 e1 : Expr}
    (hill : illAfterSubstDown inner e2 e1 = true)
    (ht1 : getTyp (inner ++ A :: ctx) e1 = some T)
    (ht2 : getTyp ctx e2 = some A) :
    getTyp (inner ++ ctx)
      (sbSubstDown inner.length
        (Sb_shift_abs_no_incr.fromMaybe e2 (Sb_shift_abs_no_incr.pstep e2))
        (Sb_shift_abs_no_incr.fromMaybe e1 (Sb_shift_abs_no_incr.pstep e1))) = none := by
  induction e1 generalizing inner T with
  | Var m =>
    simp only [illAfterSubstDown, Bool.and_eq_true, beq_iff_eq] at hill
    rcases hill with ⟨⟨rfl, _⟩, hup⟩
    simp only [Sb_shift_abs_no_incr.pstep, sb_fromMaybe_none, sbSubstDown, ↓reduceIte]
    exact getTyp_illAfterShiftUp (loc := []) hup ht2
  | EBool _ => simp [illAfterSubstDown] at hill
  | Abs u body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht1
    rw [sb_fromMaybe_pstep_abs]
    simp only [sbSubstDown, getTyp_abs]
    have hbody := ih (inner := u :: inner) hill hu
    simp only [List.cons_append, List.length_cons] at hbody
    rw [hbody]
    rfl
  | App f a ihf iha =>
    by_cases habs : ∃ t b, f = Abs t b
    · rcases habs with ⟨t, b, rfl⟩
      simp [illAfterSubstDown] at hill
    · have hnonabs : ∀ t b, f ≠ Abs t b := fun t b heq => habs ⟨t, b, heq⟩
      obtain ⟨U, hf, ha⟩ := getTyp_app_some ht1
      rw [sb_fromMaybe_pstep_app_nonabs hnonabs]
      simp only [sbSubstDown, getTyp_app]
      rw [illAfterSubstDown_app_nonabs hnonabs] at hill
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hill
      rcases hill with ((hillf | hilla) | ⟨hsf, hca⟩) | hhead
      · rw [ihf hillf hf]; rfl
      · rw [iha hilla ha]; exact appT_none_right _
      · rw [getTyp_safeDown hsf hf]
        have hne :
            getTyp (inner ++ ctx)
              (sbSubstDown inner.length
                (Sb_shift_abs_no_incr.fromMaybe e2 (Sb_shift_abs_no_incr.pstep e2))
                (Sb_shift_abs_no_incr.fromMaybe a (Sb_shift_abs_no_incr.pstep a))) ≠ some U := by
          rcases hca with hcd | hcs
          · exact changedSpineDown_not_same hcd ha
          · exact changedSubstSpine_not_same (Or.inr rfl) hcs ha ht2
        cases hta : getTyp _ _ with
        | none => rfl
        | some U' =>
          simp only [appT]
          have hne' : U ≠ U' := fun heq => hne (by rw [hta, heq])
          simp [hne']
      · cases f with
        | Var m =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
          rcases hhead with ⟨⟨hpos, hlt⟩, hmis⟩
          have hne_len : m ≠ inner.length := Nat.ne_of_lt hlt
          simp only [Sb_shift_abs_no_incr.pstep, sb_fromMaybe_none, sbSubstDown, hne_len,
            ↓reduceIte, getTyp_var]
          simp only [getTyp_var, List.getElem?_append_left hlt] at hf
          rw [List.getElem?_append_left (by omega : m - 1 < inner.length)]
          exact appT_none_of_appHeadMismatch hf hmis (fun hs => getTyp_safeDown hs ha)
        | EBool _ => simp at hhead
        | Abs t b => exact absurd rfl (hnonabs t b)
        | App _ _ => simp at hhead

theorem failsStep_app_nonabs {mustBeIll : Bool} {apps : Nat} {f a : Expr}
    (h : ∀ t b, f ≠ Abs t b) :
    failsStep mustBeIll apps (App f a) =
      (failsStep mustBeIll (apps + 1) f ||
       (preservesType f && failsStep false 0 a) ||
       failsStep true 0 a) := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

theorem pstep_of_failsStep {ctx : Ctx} {mustBeIll : Bool} {apps : Nat} {e : Expr} {T : Typ}
    (hf : failsStep mustBeIll apps e = true)
    (ht : getTyp ctx e = some T) :
    ∃ e', Sb_shift_abs_no_incr.pstep e = some e' ∧
      (if mustBeIll then getTyp ctx e' = none else ¬ SameAfterApps apps T (getTyp ctx e')) := by
  induction e generalizing ctx mustBeIll apps T with
  | Var _ => simp [failsStep] at hf
  | EBool _ => simp [failsStep] at hf
  | Abs t body ih =>
    simp only [failsStep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
    rcases hf with ⟨hm, hfb⟩
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    obtain ⟨body', hstep, hbad⟩ := ih hfb hu
    refine ⟨Abs t body', ?_, ?_⟩
    · simp [Sb_shift_abs_no_incr.pstep, hstep]
    · cases mustBeIll with
      | true =>
        simp only [ite_true] at hbad ⊢
        rw [getTyp_abs, hbad]; rfl
      | false =>
        have ha0 : apps = 0 := by simpa using hm
        subst ha0
        simp only [Bool.false_eq_true, ite_false, SameAfterApps] at hbad ⊢
        rw [getTyp_abs]
        intro heq
        cases htb : getTyp (t :: ctx) body' with
        | none => simp [htb] at heq
        | some U' =>
          simp only [htb, Option.map_some, Option.some.injEq, TFun.injEq] at heq
          exact hbad (by rw [htb, heq.2])
  | App e1 e2 ih1 ih2 =>
    by_cases habs : ∃ t b, e1 = Abs t b
    · rcases habs with ⟨t, body, rfl⟩
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
      injection hfun with htA hUT
      subst htA; subst hUT
      refine ⟨Sb_shift_abs_no_incr.substTop
        (Sb_shift_abs_no_incr.fromMaybe e2 (Sb_shift_abs_no_incr.pstep e2))
        (Sb_shift_abs_no_incr.fromMaybe body (Sb_shift_abs_no_incr.pstep body)), rfl, ?_⟩
      rw [sb_substTop_eq]
      simp only [failsStep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hf
      rcases hf with hill | ⟨hmb, hch⟩
      · have hnone := getTyp_illAfterSubstDown (inner := []) hill hb h2
        simp only [List.nil_append, List.length_nil] at hnone
        cases mustBeIll with
        | true => exact hnone
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [hnone]
          exact not_sameAfterApps_none apps T
      · subst hmb
        simp only [Bool.false_eq_true, ite_false]
        rcases hch with hcd | hcs
        · exact changedSpineDown_not_same (inner := []) hcd hb
        · exact changedSubstSpine_not_same (inner := []) (Or.inl rfl) hcs hb h2
    · have hnonabs : ∀ t b, e1 ≠ Abs t b := fun t b heq => habs ⟨t, b, heq⟩
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      rw [failsStep_app_nonabs hnonabs] at hf
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
      rcases hf with (hff | ⟨hpf, hfa⟩) | hfa_ill
      · obtain ⟨e1', hs1, hbad⟩ := ih1 hff h1
        have hstep := sb_pstep_app_nonabs_some (e2 := e2) hnonabs (Or.inl ⟨e1', hs1⟩)
        refine ⟨_, hstep, ?_⟩
        rw [hs1, sb_fromMaybe_some, getTyp_app]
        cases mustBeIll with
        | true =>
          simp only [ite_true] at hbad ⊢
          rw [hbad]; rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hbad ⊢
          intro hsame
          cases htapp : appT (getTyp ctx e1')
              (getTyp ctx (Sb_shift_abs_no_incr.fromMaybe e2 (Sb_shift_abs_no_incr.pstep e2))) with
          | none =>
            rw [htapp] at hsame
            exact not_sameAfterApps_none apps T hsame
          | some T' =>
            rw [htapp] at hsame
            have hgot : getTyp ctx (App e1' (Sb_shift_abs_no_incr.fromMaybe e2
                (Sb_shift_abs_no_incr.pstep e2))) = some T' := by
              rw [getTyp_app]; exact htapp
            obtain ⟨A', hf1', _⟩ := getTyp_app_some hgot
            rw [hf1'] at hbad
            exact hbad hsame
      · obtain ⟨e2', hs2, hbad⟩ := ih2 hfa h2
        have hstep := sb_pstep_app_nonabs_some hnonabs (Or.inr ⟨e2', hs2⟩)
        refine ⟨_, hstep, ?_⟩
        rw [hs2, sb_fromMaybe_some, getTyp_app]
        have hf1' := getTyp_fromMaybe_pstep_of_preservesType hpf h1
        rw [hf1']
        have hnone : appT (some (TFun A T)) (getTyp ctx e2') = none := by
          simp only [Bool.false_eq_true, ite_false, SameAfterApps] at hbad
          cases hta : getTyp ctx e2' with
          | none => rfl
          | some A' =>
            simp only [appT]
            have hne' : A ≠ A' := fun heq => hbad (by rw [hta, heq])
            simp [hne']
        rw [hnone]
        cases mustBeIll with
        | true => rfl
        | false => exact not_sameAfterApps_none apps T
      · obtain ⟨e2', hs2, hbad⟩ := ih2 hfa_ill h2
        have hstep := sb_pstep_app_nonabs_some hnonabs (Or.inr ⟨e2', hs2⟩)
        refine ⟨_, hstep, ?_⟩
        rw [hs2, sb_fromMaybe_some, getTyp_app]
        simp only [ite_true] at hbad
        rw [hbad, appT_none_right]
        cases mustBeIll with
        | true => rfl
        | false => exact not_sameAfterApps_none apps T

/-- **Bug soundness (BS)**: every valid member fails single-step type preservation on `Sb`. -/
theorem bug_soundness : ∀ x : Input, Valid x → member x = true → ¬ P x := by
  intro x hvalid hmem hP
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hvalid
  obtain ⟨e', hstep, hbad⟩ := pstep_of_failsStep hmem hT
  simp only [Bool.false_eq_true, ite_false, SameAfterApps] at hbad
  have hfalse : SpecSb_shift_abs_no_incr.prop_SinglePreserve x.e = some false := by
    simp only [SpecSb_shift_abs_no_incr.prop_SinglePreserve, hT, Option.some.injEq]
    cases hmc : mtypeCheck (Sb_shift_abs_no_incr.pstep x.e) T with
    | false => rfl
    | true =>
      exact absurd (mtypeCheck_eq_true_iff.mp hmc e' hstep) hbad
  exact hP hfalse

/-! ## 3. Fix correctness (FC) -/

/-- **Fix correctness (FC)**: `Sf` satisfies `prop_SinglePreserve` on every valid input. -/
theorem fix_correctness : ∀ x : Input, Valid x → member x = true → Pf x :=
  fun x _ _ => STLC.SpecSf.prop_SinglePreserve_holds x.e

/-! ## 4. Fix soundness (FS) — refuted -/

/-- Smallest valid non-member where `Sb` and `Sf` differ (size 6). -/
def fsWitness : Input :=
  ⟨App (Abs TBool (Abs TBool (Abs TBool (Var 1)))) (EBool true)⟩

/-- **Fix soundness (FS) — REFUTED**: `fsWitness` is valid, has `member = false`, and `Sb ≠ Sf`. -/
theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_shift_abs_no_incr.pstep fsWitness.e ≠ STLC.Sf.pstep fsWitness.e := by
  dsimp [Valid]
  decide

/-! ## 5. FS quantification -/

/-! ### 5a. Projection `α`, factoring lemma, `F ∖ b` split, and impossibility of α / refinement -/

/-- Projection `α`: the type of the stepped term (if any). -/
def alpha (o : Option Expr) : Option (Option Typ) := o.map (getTyp [])

/-- `prop_SinglePreserve` as a function of the input's type and `alpha` of the step output. -/
def POfAlpha (t : Typ) : Option (Option Typ) → Bool
  | none => true
  | some (some t') => decide (t = t')
  | some none => false

theorem mtypeCheck_eq_POfAlpha (o : Option Expr) (t : Typ) :
    mtypeCheck o t = POfAlpha t (alpha o) := by
  cases o with
  | none => rfl
  | some e' =>
    simp only [mtypeCheck, typeCheck, alpha, Option.map_some]
    cases getTyp [] e' <;> rfl

/-- Factoring lemma for `Sb`: `P` reads `Sb.pstep x.e` only through `alpha`. -/
theorem single_factors_Sb {x : Input} {t : Typ} (ht : mt x.e = some t) :
    SpecSb_shift_abs_no_incr.prop_SinglePreserve x.e =
      some (POfAlpha t (alpha (Sb_shift_abs_no_incr.pstep x.e))) := by
  simp [SpecSb_shift_abs_no_incr.prop_SinglePreserve, ht, mtypeCheck_eq_POfAlpha]

/-- Factoring lemma for `Sf`: `Pf` reads `Sf.pstep x.e` only through `alpha`. -/
theorem single_factors_Sf {x : Input} {t : Typ} (ht : mt x.e = some t) :
    SpecSf.prop_SinglePreserve x.e =
      some (POfAlpha t (alpha (STLC.Sf.pstep x.e))) := by
  simp [SpecSf.prop_SinglePreserve, ht, mtypeCheck_eq_POfAlpha]

/-- When `alpha (Sb x) = alpha (Sf x)`, `P` and `Pf` agree. -/
theorem P_iff_Pf_of_alpha_eq {x : Input} (hvalid : Valid x)
    (hα : alpha (Sb_shift_abs_no_incr.pstep x.e) = alpha (STLC.Sf.pstep x.e)) :
    P x ↔ Pf x := by
  obtain ⟨t, ht⟩ := isJust_eq_true_iff.mp hvalid
  unfold P Pf
  rw [single_factors_Sb ht, single_factors_Sf ht, hα]

/-- Witness in `B ∖ b` (predicate incompleteness, size 8): a compound `App` body whose head
    variable `Var 1` decrements to `Var 0` with the same domain `TBool` but a different codomain,
    changing the stepped term's type without making it ill-typed. -/
def incompletenessWitness : Input :=
  ⟨App (Abs TBool
      (Abs (TFun TBool (TFun TBool TBool))
        (Abs (TFun TBool TBool)
          (App (Var 1) (EBool true)))))
    (EBool true)⟩

theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      ¬ P incompletenessWitness ∧
      Sb_shift_abs_no_incr.pstep incompletenessWitness.e ≠ STLC.Sf.pstep incompletenessWitness.e := by
  refine ⟨by dsimp [Valid]; decide, by decide, ?_, by decide⟩
  intro hP
  exact hP (by decide)

/-- Witness in `F ∖ B` (collateral change, size 6): `Sb` and `Sf` produce different terms of the
    same type, so `P` holds and `alpha (Sb) = alpha (Sf)`. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_shift_abs_no_incr.pstep fsWitness.e ≠ STLC.Sf.pstep fsWitness.e ∧
      P fsWitness ∧
      alpha (Sb_shift_abs_no_incr.pstep fsWitness.e) = alpha (STLC.Sf.pstep fsWitness.e) := by
  refine ⟨by dsimp [Valid]; decide, by decide, by decide, ?_, by decide⟩
  intro hfalse
  have : SpecSb_shift_abs_no_incr.prop_SinglePreserve fsWitness.e = some true := by decide
  rw [this] at hfalse
  cases hfalse

/-- Because `B ∖ b` is non-empty, no projection `α'` through which `P` factors can agree on all
    valid non-members. -/
theorem no_projection_on_not_member {β : Type} (α' : Option Expr → β)
    (hfactor : ∀ x, Valid x →
      α' (Sb_shift_abs_no_incr.pstep x.e) = α' (STLC.Sf.pstep x.e) → (P x ↔ Pf x)) :
    ¬ ∀ x, Valid x → member x = false →
        α' (Sb_shift_abs_no_incr.pstep x.e) = α' (STLC.Sf.pstep x.e) := by
  intro hall
  obtain ⟨hv, hnm, hnP, _⟩ := incompleteness_witness
  have heq := hall incompletenessWitness hv hnm
  exact hnP ((hfactor incompletenessWitness hv heq).mpr
    (STLC.SpecSf.prop_SinglePreserve_holds incompletenessWitness.e))

/-- Second witness colliding with `fsWitness` under `Sb.pstep` but separated by `Sf.pstep`. -/
def refWitness2 : Input :=
  ⟨App (Abs TBool (Abs TBool (Abs TBool (Var 0)))) (EBool true)⟩

/-- No refinement `Sf x = r (Sb x)` exists: `Sb` collapses `Var 1` and `Var 0` to `Var 0`. -/
theorem no_refinement :
    ¬ ∃ r : Option Expr → Option Expr,
        ∀ x, Valid x → STLC.Sf.pstep x.e = r (Sb_shift_abs_no_incr.pstep x.e) := by
  rintro ⟨r, hr⟩
  have hv1 : Valid fsWitness := by dsimp [Valid]; decide
  have hv2 : Valid refWitness2 := by dsimp [Valid]; decide
  have hsb : Sb_shift_abs_no_incr.pstep fsWitness.e = Sb_shift_abs_no_incr.pstep refWitness2.e := by
    decide
  have hsf : STLC.Sf.pstep fsWitness.e ≠ STLC.Sf.pstep refWitness2.e := by decide
  apply hsf
  rw [hr fsWitness hv1, hr refWitness2 hv2, hsb]

/-! ### 5b. Pure-input exact footprint for `substTop` and for flat-redex `pstep` -/

/-- True when `e` contains a locally bound variable (`Var v` at depth `j` with `v < j`). -/
def hasBoundVar (j : Nat) : Expr → Bool
  | Var v => v < j
  | EBool _ => false
  | Abs _ e => hasBoundVar (j + 1) e
  | App f a => hasBoundVar j f || hasBoundVar j a

/-- Pure-input exact agreement predicate for `substTop` on body `e` at depth `k`, given whether
    the argument `s` has a locally bound variable (`sHasBV`). -/
def substTopAgrees (k : Nat) (sHasBV : Bool) : Expr → Bool
  | Var m => if m == k then (k == 0 || !sHasBV) else !(0 < m && m < k)
  | EBool _ => true
  | Abs _ e => substTopAgrees (k + 1) sHasBV e
  | App f a => substTopAgrees k sHasBV f && substTopAgrees k sHasBV a

/-- True when no beta-redex in `e` contains a nested beta-redex in its body or argument. -/
def noNestedRedex : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => noNestedRedex e
  | App (Abs _ e1) e2 => noRedex e1 && noRedex e2
  | App f a => noNestedRedex f && noNestedRedex a

/-- Pure-input exact footprint for `pstep` on flat-redex terms (`noNestedRedex`). -/
def flatAgree : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => flatAgree e
  | App (Abs _ e1) e2 => substTopAgrees 0 (hasBoundVar 0 e2) e1
  | App f a => flatAgree f && flatAgree a

/-- Closed form of `Sf.shiftGo (-1) k (Sf.subst k (Sf.shift (k + 1) s) e)`. -/
def sfSubstDown (k : Nat) (s : Expr) : Expr → Expr
  | Var m =>
    if m = k then STLC.Sf.shift (k : Int) s
    else if m < k then Var m else Var (m - 1)
  | EBool b => EBool b
  | Abs t e => Abs t (sfSubstDown (k + 1) s e)
  | App f a => App (sfSubstDown k s f) (sfSubstDown k s a)

theorem sf_shiftGo_one_nat (k j : Nat) (e : Expr) :
    STLC.Sf.shiftGo 1 (j : Int) (STLC.Sf.shiftGo (k : Int) (j : Int) e) =
      STLC.Sf.shiftGo ((k + 1 : Nat) : Int) (j : Int) e := by
  induction e generalizing j with
  | Var v =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hlt, ↓reduceIte]
    · rename_i hge
      have h1 : ((v : Int) + (k : Int)).toNat = v + k := by omega
      have h2 : ¬ v + k < j := by omega
      have h3 : (((v + k : Nat) : Int) + 1).toNat = v + (k + 1) := by omega
      have h4 : ((v : Int) + ((k + 1 : Nat) : Int)).toNat = v + (k + 1) := by omega
      simp only [h1, STLC.Sf.shiftGo, Int.toNat_natCast, h2, ↓reduceIte, h3, h4]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [STLC.Sf.shiftGo]
    have hcut : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact congrArg (Abs t) (ih (j + 1))
  | App f a ihf iha =>
    simp only [STLC.Sf.shiftGo, ihf j, iha j]

theorem sf_shiftGo_neg1_nat_succ (k j : Nat) (e : Expr) :
    STLC.Sf.shiftGo (-1) ((k + j : Nat) : Int)
      (STLC.Sf.shiftGo ((k + 1 : Nat) : Int) (j : Int) e) =
    STLC.Sf.shiftGo (k : Int) (j : Int) e := by
  induction e generalizing j with
  | Var v =>
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      have hlt' : v < k + j := by omega
      simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hlt', ↓reduceIte]
    · rename_i hge
      have h1 : ((v : Int) + ((k + 1 : Nat) : Int)).toNat = v + k + 1 := by omega
      have h2 : ¬ v + k + 1 < k + j := by omega
      have h3 : (((v + k + 1 : Nat) : Int) + (-1)).toNat = v + k := by omega
      have h4 : ((v : Int) + (k : Int)).toNat = v + k := by omega
      simp only [h1, STLC.Sf.shiftGo, Int.toNat_natCast, h2, ↓reduceIte, h3, h4]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [STLC.Sf.shiftGo]
    have h1 : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    have h2 : 1 + ((k + j : Nat) : Int) = ((k + (j + 1) : Nat) : Int) := by omega
    rw [h1, h2]
    exact congrArg (Abs t) (ih (j + 1))
  | App f a ihf iha =>
    simp only [STLC.Sf.shiftGo, ihf j, iha j]

theorem sf_shiftGo_neg1_subst (k : Nat) (s e : Expr) :
    STLC.Sf.shiftGo (-1) (k : Int)
      (STLC.Sf.subst k (STLC.Sf.shift ((k + 1 : Nat) : Int) s) e) =
    sfSubstDown k s e := by
  induction e generalizing k with
  | Var m =>
    simp only [STLC.Sf.subst, sfSubstDown]
    split
    · have h := sf_shiftGo_neg1_nat_succ k 0 s
      simpa [STLC.Sf.shift] using h
    · simp only [STLC.Sf.shiftGo, Int.toNat_natCast]
      split
      · rfl
      · have h : ((m : Int) + (-1)).toNat = m - 1 := by omega
        rw [h]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [STLC.Sf.subst, STLC.Sf.shiftGo, sfSubstDown]
    have h1 : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    have h2 : STLC.Sf.shift 1 (STLC.Sf.shift ((k + 1 : Nat) : Int) s) =
        STLC.Sf.shift ((k + 2 : Nat) : Int) s := sf_shiftGo_one_nat (k + 1) 0 s
    rw [h1, h2]
    exact congrArg (Abs t) (ih (k + 1))
  | App f a ihf iha =>
    simp only [STLC.Sf.subst, STLC.Sf.shiftGo, sfSubstDown, ihf k, iha k]

theorem sf_substTop_eq (s e : Expr) :
    STLC.Sf.substTop s e = sfSubstDown 0 s e :=
  sf_shiftGo_neg1_subst 0 s e

theorem sb_shift_eq_sf_shiftGo_iff (k j : Nat) (e : Expr) :
    Sb_shift_abs_no_incr.shift (k : Int) e = STLC.Sf.shiftGo (k : Int) (j : Int) e ↔
      (k = 0 ∨ hasBoundVar j e = false) := by
  induction e generalizing j with
  | Var v =>
    rw [sb_shift_nat_var]
    simp only [STLC.Sf.shiftGo, Int.toNat_natCast, hasBoundVar, decide_eq_false_iff_not]
    split
    · rename_i hlt
      simp only [Var.injEq]
      omega
    · rename_i hge
      have h : ((v : Int) + (k : Int)).toNat = v + k := by omega
      simp [h, hge]
  | EBool _ => simp [sb_shift_bool, STLC.Sf.shiftGo, hasBoundVar]
  | Abs t e ih =>
    simp only [sb_shift_abs, STLC.Sf.shiftGo, Abs.injEq, true_and, hasBoundVar]
    have hcut : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact ih (j + 1)
  | App f a ihf iha =>
    simp only [sb_shift_app, STLC.Sf.shiftGo, App.injEq, hasBoundVar, Bool.or_eq_false_iff]
    rw [ihf j, iha j]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with rfl | hf
      · exact Or.inl rfl
      · rcases h2 with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr ⟨hf, ha⟩
    · rintro (rfl | ⟨hf, ha⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr hf, Or.inr ha⟩

theorem sbSubstDown_eq_sfSubstDown_iff (k : Nat) (s e : Expr) :
    sbSubstDown k s e = sfSubstDown k s e ↔
      substTopAgrees k (hasBoundVar 0 s) e = true := by
  induction e generalizing k with
  | Var m =>
    simp only [sbSubstDown, sfSubstDown, substTopAgrees]
    by_cases hm : m = k
    · subst hm
      simp only [↓reduceIte, beq_self_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
      exact sb_shift_eq_sf_shiftGo_iff m 0 s
    · have hbeq : (m == k) = false := beq_false_of_ne hm
      simp only [hm, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      split
      · rename_i hlt
        simp only [Var.injEq]
        omega
      · rename_i hge
        simp [hge]
  | EBool _ => simp [sbSubstDown, sfSubstDown, substTopAgrees]
  | Abs t e ih =>
    simp only [sbSubstDown, sfSubstDown, Abs.injEq, true_and, substTopAgrees]
    exact ih (k + 1)
  | App f a ihf iha =>
    simp only [sbSubstDown, sfSubstDown, App.injEq, substTopAgrees, Bool.and_eq_true]
    rw [ihf k, iha k]

/-- Pure-input exact footprint for `substTop` on all terms. -/
theorem substTop_eq_iff (s e : Expr) :
    Sb_shift_abs_no_incr.substTop s e = STLC.Sf.substTop s e ↔
      substTopAgrees 0 (hasBoundVar 0 s) e = true := by
  rw [sb_substTop_eq, sf_substTop_eq]
  exact sbSubstDown_eq_sfSubstDown_iff 0 s e

theorem sb_pstep_eq_none_iff_noRedex (e : Expr) :
    Sb_shift_abs_no_incr.pstep e = none ↔ noRedex e = true := by
  induction e with
  | Var _ => simp [Sb_shift_abs_no_incr.pstep, noRedex]
  | EBool _ => simp [Sb_shift_abs_no_incr.pstep, noRedex]
  | Abs t e ih =>
    simp only [Sb_shift_abs_no_incr.pstep, Option.bind_eq_bind, noRedex, ← ih]
    cases Sb_shift_abs_no_incr.pstep e <;> simp
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sb_shift_abs_no_incr.pstep, noRedex]
    | Var _ =>
      simp only [Sb_shift_abs_no_incr.pstep, noRedex, Bool.true_and, ← ih2]
      cases Sb_shift_abs_no_incr.pstep e2 <;> simp
    | EBool _ =>
      simp only [Sb_shift_abs_no_incr.pstep, noRedex, Bool.true_and, ← ih2]
      cases Sb_shift_abs_no_incr.pstep e2 <;> simp
    | App _ _ =>
      simp only [Sb_shift_abs_no_incr.pstep, noRedex, Bool.and_eq_true, ← ih1, ← ih2]
      cases Sb_shift_abs_no_incr.pstep (App _ _) <;> cases Sb_shift_abs_no_incr.pstep e2 <;> simp

theorem sf_pstep_eq_none_iff_noRedex (e : Expr) :
    STLC.Sf.pstep e = none ↔ noRedex e = true := by
  induction e with
  | Var _ => simp [STLC.Sf.pstep, noRedex]
  | EBool _ => simp [STLC.Sf.pstep, noRedex]
  | Abs t e ih =>
    simp only [STLC.Sf.pstep, Option.bind_eq_bind, noRedex, ← ih]
    cases STLC.Sf.pstep e <;> simp
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [STLC.Sf.pstep, noRedex]
    | Var _ =>
      simp only [STLC.Sf.pstep, noRedex, Bool.true_and, ← ih2]
      cases STLC.Sf.pstep e2 <;> simp
    | EBool _ =>
      simp only [STLC.Sf.pstep, noRedex, Bool.true_and, ← ih2]
      cases STLC.Sf.pstep e2 <;> simp
    | App _ _ =>
      simp only [STLC.Sf.pstep, noRedex, Bool.and_eq_true, ← ih1, ← ih2]
      cases STLC.Sf.pstep (App _ _) <;> cases STLC.Sf.pstep e2 <;> simp

theorem noNestedRedex_app_nonabs {f a : Expr} (h : ∀ t b, f ≠ Abs t b) :
    noNestedRedex (App f a) = (noNestedRedex f && noNestedRedex a) := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

theorem flatAgree_app_nonabs {f a : Expr} (h : ∀ t b, f ≠ Abs t b) :
    flatAgree (App f a) = (flatAgree f && flatAgree a) := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

/-- Pure-input exact footprint for `pstep` on flat-redex terms (`noNestedRedex`). -/
theorem flatAgree_iff {e : Expr} (hflat : noNestedRedex e = true) :
    Sb_shift_abs_no_incr.pstep e = STLC.Sf.pstep e ↔ flatAgree e = true := by
  induction e with
  | Var _ => simp [Sb_shift_abs_no_incr.pstep, STLC.Sf.pstep, flatAgree]
  | EBool _ => simp [Sb_shift_abs_no_incr.pstep, STLC.Sf.pstep, flatAgree]
  | Abs t e ih =>
    simp only [Sb_shift_abs_no_incr.pstep, STLC.Sf.pstep, Option.bind_eq_bind, flatAgree]
    rw [← ih hflat]
    cases Sb_shift_abs_no_incr.pstep e <;> cases STLC.Sf.pstep e <;> simp
  | App e1 e2 ih1 ih2 =>
    by_cases habs : ∃ t b, e1 = Abs t b
    · rcases habs with ⟨t, b, rfl⟩
      simp only [noNestedRedex, Bool.and_eq_true] at hflat
      have hb1 := (sb_pstep_eq_none_iff_noRedex b).mpr hflat.1
      have hb2 := (sb_pstep_eq_none_iff_noRedex e2).mpr hflat.2
      have hf1 := (sf_pstep_eq_none_iff_noRedex b).mpr hflat.1
      have hf2 := (sf_pstep_eq_none_iff_noRedex e2).mpr hflat.2
      simp only [Sb_shift_abs_no_incr.pstep, STLC.Sf.pstep, hb1, hb2, hf1, hf2,
        sb_fromMaybe_none, STLC.Sf.fromMaybe, Option.some.injEq, flatAgree]
      exact substTop_eq_iff e2 b
    · have hnonabs : ∀ t b, e1 ≠ Abs t b := fun t b heq => habs ⟨t, b, heq⟩
      rw [noNestedRedex_app_nonabs hnonabs, Bool.and_eq_true] at hflat
      rw [flatAgree_app_nonabs hnonabs, Bool.and_eq_true, ← ih1 hflat.1, ← ih2 hflat.2]
      have hnone1 : Sb_shift_abs_no_incr.pstep e1 = none ↔ STLC.Sf.pstep e1 = none :=
        (sb_pstep_eq_none_iff_noRedex e1).trans (sf_pstep_eq_none_iff_noRedex e1).symm
      have hnone2 : Sb_shift_abs_no_incr.pstep e2 = none ↔ STLC.Sf.pstep e2 = none :=
        (sb_pstep_eq_none_iff_noRedex e2).trans (sf_pstep_eq_none_iff_noRedex e2).symm
      cases e1 with
      | Abs t b => exact absurd rfl (hnonabs t b)
      | Var _ =>
        simp only [Sb_shift_abs_no_incr.pstep, STLC.Sf.pstep] at hnone2 ⊢
        cases hsb2 : Sb_shift_abs_no_incr.pstep e2 <;> cases hsf2 : STLC.Sf.pstep e2 <;>
          simp_all [Sb_shift_abs_no_incr.fromMaybe, STLC.Sf.fromMaybe]
      | EBool _ =>
        simp only [Sb_shift_abs_no_incr.pstep, STLC.Sf.pstep] at hnone2 ⊢
        cases hsb2 : Sb_shift_abs_no_incr.pstep e2 <;> cases hsf2 : STLC.Sf.pstep e2 <;>
          simp_all [Sb_shift_abs_no_incr.fromMaybe, STLC.Sf.fromMaybe]
      | App f a =>
        simp only [Sb_shift_abs_no_incr.pstep, STLC.Sf.pstep]
        cases hsb1 : Sb_shift_abs_no_incr.pstep (App f a) <;>
          cases hsf1 : STLC.Sf.pstep (App f a) <;>
          cases hsb2 : Sb_shift_abs_no_incr.pstep e2 <;>
          cases hsf2 : STLC.Sf.pstep e2 <;>
          simp_all [Sb_shift_abs_no_incr.fromMaybe, STLC.Sf.fromMaybe]

theorem footprint_flat_sound (x : Input) (_hvalid : Valid x) (hflat : noNestedRedex x.e = true)
    (hagree : flatAgree x.e = true) :
    Sb_shift_abs_no_incr.pstep x.e = STLC.Sf.pstep x.e :=
  (flatAgree_iff hflat).mpr hagree

theorem footprint_flat_exact (x : Input) (_hvalid : Valid x) (hflat : noNestedRedex x.e = true)
    (hdis : flatAgree x.e = false) :
    Sb_shift_abs_no_incr.pstep x.e ≠ STLC.Sf.pstep x.e := by
  intro heq
  have := (flatAgree_iff hflat).mp heq
  rw [hdis] at this
  cases this

/-! ### 5c. Footprint vs `b`, and nested-redex non-exactness witnesses -/

/-- `b ⊆ F`: on every valid member, `Sb` and `Sf` produce different outputs. -/
theorem footprint_b_sub_F (x : Input) (hvalid : Valid x) (hmem : member x = true) :
    Sb_shift_abs_no_incr.pstep x.e ≠ STLC.Sf.pstep x.e := by
  intro heq
  have hP : P x := (P_iff_Pf_of_alpha_eq hvalid (congrArg alpha heq)).mpr
    (fix_correctness x hvalid hmem)
  exact bug_soundness x hvalid hmem hP

/-- On flat-redex valid inputs, `b ⊆ ¬flatAgree`. -/
theorem flatAgree_false_of_member (x : Input) (hvalid : Valid x)
    (hflat : noNestedRedex x.e = true) (hmem : member x = true) :
    flatAgree x.e = false := by
  cases hf : flatAgree x.e with
  | false => rfl
  | true => exact absurd ((flatAgree_iff hflat).mpr hf) (footprint_b_sub_F x hvalid hmem)

/-- Both `F ∖ b` witnesses (`incompletenessWitness` and `fsWitness`) are flat-redex terms. -/
theorem witnesses_flat :
    noNestedRedex incompletenessWitness.e = true ∧ noNestedRedex fsWitness.e = true := by
  decide

/-- Nested-redex argument dropping (size 9): the inner argument triggers the bug (`Sb ≠ Sf`),
    but the outer redex drops it so `Sb.pstep = Sf.pstep`. -/
def dropWitness : Input :=
  ⟨App (Abs (TFun TBool (TFun TBool TBool)) (EBool true)) fsWitness.e⟩

theorem drop_witness :
    Valid dropWitness ∧
      Sb_shift_abs_no_incr.pstep fsWitness.e ≠ STLC.Sf.pstep fsWitness.e ∧
      Sb_shift_abs_no_incr.pstep dropWitness.e = STLC.Sf.pstep dropWitness.e := by
  dsimp [Valid]
  decide

/-- Nested-redex shift cancellation (size 10): the inner redex triggers `+1` corruption
    (`Var 0 ↦ Var 1`), and the outer redex triggers `-1` corruption (`Var 1 ↦ Var 0`),
    so both branches diverge yet `Sb.pstep = Sf.pstep`. -/
def cancelInner : Expr :=
  App (Abs (TFun TBool TBool) (Abs TBool (Var 1))) (Abs TBool (Var 0))

def cancelWitness : Input :=
  ⟨App (Abs TBool (Abs TBool cancelInner)) (EBool true)⟩

theorem cancel_witness :
    Valid cancelWitness ∧
      Sb_shift_abs_no_incr.pstep cancelInner ≠ STLC.Sf.pstep cancelInner ∧
      Sb_shift_abs_no_incr.pstep cancelWitness.e = STLC.Sf.pstep cancelWitness.e := by
  dsimp [Valid]
  decide

/-! ## 6. Non-vacuity of `b` -/

example :
    Valid ⟨App (Abs TBool (Abs (TFun TBool TBool) (Abs TBool (Var 1)))) (EBool true)⟩ ∧
    member ⟨App (Abs TBool (Abs (TFun TBool TBool) (Abs TBool (Var 1)))) (EBool true)⟩ = true := by
  dsimp [Valid]
  decide

end STLC.Claims.shift_abs_no_incr
