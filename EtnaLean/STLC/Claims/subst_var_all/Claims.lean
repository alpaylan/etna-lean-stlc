import EtnaLean.STLC.Claims.subst_var_all.Pred
import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Lib.Sf
/-!
# STLC/subst_var_all: bug soundness, fix correctness, and fix soundness

Mutant `subst_var_all` replaces the variable case of `subst n s (Var m)` by `s` unconditionally
(dropping the `if m = n` check). Consequently `Sb.substTop s e` replaces *every* variable occurrence
at binder depth `k` inside `e` with `shift k s` (`substAll 0 s e`), instead of substituting only
for `Var k` and lowering `Var m` (`m > k`) to `Var (m - 1)` (`sfSubstAll 0 s e`).

Main results:
- **BS (PROVED)**: `bug_sound`: `Valid x → member x = true → ¬ P x` (unconditional, uses only
  `STLC.Lib.Typing`, no `STLC.Lib.Sf` theorems).
- **FC (PROVED)**: `fix_correct`: `Valid x → member x = true → Pf x` (from `STLC.Lib.Sf`).
- **FS (REFUTED)**: `fix_sound_refuted`, witnessed by `fsWitness` of minimum possible size 5.
- **FS quantified**:
  - Projection `alpha := Option.map mt` (output type) with factoring lemma
    `prop_SinglePreserve_eq_of_alpha_eq` / `P_iff_Pf_of_alpha_eq`; holds on the pure input
    condition `allRedexBodiesMatchParam [] x.e = true` (`alpha_eq_of_allRedexBodiesMatchParam`),
    while `no_projection_on_not_member` proves no projection through which `P` factors can hold on
    all of `¬b` because `b` is partial.
  - Exact pure-input footprint `agreeFlat` on flat-redex terms (`noNestedRedex`):
    `Sb_pstep_eq_Sf_pstep_iff_agreeFlat`, `footprint_flat_sound`, `footprint_flat_exact`, and
    `agreeFlat_eq_false_of_member`. Witnesses `coincidental_var_witness` (why hitting `m ≠ n` is
    insufficient for `Sb ≠ Sf`) and `nested_cancel_witness` (why nested redexes can disagree
    across constructors yet cancel at an enclosing redex).
  - Full footprint relationship `b ⊆ F` (`Sb_ne_Sf_of_member`), with `F \ b` split into predicate
    incompleteness (`incompleteness_witness`, size 8) and collateral change
    (`collateral_witness`, size 5).
-/

namespace STLC.Claims.subst_var_all
open STLC Typ Expr STLC.SpecLib Etna

/-! ## 1. De Bruijn shift arithmetic and `substAll` characterization of `Sb.substTop` -/

theorem Sb_shiftGo_eq_Sf (d c : Int) (e : Expr) :
    Sb_subst_var_all.shiftGo d c e = Sf.shiftGo d c e := by
  induction e generalizing c with
  | Var n => rfl
  | EBool b => rfl
  | Abs t e ih => simp only [Sb_subst_var_all.shiftGo, Sf.shiftGo, ih]
  | App e1 e2 ih1 ih2 => simp only [Sb_subst_var_all.shiftGo, Sf.shiftGo, ih1, ih2]

theorem Sb_shift_eq_Sf (d : Int) (e : Expr) :
    Sb_subst_var_all.shift d e = Sf.shift d e :=
  Sb_shiftGo_eq_Sf d 0 e

theorem Sb_shiftGo_one_add (k j : Nat) (s : Expr) :
    Sb_subst_var_all.shiftGo 1 (j : Int) (Sb_subst_var_all.shiftGo (k : Int) (j : Int) s) =
      Sb_subst_var_all.shiftGo ((k + 1 : Nat) : Int) (j : Int) s := by
  induction s generalizing j with
  | Var m =>
    simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast, hlt, ↓reduceIte]
    · rename_i hge
      have h1 : ((m : Int) + (k : Int)).toNat = m + k := by omega
      have h2 : ¬ (m + k < j) := by omega
      rw [h1]
      simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast, h2, ↓reduceIte, Var.injEq]
      omega
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_subst_var_all.shiftGo]
    have hj : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    rw [hj, ih (j + 1)]
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_subst_var_all.shiftGo, ih1 j, ih2 j]

theorem Sb_shift_one_shift (k : Nat) (s : Expr) :
    Sb_subst_var_all.shift 1 (Sb_subst_var_all.shift (k : Int) s) =
      Sb_subst_var_all.shift ((k + 1 : Nat) : Int) s :=
  Sb_shiftGo_one_add k 0 s

theorem Sb_shiftGo_neg1_shiftGo (k j : Nat) (s : Expr) :
    Sb_subst_var_all.shiftGo (-1) ((k + j : Nat) : Int)
      (Sb_subst_var_all.shiftGo ((k + 1 : Nat) : Int) (j : Int) s) =
      Sb_subst_var_all.shiftGo (k : Int) (j : Int) s := by
  induction s generalizing j with
  | Var m =>
    simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      have hlt2 : m < k + j := by omega
      simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast, hlt2, ↓reduceIte]
    · rename_i hge
      have h1 : ((m : Int) + ((k + 1 : Nat) : Int)).toNat = m + k + 1 := by omega
      have h2 : ¬ (m + k + 1 < k + j) := by omega
      rw [h1]
      simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast, h2, ↓reduceIte, Var.injEq]
      omega
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_subst_var_all.shiftGo]
    have h1 : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    have h2 : 1 + ((k + j : Nat) : Int) = ((k + (j + 1) : Nat) : Int) := by omega
    rw [h1, h2, ih (j + 1)]
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_subst_var_all.shiftGo, ih1 j, ih2 j]

theorem Sb_shiftGo_neg1_shift (k : Nat) (s : Expr) :
    Sb_subst_var_all.shiftGo (-1) (k : Int) (Sb_subst_var_all.shift ((k + 1 : Nat) : Int) s) =
      Sb_subst_var_all.shift (k : Int) s := by
  unfold Sb_subst_var_all.shift
  simpa using Sb_shiftGo_neg1_shiftGo k 0 s

/-- Buggy beta-substitution: at binder depth `k`, every `Var _` is replaced by `shift k s`. -/
def substAll (k : Nat) (s : Expr) : Expr → Expr
  | Var _ => Sb_subst_var_all.shift (k : Int) s
  | EBool b => EBool b
  | Abs t e => Abs t (substAll (k + 1) s e)
  | App e1 e2 => App (substAll k s e1) (substAll k s e2)

theorem Sb_shiftGo_neg1_subst (k n : Nat) (s e : Expr) :
    Sb_subst_var_all.shiftGo (-1) (k : Int)
      (Sb_subst_var_all.subst n (Sb_subst_var_all.shift ((k + 1 : Nat) : Int) s) e) =
      substAll k s e := by
  induction e generalizing k n with
  | Var m =>
    simp only [Sb_subst_var_all.subst, substAll]
    exact Sb_shiftGo_neg1_shift k s
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_subst_var_all.subst, Sb_subst_var_all.shiftGo, substAll]
    have hk : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hk, Sb_shift_one_shift (k + 1) s, ih (k + 1) (n + 1)]
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_subst_var_all.subst, Sb_subst_var_all.shiftGo, substAll, ih1 k n, ih2 k n]

theorem Sb_substTop_eq_substAll (s e : Expr) :
    Sb_subst_var_all.substTop s e = substAll 0 s e := by
  unfold Sb_subst_var_all.substTop
  exact Sb_shiftGo_neg1_subst 0 0 s e

/-! ## 2. Context-insertion invariance under `shiftGo` -/

theorem getTyp_Sb_shiftGo_insert (D1 D2 G : Ctx) (s : Expr) :
    getTyp (D1 ++ D2 ++ G) (Sb_subst_var_all.shiftGo (D2.length : Int) (D1.length : Int) s) =
      getTyp (D1 ++ G) s := by
  induction s generalizing D1 with
  | Var n =>
    simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [getTyp_var, List.append_assoc, List.getElem?_append_left hlt]
    · rename_i hge
      have hle : D1.length ≤ n := Nat.le_of_not_lt hge
      have hidx : ((n : Int) + (D2.length : Int)).toNat = n + D2.length := by omega
      rw [hidx, getTyp_var, getTyp_var]
      rw [List.append_assoc, List.getElem?_append_right hle]
      have hge1 : D1.length ≤ n + D2.length := by omega
      rw [List.getElem?_append_right hge1]
      have hge2 : D2.length ≤ n + D2.length - D1.length := by omega
      rw [List.getElem?_append_right hge2]
      have hsub : n + D2.length - D1.length - D2.length = n - D1.length := by omega
      rw [hsub]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_subst_var_all.shiftGo, getTyp_abs]
    have hlen : 1 + (D1.length : Int) = ((t :: D1).length : Int) := by
      simp only [List.length_cons]; omega
    rw [hlen]
    exact congrArg (Option.map (TFun t)) (ih (t :: D1))
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_subst_var_all.shiftGo, getTyp_app, ih1 D1, ih2 D1]

theorem getTyp_Sb_shift_append (D G : Ctx) (s : Expr) :
    getTyp (D ++ G) (Sb_subst_var_all.shift (D.length : Int) s) = getTyp G s :=
  getTyp_Sb_shiftGo_insert [] D G s

theorem hasVarOfOtherTyp_Sb_shiftGo_insert (D1 D2 G : Ctx) (t : Typ) (s : Expr) :
    hasVarOfOtherTyp (D1 ++ D2 ++ G) t
      (Sb_subst_var_all.shiftGo (D2.length : Int) (D1.length : Int) s) =
      hasVarOfOtherTyp (D1 ++ G) t s := by
  induction s generalizing D1 with
  | Var n =>
    simp only [Sb_subst_var_all.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [hasVarOfOtherTyp, List.append_assoc, List.getElem?_append_left hlt]
    · rename_i hge
      have hle : D1.length ≤ n := Nat.le_of_not_lt hge
      have hidx : ((n : Int) + (D2.length : Int)).toNat = n + D2.length := by omega
      rw [hidx]
      simp only [hasVarOfOtherTyp]
      rw [List.append_assoc, List.getElem?_append_right hle]
      have hge1 : D1.length ≤ n + D2.length := by omega
      rw [List.getElem?_append_right hge1]
      have hge2 : D2.length ≤ n + D2.length - D1.length := by omega
      rw [List.getElem?_append_right hge2]
      have hsub : n + D2.length - D1.length - D2.length = n - D1.length := by omega
      rw [hsub]
  | EBool _ => rfl
  | Abs t' e ih =>
    simp only [Sb_subst_var_all.shiftGo, hasVarOfOtherTyp]
    have hlen : 1 + (D1.length : Int) = ((t' :: D1).length : Int) := by
      simp only [List.length_cons]; omega
    rw [hlen]
    exact ih (t' :: D1)
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_subst_var_all.shiftGo, hasVarOfOtherTyp, ih1 D1, ih2 D1]

theorem hasVarOfOtherTyp_Sb_shift_append (D G : Ctx) (t : Typ) (s : Expr) :
    hasVarOfOtherTyp (D ++ G) t (Sb_subst_var_all.shift (D.length : Int) s) =
      hasVarOfOtherTyp G t s :=
  hasVarOfOtherTyp_Sb_shiftGo_insert [] D G t s

/-! ## 3. Equations for `Sb.fromMaybe` / `Sb.pstep` and `appT` helpers -/

theorem Sb_fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    Sb_subst_var_all.fromMaybe (Abs t e) (Sb_subst_var_all.pstep (Abs t e)) =
      Abs t (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e)) := by
  simp only [Sb_subst_var_all.pstep, Option.bind_eq_bind]
  cases Sb_subst_var_all.pstep e <;> rfl

theorem Sb_fromMaybe_pstep_app_abs (t : Typ) (e1 e2 : Expr) :
    Sb_subst_var_all.fromMaybe (App (Abs t e1) e2)
      (Sb_subst_var_all.pstep (App (Abs t e1) e2)) =
      substAll 0 (Sb_subst_var_all.fromMaybe e2 (Sb_subst_var_all.pstep e2))
        (Sb_subst_var_all.fromMaybe e1 (Sb_subst_var_all.pstep e1)) := by
  simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.fromMaybe, Sb_substTop_eq_substAll]

theorem Sb_fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb_subst_var_all.fromMaybe (App e1 e2) (Sb_subst_var_all.pstep (App e1 e2)) =
      App (Sb_subst_var_all.fromMaybe e1 (Sb_subst_var_all.pstep e1))
        (Sb_subst_var_all.fromMaybe e2 (Sb_subst_var_all.pstep e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [Sb_subst_var_all.pstep]
    cases Sb_subst_var_all.pstep (Var n) <;> cases Sb_subst_var_all.pstep e2 <;> rfl
  | EBool b =>
    simp only [Sb_subst_var_all.pstep]
    cases Sb_subst_var_all.pstep (EBool b) <;> cases Sb_subst_var_all.pstep e2 <;> rfl
  | App f a =>
    simp only [Sb_subst_var_all.pstep]
    cases Sb_subst_var_all.pstep (App f a) <;> cases Sb_subst_var_all.pstep e2 <;> rfl

theorem typ_ne_tfun_left (t t2 : Typ) : t ≠ TFun t t2 := by
  induction t generalizing t2 with
  | TBool => intro h; cases h
  | TFun a b iha _ =>
    intro h
    injection h with h1 _
    exact iha b h1

theorem appT_none_left (o : Option Typ) : appT none o = none := rfl

theorem appT_none_right (o : Option Typ) : appT o none = none := by
  cases o with
  | none => rfl
  | some t => cases t <;> rfl

theorem appT_eq_some_iff {o1 o2 : Option Typ} {T : Typ} :
    appT o1 o2 = some T ↔ ∃ A, o1 = some (TFun A T) ∧ o2 = some A := by
  constructor
  · intro h
    cases o1 with
    | none => simp [appT] at h
    | some t1 =>
      cases t1 with
      | TBool => simp [appT] at h
      | TFun a b =>
        cases o2 with
        | none => simp [appT] at h
        | some c =>
          simp only [appT] at h
          split at h
          · rename_i heq
            injection h with hb
            subst heq; subst hb
            exact ⟨a, rfl, rfl⟩
          · contradiction
  · rintro ⟨A, rfl, rfl⟩
    simp [appT]

theorem appT_some_self_eq_none (t : Typ) : appT (some t) (some t) = none := by
  cases t with
  | TBool => rfl
  | TFun a b =>
    simp only [appT]
    have hne : a ≠ TFun a b := typ_ne_tfun_left a b
    simp [hne]

/-! ## 4. Preservation for `allRedexBodiesMatchParam` and `bodySafeForParam` -/

theorem getTyp_substAll_of_noOther (D G : Ctx) {t T : Typ} {s e : Expr}
    (hs : getTyp G s = some t)
    (he : getTyp (D ++ t :: G) e = some T)
    (hno : hasVarOfOtherTyp (D ++ t :: G) t e = false) :
    getTyp (D ++ G) (substAll D.length s e) = some T := by
  induction e generalizing D T with
  | Var m =>
    simp only [substAll, getTyp_Sb_shift_append, hs]
    rw [getTyp_var] at he
    simp only [hasVarOfOtherTyp, he, bne_eq_false_iff_eq] at hno
    rw [hno]
  | EBool b =>
    rw [getTyp_bool] at he
    rw [substAll, getTyp_bool]
    exact he
  | Abs t' e ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    simp only [substAll, getTyp_abs]
    simp only [hasVarOfOtherTyp] at hno
    have hih := ih (t' :: D) hu hno
    simp only [List.length_cons, List.cons_append] at hih
    rw [hih]; rfl
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some he
    simp only [hasVarOfOtherTyp, Bool.or_eq_false_iff] at hno
    simp only [substAll]
    exact getTyp_app_of_eq (ih1 D h1 hno.1) (ih2 D h2 hno.2)

theorem hasVarOfOtherTyp_substAll_false (D G : Ctx) {t_all : Typ} {s : Expr}
    (hs : hasVarOfOtherTyp G t_all s = false) (e : Expr) :
    hasVarOfOtherTyp (D ++ G) t_all (substAll D.length s e) = false := by
  induction e generalizing D with
  | Var _ =>
    simp only [substAll, hasVarOfOtherTyp_Sb_shift_append, hs]
  | EBool _ => rfl
  | Abs t' e ih =>
    simp only [substAll, hasVarOfOtherTyp]
    exact ih (t' :: D)
  | App e1 e2 ih1 ih2 =>
    simp only [substAll, hasVarOfOtherTyp, ih1 D, ih2 D, Bool.false_or]

theorem allRedexBodiesMatchParam_preserve {ctx : Ctx} {e : Expr} {T : Typ}
    (ht : getTyp ctx e = some T) (hm : allRedexBodiesMatchParam ctx e = true) :
    getTyp ctx (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e)) = some T ∧
      ∀ t_all, hasVarOfOtherTyp ctx t_all e = false →
        hasVarOfOtherTyp ctx t_all (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e)) =
          false := by
  induction e generalizing ctx T with
  | Var m => exact ⟨ht, fun _ h => h⟩
  | EBool b => exact ⟨ht, fun _ h => h⟩
  | Abs t b ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    simp only [allRedexBodiesMatchParam] at hm
    obtain ⟨h1, h2⟩ := ih hu hm
    rw [Sb_fromMaybe_pstep_abs]
    refine ⟨?_, ?_⟩
    · rw [getTyp_abs, h1]; rfl
    · intro t_all hno
      simp only [hasVarOfOtherTyp] at hno ⊢
      exact h2 t_all hno
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    cases e1 with
    | Abs t b =>
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
      injection hfun with hta hut
      subst hta; subst hut
      simp only [allRedexBodiesMatchParam, Bool.and_eq_true, Bool.not_eq_true'] at hm
      obtain ⟨⟨hno_b, hmb⟩, hma⟩ := hm
      have ⟨h1', hno1'⟩ := ih1 h1 hmb
      rw [Sb_fromMaybe_pstep_abs] at h1'
      obtain ⟨U', hfun', hb'⟩ := getTyp_abs_some h1'
      injection hfun' with _ hu'
      subst hu'
      have hb_no_t : hasVarOfOtherTyp (A :: ctx) A
          (Sb_subst_var_all.fromMaybe b (Sb_subst_var_all.pstep b)) = false := by
        have := hno1' A hno_b
        simpa only [Sb_fromMaybe_pstep_abs, hasVarOfOtherTyp] using this
      have ⟨ha', hnoa'⟩ := ih2 h2 hma
      rw [Sb_fromMaybe_pstep_app_abs]
      refine ⟨getTyp_substAll_of_noOther [] ctx ha' hb' hb_no_t, ?_⟩
      intro t_all hno
      simp only [hasVarOfOtherTyp, Bool.or_eq_false_iff] at hno
      exact hasVarOfOtherTyp_substAll_false [] ctx (hnoa' t_all hno.2) _
    | Var n =>
      simp only [allRedexBodiesMatchParam, Bool.true_and] at hm
      have ⟨h2', hno2'⟩ := ih2 h2 hm
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      refine ⟨getTyp_app_of_eq h1 h2', ?_⟩
      intro t_all hno
      rw [hasVarOfOtherTyp, Bool.or_eq_false_iff] at hno
      rw [hasVarOfOtherTyp, Bool.or_eq_false_iff]
      exact ⟨hno.1, hno2' t_all hno.2⟩
    | EBool _ =>
      simp [getTyp_bool] at h1
    | App f a =>
      have hm' : allRedexBodiesMatchParam ctx (App f a) = true ∧
          allRedexBodiesMatchParam ctx e2 = true := by
        simpa only [allRedexBodiesMatchParam, Bool.and_eq_true] using hm
      have ⟨h1', hno1'⟩ := ih1 h1 hm'.1
      have ⟨h2', hno2'⟩ := ih2 h2 hm'.2
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      refine ⟨getTyp_app_of_eq h1' h2', ?_⟩
      intro t_all hno
      rw [hasVarOfOtherTyp, Bool.or_eq_false_iff] at hno
      rw [hasVarOfOtherTyp, Bool.or_eq_false_iff]
      exact ⟨hno1' t_all hno.1, hno2' t_all hno.2⟩

theorem getTyp_substAll_of_bodySafe (D G : Ctx) {t T : Typ} {s e : Expr}
    (hs : getTyp G s = some t)
    (he : getTyp (D ++ t :: G) e = some T)
    (hsafe : bodySafeForParam (D ++ t :: G) t e = true) :
    getTyp (D ++ G)
      (substAll D.length s (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e))) =
      some T := by
  simp only [bodySafeForParam, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
  obtain ⟨ht', hno'⟩ := allRedexBodiesMatchParam_preserve he hsafe.1
  exact getTyp_substAll_of_noOther D G hs ht' (hno' t hsafe.2)

/-! ## 5. Exposed variables, `isLamVarOfTyp`, and BS inductions -/

/-- `e` contains at least one variable occurrence anywhere. -/
def hasAnyVar : Expr → Bool
  | Var _ => true
  | EBool _ => false
  | Abs _ e => hasAnyVar e
  | App e1 e2 => hasAnyVar e1 || hasAnyVar e2

theorem hasAnyVar_Sb_fromMaybe_pstep_of_exposed {e : Expr} (h : hasExposedVar e = true) :
    hasAnyVar (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e)) = true := by
  induction e with
  | Var _ => rfl
  | EBool _ => simp [hasExposedVar] at h
  | Abs t b ih =>
    rw [Sb_fromMaybe_pstep_abs]
    exact ih h
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [hasExposedVar] at h
    | Var _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      rfl
    | EBool _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [hasExposedVar, Bool.false_or] at h
      simp [hasAnyVar, ih2 h]
    | App _ _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [hasExposedVar, Bool.or_eq_true] at h
      simp only [hasAnyVar, Bool.or_eq_true]
      exact h.imp ih1 ih2

theorem getTyp_substAll_none_of_hasAnyVar (D G : Ctx) {s e : Expr}
    (hs : getTyp G s = none) (hv : hasAnyVar e = true) :
    getTyp (D ++ G) (substAll D.length s e) = none := by
  induction e generalizing D with
  | Var _ =>
    simp only [substAll, getTyp_Sb_shift_append, hs]
  | EBool _ => simp [hasAnyVar] at hv
  | Abs t b ih =>
    simp only [substAll, getTyp_abs]
    have hih := ih (t :: D) hv
    simp only [List.length_cons, List.cons_append] at hih
    rw [hih]; rfl
  | App e1 e2 ih1 ih2 =>
    simp only [hasAnyVar, Bool.or_eq_true] at hv
    simp only [substAll, getTyp_app]
    rcases hv with h1 | h2
    · rw [ih1 D h1, appT_none_left]
    · rw [ih2 D h2, appT_none_right]

theorem Sb_pstep_eq_none_of_isLamVar {ctx : Ctx} {t : Typ} {e : Expr}
    (h : isLamVarOfTyp ctx t e = true) :
    Sb_subst_var_all.pstep e = none := by
  induction e generalizing ctx with
  | Var _ => rfl
  | EBool _ => simp [isLamVarOfTyp] at h
  | Abs t' b ih =>
    simp only [isLamVarOfTyp] at h
    simp [Sb_subst_var_all.pstep, ih h]
  | App _ _ => simp [isLamVarOfTyp] at h

theorem getTyp_substAll_ne_of_isLamVar (D G : Ctx) {t T : Typ} {s e : Expr}
    (he : getTyp (D ++ t :: G) e = some T)
    (hl : isLamVarOfTyp (D ++ t :: G) t e = true)
    (hs : getTyp G s ≠ some t) :
    getTyp (D ++ G) (substAll D.length s e) ≠ some T := by
  induction e generalizing D T with
  | Var m =>
    rw [getTyp_var] at he
    simp only [isLamVarOfTyp, he, beq_iff_eq] at hl
    subst hl
    simp only [substAll, getTyp_Sb_shift_append]
    exact hs
  | EBool _ => simp [isLamVarOfTyp] at hl
  | Abs t' b ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    simp only [isLamVarOfTyp] at hl
    simp only [substAll, getTyp_abs]
    intro heq
    have hih := ih (t' :: D) hu hl
    simp only [List.length_cons, List.cons_append] at hih
    cases hsub : getTyp (t' :: (D ++ G)) (substAll (D.length + 1) s b) with
    | none => simp [hsub] at heq
    | some U' =>
      simp only [hsub, Option.map_some, Option.some.injEq, TFun.injEq] at heq
      exact hih (by rw [hsub, heq.2])
  | App _ _ => simp [isLamVarOfTyp] at hl

/-- Main body-mismatch lemma: an uncancelled variable-type mismatch in the non-redex spine of a
redex body changes the body's type (or renders it ill-typed) under `substAll`. -/
theorem getTyp_substAll_ne_of_bodyHasUncancelledMismatch (D G : Ctx) {t T : Typ} {s e : Expr}
    (hs : getTyp G s = some t)
    (he : getTyp (D ++ t :: G) e = some T)
    (hm : bodyHasUncancelledMismatch (D ++ t :: G) t e = true) :
    getTyp (D ++ G)
      (substAll D.length s (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e))) ≠
      some T := by
  induction e generalizing D T with
  | Var m =>
    rw [getTyp_var] at he
    simp only [bodyHasUncancelledMismatch, he, bne_iff_ne] at hm
    simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.fromMaybe, substAll,
      getTyp_Sb_shift_append, hs, ne_eq, Option.some.injEq]
    exact Ne.symm hm
  | EBool _ => simp [bodyHasUncancelledMismatch] at hm
  | Abs t' b ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    simp only [bodyHasUncancelledMismatch] at hm
    rw [Sb_fromMaybe_pstep_abs]
    simp only [substAll, getTyp_abs]
    intro heq
    have hih := ih (t' :: D) hu hm
    simp only [List.length_cons, List.cons_append] at hih
    cases hsub : getTyp (t' :: (D ++ G))
        (substAll (D.length + 1) s (Sb_subst_var_all.fromMaybe b (Sb_subst_var_all.pstep b))) with
    | none => simp [hsub] at heq
    | some U' =>
      simp only [hsub, Option.map_some, Option.some.injEq, TFun.injEq] at heq
      exact hih (by rw [hsub, heq.2])
  | App f a ihf iha =>
    obtain ⟨A, hf, ha⟩ := getTyp_app_some he
    cases f with
    | Abs _ _ => simp [bodyHasUncancelledMismatch] at hm
    | Var m =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [substAll, getTyp_app]
      simp only [bodyHasUncancelledMismatch, he, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ((⟨hsf, hma⟩ | ⟨hsa, hmf⟩) | hvv) | hhead
      · have hsf' := getTyp_substAll_of_bodySafe D G hs hf hsf
        have hma' := iha D ha hma
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1', h2'⟩ := heq
        rw [hsf'] at h1'
        injection h1' with hfun
        injection hfun with hA _
        subst hA
        exact hma' h2'
      · have hsa' := getTyp_substAll_of_bodySafe D G hs ha hsa
        have hmf' := ihf D hf hmf
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1', h2'⟩ := heq
        rw [hsa'] at h2'
        injection h2' with hA
        subst hA
        exact hmf' h1'
      · cases a with
        | Var _ =>
          simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.fromMaybe, substAll,
            getTyp_Sb_shift_append, hs, appT_some_self_eq_none]
          simp
        | EBool _ => simp at hvv
        | Abs _ _ => simp at hvv
        | App _ _ => simp at hvv
      · simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.fromMaybe, substAll,
          getTyp_Sb_shift_append, hs]
        cases t with
        | TBool => simp [appT]
        | TFun t1 t2 =>
          simp only [bne_iff_ne] at hhead
          intro heq
          rw [appT_eq_some_iff] at heq
          obtain ⟨A', h1', _⟩ := heq
          injection h1' with hfun
          injection hfun with _ h2eq
          exact hhead h2eq
    | EBool _ =>
      simp [getTyp_bool] at hf
    | App _ _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [substAll, getTyp_app]
      simp only [bodyHasUncancelledMismatch, Bool.or_eq_true, Bool.and_eq_true,
        Bool.false_eq_true, or_false] at hm
      rcases hm with ⟨hsf, hma⟩ | ⟨hsa, hmf⟩
      · have hsf' := getTyp_substAll_of_bodySafe D G hs hf hsf
        have hma' := iha D ha hma
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1', h2'⟩ := heq
        rw [hsf'] at h1'
        injection h1' with hfun
        injection hfun with hA _
        subst hA
        exact hma' h2'
      · have hsa' := getTyp_substAll_of_bodySafe D G hs ha hsa
        have hmf' := ihf D hf hmf
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1', h2'⟩ := heq
        rw [hsa'] at h2'
        injection h2' with hA
        subst hA
        exact hmf' h1'

/-- Ill-typed application lemma: `bodyHasIllTypedApp` forces `getTyp = none` under `substAll`. -/
theorem getTyp_substAll_none_of_bodyHasIllTypedApp (D G : Ctx) {t T : Typ} {s e : Expr}
    (hs : getTyp G s = some t)
    (he : getTyp (D ++ t :: G) e = some T)
    (hm : bodyHasIllTypedApp (D ++ t :: G) t e = true) :
    getTyp (D ++ G)
      (substAll D.length s (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e))) = none := by
  induction e generalizing D T with
  | Var _ => simp [bodyHasIllTypedApp] at hm
  | EBool _ => simp [bodyHasIllTypedApp] at hm
  | Abs t' b ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some he
    simp only [bodyHasIllTypedApp] at hm
    rw [Sb_fromMaybe_pstep_abs]
    simp only [substAll, getTyp_abs]
    have hih := ih (t' :: D) hu hm
    simp only [List.length_cons, List.cons_append] at hih
    rw [hih]; rfl
  | App f a ihf iha =>
    obtain ⟨A, hf, ha⟩ := getTyp_app_some he
    cases f with
    | Abs _ _ => simp [bodyHasIllTypedApp] at hm
    | Var m =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [substAll, getTyp_app]
      simp only [bodyHasIllTypedApp, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ((hmf | hma) | ⟨hsf, hma⟩) | hhead
      · rw [ihf D hf hmf, appT_none_left]
      · rw [iha D ha hma, appT_none_right]
      · have hsf' := getTyp_substAll_of_bodySafe D G hs hf hsf
        have hma' := getTyp_substAll_ne_of_bodyHasUncancelledMismatch D G hs ha hma
        rw [hsf']
        cases hta : getTyp (D ++ G)
            (substAll D.length s (Sb_subst_var_all.fromMaybe a (Sb_subst_var_all.pstep a))) with
        | none => rfl
        | some A' =>
          simp only [appT]
          have hne : A ≠ A' := fun heq => hma' (by rw [hta, heq])
          simp [hne]
      · have hvf : getTyp (D ++ G)
            (substAll D.length s
              (Sb_subst_var_all.fromMaybe (Var m) (Sb_subst_var_all.pstep (Var m)))) = some t := by
          simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.fromMaybe, substAll,
            getTyp_Sb_shift_append, hs]
        rw [hvf]
        cases a with
        | Var _ =>
          simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.fromMaybe, substAll,
            getTyp_Sb_shift_append, hs, appT_some_self_eq_none]
        | EBool _ =>
          cases t with
          | TBool => rfl
          | TFun t1 t2 =>
            simp only [ha, Bool.and_eq_true, bne_iff_ne] at hhead
            rw [getTyp_substAll_of_bodySafe D G hs ha hhead.1]
            simp [appT, hhead.2]
        | Abs _ _ =>
          cases t with
          | TBool => rfl
          | TFun t1 t2 =>
            simp only [ha, Bool.and_eq_true, bne_iff_ne] at hhead
            rw [getTyp_substAll_of_bodySafe D G hs ha hhead.1]
            simp [appT, hhead.2]
        | App _ _ =>
          cases t with
          | TBool => rfl
          | TFun t1 t2 =>
            simp only [ha, Bool.and_eq_true, bne_iff_ne] at hhead
            rw [getTyp_substAll_of_bodySafe D G hs ha hhead.1]
            simp [appT, hhead.2]
    | EBool _ =>
      simp [getTyp_bool] at hf
    | App _ _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [substAll, getTyp_app]
      simp only [bodyHasIllTypedApp, Bool.or_eq_true, Bool.and_eq_true,
        Bool.false_eq_true, or_false] at hm
      rcases hm with (hmf | hma) | ⟨hsf, hma⟩
      · rw [ihf D hf hmf, appT_none_left]
      · rw [iha D ha hma, appT_none_right]
      · have hsf' := getTyp_substAll_of_bodySafe D G hs hf hsf
        have hma' := getTyp_substAll_ne_of_bodyHasUncancelledMismatch D G hs ha hma
        rw [hsf']
        cases hta : getTyp (D ++ G)
            (substAll D.length s (Sb_subst_var_all.fromMaybe a (Sb_subst_var_all.pstep a))) with
        | none => rfl
        | some A' =>
          simp only [appT]
          have hne : A ≠ A' := fun heq => hma' (by rw [hta, heq])
          simp [hne]

theorem getTyp_Sb_pstep_none_of_hasIllTypedRedex {ctx : Ctx} {e : Expr} {T : Typ}
    (ht : getTyp ctx e = some T) (hm : hasIllTypedRedex ctx e = true) :
    getTyp ctx (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e)) = none := by
  induction e generalizing ctx T with
  | Var _ => simp [hasIllTypedRedex] at hm
  | EBool _ => simp [hasIllTypedRedex] at hm
  | Abs t b ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [Sb_fromMaybe_pstep_abs, getTyp_abs, ih hu hm]; rfl
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    cases e1 with
    | Abs t b =>
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
      injection hfun with hta hut
      subst hta; subst hut
      rw [Sb_fromMaybe_pstep_app_abs]
      simp only [hasIllTypedRedex, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ⟨hma, hmb⟩ | ⟨hexp, hbad2⟩
      · have ⟨ha', _⟩ := allRedexBodiesMatchParam_preserve h2 hma
        exact getTyp_substAll_none_of_bodyHasIllTypedApp [] ctx ha' hb hmb
      · have h2none := ih2 h2 hbad2
        have hvar := hasAnyVar_Sb_fromMaybe_pstep_of_exposed hexp
        exact getTyp_substAll_none_of_hasAnyVar [] ctx h2none hvar
    | Var _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp), getTyp_app]
      simp only [hasIllTypedRedex, Bool.or_eq_true] at hm
      rcases hm with h | h
      · rw [ih1 h1 h, appT_none_left]
      · rw [ih2 h2 h, appT_none_right]
    | EBool _ =>
      simp [getTyp_bool] at h1
    | App _ _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp), getTyp_app]
      simp only [hasIllTypedRedex, Bool.or_eq_true] at hm
      rcases hm with h | h
      · rw [ih1 h1 h, appT_none_left]
      · rw [ih2 h2 h, appT_none_right]

theorem getTyp_Sb_pstep_ne_of_hasTypeBreakingRedex {ctx : Ctx} {e : Expr} {T : Typ}
    (ht : getTyp ctx e = some T) (hm : hasTypeBreakingRedex ctx e = true) :
    getTyp ctx (Sb_subst_var_all.fromMaybe e (Sb_subst_var_all.pstep e)) ≠ some T := by
  induction e generalizing ctx T with
  | Var _ => simp [hasTypeBreakingRedex] at hm
  | EBool _ => simp [hasTypeBreakingRedex] at hm
  | Abs t b ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [Sb_fromMaybe_pstep_abs, getTyp_abs]
    intro heq
    cases hb' : getTyp (t :: ctx) (Sb_subst_var_all.fromMaybe b (Sb_subst_var_all.pstep b)) with
    | none => simp [hb'] at heq
    | some U' =>
      simp only [hb', Option.map_some, Option.some.injEq, TFun.injEq] at heq
      exact ih hu hm (by rw [hb', heq.2])
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    cases e1 with
    | Abs t b =>
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
      injection hfun with hta hut
      subst hta; subst hut
      rw [Sb_fromMaybe_pstep_app_abs]
      simp only [hasTypeBreakingRedex, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with (⟨hma, hmb⟩ | ⟨hexp, hbad2⟩) | ⟨hlam, hbad2⟩
      · have ⟨ha', _⟩ := allRedexBodiesMatchParam_preserve h2 hma
        exact getTyp_substAll_ne_of_bodyHasUncancelledMismatch [] ctx ha' hb hmb
      · have h2none := getTyp_Sb_pstep_none_of_hasIllTypedRedex h2 hbad2
        have hvar := hasAnyVar_Sb_fromMaybe_pstep_of_exposed hexp
        have hnone := getTyp_substAll_none_of_hasAnyVar [] ctx h2none hvar
        simp only [List.nil_append, List.length_nil] at hnone
        rw [hnone]
        simp
      · have h2ne := ih2 h2 hbad2
        rw [Sb_pstep_eq_none_of_isLamVar hlam]
        exact getTyp_substAll_ne_of_isLamVar [] ctx hb hlam h2ne
    | Var _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp), getTyp_app]
      simp only [hasTypeBreakingRedex, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ((h | h) | ⟨hm2, hbad1⟩) | ⟨hm1, hbad2⟩
      · rw [getTyp_Sb_pstep_none_of_hasIllTypedRedex h1 h, appT_none_left]; simp
      · rw [getTyp_Sb_pstep_none_of_hasIllTypedRedex h2 h, appT_none_right]; simp
      · have ⟨h2', _⟩ := allRedexBodiesMatchParam_preserve h2 hm2
        have h1ne := ih1 h1 hbad1
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1', h2''⟩ := heq
        rw [h2'] at h2''
        injection h2'' with hA
        subst hA
        exact h1ne h1'
      · have ⟨h1', _⟩ := allRedexBodiesMatchParam_preserve h1 hm1
        have h2ne := ih2 h2 hbad2
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1'', h2'⟩ := heq
        rw [h1'] at h1''
        injection h1'' with hfun
        injection hfun with hA _
        subst hA
        exact h2ne h2'
    | EBool _ =>
      simp [getTyp_bool] at h1
    | App _ _ =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp), getTyp_app]
      simp only [hasTypeBreakingRedex, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ((h | h) | ⟨hm2, hbad1⟩) | ⟨hm1, hbad2⟩
      · rw [getTyp_Sb_pstep_none_of_hasIllTypedRedex h1 h, appT_none_left]; simp
      · rw [getTyp_Sb_pstep_none_of_hasIllTypedRedex h2 h, appT_none_right]; simp
      · have ⟨h2', _⟩ := allRedexBodiesMatchParam_preserve h2 hm2
        have h1ne := ih1 h1 hbad1
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1', h2''⟩ := heq
        rw [h2'] at h2''
        injection h2'' with hA
        subst hA
        exact h1ne h1'
      · have ⟨h1', _⟩ := allRedexBodiesMatchParam_preserve h1 hm1
        have h2ne := ih2 h2 hbad2
        intro heq
        rw [appT_eq_some_iff] at heq
        obtain ⟨A', h1'', h2'⟩ := heq
        rw [h1'] at h1''
        injection h1'' with hfun
        injection hfun with hA _
        subst hA
        exact h2ne h2'

/-! ## 6. Bug Soundness (BS), Fix Correctness (FC), and Fix Soundness (FS) -/

/-- **BS (PROVED)**: every valid member of `b` fails `SinglePreserve` on `Sb_subst_var_all`. -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have hne := getTyp_Sb_pstep_ne_of_hasTypeBreakingRedex hT hm
  intro hP
  unfold P Holds SpecSb_subst_var_all.prop_SinglePreserve at hP
  rw [hT] at hP
  cases hs : Sb_subst_var_all.pstep x.e with
  | none =>
    rw [hs] at hne
    exact hne hT
  | some e' =>
    rw [hs] at hne hP
    simp only [Sb_subst_var_all.fromMaybe] at hne
    apply hP
    simp only [mtypeCheck, Option.some.injEq, Bool.eq_false_iff, ne_eq, typeCheck_eq_true_iff]
    exact hne

/-- `b` is non-vacuous: smallest member witness (size 5). -/
example :
    let w : Input := ⟨App (Abs TBool (Abs (TFun TBool TBool) (Var 0))) (EBool true)⟩
    Valid w ∧ member w = true := by
  refine ⟨?_, by decide⟩
  unfold Valid
  decide

/-- **FC (PROVED)**: every valid member of `b` (in fact every valid input) satisfies
`SinglePreserve` on `Sf`. -/
theorem fix_correct (x : Input) (_hv : Valid x) (_hm : member x = true) : Pf x :=
  STLC.SpecSf.prop_SinglePreserve_holds x.e

/-- Smallest FS counterexample (size 5, minimum possible for any closed well-typed `Sb ≠ Sf`). -/
def fsWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (Var 1)) (EBool true))⟩

theorem fsWitness_refutes :
    Valid fsWitness ∧ member fsWitness = false ∧
      Sb_subst_var_all.pstep fsWitness.e ≠ Sf.pstep fsWitness.e := by
  refine ⟨by unfold Valid; decide, by decide, by decide⟩

/-- **FS (REFUTED)**: `Sb` and `Sf` can disagree on valid non-members. -/
theorem fix_sound_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧
      Sb_subst_var_all.pstep x.e ≠ Sf.pstep x.e :=
  ⟨fsWitness, fsWitness_refutes⟩

/-! ## 7. Quantifying FS: projection `alpha` and factoring lemma -/

/-- Projection `alpha`: the type of `pstep`'s output (or `none` if `pstep` did not step). -/
def alpha (o : Option Expr) : Option (Option Typ) := o.map SpecLib.mt

/-- Factoring lemma: `prop_SinglePreserve` reads `pstep`'s output solely through `alpha`. -/
theorem prop_SinglePreserve_eq_of_alpha_eq {e : Expr}
    (h : alpha (Sb_subst_var_all.pstep e) = alpha (Sf.pstep e)) :
    SpecSb_subst_var_all.prop_SinglePreserve e = SpecSf.prop_SinglePreserve e := by
  unfold SpecSb_subst_var_all.prop_SinglePreserve SpecSf.prop_SinglePreserve
  cases hmt : SpecLib.mt e with
  | none => rfl
  | some t' =>
    congr 1
    unfold alpha at h
    cases hb : Sb_subst_var_all.pstep e <;> cases hf : Sf.pstep e
    · rfl
    · simp [hb, hf] at h
    · simp [hb, hf] at h
    · simp only [hb, hf, Option.map_some, Option.some.injEq, SpecLib.mt] at h
      simp only [mtypeCheck, typeCheck, h]

theorem P_iff_Pf_of_alpha_eq {x : Input}
    (h : alpha (Sb_subst_var_all.pstep x.e) = alpha (Sf.pstep x.e)) :
    P x ↔ Pf x := by
  unfold P Pf
  rw [prop_SinglePreserve_eq_of_alpha_eq h]

theorem Sb_pstep_eq_none_iff_isNF (e : Expr) :
    Sb_subst_var_all.pstep e = none ↔ Sb_subst_var_all.isNF e = true := by
  induction e with
  | Var _ => simp [Sb_subst_var_all.pstep, Sb_subst_var_all.isNF]
  | EBool _ => simp [Sb_subst_var_all.pstep, Sb_subst_var_all.isNF]
  | Abs t b ih =>
    simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.isNF, Option.bind_eq_bind]
    cases hb : Sb_subst_var_all.pstep b <;> simp [← ih, hb]
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sb_subst_var_all.pstep, Sb_subst_var_all.isNF]
    | Var _ =>
      simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.isNF, Bool.and_eq_true]
      cases h2 : Sb_subst_var_all.pstep e2 <;> simp [← ih2, h2]
    | EBool _ =>
      simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.isNF, Bool.and_eq_true]
      cases h2 : Sb_subst_var_all.pstep e2 <;> simp [← ih2, h2]
    | App _ _ =>
      simp only [Sb_subst_var_all.pstep, Sb_subst_var_all.isNF, Bool.and_eq_true]
      cases h1 : Sb_subst_var_all.pstep (App _ _) <;> cases h2 : Sb_subst_var_all.pstep e2 <;>
        simp [← ih1, ← ih2, h1, h2]

theorem Sf_pstep_eq_none_iff_isNF (e : Expr) :
    Sf.pstep e = none ↔ Sb_subst_var_all.isNF e = true := by
  induction e with
  | Var _ => simp [Sf.pstep, Sb_subst_var_all.isNF]
  | EBool _ => simp [Sf.pstep, Sb_subst_var_all.isNF]
  | Abs t b ih =>
    simp only [Sf.pstep, Sb_subst_var_all.isNF, Option.bind_eq_bind]
    cases hb : Sf.pstep b <;> simp [← ih, hb]
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sf.pstep, Sb_subst_var_all.isNF]
    | Var _ =>
      simp only [Sf.pstep, Sb_subst_var_all.isNF, Bool.and_eq_true]
      cases h2 : Sf.pstep e2 <;> simp [← ih2, h2]
    | EBool _ =>
      simp only [Sf.pstep, Sb_subst_var_all.isNF, Bool.and_eq_true]
      cases h2 : Sf.pstep e2 <;> simp [← ih2, h2]
    | App _ _ =>
      simp only [Sf.pstep, Sb_subst_var_all.isNF, Bool.and_eq_true]
      cases h1 : Sf.pstep (App _ _) <;> cases h2 : Sf.pstep e2 <;>
        simp [← ih1, ← ih2, h1, h2]

theorem Sb_pstep_eq_none_iff_Sf_pstep_eq_none (e : Expr) :
    Sb_subst_var_all.pstep e = none ↔ Sf.pstep e = none :=
  (Sb_pstep_eq_none_iff_isNF e).trans (Sf_pstep_eq_none_iff_isNF e).symm

/-- Projection guarantee on the pure input condition `allRedexBodiesMatchParam [] x.e = true`:
`Sb` and `Sf` produce outputs with the exact same `alpha` (output type), even when the output
terms themselves differ. -/
theorem alpha_eq_of_allRedexBodiesMatchParam {x : Input} (hv : Valid x)
    (hm : allRedexBodiesMatchParam [] x.e = true) :
    alpha (Sb_subst_var_all.pstep x.e) = alpha (Sf.pstep x.e) := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have ⟨hbt, _⟩ := allRedexBodiesMatchParam_preserve hT hm
  unfold alpha
  cases hb : Sb_subst_var_all.pstep x.e with
  | none =>
    rw [(Sb_pstep_eq_none_iff_Sf_pstep_eq_none x.e).mp hb]
  | some eb =>
    cases hf : Sf.pstep x.e with
    | none =>
      exact absurd ((Sb_pstep_eq_none_iff_Sf_pstep_eq_none x.e).mpr hf) (by simp [hb])
    | some ef =>
      rw [hb] at hbt
      simp only [Sb_subst_var_all.fromMaybe] at hbt
      have hft : getTyp [] ef = some T := Sf.getTyp_pstep hT hf
      simp only [Option.map_some, SpecLib.mt, hbt, hft]

/-! ## 8. Quantifying FS: exact pure-input footprint on flat-redex terms (`noNestedRedex`) -/

/-- Correct beta-substitution `Sf.substTop`, expressed directly at binder depth `k`. -/
def sfSubstAll (k : Nat) (s : Expr) : Expr → Expr
  | Var m =>
    if m = k then Sb_subst_var_all.shift (k : Int) s
    else if m < k then Var m
    else Var (m - 1)
  | EBool b => EBool b
  | Abs t e => Abs t (sfSubstAll (k + 1) s e)
  | App e1 e2 => App (sfSubstAll k s e1) (sfSubstAll k s e2)

theorem Sf_shiftGo_neg1_subst (k : Nat) (s e : Expr) :
    Sf.shiftGo (-1) (k : Int) (Sf.subst k (Sf.shift ((k + 1 : Nat) : Int) s) e) =
      sfSubstAll k s e := by
  induction e generalizing k with
  | Var m =>
    simp only [Sf.subst, sfSubstAll]
    split
    · rename_i heq
      rw [← Sb_shiftGo_eq_Sf, ← Sb_shift_eq_Sf]
      exact Sb_shiftGo_neg1_shift k s
    · rename_i hne
      simp only [Sf.shiftGo, Int.toNat_natCast]
      split
      · rfl
      · rename_i hge
        have hidx : ((m : Int) + (-1)).toNat = m - 1 := by omega
        rw [hidx]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sf.subst, Sf.shiftGo, sfSubstAll]
    have hk : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hk, ← Sb_shift_eq_Sf, ← Sb_shift_eq_Sf, Sb_shift_one_shift (k + 1) s, Sb_shift_eq_Sf]
    exact congrArg (Abs t) (ih (k + 1))
  | App e1 e2 ih1 ih2 =>
    simp only [Sf.subst, Sf.shiftGo, sfSubstAll, ih1 k, ih2 k]

theorem Sf_substTop_eq_sfSubstAll (s e : Expr) :
    Sf.substTop s e = sfSubstAll 0 s e := by
  unfold Sf.substTop
  exact Sf_shiftGo_neg1_subst 0 s e

/-- Pure input condition for `Sb.substTop s e = Sf.substTop s e` at binder depth `k`:
every `Var m` in `e` either matches the redex binder (`m = k`) or lies above `k` with
`s = Var (m - 1 - k)` so that `shift k s = Var (m - 1)`. -/
def substAgreeAt (k : Nat) (s : Expr) : Expr → Bool
  | Var m => decide (m = k) || (decide (m > k) && decide (s = Var (m - 1 - k)))
  | EBool _ => true
  | Abs _ e => substAgreeAt (k + 1) s e
  | App f a => substAgreeAt k s f && substAgreeAt k s a

theorem shift_eq_var_iff (k m : Nat) (s : Expr) :
    Sb_subst_var_all.shift (k : Int) s = Var m ↔ k ≤ m ∧ s = Var (m - k) := by
  cases s with
  | Var n =>
    simp only [Sb_subst_var_all.shift, Sb_subst_var_all.shiftGo, Int.toNat_zero,
      Nat.not_lt_zero, ↓reduceIte, Var.injEq]
    have hidx : ((n : Int) + (k : Int)).toNat = n + k := by omega
    rw [hidx]
    omega
  | EBool _ => simp [Sb_subst_var_all.shift, Sb_subst_var_all.shiftGo]
  | Abs _ _ => simp [Sb_subst_var_all.shift, Sb_subst_var_all.shiftGo]
  | App _ _ => simp [Sb_subst_var_all.shift, Sb_subst_var_all.shiftGo]

theorem substAll_eq_sfSubstAll_iff (k : Nat) (s e : Expr) :
    substAll k s e = sfSubstAll k s e ↔ substAgreeAt k s e = true := by
  induction e generalizing k with
  | Var m =>
    simp only [substAll, sfSubstAll, substAgreeAt, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hmk : m = k
    · simp [hmk]
    · by_cases hlt : m < k
      · simp only [hmk, hlt, ↓reduceIte, shift_eq_var_iff, false_or]
        constructor
        · rintro ⟨hle, _⟩; omega
        · rintro ⟨hgt, _⟩; omega
      · have hgt : m > k := by omega
        simp only [hmk, hlt, ↓reduceIte, shift_eq_var_iff, false_or]
        constructor
        · rintro ⟨_, hs⟩
          exact ⟨hgt, hs⟩
        · rintro ⟨_, hs⟩
          exact ⟨by omega, hs⟩
  | EBool _ => simp [substAll, sfSubstAll, substAgreeAt]
  | Abs t e ih =>
    simp only [substAll, sfSubstAll, substAgreeAt, Abs.injEq, true_and]
    exact ih (k + 1)
  | App f a ihf iha =>
    simp only [substAll, sfSubstAll, substAgreeAt, App.injEq, Bool.and_eq_true]
    exact and_congr (ihf k) (iha k)

/-- `e` has no beta-redex nested inside the body or argument of another beta-redex. -/
def noNestedRedex : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => noNestedRedex e
  | App (Abs _ e1) e2 => Sb_subst_var_all.isNF e1 && Sb_subst_var_all.isNF e2
  | App e1 e2 => noNestedRedex e1 && noNestedRedex e2

/-- Pure input footprint on flat-redex terms: every redex `(λ x. e1) e2` satisfies
`substAgreeAt 0 e2 e1`. Calls none of `Sb`/`Sf`/`shift`/`subst`/`pstep`. -/
def agreeFlat : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => agreeFlat e
  | App (Abs _ e1) e2 => substAgreeAt 0 e2 e1
  | App e1 e2 => agreeFlat e1 && agreeFlat e2

theorem Sb_pstep_eq_Sf_pstep_iff_agreeFlat {e : Expr} (hf : noNestedRedex e = true) :
    Sb_subst_var_all.pstep e = Sf.pstep e ↔ agreeFlat e = true := by
  induction e with
  | Var _ => simp [Sb_subst_var_all.pstep, Sf.pstep, agreeFlat]
  | EBool _ => simp [Sb_subst_var_all.pstep, Sf.pstep, agreeFlat]
  | Abs t b ih =>
    simp only [noNestedRedex] at hf
    simp only [Sb_subst_var_all.pstep, Sf.pstep, agreeFlat, Option.bind_eq_bind]
    rw [← ih hf]
    cases hb : Sb_subst_var_all.pstep b <;> cases hsf : Sf.pstep b <;> simp
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t b =>
      simp only [noNestedRedex, Bool.and_eq_true] at hf
      have hb1 : Sb_subst_var_all.pstep b = none := (Sb_pstep_eq_none_iff_isNF b).mpr hf.1
      have hf1 : Sf.pstep b = none := (Sf_pstep_eq_none_iff_isNF b).mpr hf.1
      have hb2 : Sb_subst_var_all.pstep e2 = none := (Sb_pstep_eq_none_iff_isNF e2).mpr hf.2
      have hf2 : Sf.pstep e2 = none := (Sf_pstep_eq_none_iff_isNF e2).mpr hf.2
      simp only [Sb_subst_var_all.pstep, Sf.pstep, hb1, hf1, hb2, hf2,
        Sb_subst_var_all.fromMaybe, Sf.fromMaybe, Option.some.injEq, agreeFlat,
        Sb_substTop_eq_substAll, Sf_substTop_eq_sfSubstAll]
      exact substAll_eq_sfSubstAll_iff 0 e2 b
    | Var n =>
      simp only [noNestedRedex, Bool.and_eq_true] at hf
      simp only [Sb_subst_var_all.pstep, Sf.pstep, agreeFlat, Bool.true_and]
      rw [← ih2 hf.2]
      cases hb : Sb_subst_var_all.pstep e2 <;> cases hsf : Sf.pstep e2 <;>
        simp [Sb_subst_var_all.fromMaybe, Sf.fromMaybe]
    | EBool b =>
      simp only [noNestedRedex, Bool.and_eq_true] at hf
      simp only [Sb_subst_var_all.pstep, Sf.pstep, agreeFlat, Bool.true_and]
      rw [← ih2 hf.2]
      cases hb : Sb_subst_var_all.pstep e2 <;> cases hsf : Sf.pstep e2 <;>
        simp [Sb_subst_var_all.fromMaybe, Sf.fromMaybe]
    | App f a =>
      simp only [noNestedRedex, Bool.and_eq_true] at hf
      simp only [agreeFlat, Bool.and_eq_true, ← ih1 hf.1, ← ih2 hf.2]
      have heq1 := Sb_pstep_eq_none_iff_Sf_pstep_eq_none (App f a)
      have heq2 := Sb_pstep_eq_none_iff_Sf_pstep_eq_none e2
      simp only [Sb_subst_var_all.pstep, Sf.pstep]
      cases hb1 : Sb_subst_var_all.pstep (App f a) <;>
        cases hf1 : Sf.pstep (App f a) <;>
        cases hb2 : Sb_subst_var_all.pstep e2 <;>
        cases hf2 : Sf.pstep e2 <;>
        simp_all [Sb_subst_var_all.fromMaybe, Sf.fromMaybe]

theorem footprint_flat_sound {x : Input} (_hv : Valid x) (hf : noNestedRedex x.e = true)
    (hr : agreeFlat x.e = true) :
    Sb_subst_var_all.pstep x.e = Sf.pstep x.e :=
  (Sb_pstep_eq_Sf_pstep_iff_agreeFlat hf).mpr hr

theorem footprint_flat_exact {x : Input} (_hv : Valid x) (hf : noNestedRedex x.e = true)
    (hr : agreeFlat x.e = false) :
    Sb_subst_var_all.pstep x.e ≠ Sf.pstep x.e := by
  intro heq
  have := (Sb_pstep_eq_Sf_pstep_iff_agreeFlat hf).mp heq
  simp [hr] at this

/-! ## 9. Relationship between `b`, `B`, and the true footprint `F` -/

/-- `b ⊆ F`: on every valid member of `b`, `Sb` and `Sf` produce different outputs. -/
theorem Sb_ne_Sf_of_member {x : Input} (hv : Valid x) (hm : member x = true) :
    Sb_subst_var_all.pstep x.e ≠ Sf.pstep x.e := by
  intro heq
  have hnotP := bug_sound x hv hm
  have hPf := fix_correct x hv hm
  exact hnotP ((P_iff_Pf_of_alpha_eq (congrArg alpha heq)).mpr hPf)

theorem agreeFlat_eq_false_of_member {x : Input} (hv : Valid x) (hf : noNestedRedex x.e = true)
    (hm : member x = true) :
    agreeFlat x.e = false := by
  cases h : agreeFlat x.e with
  | false => rfl
  | true => exact absurd (footprint_flat_sound hv hf h) (Sb_ne_Sf_of_member hv hm)

/-- Predicate incompleteness witness (`B \ b`, size 8): valid, `member = false`, fails `P` on
`Sb`, and `Sb ≠ Sf` (with `alpha (Sb) ≠ alpha (Sf)`). -/
def incompletenessWitness : Input :=
  ⟨Abs (TFun TBool TBool)
    (App (Abs TBool (App (Abs (TFun TBool TBool) (Var 0)) (Var 1))) (EBool true))⟩

theorem incompleteness_witness :
    Valid incompletenessWitness ∧
      member incompletenessWitness = false ∧
      ¬ P incompletenessWitness ∧
      Sb_subst_var_all.pstep incompletenessWitness.e ≠ Sf.pstep incompletenessWitness.e ∧
      alpha (Sb_subst_var_all.pstep incompletenessWitness.e) ≠
        alpha (Sf.pstep incompletenessWitness.e) := by
  refine ⟨by unfold Valid; decide, by decide, ?_, by decide, by decide⟩
  unfold P Holds
  decide

/-- No projection through which `P` factors can equate `Sb` and `Sf` on all of `¬b`. -/
theorem no_projection_on_not_member {β : Type} (f : Option Expr → β)
    (hfactor : ∀ x, Valid x → f (Sb_subst_var_all.pstep x.e) = f (Sf.pstep x.e) → (P x ↔ Pf x)) :
    ∃ x, Valid x ∧ member x = false ∧
      f (Sb_subst_var_all.pstep x.e) ≠ f (Sf.pstep x.e) := by
  obtain ⟨hv, hm, hnotP, _, _⟩ := incompleteness_witness
  refine ⟨incompletenessWitness, hv, hm, fun heq => ?_⟩
  have hPf : Pf incompletenessWitness := STLC.SpecSf.prop_SinglePreserve_holds _
  exact hnotP ((hfactor incompletenessWitness hv heq).mpr hPf)

/-- Collateral change witness (`F \ B`, size 5): valid, `member = false`, `P` holds on `Sb`,
`Sb ≠ Sf`, yet `alpha (Sb) = alpha (Sf)` and `allRedexBodiesMatchParam = true`. -/
theorem collateral_witness :
    Valid fsWitness ∧
      member fsWitness = false ∧
      P fsWitness ∧
      Sb_subst_var_all.pstep fsWitness.e ≠ Sf.pstep fsWitness.e ∧
      alpha (Sb_subst_var_all.pstep fsWitness.e) = alpha (Sf.pstep fsWitness.e) ∧
      allRedexBodiesMatchParam [] fsWitness.e = true := by
  refine ⟨by unfold Valid; decide, by decide, ?_, by decide, by decide, by decide⟩
  unfold P Holds
  decide

/-- Even on flat redexes, reaching `m ≠ n` in `subst` does not force `Sb ≠ Sf`: here `Var 1`
(`m = 1 ≠ 0`) lowers to `Var 0` under `Sf` and is replaced by `e2 = Var 0` under `Sb`. -/
def coincidentalVarWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (Var 1)) (Var 0))⟩

theorem coincidental_var_witness :
    Valid coincidentalVarWitness ∧
      noNestedRedex coincidentalVarWitness.e = true ∧
      agreeFlat coincidentalVarWitness.e = true ∧
      Sb_subst_var_all.pstep coincidentalVarWitness.e = Sf.pstep coincidentalVarWitness.e := by
  refine ⟨by unfold Valid; decide, by decide, by decide, by decide⟩

/-- On nested redexes, an inner redex can produce different AST constructors (`EBool true` vs
`Var 0`) under `Sb` and `Sf` yet yield identical outputs (`some (EBool true)`) after the outer
redex contracts. -/
def nestedCancelWitness : Input :=
  ⟨App (Abs TBool (App (Abs TBool (Var 1)) (EBool true))) (EBool true)⟩

theorem nested_cancel_witness :
    Valid nestedCancelWitness ∧
      Sb_subst_var_all.pstep (App (Abs TBool (Var 1)) (EBool true)) ≠
        Sf.pstep (App (Abs TBool (Var 1)) (EBool true)) ∧
      Sb_subst_var_all.pstep nestedCancelWitness.e = Sf.pstep nestedCancelWitness.e := by
  refine ⟨by unfold Valid; decide, by decide, by decide⟩

end STLC.Claims.subst_var_all
