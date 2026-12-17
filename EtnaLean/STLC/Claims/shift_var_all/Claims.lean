import EtnaLean.STLC.Claims.shift_var_all.Pred
import EtnaLean.STLC.Lib.Typing
import EtnaLean.STLC.Lib.Sf
/-!
# STLC/shift_var_all: bug soundness, fix correctness, and fix soundness

Mutant `shift_var_all` drops the cutoff guard `n < c.toNat` in `shiftGo`, shifting every `Var n`
by `d` (clamped at `0` by `Int.toNat`). In `substTop s e = shift (-1) (subst 0 (shift 1 s) e)`:
- under `k ≥ 1` inner `Abs` binders of `e1'`, the parameter `Var k` becomes `shift k e2'`,
  corrupting bound variables `Var j` (`j < d`) of `e2'` to `Var (j + k)`;
- under `k ≥ 2` inner `Abs` binders of `e1'`, inner-bound variables `Var m` (`1 ≤ m < k`) are
  decremented to `Var (m - 1)` (while `Var 0` clamps back to `Var 0`).

Claims:
- **BS** (`bug_sound`): PROVED. Uses only `SpecLib`/`Typing`, not `Lib.Sf`.
- **FC** (`fix_correct`): PROVED, directly from `SpecSf.prop_SinglePreserve_holds`.
- **FS** (`fix_sound_refuted`): REFUTED by a minimal size-6 witness `wFS`.
- **FS quantification**:
  - `P_iff_Pf_of_alpha_eq`: `P` reads `S x` only through `alpha = Option.map (getTyp [])`.
  - `no_projection_on_not_b`: no projection through which `P` factors equates `Sb` and `Sf` on all of `¬b`.
  - `no_refinement`: `Sf` is not a function of `Sb` (clamping loses information).
  - `Sb_substTop_eq_Sf_substTop_iff`: exact pure structural footprint `substTopAgree` for `substTop`
    (and hence for normal-form redexes, `flat_redex_footprint`), plus pure structural sufficient
    condition `pstepSafe_sound` for `pstep`.
  - Footprint `F = { x | Valid x ∧ Sb x ≠ Sf x }`: `b ⊆ F` (`Sb_ne_Sf_of_member`), and `F ∖ b`
    splits into predicate incompleteness `B ∖ b` (`incompleteness_witness`, minimal size 8) and
    type-preserving collateral `F ∖ B` (`collateral_witness`, minimal size 6).
  - `drop_witness`, `cancellation_witness`: inner mutations can be dropped or canceled by an outer
    mutation, showing why no local reachability predicate is an exact footprint on nested redexes.
-/

namespace STLC.Claims.shift_var_all
open STLC Typ Expr STLC.SpecLib Etna

/-! ## 1. Buggy-code helpers (`stepOf`, `shiftGo`, `substShift`, `noVars`) -/

/-- One parallel step of `Sb_shift_var_all`, defaulting to the input on normal forms. -/
abbrev stepOf (e : Expr) : Expr :=
  Sb_shift_var_all.fromMaybe e (Sb_shift_var_all.pstep e)

theorem stepOf_var (n : Nat) : stepOf (Var n) = Var n := rfl

theorem stepOf_bool (b : Bool) : stepOf (EBool b) = EBool b := rfl

theorem stepOf_abs (t : Typ) (e : Expr) :
    stepOf (Abs t e) = Abs t (stepOf e) := by
  simp only [stepOf, Sb_shift_var_all.pstep, Option.bind_eq_bind]
  cases Sb_shift_var_all.pstep e <;> rfl

theorem stepOf_app_abs (t : Typ) (e1 e2 : Expr) :
    stepOf (App (Abs t e1) e2) = Sb_shift_var_all.substTop (stepOf e2) (stepOf e1) := rfl

theorem stepOf_app_nonabs {f a : Expr} (h : ∀ t b, f ≠ Abs t b) :
    stepOf (App f a) = App (stepOf f) (stepOf a) := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [stepOf, Sb_shift_var_all.pstep]
    cases Sb_shift_var_all.pstep (Var n) <;> cases Sb_shift_var_all.pstep a <;> rfl
  | EBool b =>
    simp only [stepOf, Sb_shift_var_all.pstep]
    cases Sb_shift_var_all.pstep (EBool b) <;> cases Sb_shift_var_all.pstep a <;> rfl
  | App f1 f2 =>
    simp only [stepOf, Sb_shift_var_all.pstep]
    cases Sb_shift_var_all.pstep (App f1 f2) <;> cases Sb_shift_var_all.pstep a <;> rfl

theorem pstep_app_nonabs_some_left {f a : Expr} (h : ∀ t b, f ≠ Abs t b)
    (hf : Sb_shift_var_all.pstep f = some (stepOf f)) :
    Sb_shift_var_all.pstep (App f a) = some (stepOf (App f a)) := by
  rw [stepOf_app_nonabs h]
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var n => simp [Sb_shift_var_all.pstep] at hf
  | EBool b => simp [Sb_shift_var_all.pstep] at hf
  | App f1 f2 =>
    dsimp only [Sb_shift_var_all.pstep]
    rw [hf]
    cases ha : Sb_shift_var_all.pstep a <;> simp [stepOf, ha, Sb_shift_var_all.fromMaybe]

theorem pstep_app_nonabs_some_right {f a : Expr} (h : ∀ t b, f ≠ Abs t b)
    (ha : Sb_shift_var_all.pstep a = some (stepOf a)) :
    Sb_shift_var_all.pstep (App f a) = some (stepOf (App f a)) := by
  rw [stepOf_app_nonabs h]
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    dsimp only [Sb_shift_var_all.pstep]
    rw [ha]
    rfl
  | EBool b =>
    dsimp only [Sb_shift_var_all.pstep]
    rw [ha]
    rfl
  | App f1 f2 =>
    dsimp only [Sb_shift_var_all.pstep]
    rw [ha]
    cases hf : Sb_shift_var_all.pstep (App f1 f2) <;> simp [stepOf, hf, Sb_shift_var_all.fromMaybe]

theorem Sb_shiftGo_cutoff (d c1 c2 : Int) (e : Expr) :
    Sb_shift_var_all.shiftGo d c1 e = Sb_shift_var_all.shiftGo d c2 e := by
  induction e generalizing c1 c2 with
  | Var n => rfl
  | EBool b => rfl
  | Abs t body ih => simp only [Sb_shift_var_all.shiftGo, ih (1 + c1) (1 + c2)]
  | App f a ih1 ih2 => simp only [Sb_shift_var_all.shiftGo, ih1 c1 c2, ih2 c1 c2]

theorem Sb_shift_nat_add (a b : Nat) (e : Expr) :
    Sb_shift_var_all.shift (a : Int) (Sb_shift_var_all.shift (b : Int) e) =
      Sb_shift_var_all.shift ((a + b : Nat) : Int) e := by
  induction e with
  | Var n =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo]
    congr 1; omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo] at ih ⊢
    rw [Sb_shiftGo_cutoff (b : Int) (1 + 0) 0, Sb_shiftGo_cutoff (a : Int) (1 + 0) 0,
        Sb_shiftGo_cutoff ((a + b : Nat) : Int) (1 + 0) 0, ih]
  | App f a' ih1 ih2 =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo] at ih1 ih2 ⊢
    rw [ih1, ih2]

theorem Sb_shift_neg1_succ (k : Nat) (e : Expr) :
    Sb_shift_var_all.shift (-1) (Sb_shift_var_all.shift ((k + 1 : Nat) : Int) e) =
      Sb_shift_var_all.shift (k : Int) e := by
  induction e with
  | Var n =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo]
    congr 1; omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo] at ih ⊢
    rw [Sb_shiftGo_cutoff ((k + 1 : Nat) : Int) (1 + 0) 0, Sb_shiftGo_cutoff (-1) (1 + 0) 0,
        Sb_shiftGo_cutoff (k : Int) (1 + 0) 0, ih]
  | App f a ih1 ih2 =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo] at ih1 ih2 ⊢
    rw [ih1, ih2]

theorem Sb_shift_zero (e : Expr) : Sb_shift_var_all.shift 0 e = e := by
  induction e with
  | Var n => simp [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo]
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo] at ih ⊢
    rw [Sb_shiftGo_cutoff 0 (1 + 0) 0, ih]
  | App f a ih1 ih2 =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo] at ih1 ih2 ⊢
    rw [ih1, ih2]

/-- Buggy `substTop` generalized to binder depth `k`. -/
def substShift (k : Nat) (s e : Expr) : Expr :=
  Sb_shift_var_all.shift (-1)
    (Sb_shift_var_all.subst k (Sb_shift_var_all.shift ((k + 1 : Nat) : Int) s) e)

theorem substShift_zero (s e : Expr) : substShift 0 s e = Sb_shift_var_all.substTop s e := rfl

theorem substShift_var (k : Nat) (s : Expr) (m : Nat) :
    substShift k s (Var m) =
      if m = k then Sb_shift_var_all.shift (k : Int) s else Var (m - 1) := by
  unfold substShift
  simp only [Sb_shift_var_all.subst]
  split
  · exact Sb_shift_neg1_succ k s
  · simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo]
    congr 1; omega

theorem substShift_abs (k : Nat) (s : Expr) (t : Typ) (body : Expr) :
    substShift k s (Abs t body) = Abs t (substShift (k + 1) s body) := by
  unfold substShift
  simp only [Sb_shift_var_all.subst, Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo]
  rw [Sb_shiftGo_cutoff (-1) (1 + 0) 0]
  have hsh : Sb_shift_var_all.shift 1 (Sb_shift_var_all.shift ((k + 1 : Nat) : Int) s) =
      Sb_shift_var_all.shift ((k + 2 : Nat) : Int) s := by
    have h := Sb_shift_nat_add 1 (k + 1) s
    have h1 : (1 : Int) = ((1 : Nat) : Int) := rfl
    have h2 : (1 + (k + 1) : Nat) = k + 2 := by omega
    rw [h1, h, h2]
  simp only [Sb_shift_var_all.shift] at hsh
  rw [hsh]

theorem substShift_app (k : Nat) (s f a : Expr) :
    substShift k s (App f a) = App (substShift k s f) (substShift k s a) := rfl

/-! ### `noVars` invariance -/

theorem getTyp_noVars {e : Expr} (h : noVars e = true) (ctx1 ctx2 : Ctx) :
    getTyp ctx1 e = getTyp ctx2 e := by
  induction e generalizing ctx1 ctx2 with
  | Var _ => simp [noVars] at h
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noVars] at h
    simp only [getTyp_abs, ih h (t :: ctx1) (t :: ctx2)]
  | App f a ih1 ih2 =>
    simp only [noVars, Bool.and_eq_true] at h
    simp only [getTyp_app, ih1 h.1 ctx1 ctx2, ih2 h.2 ctx1 ctx2]

theorem Sb_shiftGo_noVars {e : Expr} (h : noVars e = true) (d c : Int) :
    Sb_shift_var_all.shiftGo d c e = e := by
  induction e generalizing c with
  | Var _ => simp [noVars] at h
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noVars] at h
    simp only [Sb_shift_var_all.shiftGo, ih h (1 + c)]
  | App f a ih1 ih2 =>
    simp only [noVars, Bool.and_eq_true] at h
    simp only [Sb_shift_var_all.shiftGo, ih1 h.1 c, ih2 h.2 c]

theorem Sb_shift_noVars {e : Expr} (h : noVars e = true) (d : Int) :
    Sb_shift_var_all.shift d e = e :=
  Sb_shiftGo_noVars h d 0

theorem Sb_subst_noVars {e : Expr} (h : noVars e = true) (n : Nat) (s : Expr) :
    Sb_shift_var_all.subst n s e = e := by
  induction e generalizing n s with
  | Var _ => simp [noVars] at h
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noVars] at h
    simp only [Sb_shift_var_all.subst, ih h (n + 1) (Sb_shift_var_all.shift 1 s)]
  | App f a ih1 ih2 =>
    simp only [noVars, Bool.and_eq_true] at h
    simp only [Sb_shift_var_all.subst, ih1 h.1 n s, ih2 h.2 n s]

theorem substShift_noVars {e : Expr} (h : noVars e = true) (k : Nat) (s : Expr) :
    substShift k s e = e := by
  unfold substShift
  rw [Sb_subst_noVars h, Sb_shift_noVars h]

theorem noVars_stepOf {e : Expr} (h : noVars e = true) : noVars (stepOf e) = true := by
  induction e with
  | Var _ => simp [noVars] at h
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noVars] at h
    rw [stepOf_abs]
    exact ih h
  | App f a ih1 ih2 =>
    simp only [noVars, Bool.and_eq_true] at h
    cases f with
    | Abs t b =>
      simp only [noVars] at h
      rw [stepOf_app_abs, ← substShift_zero]
      have hb : noVars (stepOf b) = true := by
        have := ih1 h.1
        rw [stepOf_abs] at this
        exact this
      rw [substShift_noVars hb]
      exact hb
    | Var _ => simp [noVars] at h
    | EBool _ =>
      rw [stepOf_app_nonabs (fun _ _ => by simp)]
      simp [noVars, ih1 h.1, ih2 h.2]
    | App _ _ =>
      rw [stepOf_app_nonabs (fun _ _ => by simp)]
      simp [noVars, ih1 h.1, ih2 h.2]

theorem getTyp_stepOf_noVars {e : Expr} (h : noVars e = true) {ctx : Ctx} {T : Typ}
    (ht : getTyp ctx e = some T) :
    getTyp ctx (stepOf e) = some T := by
  induction e generalizing ctx T with
  | Var _ => simp [noVars] at h
  | EBool _ => exact ht
  | Abs t body ih =>
    simp only [noVars] at h
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    rw [stepOf_abs, getTyp_abs, ih h hu]
    rfl
  | App f a ih1 ih2 =>
    simp only [noVars, Bool.and_eq_true] at h
    obtain ⟨A, hf, ha⟩ := getTyp_app_some ht
    cases f with
    | Abs t b =>
      simp only [noVars] at h
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some hf
      injection hfun with hta hut
      subst hta; subst hut
      rw [stepOf_app_abs, ← substShift_zero]
      have hb' : getTyp (A :: ctx) (stepOf b) = some T := by
        have := ih1 h.1 hf
        rw [stepOf_abs] at this
        obtain ⟨U', hfun', hb''⟩ := getTyp_abs_some this
        injection hfun' with _ hu'
        subst hu'
        exact hb''
      have hnv : noVars (stepOf b) = true := noVars_stepOf h.1
      rw [substShift_noVars hnv, getTyp_noVars hnv ctx (A :: ctx)]
      exact hb'
    | Var _ => simp [noVars] at h
    | EBool _ =>
      rw [stepOf_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (ih1 h.1 hf) (ih2 h.2 ha)
    | App _ _ =>
      rw [stepOf_app_nonabs (fun _ _ => by simp)]
      exact getTyp_app_of_eq (ih1 h.1 hf) (ih2 h.2 ha)

/-! ## 2. Bug Soundness (BS) -/

/-- Two types differ after stripping `n` arrows, lifted past `m` enclosing `TFun` binders. -/
def typesDifferAt (n m : Nat) (t1 t2 : Typ) : Prop :=
  if n ≤ m then t1 ≠ t2 else stripArrows (n - m) t1 ≠ stripArrows (n - m) t2

theorem typesDifferAt_abs {n m : Nat} {t u1 u2 : Typ}
    (h : typesDifferAt n (m + 1) u1 u2) :
    typesDifferAt n m (TFun t u1) (TFun t u2) := by
  unfold typesDifferAt at h ⊢
  split
  · rename_i hle
    have hle' : n ≤ m + 1 := by omega
    rw [ite_eq_left hle'] at h
    intro heq
    injection heq with _ hu
    exact h hu
  · rename_i hgt
    by_cases hle' : n ≤ m + 1
    · rw [ite_eq_left hle'] at h
      have hsub : n - m = 1 := by omega
      rw [hsub]
      simp only [stripArrows, ne_eq, Option.some.injEq]
      exact h
    · rw [ite_eq_right hle'] at h
      have hsub : n - m = (n - (m + 1)) + 1 := by omega
      rw [hsub]
      simp only [stripArrows]
      exact h

theorem typesDifferAt_zero {n : Nat} {t1 t2 : Typ} (h : typesDifferAt n 0 t1 t2) :
    stripArrows n t1 ≠ stripArrows n t2 := by
  unfold typesDifferAt at h
  cases n with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte] at h
    simp only [stripArrows, ne_eq, Option.some.injEq]
    exact h
  | succ n =>
    simp only [Nat.sub_zero] at h
    rw [ite_eq_right (Nat.not_succ_le_zero n)] at h
    exact h

/-- Helper: `appT o none = none`. -/
theorem appT_none_right (o : Option Typ) : appT o none = none := by
  cases o with
  | none => rfl
  | some t => cases t <;> rfl

private def shiftVarTBool (extCtx sCtx : Ctx) (k : Nat) : Expr → Bool
  | Var j => j < sCtx.length && (sCtx ++ extCtx)[j + k]? == some TBool
  | _ => false

private def bodyVarTBool (innerCtx : Ctx) : Expr → Bool
  | Var m => 1 ≤ m && m < innerCtx.length && innerCtx[m - 1]? == some TBool
  | _ => false

/-- Equational lemma for `shiftBreak` on a non-redex `App f a`. -/
theorem shiftBreak_app_nonabs {extCtx sCtx : Ctx} {k : Nat} {f a : Expr}
    (h : ∀ t b, f ≠ Abs t b) :
    shiftBreak extCtx k sCtx (App f a) =
      if shiftBreak extCtx k sCtx f == .illTyped || shiftBreak extCtx k sCtx a == .illTyped then
        .illTyped
      else if noVars f && shiftBreak extCtx k sCtx a != .none then .illTyped
      else if shiftVarTBool extCtx sCtx k f then .illTyped
      else if noVars a && shiftBreak extCtx k sCtx f != .none then .wrongType
      else .none := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

/-- Equational lemma for `bodyBreak` on a non-redex `App f a`. -/
theorem bodyBreak_app_nonabs {ctx innerCtx : Ctx} {e2 f a : Expr}
    (h : ∀ t b, f ≠ Abs t b) :
    bodyBreak ctx e2 innerCtx (App f a) =
      if bodyBreak ctx e2 innerCtx f == .illTyped || bodyBreak ctx e2 innerCtx a == .illTyped then
        .illTyped
      else if noVars f && bodyBreak ctx e2 innerCtx a != .none then .illTyped
      else if bodyVarTBool innerCtx f then .illTyped
      else if noVars a && bodyBreak ctx e2 innerCtx f != .none then .wrongType
      else .none := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

/-- Equational lemma for `exprBreak` on a non-redex `App f a`. -/
theorem exprBreak_app_nonabs {ctx : Ctx} {n : Nat} {f a : Expr}
    (h : ∀ t b, f ≠ Abs t b) :
    exprBreak ctx n (App f a) =
      if exprBreak ctx (n + 1) f == .illTyped || exprBreak ctx 0 a == .illTyped then .illTyped
      else if noVars f && exprBreak ctx 0 a != .none then .illTyped
      else if exprBreak ctx (n + 1) f == .wrongType then .wrongType
      else if n == 0 && noVars a && exprBreak ctx 0 f != .none then .wrongType
      else .none := by
  cases f with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

theorem shiftBreak_sound {extCtx ctx0 sCtx : Ctx} {k : Nat} {e : Expr} {T : Typ}
    (ht : getTyp (sCtx ++ ctx0) e = some T) :
    (shiftBreak extCtx k sCtx e = .illTyped →
      getTyp (sCtx ++ extCtx) (Sb_shift_var_all.shift (k : Int) (stepOf e)) = none) ∧
    (shiftBreak extCtx k sCtx e = .wrongType →
      getTyp (sCtx ++ extCtx) (Sb_shift_var_all.shift (k : Int) (stepOf e)) ≠ some T) := by
  induction e generalizing sCtx T with
  | Var j =>
    constructor
    · intro h
      simp only [shiftBreak] at h
      split at h <;> cases h
    · intro h
      simp only [shiftBreak] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
        obtain ⟨hj, hne⟩ := hcond
        rw [getTyp_var, List.getElem?_append_left hj] at ht
        rw [stepOf_var]
        simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, getTyp_var]
        have hidx : ((j : Int) + (k : Int)).toNat = j + k := by omega
        rw [hidx, ← ht]
        exact hne
      · cases h
  | EBool _ =>
    constructor <;> (intro h; cases h)
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    have hcons : getTyp ((t :: sCtx) ++ ctx0) body = some U := hu
    obtain ⟨ihIll, ihWrong⟩ := ih hcons
    rw [stepOf_abs]
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, getTyp_abs]
    rw [Sb_shiftGo_cutoff (k : Int) (1 + 0) 0]
    simp only [Sb_shift_var_all.shift, List.cons_append] at ihIll ihWrong
    constructor
    · intro h
      simp only [shiftBreak] at h
      rw [ihIll h]; rfl
    · intro h heq
      simp only [shiftBreak] at h
      cases h' : getTyp (t :: (sCtx ++ extCtx))
          (Sb_shift_var_all.shiftGo (k : Int) 0 (stepOf body)) with
      | none => simp [h'] at heq
      | some U' =>
        rw [h'] at heq
        simp only [Option.map_some, Option.some.injEq, TFun.injEq] at heq
        exact ihWrong h (by rw [h', heq.2])
  | App f a ih1 ih2 =>
    by_cases hf_abs : ∃ t b, f = Abs t b
    · obtain ⟨t, b, rfl⟩ := hf_abs
      constructor <;> (intro h; simp [shiftBreak] at h)
    · have hnon : ∀ t b, f ≠ Abs t b := fun t b heq => hf_abs ⟨t, b, heq⟩
      obtain ⟨A, hf, ha⟩ := getTyp_app_some ht
      obtain ⟨ih1Ill, ih1Wrong⟩ := ih1 hf
      obtain ⟨ih2Ill, ih2Wrong⟩ := ih2 ha
      rw [stepOf_app_nonabs hnon, shiftBreak_app_nonabs hnon]
      simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, getTyp_app]
      simp only [Sb_shift_var_all.shift] at ih1Ill ih1Wrong ih2Ill ih2Wrong
      constructor
      · intro h
        split at h
        · rename_i hor
          simp only [Bool.or_eq_true, beq_iff_eq] at hor
          rcases hor with h1 | h2
          · rw [ih1Ill h1]; rfl
          · rw [ih2Ill h2, appT_none_right]
        · split at h
          · rename_i hnvba
            simp only [Bool.and_eq_true, bne_iff_ne] at hnvba
            obtain ⟨hnvf, hbane⟩ := hnvba
            have hnvf' : noVars (stepOf f) = true := noVars_stepOf hnvf
            have hf' : getTyp (sCtx ++ extCtx) (Sb_shift_var_all.shiftGo (k : Int) 0 (stepOf f)) =
                some (TFun A T) := by
              rw [Sb_shiftGo_noVars hnvf', getTyp_noVars hnvf' (sCtx ++ extCtx) (sCtx ++ ctx0)]
              exact getTyp_stepOf_noVars hnvf hf
            have ha' : getTyp (sCtx ++ extCtx) (Sb_shift_var_all.shiftGo (k : Int) 0 (stepOf a)) ≠
                some A := by
              cases hba : shiftBreak extCtx k sCtx a with
              | none => exact absurd hba hbane
              | wrongType => exact ih2Wrong hba
              | illTyped => rw [ih2Ill hba]; simp
            rw [hf']
            cases hga : getTyp (sCtx ++ extCtx) (Sb_shift_var_all.shiftGo (k : Int) 0 (stepOf a)) with
            | none => rfl
            | some C =>
              simp only [appT]
              split
              · rename_i heq; subst heq; exact absurd hga ha'
              · rfl
          · split at h
            · rename_i hvar
              cases f with
              | Var j =>
                simp only [shiftVarTBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvar
                rw [stepOf_var]
                simp only [Sb_shift_var_all.shiftGo, getTyp_var]
                have hidx : ((j : Int) + (k : Int)).toNat = j + k := by omega
                rw [hidx, hvar.2]
                rfl
              | EBool _ => simp [shiftVarTBool] at hvar
              | Abs _ _ => simp [shiftVarTBool] at hvar
              | App _ _ => simp [shiftVarTBool] at hvar
            · split at h <;> cases h
      · intro h heq
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · rename_i hnvbf
                simp only [Bool.and_eq_true, bne_iff_ne] at hnvbf
                obtain ⟨hnva, hbfne⟩ := hnvbf
                have hnva' : noVars (stepOf a) = true := noVars_stepOf hnva
                have ha' : getTyp (sCtx ++ extCtx)
                    (Sb_shift_var_all.shiftGo (k : Int) 0 (stepOf a)) = some A := by
                  rw [Sb_shiftGo_noVars hnva', getTyp_noVars hnva' (sCtx ++ extCtx) (sCtx ++ ctx0)]
                  exact getTyp_stepOf_noVars hnva ha
                have hf' : getTyp (sCtx ++ extCtx)
                    (Sb_shift_var_all.shiftGo (k : Int) 0 (stepOf f)) ≠ some (TFun A T) := by
                  cases hbf : shiftBreak extCtx k sCtx f with
                  | none => exact absurd hbf hbfne
                  | wrongType => exact ih1Wrong hbf
                  | illTyped => rw [ih1Ill hbf]; simp
                rw [← getTyp_app] at heq
                obtain ⟨A', hfEq, haEq⟩ := getTyp_app_some heq
                rw [ha'] at haEq
                injection haEq with hAA
                subst hAA
                exact hf' hfEq
              · cases h

theorem bodyBreak_sound {ctx innerCtx : Ctx} {e2 sub : Expr} {A T : Typ}
    (he2 : getTyp ctx e2 = some A)
    (hsub : getTyp (innerCtx ++ A :: ctx) sub = some T) :
    (bodyBreak ctx e2 innerCtx sub = .illTyped →
      getTyp (innerCtx ++ ctx) (substShift innerCtx.length (stepOf e2) (stepOf sub)) = none) ∧
    (bodyBreak ctx e2 innerCtx sub = .wrongType →
      getTyp (innerCtx ++ ctx) (substShift innerCtx.length (stepOf e2) (stepOf sub)) ≠ some T) := by
  induction sub generalizing innerCtx T with
  | Var m =>
    rw [stepOf_var, substShift_var]
    simp only [bodyBreak]
    by_cases h1 : 1 ≤ m ∧ m < innerCtx.length
    · have hcond : (decide (1 ≤ m) && decide (m < innerCtx.length)) = true := by
        simp [h1.1, h1.2]
      have hne_k : m ≠ innerCtx.length := by omega
      rw [ite_eq_right hne_k, ite_eq_left hcond]
      constructor
      · intro h; split at h <;> cases h
      · intro h
        split at h
        · rename_i hdiff
          simp only [bne_iff_ne] at hdiff
          rw [getTyp_var, List.getElem?_append_left h1.2] at hsub
          rw [getTyp_var, List.getElem?_append_left (by omega), ← hsub]
          exact hdiff
        · cases h
    · have hcond : (decide (1 ≤ m) && decide (m < innerCtx.length)) ≠ true := by
        intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
      rw [ite_eq_right hcond]
      by_cases h2 : m = innerCtx.length ∧ innerCtx.length ≥ 1
      · have hcond2 : ((m == innerCtx.length) && decide (innerCtx.length ≥ 1)) = true := by
          simp [h2.1, h2.2]
        rw [ite_eq_left h2.1, ite_eq_left hcond2]
        rw [getTyp_var, h2.1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hsub
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsub
        subst hsub
        have hsb := shiftBreak_sound (extCtx := innerCtx ++ ctx) (ctx0 := ctx) (sCtx := [])
          (k := innerCtx.length) he2
        simpa using hsb
      · have hcond2 : ((m == innerCtx.length) && decide (innerCtx.length ≥ 1)) ≠ true := by
          intro hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; exact h2 hc
        rw [ite_eq_right hcond2]
        constructor <;> (intro h; cases h)
  | EBool _ =>
    constructor <;> (intro h; cases h)
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some hsub
    have hcons : getTyp ((t :: innerCtx) ++ A :: ctx) body = some U := hu
    obtain ⟨ihIll, ihWrong⟩ := ih hcons
    rw [stepOf_abs, substShift_abs, getTyp_abs]
    simp only [List.length_cons, List.cons_append] at ihIll ihWrong
    constructor
    · intro h
      simp only [bodyBreak] at h
      rw [ihIll h]; rfl
    · intro h heq
      simp only [bodyBreak] at h
      cases h' : getTyp (t :: (innerCtx ++ ctx))
          (substShift (innerCtx.length + 1) (stepOf e2) (stepOf body)) with
      | none => simp [h'] at heq
      | some U' =>
        rw [h'] at heq
        simp only [Option.map_some, Option.some.injEq, TFun.injEq] at heq
        exact ihWrong h (by rw [h', heq.2])
  | App f a ih1 ih2 =>
    by_cases hf_abs : ∃ t b, f = Abs t b
    · obtain ⟨t, b, rfl⟩ := hf_abs
      constructor <;> (intro h; simp [bodyBreak] at h)
    · have hnon : ∀ t b, f ≠ Abs t b := fun t b heq => hf_abs ⟨t, b, heq⟩
      obtain ⟨C, hf, ha⟩ := getTyp_app_some hsub
      obtain ⟨ih1Ill, ih1Wrong⟩ := ih1 hf
      obtain ⟨ih2Ill, ih2Wrong⟩ := ih2 ha
      rw [stepOf_app_nonabs hnon, substShift_app, bodyBreak_app_nonabs hnon, getTyp_app]
      constructor
      · intro h
        split at h
        · rename_i hor
          simp only [Bool.or_eq_true, beq_iff_eq] at hor
          rcases hor with h1 | h2
          · rw [ih1Ill h1]; rfl
          · rw [ih2Ill h2, appT_none_right]
        · split at h
          · rename_i hnvba
            simp only [Bool.and_eq_true, bne_iff_ne] at hnvba
            obtain ⟨hnvf, hbane⟩ := hnvba
            have hnvf' : noVars (stepOf f) = true := noVars_stepOf hnvf
            have hf' : getTyp (innerCtx ++ ctx)
                (substShift innerCtx.length (stepOf e2) (stepOf f)) = some (TFun C T) := by
              rw [substShift_noVars hnvf',
                  getTyp_noVars hnvf' (innerCtx ++ ctx) (innerCtx ++ A :: ctx)]
              exact getTyp_stepOf_noVars hnvf hf
            have ha' : getTyp (innerCtx ++ ctx)
                (substShift innerCtx.length (stepOf e2) (stepOf a)) ≠ some C := by
              cases hba : bodyBreak ctx e2 innerCtx a with
              | none => exact absurd hba hbane
              | wrongType => exact ih2Wrong hba
              | illTyped => rw [ih2Ill hba]; simp
            rw [hf']
            cases hga : getTyp (innerCtx ++ ctx)
                (substShift innerCtx.length (stepOf e2) (stepOf a)) with
            | none => rfl
            | some D =>
              simp only [appT]
              split
              · rename_i heq; subst heq; exact absurd hga ha'
              · rfl
          · split at h
            · rename_i hvar
              cases f with
              | Var m =>
                simp only [bodyVarTBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvar
                obtain ⟨⟨hm1, hmlt⟩, htb⟩ := hvar
                rw [stepOf_var, substShift_var, ite_eq_right (by omega), getTyp_var,
                    List.getElem?_append_left (by omega), htb]
                rfl
              | EBool _ => simp [bodyVarTBool] at hvar
              | Abs _ _ => simp [bodyVarTBool] at hvar
              | App _ _ => simp [bodyVarTBool] at hvar
            · split at h <;> cases h
      · intro h heq
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · rename_i hnvbf
                simp only [Bool.and_eq_true, bne_iff_ne] at hnvbf
                obtain ⟨hnva, hbfne⟩ := hnvbf
                have hnva' : noVars (stepOf a) = true := noVars_stepOf hnva
                have ha' : getTyp (innerCtx ++ ctx)
                    (substShift innerCtx.length (stepOf e2) (stepOf a)) = some C := by
                  rw [substShift_noVars hnva',
                      getTyp_noVars hnva' (innerCtx ++ ctx) (innerCtx ++ A :: ctx)]
                  exact getTyp_stepOf_noVars hnva ha
                have hf' : getTyp (innerCtx ++ ctx)
                    (substShift innerCtx.length (stepOf e2) (stepOf f)) ≠ some (TFun C T) := by
                  cases hbf : bodyBreak ctx e2 innerCtx f with
                  | none => exact absurd hbf hbfne
                  | wrongType => exact ih1Wrong hbf
                  | illTyped => rw [ih1Ill hbf]; simp
                rw [← getTyp_app] at heq
                obtain ⟨C', hfEq, haEq⟩ := getTyp_app_some heq
                rw [ha'] at haEq
                injection haEq with hCC
                subst hCC
                exact hf' hfEq
              · cases h

theorem shiftSpineChanges_sound {extCtx ctx0 sCtx : Ctx} {k n : Nat} {e : Expr} {T : Typ}
    (ht : getTyp (sCtx ++ ctx0) e = some T)
    (hs : shiftSpineChanges extCtx k n sCtx e = true) :
    ∃ T', getTyp (sCtx ++ extCtx) (Sb_shift_var_all.shift (k : Int) (stepOf e)) = some T' ∧
      typesDifferAt n (k + sCtx.length) T' T := by
  induction e generalizing sCtx T with
  | EBool _ => simp [shiftSpineChanges] at hs
  | App _ _ => simp [shiftSpineChanges] at hs
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    simp only [shiftSpineChanges] at hs
    obtain ⟨U', hU', hdiff⟩ := ih hu hs
    rw [stepOf_abs]
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, getTyp_abs]
    rw [Sb_shiftGo_cutoff (k : Int) (1 + 0) 0]
    simp only [Sb_shift_var_all.shift, List.cons_append] at hU'
    rw [hU']
    refine ⟨TFun t U', rfl, ?_⟩
    simp only [List.length_cons] at hdiff
    have hlen : k + (sCtx.length + 1) = (k + sCtx.length) + 1 := by omega
    rw [hlen] at hdiff
    exact typesDifferAt_abs hdiff
  | Var j =>
    simp only [shiftSpineChanges] at hs
    split at hs
    · rename_i hj
      cases hnew : (sCtx ++ extCtx)[j + k]? with
      | none => simp [hnew] at hs
      | some tNew =>
        cases hold : sCtx[j]? with
        | none => simp [hnew, hold] at hs
        | some tOld =>
          simp only [hnew, hold] at hs
          rw [getTyp_var, List.getElem?_append_left hj, hold] at ht
          injection ht with hT; subst hT
          rw [stepOf_var]
          simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, getTyp_var]
          have hidx : ((j : Int) + (k : Int)).toNat = j + k := by omega
          rw [hidx, hnew]
          refine ⟨tNew, rfl, ?_⟩
          unfold typesDifferAt
          split at hs
          · rename_i hle
            rw [ite_eq_left hle]
            exact bne_iff_ne.mp hs
          · rename_i hgt
            rw [ite_eq_right hgt]
            exact bne_iff_ne.mp hs
    · simp at hs

theorem spineCodomainChanges_sound {ctx innerCtx : Ctx} {e2 sub : Expr} {n : Nat} {A T : Typ}
    (he2 : getTyp ctx e2 = some A)
    (hsub : getTyp (innerCtx ++ A :: ctx) sub = some T)
    (hs : spineCodomainChanges ctx e2 n innerCtx sub = true) :
    ∃ T', getTyp (innerCtx ++ ctx) (substShift innerCtx.length (stepOf e2) (stepOf sub)) = some T' ∧
      typesDifferAt n innerCtx.length T' T := by
  induction sub generalizing innerCtx T with
  | EBool _ => simp [spineCodomainChanges] at hs
  | App _ _ => simp [spineCodomainChanges] at hs
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some hsub
    simp only [spineCodomainChanges] at hs
    obtain ⟨U', hU', hdiff⟩ := ih hu hs
    rw [stepOf_abs, substShift_abs, getTyp_abs]
    simp only [List.length_cons, List.cons_append] at hU' hdiff
    rw [hU']
    exact ⟨TFun t U', rfl, typesDifferAt_abs hdiff⟩
  | Var m =>
    rw [stepOf_var, substShift_var]
    simp only [spineCodomainChanges] at hs
    by_cases h1 : 1 ≤ m ∧ m < innerCtx.length
    · have hcond : (decide (1 ≤ m) && decide (m < innerCtx.length)) = true := by
        simp [h1.1, h1.2]
      rw [ite_eq_left hcond] at hs
      rw [ite_eq_right (by omega)]
      cases hnew : innerCtx[m - 1]? with
      | none => simp [hnew] at hs
      | some tNew =>
        cases hold : innerCtx[m]? with
        | none => simp [hnew, hold] at hs
        | some tOld =>
          simp only [hnew, hold] at hs
          rw [getTyp_var, List.getElem?_append_left h1.2, hold] at hsub
          injection hsub with hT; subst hT
          rw [getTyp_var, List.getElem?_append_left (by omega), hnew]
          refine ⟨tNew, rfl, ?_⟩
          unfold typesDifferAt
          split at hs
          · rename_i hle
            rw [ite_eq_left hle]
            exact bne_iff_ne.mp hs
          · rename_i hgt
            rw [ite_eq_right hgt]
            exact bne_iff_ne.mp hs
    · have hcond : (decide (1 ≤ m) && decide (m < innerCtx.length)) ≠ true := by
        intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
      rw [ite_eq_right hcond] at hs
      split at hs
      · rename_i h2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        rw [ite_eq_left h2.1]
        rw [getTyp_var, h2.1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hsub
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsub
        subst hsub
        obtain ⟨T', hT', hdiff⟩ := shiftSpineChanges_sound (extCtx := innerCtx ++ ctx)
          (ctx0 := ctx) (sCtx := []) he2 hs
        simp only [List.nil_append, List.length_nil, Nat.add_zero] at hT' hdiff
        exact ⟨T', hT', hdiff⟩
      · simp at hs

theorem exprBreak_sound {ctx : Ctx} {n : Nat} {e : Expr} {T R : Typ}
    (ht : getTyp ctx e = some T)
    (hr : stripArrows n T = some R) :
    (exprBreak ctx n e ≠ .none → Sb_shift_var_all.pstep e = some (stepOf e)) ∧
    (exprBreak ctx n e = .illTyped → getTyp ctx (stepOf e) = none) ∧
    (exprBreak ctx n e = .wrongType → (getTyp ctx (stepOf e)).bind (stripArrows n) ≠ some R) := by
  induction e generalizing ctx n T R with
  | Var _ => refine ⟨by simp [exprBreak], by simp [exprBreak], by simp [exprBreak]⟩
  | EBool _ => refine ⟨by simp [exprBreak], by simp [exprBreak], by simp [exprBreak]⟩
  | Abs t body ih =>
    obtain ⟨U, rfl, hu⟩ := getTyp_abs_some ht
    cases n with
    | succ n => refine ⟨by simp [exprBreak], by simp [exprBreak], by simp [exprBreak]⟩
    | zero =>
      simp only [stripArrows, Option.some.injEq] at hr
      subst hr
      obtain ⟨ihStep, ihIll, ihWrong⟩ := ih hu (n := 0) (R := U) rfl
      refine ⟨?_, ?_, ?_⟩
      · intro h
        simp only [exprBreak, beq_self_eq_true, ↓reduceIte] at h
        rw [stepOf_abs]
        simp only [Sb_shift_var_all.pstep, Option.bind_eq_bind, ihStep h]
        rfl
      · intro h
        simp only [exprBreak, beq_self_eq_true, ↓reduceIte] at h
        rw [stepOf_abs, getTyp_abs, ihIll h]
        rfl
      · intro h heq
        simp only [exprBreak, beq_self_eq_true, ↓reduceIte] at h
        rw [stepOf_abs, getTyp_abs] at heq
        cases h' : getTyp (t :: ctx) (stepOf body) with
        | none => simp [h'] at heq
        | some U' =>
          rw [h'] at heq
          simp only [Option.map_some, Option.bind_some, stripArrows, Option.some.injEq,
                     TFun.injEq] at heq
          exact ihWrong h (by simp [h', stripArrows, heq.2])
  | App f a ih1 ih2 =>
    obtain ⟨A, hf, ha⟩ := getTyp_app_some ht
    by_cases hf_abs : ∃ t e1, f = Abs t e1
    · obtain ⟨t, e1, rfl⟩ := hf_abs
      obtain ⟨U, hfun, he1⟩ := getTyp_abs_some hf
      injection hfun with htA hUT
      subst htA; subst hUT
      obtain ⟨hBodyIll, hBodyWrong⟩ := bodyBreak_sound (innerCtx := []) ha he1
      simp only [List.nil_append, List.length_nil, substShift_zero] at hBodyIll hBodyWrong
      refine ⟨?_, ?_, ?_⟩
      · intro _
        rfl
      · intro h
        simp only [exprBreak] at h
        split at h
        · rename_i hill
          exact hBodyIll (beq_iff_eq.mp hill)
        · split at h <;> cases h
      · intro h heq
        simp only [exprBreak] at h
        split at h
        · cases h
        · split at h
          · rename_i hor
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hor
            rcases hor with ⟨rfl, hwrong⟩ | hspine
            · simp only [stripArrows, Option.some.injEq] at hr
              subst hr
              rw [stepOf_app_abs] at heq
              cases h' : getTyp ctx (Sb_shift_var_all.substTop (stepOf a) (stepOf e1)) with
              | none => simp [h'] at heq
              | some T' =>
                rw [h'] at heq
                simp only [Option.bind_some, stripArrows, Option.some.injEq] at heq
                subst heq
                exact hBodyWrong hwrong h'
            · obtain ⟨T', hT', hdiff⟩ :=
                spineCodomainChanges_sound (innerCtx := []) ha he1 hspine
              simp only [List.nil_append, List.length_nil, substShift_zero] at hT' hdiff
              rw [stepOf_app_abs, hT'] at heq
              simp only [Option.bind_some] at heq
              rw [← hr] at heq
              exact typesDifferAt_zero hdiff heq
          · cases h
    · have hnon : ∀ t b, f ≠ Abs t b := fun t b heq => hf_abs ⟨t, b, heq⟩
      have hr1 : stripArrows (n + 1) (TFun A T) = some R := hr
      obtain ⟨ih1Step, ih1Ill, ih1Wrong⟩ := ih1 hf hr1
      obtain ⟨ih10Step, ih10Ill, ih10Wrong⟩ := ih1 hf (n := 0) (R := TFun A T) rfl
      obtain ⟨ih2Step, ih2Ill, ih2Wrong⟩ := ih2 ha (n := 0) (R := A) rfl
      rw [exprBreak_app_nonabs hnon]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        split at h
        · rename_i hor
          simp only [Bool.or_eq_true, beq_iff_eq] at hor
          rcases hor with h1 | h2
          · exact pstep_app_nonabs_some_left hnon (ih1Step (by simp [h1]))
          · exact pstep_app_nonabs_some_right hnon (ih2Step (by simp [h2]))
        · split at h
          · rename_i hnv
            simp only [Bool.and_eq_true, bne_iff_ne] at hnv
            exact pstep_app_nonabs_some_right hnon (ih2Step hnv.2)
          · split at h
            · rename_i hbf
              exact pstep_app_nonabs_some_left hnon (ih1Step (by simp [beq_iff_eq.mp hbf]))
            · split at h
              · rename_i hnva
                simp only [Bool.and_eq_true, bne_iff_ne] at hnva
                exact pstep_app_nonabs_some_left hnon (ih10Step hnva.2)
              · exact absurd rfl h
      · intro h
        rw [stepOf_app_nonabs hnon, getTyp_app]
        split at h
        · rename_i hor
          simp only [Bool.or_eq_true, beq_iff_eq] at hor
          rcases hor with h1 | h2
          · rw [ih1Ill h1]; rfl
          · rw [ih2Ill h2, appT_none_right]
        · split at h
          · rename_i hnv
            simp only [Bool.and_eq_true, bne_iff_ne] at hnv
            obtain ⟨hnvf, hbane⟩ := hnv
            rw [getTyp_stepOf_noVars hnvf hf]
            have ha' : getTyp ctx (stepOf a) ≠ some A := by
              cases hba : exprBreak ctx 0 a with
              | none => exact absurd hba hbane
              | illTyped => rw [ih2Ill hba]; simp
              | wrongType =>
                intro heq
                exact ih2Wrong hba (by simp [heq, stripArrows])
            cases hga : getTyp ctx (stepOf a) with
            | none => rfl
            | some C =>
              simp only [appT]
              split
              · rename_i heq; subst heq; exact absurd hga ha'
              · rfl
          · split at h
            · cases h
            · split at h <;> cases h
      · intro h heq
        rw [stepOf_app_nonabs hnon] at heq
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · rename_i hbf
              cases hga : getTyp ctx (App (stepOf f) (stepOf a)) with
              | none => simp [hga] at heq
              | some T' =>
                rw [hga] at heq
                simp only [Option.bind_some] at heq
                obtain ⟨A', hf', _⟩ := getTyp_app_some hga
                exact ih1Wrong (beq_iff_eq.mp hbf) (by simp [hf', stripArrows, heq])
            · split at h
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                obtain ⟨⟨rfl, hnva⟩, hbf0⟩ := hcond
                simp only [stripArrows, Option.some.injEq] at hr
                subst hr
                cases hga : getTyp ctx (App (stepOf f) (stepOf a)) with
                | none => simp [hga] at heq
                | some T' =>
                  rw [hga] at heq
                  simp only [Option.bind_some, stripArrows, Option.some.injEq] at heq
                  subst heq
                  obtain ⟨A', hf', ha'⟩ := getTyp_app_some hga
                  rw [getTyp_stepOf_noVars hnva ha] at ha'
                  injection ha' with hAA
                  subst hAA
                  cases h0 : exprBreak ctx 0 f with
                  | none => exact absurd h0 hbf0
                  | illTyped => rw [ih10Ill h0] at hf'; cases hf'
                  | wrongType => exact ih10Wrong h0 (by simp [hf', stripArrows])
              · cases h

/-- **Bug soundness (BS)**: every well-typed closed term satisfying `member` violates
`prop_SinglePreserve` under `Sb_shift_var_all`. -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have hne : exprBreak [] 0 x.e ≠ .none := by
    simpa [member, bne_iff_ne] using hm
  obtain ⟨hStep, hIll, hWrong⟩ := exprBreak_sound (ctx := []) (n := 0) (R := T) hT rfl
  have hps : Sb_shift_var_all.pstep x.e = some (stepOf x.e) := hStep hne
  have hbad : getTyp [] (stepOf x.e) ≠ some T := by
    cases hb : exprBreak [] 0 x.e with
    | none => exact absurd hb hne
    | illTyped => rw [hIll hb]; simp
    | wrongType =>
      intro heq
      exact hWrong hb (by simp [heq, stripArrows])
  intro hP
  unfold P Holds SpecSb_shift_var_all.prop_SinglePreserve at hP
  rw [hT, hps] at hP
  have hmtc : mtypeCheck (some (stepOf x.e)) T = true := by
    cases h : mtypeCheck (some (stepOf x.e)) T with
    | true => rfl
    | false => exact absurd (congrArg some h) hP
  exact hbad (mtypeCheck_eq_true_iff.mp hmtc (stepOf x.e) rfl)

/-- `b` is non-vacuous: minimal size-6 witness with `Valid ∧ member`. -/
example :
    let w : Input := ⟨App (Abs TBool (Abs TBool (Abs (TFun TBool TBool) (Var 1)))) (EBool true)⟩
    Valid w ∧ member w = true := by
  dsimp only [Valid]
  decide

/-! ## 3. Fix Correctness (FC) -/

/-- **Fix correctness (FC)**: `Sf` satisfies `prop_SinglePreserve` on every valid member input. -/
theorem fix_correct (x : Input) (_hv : Valid x) (_hm : member x = true) : Pf x :=
  SpecSf.prop_SinglePreserve_holds x.e

/-! ## 4. Fix Soundness (FS) — Refuted -/

/-- Minimal size-6 witness refuting FS (and serving as the collateral witness in `F ∖ B`).
Under two `TBool` binders, `Var 1` is erroneously decremented to `Var 0`, changing the output
while keeping its type `TBool → TBool → TBool`. -/
def wFS : Input :=
  ⟨App (Abs TBool (Abs TBool (Abs TBool (Var 1)))) (EBool true)⟩

/-- **Fix soundness (FS) is refuted**: `wFS` is valid with `member wFS = false`, yet
`Sb_shift_var_all.pstep` and `Sf.pstep` return different terms. -/
theorem fix_sound_refuted :
    ∃ x : Input, Valid x ∧ member x = false ∧
      Sb_shift_var_all.pstep x.e ≠ Sf.pstep x.e := by
  refine ⟨wFS, ?_⟩
  dsimp only [Valid]
  decide

/-! ## 5. FS Quantification -/

/-! ### 5.1. Projection `α` and factoring lemma; impossibility of a projection on `¬b` -/

/-- Type projection of an optional step output. -/
def alpha (o : Option Expr) : Option (Option Typ) :=
  o.map (getTyp [])

theorem mtypeCheck_eq_of_alpha_eq {o1 o2 : Option Expr} {T : Typ}
    (h : alpha o1 = alpha o2) :
    mtypeCheck o1 T = mtypeCheck o2 T := by
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some _ => simp [alpha] at h
  | some e1 =>
    cases o2 with
    | none => simp [alpha] at h
    | some e2 =>
      simp only [alpha, Option.map_some, Option.some.injEq] at h
      simp only [mtypeCheck, typeCheck, h]

/-- Factoring lemma: `P` reads the output of `pstep` only through `alpha`. -/
theorem P_iff_Pf_of_alpha_eq {x : Input}
    (h : alpha (Sb_shift_var_all.pstep x.e) = alpha (Sf.pstep x.e)) :
    P x ↔ Pf x := by
  unfold P Pf Holds SpecSb_shift_var_all.prop_SinglePreserve SpecSf.prop_SinglePreserve
  cases mt x.e with
  | none => rfl
  | some T => simp only [mtypeCheck_eq_of_alpha_eq h]

/-- Minimal size-8 witness for predicate incompleteness (`B ∖ b`).
Inside `e1`, `App (Var 1) (Var 0)` becomes the ill-typed self-application `App (Var 0) (Var 0)`
under `innerCtx = [B→B, (B→B)→B]`, where neither side is `noVars` and `innerCtx[0] ≠ TBool`. -/
def wIncomp : Input :=
  ⟨App
    (Abs TBool
      (Abs (TFun (TFun TBool TBool) TBool)
        (Abs (TFun TBool TBool) (App (Var 1) (Var 0)))))
    (EBool true)⟩

/-- `B ∖ b` is non-empty: `wIncomp` is valid, missed by `b`, fails `P`, and changes `alpha`. -/
theorem incompleteness_witness :
    Valid wIncomp ∧ member wIncomp = false ∧ ¬ P wIncomp ∧
      Sb_shift_var_all.pstep wIncomp.e ≠ Sf.pstep wIncomp.e ∧
      alpha (Sb_shift_var_all.pstep wIncomp.e) ≠ alpha (Sf.pstep wIncomp.e) := by
  dsimp only [Valid, P, Holds]
  decide

/-- `F ∖ B` is non-empty: `wFS` is valid, missed by `b`, satisfies `P` (same `alpha`), yet
changes the output term (type-preserving collateral change). -/
theorem collateral_witness :
    Valid wFS ∧ member wFS = false ∧ P wFS ∧
      Sb_shift_var_all.pstep wFS.e ≠ Sf.pstep wFS.e ∧
      alpha (Sb_shift_var_all.pstep wFS.e) = alpha (Sf.pstep wFS.e) := by
  dsimp only [Valid, P, Holds]
  decide

/-- No projection `α` through which `P` factors can equate `Sb` and `Sf` on all of `¬b`. -/
theorem no_projection_on_not_b {γ : Type} (α : Option Expr → γ)
    (hfac : ∀ x, Valid x → α (Sb_shift_var_all.pstep x.e) = α (Sf.pstep x.e) → (P x ↔ Pf x)) :
    ¬ ∀ x, Valid x → member x = false → α (Sb_shift_var_all.pstep x.e) = α (Sf.pstep x.e) := by
  intro hall
  obtain ⟨hv, hmb, hnp, _, _⟩ := incompleteness_witness
  have hpf : Pf wIncomp := by dsimp only [Pf, Holds]; decide
  exact hnp ((hfac wIncomp hv (hall wIncomp hv hmb)).mpr hpf)

/-! ### 5.2. Impossibility of a refinement `Sf x = r (Sb x)` -/

/-- A valid term whose buggy output collides with `wFS`'s buggy output (`Var 0` vs `Var 1`
clamped to `Var 0`), while `Sf` keeps them distinct. -/
def wSameSb : Input :=
  ⟨App (Abs TBool (Abs TBool (Abs TBool (Var 0)))) (EBool true)⟩

/-- No function `r` recovers `Sf.pstep` from `Sb_shift_var_all.pstep` on all valid inputs. -/
theorem no_refinement :
    ¬ ∃ r : Option Expr → Option Expr,
      ∀ x : Input, Valid x → Sf.pstep x.e = r (Sb_shift_var_all.pstep x.e) := by
  rintro ⟨r, hr⟩
  have h1 : Valid wFS := by dsimp only [Valid]; decide
  have h2 : Valid wSameSb := by dsimp only [Valid]; decide
  have hsb : Sb_shift_var_all.pstep wFS.e = Sb_shift_var_all.pstep wSameSb.e := by decide
  have hsf : Sf.pstep wFS.e ≠ Sf.pstep wSameSb.e := by decide
  exact hsf (by rw [hr wFS h1, hr wSameSb h2, hsb])

/-! ### 5.3. Exact pure structural footprint of `substTop`, and sufficient condition for `pstep` -/

/-- True when every `Var j` occurring under `d'` additional binders satisfies `d + d' ≤ j`
(at `d = 0`, `e` contains no bound variables). -/
def noBoundVars (d : Nat) : Expr → Bool
  | Var j => decide (d ≤ j)
  | EBool _ => true
  | Abs _ body => noBoundVars (d + 1) body
  | App f a => noBoundVars d f && noBoundVars d a

/-- Pure structural predicate characterizing `Sb_shift_var_all.substTop s e = Sf.substTop s e`
(generalized to binder depth `k`). -/
def substTopAgree (k : Nat) (s : Expr) : Expr → Bool
  | Var m =>
    if m == k then (k == 0) || noBoundVars 0 s
    else (m == 0) || decide (k ≤ m)
  | EBool _ => true
  | Abs _ body => substTopAgree (k + 1) s body
  | App f a => substTopAgree k s f && substTopAgree k s a

theorem Sf_shiftGo_zero (c : Int) (e : Expr) : Sf.shiftGo 0 c e = e := by
  induction e generalizing c with
  | Var n =>
    simp only [Sf.shiftGo]
    split <;> simp
  | EBool _ => rfl
  | Abs t body ih => simp only [Sf.shiftGo, ih (1 + c)]
  | App f a ih1 ih2 => simp only [Sf.shiftGo, ih1 c, ih2 c]

theorem Sf_shiftGo_nat_add (a b c : Nat) (e : Expr) :
    Sf.shiftGo (a : Int) (c : Int) (Sf.shiftGo (b : Int) (c : Int) e) =
      Sf.shiftGo ((a + b : Nat) : Int) (c : Int) e := by
  induction e generalizing c with
  | Var n =>
    simp only [Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      simp only [Sf.shiftGo, Int.toNat_natCast, hlt, ↓reduceIte]
    · rename_i hge
      have hge' : ¬ ((n : Int) + (b : Int)).toNat < c := by omega
      simp only [Sf.shiftGo, Int.toNat_natCast, hge', ↓reduceIte]
      congr 1; omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [Sf.shiftGo]
    have hc : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hc, ih (c + 1)]
  | App f a' ih1 ih2 =>
    simp only [Sf.shiftGo, ih1 c, ih2 c]

theorem Sf_shiftGo_neg1_succ (k c : Nat) (e : Expr) :
    Sf.shiftGo (-1) ((k + c : Nat) : Int) (Sf.shiftGo ((k + 1 : Nat) : Int) (c : Int) e) =
      Sf.shiftGo (k : Int) (c : Int) e := by
  induction e generalizing c with
  | Var n =>
    simp only [Sf.shiftGo, Int.toNat_natCast]
    split
    · rename_i hlt
      have hlt' : n < k + c := by omega
      simp only [Sf.shiftGo, Int.toNat_natCast, hlt', ↓reduceIte]
    · rename_i hge
      have hge' : ¬ ((n : Int) + ((k + 1 : Nat) : Int)).toNat < k + c := by omega
      simp only [Sf.shiftGo, Int.toNat_natCast, hge', ↓reduceIte]
      congr 1; omega
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [Sf.shiftGo]
    have hc1 : 1 + ((k + c : Nat) : Int) = ((k + (c + 1) : Nat) : Int) := by omega
    have hc2 : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hc1, hc2, ih (c + 1)]
  | App f a ih1 ih2 =>
    simp only [Sf.shiftGo, ih1 c, ih2 c]

/-- Correct `substTop` generalized to binder depth `k`. -/
def substShiftF (k : Nat) (s e : Expr) : Expr :=
  Sf.shiftGo (-1) (k : Int)
    (Sf.subst k (Sf.shiftGo ((k + 1 : Nat) : Int) 0 s) e)

theorem substShiftF_zero (s e : Expr) : substShiftF 0 s e = Sf.substTop s e := rfl

theorem substShiftF_var (k : Nat) (s : Expr) (m : Nat) :
    substShiftF k s (Var m) =
      if m = k then Sf.shiftGo (k : Int) 0 s
      else if m < k then Var m else Var (m - 1) := by
  unfold substShiftF
  simp only [Sf.subst]
  split
  · have h := Sf_shiftGo_neg1_succ k 0 s
    simpa using h
  · simp only [Sf.shiftGo, Int.toNat_natCast]
    split
    · rfl
    · congr 1; omega

theorem substShiftF_abs (k : Nat) (s : Expr) (t : Typ) (body : Expr) :
    substShiftF k s (Abs t body) = Abs t (substShiftF (k + 1) s body) := by
  unfold substShiftF
  simp only [Sf.subst, Sf.shiftGo]
  have hc : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
  have hsh : Sf.shift 1 (Sf.shiftGo ((k + 1 : Nat) : Int) 0 s) =
      Sf.shiftGo ((k + 2 : Nat) : Int) 0 s := by
    have h := Sf_shiftGo_nat_add 1 (k + 1) 0 s
    have h1 : (1 + (k + 1) : Nat) = k + 2 := by omega
    simpa [Sf.shift, h1] using h
  rw [hc, hsh]

theorem substShiftF_app (k : Nat) (s f a : Expr) :
    substShiftF k s (App f a) = App (substShiftF k s f) (substShiftF k s a) := rfl

theorem Sb_shift_eq_Sf_shiftGo_iff {k : Nat} (hk : 1 ≤ k) (c : Nat) (s : Expr) :
    Sb_shift_var_all.shift (k : Int) s = Sf.shiftGo (k : Int) (c : Int) s ↔
      noBoundVars c s = true := by
  induction s generalizing c with
  | Var j =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, Sf.shiftGo,
               Int.toNat_natCast, noBoundVars, decide_eq_true_eq]
    split
    · rename_i hlt
      constructor
      · intro heq; injection heq with h; omega
      · intro hle; omega
    · rename_i hge
      constructor
      · intro _; omega
      · intro _; rfl
  | EBool _ => simp [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, Sf.shiftGo, noBoundVars]
  | Abs t body ih =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, Sf.shiftGo, noBoundVars,
               Abs.injEq, true_and]
    rw [Sb_shiftGo_cutoff (k : Int) (1 + 0) 0]
    have hc : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hc]
    exact ih (c + 1)
  | App f a ih1 ih2 =>
    simp only [Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, Sf.shiftGo, noBoundVars,
               App.injEq, Bool.and_eq_true]
    exact and_congr (ih1 c) (ih2 c)

theorem substShift_eq_substShiftF_iff (k : Nat) (s e : Expr) :
    substShift k s e = substShiftF k s e ↔ substTopAgree k s e = true := by
  induction e generalizing k with
  | Var m =>
    rw [substShift_var, substShiftF_var]
    simp only [substTopAgree]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte, beq_self_eq_true]
      cases m with
      | zero =>
        simp [Sb_shift_zero, Sf_shiftGo_zero]
      | succ k' =>
        have hnz : (k' + 1 == 0) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero k')
        rw [hnz, Bool.false_or]
        exact Sb_shift_eq_Sf_shiftGo_iff (by omega) 0 s
    · have hbeq : (m == k) = false := beq_eq_false_iff_ne.mpr hmk
      rw [ite_eq_right hmk, ite_eq_right hmk, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      split
      · rename_i hlt
        constructor
        · intro heq; injection heq with h; left; omega
        · rintro (rfl | hle)
          · rfl
          · omega
      · rename_i hge
        constructor
        · intro _; right; omega
        · intro _; rfl
  | EBool _ => simp [substShift, substShiftF, Sb_shift_var_all.subst, Sf.subst,
                     Sb_shift_var_all.shift, Sb_shift_var_all.shiftGo, Sf.shiftGo, substTopAgree]
  | Abs t body ih =>
    rw [substShift_abs, substShiftF_abs]
    simp only [substTopAgree, Abs.injEq, true_and]
    exact ih (k + 1)
  | App f a ih1 ih2 =>
    rw [substShift_app, substShiftF_app]
    simp only [substTopAgree, App.injEq, Bool.and_eq_true]
    exact and_congr (ih1 k) (ih2 k)

/-- Exact pure structural characterization of when buggy and fixed `substTop` agree. -/
theorem Sb_substTop_eq_Sf_substTop_iff (s e : Expr) :
    Sb_shift_var_all.substTop s e = Sf.substTop s e ↔ substTopAgree 0 s e = true :=
  substShift_eq_substShiftF_iff 0 s e

theorem Sb_pstep_eq_none_of_isNF {e : Expr} (h : Sf.isNF e = true) :
    Sb_shift_var_all.pstep e = none := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ body ih =>
    simp only [Sf.isNF] at h
    simp [Sb_shift_var_all.pstep, ih h]
  | App f a ih1 ih2 =>
    cases f with
    | Abs _ _ => simp [Sf.isNF] at h
    | Var _ =>
      simp only [Sf.isNF, Bool.and_eq_true] at h
      simp [Sb_shift_var_all.pstep, ih2 h.2]
    | EBool _ =>
      simp only [Sf.isNF, Bool.and_eq_true] at h
      simp [Sb_shift_var_all.pstep, ih2 h.2]
    | App _ _ =>
      simp only [Sf.isNF, Bool.and_eq_true] at h
      simp [Sb_shift_var_all.pstep, ih1 h.1, ih2 h.2]

theorem Sf_pstep_eq_none_of_isNF {e : Expr} (h : Sf.isNF e = true) :
    Sf.pstep e = none := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ body ih =>
    simp only [Sf.isNF] at h
    simp [Sf.pstep, ih h]
  | App f a ih1 ih2 =>
    cases f with
    | Abs _ _ => simp [Sf.isNF] at h
    | Var _ =>
      simp only [Sf.isNF, Bool.and_eq_true] at h
      simp [Sf.pstep, ih2 h.2]
    | EBool _ =>
      simp only [Sf.isNF, Bool.and_eq_true] at h
      simp [Sf.pstep, ih2 h.2]
    | App _ _ =>
      simp only [Sf.isNF, Bool.and_eq_true] at h
      simp [Sf.pstep, ih1 h.1, ih2 h.2]

/-- On any redex with normal-form body and argument, `substTopAgree 0 e2 e1` is an exact
pure structural footprint for `pstep`. -/
theorem flat_redex_footprint {t : Typ} {e1 e2 : Expr}
    (h1 : Sf.isNF e1 = true) (h2 : Sf.isNF e2 = true) :
    Sb_shift_var_all.pstep (App (Abs t e1) e2) = Sf.pstep (App (Abs t e1) e2) ↔
      substTopAgree 0 e2 e1 = true := by
  simp only [Sb_shift_var_all.pstep, Sf.pstep, Sb_pstep_eq_none_of_isNF h1,
             Sb_pstep_eq_none_of_isNF h2, Sf_pstep_eq_none_of_isNF h1,
             Sf_pstep_eq_none_of_isNF h2, Sb_shift_var_all.fromMaybe, Sf.fromMaybe,
             Option.some.injEq]
  exact Sb_substTop_eq_Sf_substTop_iff e2 e1

/-- True when `e` contains any `Abs` node. -/
def hasAbs : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs _ _ => true
  | App f a => hasAbs f || hasAbs a

theorem isNF_of_not_hasAbs {e : Expr} (h : hasAbs e = false) : Sf.isNF e = true := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ _ => simp [hasAbs] at h
  | App f a ih1 ih2 =>
    simp only [hasAbs, Bool.or_eq_false_iff] at h
    cases f with
    | Abs _ _ => simp [hasAbs] at h
    | Var _ => simp [Sf.isNF, ih2 h.2]
    | EBool _ => simp [Sf.isNF, ih2 h.2]
    | App _ _ => simp [Sf.isNF, ih1 h.1, ih2 h.2]

theorem substTopAgree_zero_of_not_hasAbs {e : Expr} (h : hasAbs e = false) (s : Expr) :
    substTopAgree 0 s e = true := by
  induction e with
  | Var m =>
    simp only [substTopAgree]
    cases m <;> simp
  | EBool _ => rfl
  | Abs _ _ => simp [hasAbs] at h
  | App f a ih1 ih2 =>
    simp only [hasAbs, Bool.or_eq_false_iff] at h
    simp [substTopAgree, ih1 h.1, ih2 h.2]

/-- Pure structural sufficient condition guaranteeing `Sb_shift_var_all.pstep e = Sf.pstep e`
(no simulation of `pstep`). -/
def pstepSafe : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ body => pstepSafe body
  | App (Abs _ e1) e2 =>
    pstepSafe e1 && pstepSafe e2 &&
      ((Sf.isNF e1 && Sf.isNF e2 && substTopAgree 0 e2 e1) || !hasAbs e1)
  | App f a => pstepSafe f && pstepSafe a

theorem pstepSafe_sound {e : Expr} (h : pstepSafe e = true) :
    Sb_shift_var_all.pstep e = Sf.pstep e := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [pstepSafe] at h
    simp only [Sb_shift_var_all.pstep, Sf.pstep, ih h]
  | App f a ih1 ih2 =>
    cases f with
    | Abs t e1 =>
      simp only [pstepSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hs1, hs2⟩, hflat | hnoabs⟩ := h
      · obtain ⟨⟨hnf1, hnf2⟩, hagree⟩ := hflat
        exact (flat_redex_footprint hnf1 hnf2).mpr hagree
      · have hnf1 : Sf.isNF e1 = true := isNF_of_not_hasAbs hnoabs
        simp only [Sb_shift_var_all.pstep, Sf.pstep, Sb_pstep_eq_none_of_isNF hnf1,
                   Sf_pstep_eq_none_of_isNF hnf1, Sb_shift_var_all.fromMaybe, Sf.fromMaybe,
                   Option.some.injEq, ih2 hs2]
        exact (Sb_substTop_eq_Sf_substTop_iff _ e1).mpr
          (substTopAgree_zero_of_not_hasAbs hnoabs _)
    | Var _ =>
      simp only [pstepSafe, Bool.and_eq_true] at h
      simp only [Sb_shift_var_all.pstep, Sf.pstep, ih2 h.2]
      cases Sf.pstep a <;> rfl
    | EBool _ =>
      simp only [pstepSafe, Bool.and_eq_true] at h
      simp only [Sb_shift_var_all.pstep, Sf.pstep, ih2 h.2]
      cases Sf.pstep a <;> rfl
    | App _ _ =>
      simp only [pstepSafe, Bool.and_eq_true] at h
      simp only [Sb_shift_var_all.pstep, Sf.pstep, ih1 h.1, ih2 h.2]
      cases Sf.pstep _ <;> cases Sf.pstep a <;> rfl

/-! ### 5.4. Relationship between `b` and footprint `F`, plus nested-redex masking witnesses -/

/-- `b ⊆ F`: every valid input accepted by `member` changes output under the fix. -/
theorem Sb_ne_Sf_of_member {x : Input} (hv : Valid x) (hm : member x = true) :
    Sb_shift_var_all.pstep x.e ≠ Sf.pstep x.e := by
  intro heq
  have hnp : ¬ P x := bug_sound x hv hm
  have hpf : Pf x := fix_correct x hv hm
  exact hnp ((P_iff_Pf_of_alpha_eq (congrArg alpha heq)).mpr hpf)

/-- Dropped inner mutation: `wFS` sits in argument position of a constant abstraction, so the
inner mutated branch changes `wFS`, yet `Sb.pstep wDrop.e = Sf.pstep wDrop.e`. -/
def wDrop : Input :=
  ⟨App (Abs (TFun TBool (TFun TBool TBool)) (EBool true)) wFS.e⟩

theorem drop_witness :
    Valid wDrop ∧
      Sb_shift_var_all.pstep wFS.e ≠ Sf.pstep wFS.e ∧
      Sb_shift_var_all.pstep wDrop.e = Sf.pstep wDrop.e := by
  dsimp only [Valid]
  decide

/-- Canceled nested mutations: `wFS` decrements `Var 1` to `Var 0`, and the enclosing redex
uses the result under one `Abs` binder, erroneously shifting `Var 0` back up to `Var 1`. Both
inner and outer redexes hit the mutated branch, yet `Sb.pstep wCancel.e = Sf.pstep wCancel.e`. -/
def wCancel : Input :=
  ⟨App (Abs (TFun TBool (TFun TBool TBool)) (Abs TBool (Var 1))) wFS.e⟩

theorem cancellation_witness :
    Valid wCancel ∧
      Sb_shift_var_all.pstep wFS.e ≠ Sf.pstep wFS.e ∧
      substTopAgree 0 (Sf.fromMaybe wFS.e (Sf.pstep wFS.e)) (Abs TBool (Var 1)) = false ∧
      Sb_shift_var_all.pstep wCancel.e = Sf.pstep wCancel.e := by
  dsimp only [Valid]
  decide

end STLC.Claims.shift_var_all
