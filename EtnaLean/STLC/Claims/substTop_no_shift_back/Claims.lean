import EtnaLean.STLC.Claims.substTop_no_shift_back.BS
import EtnaLean.STLC.Lib.Sf
/-!
# STLC/substTop_no_shift_back: the three claims and FS quantification

S = `pstep x.e`; Sb = `Sb_substTop_no_shift_back.pstep` (`substTop` omits the final `shift (-1)`),
Sf = `Sf.pstep`. b = `member` (`Pred.lean`).

* **BS** (`bug_sound`, in `BS.lean`): **PROVED** unconditionally on all valid inputs, with zero
  dependence on `STLC.Lib.Sf`.
* **FC** (`fix_correct`): **PROVED**, via `SpecSf.prop_SinglePreserve_holds`.
* **FS** (`fix_sound_refuted`): **REFUTED** by a minimal size-6 collateral witness (`fsWitness`).
* **FS quantified**:
  - `P` factors through `alpha o := o.map (getTyp [])` (`single_factors`, `P_iff_Pf_of_alpha_eq`),
    but **no projection** through which `P` factors can agree on all of `¬b`
    (`no_projection_on_not_member`), because `b` is partial.
  - **No refinement** `Sf x = r (Sb x)` exists, not even on `¬b` (`no_refinement`).
  - For the semantic footprint `F = {x | Sb x ≠ Sf x}`: `b ⊆ F` (`footprint_b_in_F`), and
    `F ∖ b` splits into predicate incompleteness `B ∖ b` (`incompleteness_witness`, minimal size 7;
    `incompleteness_oob_witness`, size 8) and collateral changes `F ∖ B` (`collateral_witness`,
    minimal size 6, where `alpha (Sb x) = alpha (Sf x)`).
  - At the mutated helper `substTop`, `Sb.substTop s e = Sf.substTop s e` has an exact pure-input
    characterization (`Sb_substTop_eq_Sf_substTop_iff`).
  - For `pstep`, `allRedexesClosed` is a pure-input sound footprint on all terms
    (`allRedexesClosed_sound`) and is **exact** on non-nested-redex terms
    (`allRedexesClosed_exact_of_noNestedRedex`). On nested redexes, `drop_witness` and
    `cancel_witness` show that inner-redex variable dropping and nested-redex error cancellation
    prevent even a control-flow reachability predicate from being exact.
-/

namespace STLC.Claims.substTop_no_shift_back
open STLC Typ Expr STLC.SpecLib Etna

/-! ## Fix Correctness (FC) -/

/-- **FC**: on every valid input (in particular every member), the fixed code satisfies `Pf`. -/
theorem fix_correct (x : Input) (_hv : Valid x) (_hm : member x = true) : Pf x :=
  SpecSf.prop_SinglePreserve_holds x.e

/-! ## Non-vacuity of `b` -/

/-- Smallest valid witness for the `outermostInRedex` disjunct of `member` (size 5). -/
def outermostWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (Var 1)) (EBool true))⟩

/-- Smallest valid witness for the `typeShift` disjunct of `member` (size 6). -/
def typeShiftWitness : Input :=
  ⟨Abs (TFun TBool TBool) (Abs TBool (App (Abs TBool (Var 1)) (EBool true)))⟩

example : Valid outermostWitness ∧ outermostInRedex 0 false outermostWitness.e = true ∧
    member outermostWitness = true := by
  unfold Valid; decide

example : Valid typeShiftWitness ∧ outermostInRedex 0 false typeShiftWitness.e = false ∧
    typeShift [] typeShiftWitness.e = true ∧ member typeShiftWitness = true := by
  unfold Valid; decide

/-! ## Fix Soundness (FS): refuted -/

/-- Minimal valid FS counterexample (size 6): under two `TBool` binders, `Sb` returns `Var 1`
and `Sf` returns `Var 0`, both of type `TBool`. -/
def fsWitness : Input :=
  ⟨Abs TBool (Abs TBool (App (Abs TBool (Var 0)) (Var 0)))⟩

/-- **FS**: refuted by `fsWitness`. -/
theorem fix_sound_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧
    Sb_substTop_no_shift_back.pstep fsWitness.e ≠ Sf.pstep fsWitness.e := by
  unfold Valid; decide

/-! ## FS Quantification: projection `alpha`, factoring lemma, and impossibilities -/

/-- Output type projection: `none` for normal form, `some (getTyp [] e')` for stepped term. -/
def alpha (o : Option Expr) : Option (Option Typ) := o.map (getTyp [])

/-- Pure verdict function reading the output of `pstep` only through `alpha`. -/
def P1 : Option Typ → Option (Option Typ) → Option Bool
  | none, _ => none
  | some _, none => some true
  | some t, some (some t') => some (decide (t = t'))
  | some _, some none => some false

theorem mtypeCheck_eq_P1 (t : Typ) (o : Option Expr) :
    some (mtypeCheck o t) = P1 (some t) (alpha o) := by
  cases o with
  | none => rfl
  | some e' =>
    simp only [mtypeCheck, typeCheck, alpha, Option.map_some]
    cases getTyp [] e' <;> rfl

/-- **Factoring lemma**: `prop_SinglePreserve` reads `pstep`'s output only through `alpha`,
identically for `Sb` and `Sf`. -/
theorem single_factors (x : Input) :
    SpecSb_substTop_no_shift_back.prop_SinglePreserve x.e =
      P1 (mt x.e) (alpha (Sb_substTop_no_shift_back.pstep x.e)) ∧
    SpecSf.prop_SinglePreserve x.e =
      P1 (mt x.e) (alpha (Sf.pstep x.e)) := by
  constructor <;> {
    simp only [SpecSb_substTop_no_shift_back.prop_SinglePreserve, SpecSf.prop_SinglePreserve]
    cases mt x.e with
    | none => rfl
    | some t => exact mtypeCheck_eq_P1 t _
  }

/-- If `Sb` and `Sf` have the same `alpha`-projection, `P` and `Pf` have the same verdict. -/
theorem P_iff_Pf_of_alpha_eq {x : Input}
    (h : alpha (Sb_substTop_no_shift_back.pstep x.e) = alpha (Sf.pstep x.e)) :
    P x ↔ Pf x := by
  obtain ⟨hsb, hsf⟩ := single_factors x
  simp only [P, Pf, Holds, hsb, hsf, h]

/-- Minimal `B ∖ b` witness (predicate incompleteness, size 7): a compound redex body
`Abs TBool (Var 2)` shifts `Var 2` onto a binder of a different type (`TFun TBool TBool`). -/
def incompletenessWitness : Input :=
  ⟨Abs (TFun TBool TBool) (Abs TBool (App (Abs TBool (Abs TBool (Var 2))) (EBool true)))⟩

theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
    ¬ P incompletenessWitness ∧
    Sb_substTop_no_shift_back.pstep incompletenessWitness.e ≠ Sf.pstep incompletenessWitness.e := by
  unfold Valid P Holds; decide

/-- Cumulative 2-redex OOB witness in `B ∖ b` (size 8): an inner redex leaves `Var 1` unshifted,
so the outer redex does not substitute it and `Var 1` escapes past the single outer `Abs`. -/
def incompletenessOOBWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (App (Abs TBool (Var 1)) (EBool true))) (EBool true))⟩

theorem incompleteness_oob_witness :
    Valid incompletenessOOBWitness ∧ member incompletenessOOBWitness = false ∧
    ¬ P incompletenessOOBWitness ∧
    Sb_substTop_no_shift_back.pstep incompletenessOOBWitness.e ≠
      Sf.pstep incompletenessOOBWitness.e := by
  unfold Valid P Holds; decide

/-- Collateral witness in `F ∖ B` (minimal size 6): `Sb` and `Sf` produce different terms,
but with the same `alpha`-projection, so `P` already holds on `Sb`. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ P fsWitness ∧
    alpha (Sb_substTop_no_shift_back.pstep fsWitness.e) = alpha (Sf.pstep fsWitness.e) ∧
    Sb_substTop_no_shift_back.pstep fsWitness.e ≠ Sf.pstep fsWitness.e := by
  unfold Valid P Holds; decide

/-- No projection `f` through which `P` factors can agree on `Sb` and `Sf` across all of `¬b`. -/
theorem no_projection_on_not_member :
    ¬ ∃ (β : Type) (f : Option Expr → β),
      (∀ x, Valid x → member x = false →
        f (Sb_substTop_no_shift_back.pstep x.e) = f (Sf.pstep x.e)) ∧
      (∀ x, Valid x →
        f (Sb_substTop_no_shift_back.pstep x.e) = f (Sf.pstep x.e) → (P x ↔ Pf x)) := by
  rintro ⟨_, f, hagree, hfactor⟩
  obtain ⟨hv, hnm, hnp, _⟩ := incompleteness_witness
  have heq := hagree incompletenessWitness hv hnm
  have hp := (hfactor incompletenessWitness hv heq).mpr
    (SpecSf.prop_SinglePreserve_holds incompletenessWitness.e)
  exact hnp hp

/-- Two valid `¬b` inputs with identical `Sb.pstep` output but distinct `Sf.pstep` outputs,
refuting any refinement `Sf x = r (Sb x)`. -/
def refWitness1 : Input :=
  ⟨Abs (TFun TBool TBool) (Abs (TFun TBool TBool)
    (App (App (Abs TBool (Var 1)) (EBool true)) (EBool true)))⟩

def refWitness2 : Input :=
  ⟨Abs (TFun TBool TBool) (Abs (TFun TBool TBool)
    (App (Var 1) (App (Abs TBool (EBool true)) (EBool true))))⟩

theorem no_refinement_witnesses :
    Valid refWitness1 ∧ member refWitness1 = false ∧
    Valid refWitness2 ∧ member refWitness2 = false ∧
    Sb_substTop_no_shift_back.pstep refWitness1.e = Sb_substTop_no_shift_back.pstep refWitness2.e ∧
    Sf.pstep refWitness1.e ≠ Sf.pstep refWitness2.e := by
  unfold Valid; decide

/-- No refinement function `r` can recover `Sf.pstep` from `Sb.pstep` (even restricted to `¬b`). -/
theorem no_refinement :
    ¬ ∃ r : Option Expr → Option Expr,
      ∀ x, Valid x → member x = false → Sf.pstep x.e = r (Sb_substTop_no_shift_back.pstep x.e) := by
  rintro ⟨r, hr⟩
  obtain ⟨hv1, hm1, hv2, hm2, hsb, hsf⟩ := no_refinement_witnesses
  apply hsf
  rw [hr refWitness1 hv1 hm1, hr refWitness2 hv2 hm2, hsb]

/-! ## FS Quantification: footprint analysis -/

/-- `b ⊆ F`: on every valid member input, `Sb` and `Sf` produce different outputs. -/
theorem footprint_b_in_F (x : Input) (hv : Valid x) (hm : member x = true) :
    Sb_substTop_no_shift_back.pstep x.e ≠ Sf.pstep x.e := by
  intro heq
  have hnp : ¬ P x := bug_sound x hv hm
  have hpf : Pf x := fix_correct x hv hm
  have halpha : alpha (Sb_substTop_no_shift_back.pstep x.e) = alpha (Sf.pstep x.e) :=
    congrArg alpha heq
  exact hnp ((P_iff_Pf_of_alpha_eq halpha).mpr hpf)

/-! ### Unmutated helpers coincide between `Sb` and `Sf` -/

theorem Sb_shiftGo_eq_Sf (d c : Int) (e : Expr) :
    Sb_substTop_no_shift_back.shiftGo d c e = Sf.shiftGo d c e := by
  induction e generalizing c with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ e ih => simp only [Sb_substTop_no_shift_back.shiftGo, Sf.shiftGo, ih]
  | App e1 e2 ih1 ih2 => simp only [Sb_substTop_no_shift_back.shiftGo, Sf.shiftGo, ih1, ih2]

theorem Sb_shift_eq_Sf (d : Int) (e : Expr) :
    Sb_substTop_no_shift_back.shift d e = Sf.shift d e :=
  Sb_shiftGo_eq_Sf d 0 e

theorem Sb_subst_eq_Sf (n : Nat) (s e : Expr) :
    Sb_substTop_no_shift_back.subst n s e = Sf.subst n s e := by
  induction e generalizing n s with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ e ih =>
    simp only [Sb_substTop_no_shift_back.subst, Sf.subst, Sb_shift_eq_Sf, ih]
  | App e1 e2 ih1 ih2 => simp only [Sb_substTop_no_shift_back.subst, Sf.subst, ih1, ih2]

theorem Sb_fromMaybe_eq_Sf {α : Type} (a : α) (o : Option α) :
    Sb_substTop_no_shift_back.fromMaybe a o = Sf.fromMaybe a o := by
  cases o <;> rfl

theorem Sb_pstep_eq_none_iff (e : Expr) :
    Sb_substTop_no_shift_back.pstep e = none ↔ Sf.isNF e = true := by
  induction e with
  | Var _ => simp [Sb_substTop_no_shift_back.pstep, Sf.isNF]
  | EBool _ => simp [Sb_substTop_no_shift_back.pstep, Sf.isNF]
  | Abs t e ih =>
    simp only [Sb_substTop_no_shift_back.pstep, Sf.isNF, Option.bind_eq_bind]
    cases h : Sb_substTop_no_shift_back.pstep e with
    | none => simpa [h] using ih
    | some _ => simpa [h] using ih
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t b => simp [Sb_substTop_no_shift_back.pstep, Sf.isNF]
    | Var n =>
      simp only [Sb_substTop_no_shift_back.pstep, Sf.isNF, Bool.true_and]
      cases h2 : Sb_substTop_no_shift_back.pstep e2 <;> simpa [h2] using ih2
    | EBool b =>
      simp only [Sb_substTop_no_shift_back.pstep, Sf.isNF, Bool.true_and]
      cases h2 : Sb_substTop_no_shift_back.pstep e2 <;> simpa [h2] using ih2
    | App f a =>
      simp only [Sb_substTop_no_shift_back.pstep, Sf.isNF, Bool.and_eq_true]
      cases h1 : Sb_substTop_no_shift_back.pstep (App f a) <;>
        cases h2 : Sb_substTop_no_shift_back.pstep e2 <;>
        simp [h1, h2] at ih1 ih2 ⊢ <;>
        simp [ih1, ih2]

theorem Sf_pstep_eq_none_iff (e : Expr) :
    Sf.pstep e = none ↔ Sf.isNF e = true := by
  induction e with
  | Var _ => simp [Sf.pstep, Sf.isNF]
  | EBool _ => simp [Sf.pstep, Sf.isNF]
  | Abs t e ih =>
    simp only [Sf.pstep, Sf.isNF, Option.bind_eq_bind]
    cases h : Sf.pstep e <;> simpa [h] using ih
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t b => simp [Sf.pstep, Sf.isNF]
    | Var n =>
      simp only [Sf.pstep, Sf.isNF, Bool.true_and]
      cases h2 : Sf.pstep e2 <;> simpa [h2] using ih2
    | EBool b =>
      simp only [Sf.pstep, Sf.isNF, Bool.true_and]
      cases h2 : Sf.pstep e2 <;> simpa [h2] using ih2
    | App f a =>
      simp only [Sf.pstep, Sf.isNF, Bool.and_eq_true]
      cases h1 : Sf.pstep (App f a) <;> cases h2 : Sf.pstep e2 <;>
        simp [h1, h2] at ih1 ih2 ⊢ <;>
        simp [ih1, ih2]

theorem Sb_pstep_eq_Sf_pstep_iff_fromMaybe (e : Expr) :
    Sb_substTop_no_shift_back.pstep e = Sf.pstep e ↔
    Sb_substTop_no_shift_back.fromMaybe e (Sb_substTop_no_shift_back.pstep e) =
      Sf.fromMaybe e (Sf.pstep e) := by
  cases hnf : Sf.isNF e with
  | true =>
    have hb := (Sb_pstep_eq_none_iff e).mpr hnf
    have hf := (Sf_pstep_eq_none_iff e).mpr hnf
    simp [hb, hf, Sb_substTop_no_shift_back.fromMaybe, Sf.fromMaybe]
  | false =>
    cases hb : Sb_substTop_no_shift_back.pstep e with
    | none =>
      have := (Sb_pstep_eq_none_iff e).mp hb
      rw [hnf] at this; contradiction
    | some eb =>
      cases hf : Sf.pstep e with
      | none =>
        have := (Sf_pstep_eq_none_iff e).mp hf
        rw [hnf] at this; contradiction
      | some ef =>
        simp [Sb_substTop_no_shift_back.fromMaybe, Sf.fromMaybe]

/-! ### Exact pure-input footprint of the mutated contraction `substTop` -/

theorem hasFreeFrom_iff_noOcc_and_succ (k : Nat) (e : Expr) :
    hasFreeFrom k e = false ↔ NoOcc k e ∧ hasFreeFrom (k + 1) e = false := by
  induction e generalizing k with
  | Var n =>
    simp only [hasFreeFrom, NoOcc, decide_eq_false_iff_not, Nat.not_le]
    omega
  | EBool _ => simp [hasFreeFrom, NoOcc]
  | Abs _ e ih =>
    simp only [hasFreeFrom, NoOcc]
    exact ih (k + 1)
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, NoOcc, Bool.or_eq_false_iff]
    rw [ih1 k, ih2 k]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem Sf_shiftGo_neg_one_eq_self_iff {c : Nat} {u : Expr} (hno : NoOcc c u) :
    Sf.shiftGo (-1) (c : Int) u = u ↔ hasFreeFrom c u = false := by
  induction u generalizing c with
  | Var n =>
    simp only [NoOcc] at hno
    simp only [Sf.shiftGo, Int.toNat_natCast, hasFreeFrom, decide_eq_false_iff_not, Nat.not_le]
    split
    · rename_i hlt
      exact ⟨fun _ => hlt, fun _ => rfl⟩
    · rename_i hge
      constructor
      · intro heq
        injection heq with hidx
        omega
      · intro hlt; omega
  | EBool _ => simp [Sf.shiftGo, hasFreeFrom]
  | Abs t e ih =>
    simp only [NoOcc] at hno
    simp only [Sf.shiftGo, hasFreeFrom, Abs.injEq, true_and]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact ih hno
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at hno
    simp only [Sf.shiftGo, hasFreeFrom, App.injEq, Bool.or_eq_false_iff]
    rw [ih1 hno.1, ih2 hno.2]

/-- Exact characterization of when `Sb.substTop` and `Sf.substTop` agree: the body has no free
variable `≥ 1`, and either `Var 0` does not occur free in the body or the argument is closed. -/
theorem Sb_substTop_eq_Sf_substTop_iff (s e : Expr) :
    Sb_substTop_no_shift_back.substTop s e = Sf.substTop s e ↔
    hasFreeFrom 1 e = false ∧ (NoOcc 0 e ∨ hasFreeFrom 0 s = false) := by
  simp only [Sb_substTop_no_shift_back.substTop, Sf.substTop, Sb_subst_eq_Sf, Sb_shift_eq_Sf]
  let u := Sf.subst 0 (Sf.shift 1 s) e
  have hno : NoOcc 0 u := Sf.noOcc_subst e 0 (Sf.noOcc_shiftGo_one_cut s 0)
  have hiff : u = Sf.shift (-1) u ↔ hasFreeFrom 0 u = false := by
    rw [eq_comm]
    exact Sf_shiftGo_neg_one_eq_self_iff hno
  change u = Sf.shift (-1) u ↔ _
  rw [hiff]
  constructor
  · intro hu0
    have hu1 : hasFreeFrom 1 u = false := hasFreeFrom_false_mono (Nat.zero_le 1) hu0
    have he1 : hasFreeFrom 1 e = false := by
      cases h : hasFreeFrom 1 e with
      | false => rfl
      | true =>
        have h' := hasFreeFrom_subst_of_lt (m := 0) (k := 1) (s := Sf.shift 1 s) (by omega) h
        rw [Sb_subst_eq_Sf] at h'
        change hasFreeFrom 1 u = true at h'
        rw [h'] at hu1; contradiction
    refine ⟨he1, ?_⟩
    by_cases hocc : NoOcc 0 e
    · exact Or.inl hocc
    · right
      cases hs : hasFreeFrom 0 s with
      | false => rfl
      | true =>
        have hsh : hasFreeFrom 1 (Sf.shift 1 s) = true := by
          rw [← Sb_shift_eq_Sf]
          exact hasFreeFrom_shift_one hs
        have h' := hasFreeFrom_subst_of_occ hocc hsh
        rw [Sb_subst_eq_Sf] at h'
        change hasFreeFrom 1 u = true at h'
        rw [h'] at hu1; contradiction
  · rintro ⟨he1, hno0 | hs0⟩
    · have he0 : hasFreeFrom 0 e = false := (hasFreeFrom_iff_noOcc_and_succ 0 e).mpr ⟨hno0, he1⟩
      have hsub : u = e := by
        change Sf.subst 0 (Sf.shift 1 s) e = e
        rw [← Sb_subst_eq_Sf]
        exact Sb_subst_eq_of_hasFreeFrom_false (Nat.le_refl 0) he0
      rw [hsub]
      exact he0
    · have hsh : Sf.shift 1 s = s := by
        rw [← Sb_shift_eq_Sf]
        exact Sb_shiftGo_eq_of_hasFreeFrom_false hs0
      change hasFreeFrom 0 (Sf.subst 0 (Sf.shift 1 s) e) = false
      rw [hsh, ← Sb_subst_eq_Sf]
      exact hasFreeFrom_Sb_subst_closed he1 hs0

/-! ### Pure-input footprint `allRedexesClosed` and exactness on flat terms -/

/-- Pure-input sound footprint: whenever `allRedexesClosed e = true`, `Sb` and `Sf` produce the
exact same parallel step (for any term `e`, valid or not). -/
theorem allRedexesClosed_sound (e : Expr) (hc : allRedexesClosed e = true) :
    Sb_substTop_no_shift_back.pstep e = Sf.pstep e := by
  match e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t e1 =>
    simp only [allRedexesClosed] at hc
    simp only [Sb_substTop_no_shift_back.pstep, Sf.pstep, allRedexesClosed_sound e1 hc]
  | App e1 e2 =>
    match e1 with
    | Abs t body =>
      simp only [Sb_substTop_no_shift_back.pstep, Sf.pstep, Option.some.injEq]
      cases hb0 : hasFreeFrom 0 body with
      | false =>
        simp only [allRedexesClosed, hb0, Bool.not_false, ↓reduceIte] at hc
        have hbody : Sb_substTop_no_shift_back.pstep body = Sf.pstep body :=
          allRedexesClosed_sound body hc
        have hb'0 : hasFreeFrom 0
            (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)) = false :=
          (allRedexesClosed_pstep body hc).1 0 hb0
        have hfb_eq : Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body) =
            Sf.fromMaybe body (Sf.pstep body) := by
          rw [hbody, Sb_fromMaybe_eq_Sf]
        rw [← hfb_eq]
        let b' := Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)
        have hsb : Sb_substTop_no_shift_back.substTop
            (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2)) b' = b' :=
          Sb_subst_eq_of_hasFreeFrom_false (Nat.le_refl 0) hb'0
        have hsf : Sf.substTop (Sf.fromMaybe e2 (Sf.pstep e2)) b' = b' := by
          simp only [Sf.substTop, ← Sb_subst_eq_Sf, ← Sb_shift_eq_Sf]
          rw [Sb_subst_eq_of_hasFreeFrom_false (Nat.le_refl 0) hb'0]
          exact Sb_shiftGo_eq_of_hasFreeFrom_false hb'0
        exact hsb.trans hsf.symm
      | true =>
        simp only [allRedexesClosed, hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨hb1, ha0⟩, hcb⟩, hca⟩ := hc
        have hbody := allRedexesClosed_sound body hcb
        have harg := allRedexesClosed_sound e2 hca
        have hb'1 : hasFreeFrom 1
            (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)) = false :=
          (allRedexesClosed_pstep body hcb).1 1 hb1
        have ha'0 : hasFreeFrom 0
            (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2)) = false :=
          (allRedexesClosed_pstep e2 hca).1 0 ha0
        rw [← hbody, ← harg, ← Sb_fromMaybe_eq_Sf, ← Sb_fromMaybe_eq_Sf]
        exact (Sb_substTop_eq_Sf_substTop_iff _ _).mpr ⟨hb'1, Or.inr ha'0⟩
    | Var n =>
      simp only [allRedexesClosed, Bool.true_and] at hc
      have h2 := allRedexesClosed_sound e2 hc
      simp only [Sb_substTop_no_shift_back.pstep, Sf.pstep, h2]
      cases Sf.pstep e2 <;> rfl
    | EBool b =>
      simp only [allRedexesClosed, Bool.true_and] at hc
      have h2 := allRedexesClosed_sound e2 hc
      simp only [Sb_substTop_no_shift_back.pstep, Sf.pstep, h2]
      cases Sf.pstep e2 <;> rfl
    | App f a =>
      simp only [allRedexesClosed, Bool.and_eq_true] at hc
      have h1 := allRedexesClosed_sound (App f a) hc.1
      have h2 := allRedexesClosed_sound e2 hc.2
      simp only [Sb_substTop_no_shift_back.pstep, Sf.pstep, h1, h2]
      cases Sf.pstep (App f a) <;> cases Sf.pstep e2 <;> rfl
termination_by sizeSTLC e
decreasing_by all_goals (simp [sizeSTLC]; try omega)

/-- A term has no nested beta-redexes in any reachable redex body or used argument. -/
def noNestedRedex : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => noNestedRedex e
  | App (Abs _ body) arg =>
    Sf.isNF body && (if !hasFreeFrom 0 body then true else Sf.isNF arg)
  | App e1 e2 => noNestedRedex e1 && noNestedRedex e2

theorem allRedexesClosed_of_isNF {e : Expr} (h : Sf.isNF e = true) :
    allRedexesClosed e = true := by
  induction e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs _ e ih => exact ih h
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs _ _ => simp [Sf.isNF] at h
    | Var _ =>
      simp only [Sf.isNF, Bool.true_and] at h
      simp [allRedexesClosed, ih2 h]
    | EBool _ =>
      simp only [Sf.isNF, Bool.true_and] at h
      simp [allRedexesClosed, ih2 h]
    | App f a =>
      simp only [Sf.isNF, Bool.and_eq_true] at h
      simp [allRedexesClosed, ih1 h.1, ih2 h.2]

/-- On flat (non-nested-redex) terms, `allRedexesClosed` is the **exact** footprint of `pstep`. -/
theorem allRedexesClosed_exact_of_noNestedRedex (e : Expr) (hflat : noNestedRedex e = true) :
    Sb_substTop_no_shift_back.pstep e = Sf.pstep e ↔ allRedexesClosed e = true := by
  refine ⟨?_, allRedexesClosed_sound e⟩
  intro heq
  match e with
  | Var _ => rfl
  | EBool _ => rfl
  | Abs t e1 =>
    simp only [noNestedRedex] at hflat
    simp only [allRedexesClosed]
    apply (allRedexesClosed_exact_of_noNestedRedex e1 hflat).mp
    rw [Sb_pstep_eq_Sf_pstep_iff_fromMaybe] at heq ⊢
    rw [Sb_fromMaybe_pstep_abs, Sf.fromMaybe_pstep_abs] at heq
    exact (Abs.inj heq).2
  | App e1 e2 =>
    match e1 with
    | Abs t body =>
      cases hb0 : hasFreeFrom 0 body with
      | false =>
        simp only [noNestedRedex, hb0, Bool.not_false, ↓reduceIte, Bool.and_true] at hflat
        simp only [allRedexesClosed, hb0, Bool.not_false, ↓reduceIte]
        exact allRedexesClosed_of_isNF hflat
      | true =>
        simp only [noNestedRedex, hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hflat
        obtain ⟨hnf_b, hnf_a⟩ := hflat
        have hb_sb := (Sb_pstep_eq_none_iff body).mpr hnf_b
        have hb_sf := (Sf_pstep_eq_none_iff body).mpr hnf_b
        have ha_sb := (Sb_pstep_eq_none_iff e2).mpr hnf_a
        have ha_sf := (Sf_pstep_eq_none_iff e2).mpr hnf_a
        simp only [Sb_substTop_no_shift_back.pstep, Sf.pstep, hb_sb, hb_sf, ha_sb, ha_sf,
          Sb_substTop_no_shift_back.fromMaybe, Sf.fromMaybe, Option.some.injEq] at heq
        obtain ⟨hb1, hno0 | ha0⟩ := (Sb_substTop_eq_Sf_substTop_iff e2 body).mp heq
        · have := (hasFreeFrom_iff_noOcc_and_succ 0 body).mpr ⟨hno0, hb1⟩
          rw [hb0] at this; contradiction
        · simp [allRedexesClosed, hb0, hb1, ha0,
            allRedexesClosed_of_isNF hnf_b, allRedexesClosed_of_isNF hnf_a]
    | Var n =>
      simp only [noNestedRedex, Bool.true_and] at hflat
      simp only [allRedexesClosed, Bool.true_and]
      apply (allRedexesClosed_exact_of_noNestedRedex e2 hflat).mp
      rw [Sb_pstep_eq_Sf_pstep_iff_fromMaybe] at heq ⊢
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
          Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)] at heq
      exact (App.inj heq).2
    | EBool b =>
      simp only [noNestedRedex, Bool.true_and] at hflat
      simp only [allRedexesClosed, Bool.true_and]
      apply (allRedexesClosed_exact_of_noNestedRedex e2 hflat).mp
      rw [Sb_pstep_eq_Sf_pstep_iff_fromMaybe] at heq ⊢
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
          Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)] at heq
      exact (App.inj heq).2
    | App f a =>
      simp only [noNestedRedex, Bool.and_eq_true] at hflat
      simp only [allRedexesClosed, Bool.and_eq_true]
      rw [Sb_pstep_eq_Sf_pstep_iff_fromMaybe] at heq
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp),
          Sf.fromMaybe_pstep_app_nonabs (fun _ _ => by simp)] at heq
      obtain ⟨h1, h2⟩ := App.inj heq
      exact ⟨(allRedexesClosed_exact_of_noNestedRedex (App f a) hflat.1).mp
               ((Sb_pstep_eq_Sf_pstep_iff_fromMaybe _).mpr h1),
             (allRedexesClosed_exact_of_noNestedRedex e2 hflat.2).mp
               ((Sb_pstep_eq_Sf_pstep_iff_fromMaybe _).mpr h2)⟩
termination_by sizeSTLC e
decreasing_by all_goals (simp [sizeSTLC]; try omega)

/-! ### Why nested redexes break exactness (even for control-flow reachability) -/

/-- Nested redex dropping `Var 0`: `allRedexesClosed = false`, yet `Sb.pstep = Sf.pstep`. -/
def dropWitness : Input :=
  ⟨Abs TBool (App (Abs TBool (App (Abs TBool (EBool true)) (Var 0))) (Var 0))⟩

theorem drop_witness :
    Valid dropWitness ∧ allRedexesClosed dropWitness.e = false ∧
    Sb_substTop_no_shift_back.pstep dropWitness.e = Sf.pstep dropWitness.e := by
  unfold Valid; decide

/-- Nested-redex error cancellation: the inner redex diverges (`Sb` gives `Var 1`, `Sf` gives
`Var 0`), and the outer redex diverges again in `shift (-1)`, yet the two divergences cancel
out so `Sb.pstep = Sf.pstep`. -/
def cancelInner : Expr :=
  App (Abs TBool (Var 1)) (EBool true)

def cancelWitness : Input :=
  ⟨Abs TBool (Abs TBool (App (Abs TBool cancelInner) (Var 1)))⟩

theorem cancel_witness :
    Valid cancelWitness ∧ allRedexesClosed cancelWitness.e = false ∧
    Sb_substTop_no_shift_back.pstep cancelInner ≠ Sf.pstep cancelInner ∧
    Sb_substTop_no_shift_back.pstep cancelWitness.e = Sf.pstep cancelWitness.e := by
  unfold Valid; decide

end STLC.Claims.substTop_no_shift_back
