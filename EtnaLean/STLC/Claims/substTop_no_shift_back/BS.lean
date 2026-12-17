import EtnaLean.STLC.Claims.substTop_no_shift_back.Pred
import EtnaLean.STLC.Lib.Typing
/-!
# STLC/substTop_no_shift_back: Bug Soundness (BS)

`bug_sound`: `∀ x, Valid x → member x = true → ¬ P x`.

This module imports only `Pred` and `STLC.Lib.Typing` (not `STLC.Lib.Sf`), mechanically
verifying that Bug Soundness does not depend on any `Sf` correctness theorems.
-/

namespace STLC.Claims.substTop_no_shift_back
open STLC Typ Expr STLC.SpecLib Etna

/-! ## Equational lemmas for `Sb.pstep` -/

theorem Sb_fromMaybe_pstep_abs (t : Typ) (e : Expr) :
    Sb_substTop_no_shift_back.fromMaybe (Abs t e) (Sb_substTop_no_shift_back.pstep (Abs t e)) =
      Abs t (Sb_substTop_no_shift_back.fromMaybe e (Sb_substTop_no_shift_back.pstep e)) := by
  simp only [Sb_substTop_no_shift_back.pstep, Option.bind_eq_bind]
  cases Sb_substTop_no_shift_back.pstep e <;> rfl

theorem Sb_fromMaybe_pstep_app_abs (t : Typ) (body arg : Expr) :
    Sb_substTop_no_shift_back.fromMaybe (App (Abs t body) arg)
      (Sb_substTop_no_shift_back.pstep (App (Abs t body) arg)) =
    Sb_substTop_no_shift_back.subst 0
      (Sb_substTop_no_shift_back.shift 1
        (Sb_substTop_no_shift_back.fromMaybe arg (Sb_substTop_no_shift_back.pstep arg)))
      (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)) :=
  rfl

theorem Sb_fromMaybe_pstep_app_nonabs {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    Sb_substTop_no_shift_back.fromMaybe (App e1 e2) (Sb_substTop_no_shift_back.pstep (App e1 e2)) =
      App (Sb_substTop_no_shift_back.fromMaybe e1 (Sb_substTop_no_shift_back.pstep e1))
          (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [Sb_substTop_no_shift_back.pstep]
    cases Sb_substTop_no_shift_back.pstep (Var n) <;> cases Sb_substTop_no_shift_back.pstep e2 <;> rfl
  | EBool b =>
    simp only [Sb_substTop_no_shift_back.pstep]
    cases Sb_substTop_no_shift_back.pstep (EBool b) <;> cases Sb_substTop_no_shift_back.pstep e2 <;> rfl
  | App f a =>
    simp only [Sb_substTop_no_shift_back.pstep]
    cases Sb_substTop_no_shift_back.pstep (App f a) <;> cases Sb_substTop_no_shift_back.pstep e2 <;> rfl

theorem Sb_pstep_app_nonabs_some_left {e1 e2 e1' : Expr} (h : ∀ t b, e1 ≠ Abs t b)
    (h1 : Sb_substTop_no_shift_back.pstep e1 = some e1') :
    Sb_substTop_no_shift_back.pstep (App e1 e2) =
      some (App e1' (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2))) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n => simp [Sb_substTop_no_shift_back.pstep] at h1
  | EBool b => simp [Sb_substTop_no_shift_back.pstep] at h1
  | App f a =>
    simp only [Sb_substTop_no_shift_back.pstep, h1, Sb_substTop_no_shift_back.fromMaybe]

theorem Sb_pstep_app_nonabs_some_right {e1 e2 e2' : Expr} (h : ∀ t b, e1 ≠ Abs t b)
    (h2 : Sb_substTop_no_shift_back.pstep e2 = some e2') :
    Sb_substTop_no_shift_back.pstep (App e1 e2) =
      some (App (Sb_substTop_no_shift_back.fromMaybe e1 (Sb_substTop_no_shift_back.pstep e1)) e2') := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var n =>
    simp only [Sb_substTop_no_shift_back.pstep, h2, Sb_substTop_no_shift_back.fromMaybe]
  | EBool b =>
    simp only [Sb_substTop_no_shift_back.pstep, h2, Sb_substTop_no_shift_back.fromMaybe]
  | App f a =>
    simp only [Sb_substTop_no_shift_back.pstep, h2, Sb_substTop_no_shift_back.fromMaybe]
    cases Sb_substTop_no_shift_back.pstep (App f a) <;> rfl

/-! ## Free-variable lemmas (`hasFreeFrom`, `usesVarDirect`, `NoOcc`) -/

theorem hasFreeFrom_mono {k1 k2 : Nat} {e : Expr} (hle : k1 ≤ k2)
    (h : hasFreeFrom k2 e = true) : hasFreeFrom k1 e = true := by
  induction e generalizing k1 k2 with
  | Var n =>
    simp only [hasFreeFrom, decide_eq_true_eq] at h ⊢
    omega
  | EBool _ => simp [hasFreeFrom] at h
  | Abs _ e ih =>
    simp only [hasFreeFrom] at h ⊢
    exact ih (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (ih1 hle h1)
    · exact Or.inr (ih2 hle h2)

theorem hasFreeFrom_false_mono {k1 k2 : Nat} {e : Expr} (hle : k1 ≤ k2)
    (h : hasFreeFrom k1 e = false) : hasFreeFrom k2 e = false := by
  cases h2 : hasFreeFrom k2 e with
  | false => rfl
  | true =>
    have := hasFreeFrom_mono hle h2
    rw [h] at this
    contradiction

theorem hasFreeFrom_shiftGo_one {k c : Nat} {e : Expr} (hc : c ≤ k)
    (h : hasFreeFrom k e = true) :
    hasFreeFrom (k + 1) (Sb_substTop_no_shift_back.shiftGo 1 (c : Int) e) = true := by
  induction e generalizing k c with
  | Var n =>
    simp only [hasFreeFrom, decide_eq_true_eq] at h
    simp only [Sb_substTop_no_shift_back.shiftGo, Int.toNat_natCast]
    split
    · omega
    · simp only [hasFreeFrom, decide_eq_true_eq]
      omega
  | EBool _ => simp [hasFreeFrom] at h
  | Abs t e ih =>
    simp only [hasFreeFrom] at h
    simp only [Sb_substTop_no_shift_back.shiftGo, hasFreeFrom]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut]
    exact ih (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_true] at h
    simp only [Sb_substTop_no_shift_back.shiftGo, hasFreeFrom, Bool.or_eq_true]
    rcases h with h1 | h2
    · exact Or.inl (ih1 hc h1)
    · exact Or.inr (ih2 hc h2)

theorem hasFreeFrom_shift_one {k : Nat} {e : Expr} (h : hasFreeFrom k e = true) :
    hasFreeFrom (k + 1) (Sb_substTop_no_shift_back.shift 1 e) = true :=
  hasFreeFrom_shiftGo_one (Nat.zero_le k) h

theorem hasFreeFrom_subst_of_lt {m k : Nat} {s e : Expr} (hlt : m < k)
    (h : hasFreeFrom k e = true) :
    hasFreeFrom k (Sb_substTop_no_shift_back.subst m s e) = true := by
  induction e generalizing m k s with
  | Var n =>
    simp only [hasFreeFrom, decide_eq_true_eq] at h
    simp only [Sb_substTop_no_shift_back.subst]
    split
    · omega
    · simp only [hasFreeFrom, decide_eq_true_eq]
      exact h
  | EBool _ => simp [hasFreeFrom] at h
  | Abs t e ih =>
    simp only [hasFreeFrom] at h
    simp only [Sb_substTop_no_shift_back.subst, hasFreeFrom]
    exact ih (by omega) h
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_true] at h
    simp only [Sb_substTop_no_shift_back.subst, hasFreeFrom, Bool.or_eq_true]
    rcases h with h1 | h2
    · exact Or.inl (ih1 hlt h1)
    · exact Or.inr (ih2 hlt h2)

theorem hasFreeFrom_subst_of_occ {m k : Nat} {s e : Expr}
    (hocc : ¬ NoOcc m e) (hs : hasFreeFrom k s = true) :
    hasFreeFrom k (Sb_substTop_no_shift_back.subst m s e) = true := by
  induction e generalizing m k s with
  | Var n =>
    simp only [NoOcc] at hocc
    have heq : n = m := by omega
    subst heq
    simp [Sb_substTop_no_shift_back.subst, hs]
  | EBool _ => exact absurd trivial hocc
  | Abs t e ih =>
    simp only [NoOcc] at hocc
    simp only [Sb_substTop_no_shift_back.subst, hasFreeFrom]
    exact ih hocc (hasFreeFrom_shift_one hs)
  | App e1 e2 ih1 ih2 =>
    simp only [NoOcc] at hocc
    simp only [Sb_substTop_no_shift_back.subst, hasFreeFrom, Bool.or_eq_true]
    by_cases h1 : NoOcc m e1
    · exact Or.inr (ih2 (fun h2 => hocc ⟨h1, h2⟩) hs)
    · exact Or.inl (ih1 h1 hs)

theorem not_noOcc_fromMaybe_pstep_of_usesVarDirect {k : Nat} {e : Expr}
    (h : usesVarDirect k e = true) :
    ¬ NoOcc k (Sb_substTop_no_shift_back.fromMaybe e (Sb_substTop_no_shift_back.pstep e)) := by
  induction e generalizing k with
  | Var n =>
    simp only [usesVarDirect, beq_iff_eq] at h
    subst h
    simp [Sb_substTop_no_shift_back.pstep, Sb_substTop_no_shift_back.fromMaybe, NoOcc]
  | EBool _ => simp [usesVarDirect] at h
  | Abs t e ih =>
    simp only [usesVarDirect] at h
    rw [Sb_fromMaybe_pstep_abs]
    exact ih h
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t b => simp [usesVarDirect] at h
    | Var n =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [usesVarDirect, Bool.or_eq_true] at h
      intro hno
      rcases h with h1 | h2
      · exact ih1 h1 hno.1
      · exact ih2 h2 hno.2
    | EBool b =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [usesVarDirect, Bool.or_eq_true] at h
      intro hno
      rcases h with h1 | h2
      · exact ih1 h1 hno.1
      · exact ih2 h2 hno.2
    | App f a =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [usesVarDirect, Bool.or_eq_true] at h
      intro hno
      rcases h with h1 | h2
      · exact ih1 h1 hno.1
      · exact ih2 h2 hno.2

theorem getTyp_eq_none_of_hasFreeFrom {ctx : Ctx} {e : Expr}
    (h : hasFreeFrom ctx.length e = true) : getTyp ctx e = none := by
  induction e generalizing ctx with
  | Var n =>
    simp only [hasFreeFrom, decide_eq_true_eq] at h
    rw [getTyp_var]
    exact List.getElem?_eq_none h
  | EBool _ => simp [hasFreeFrom] at h
  | Abs t e ih =>
    simp only [hasFreeFrom] at h
    rw [getTyp_abs]
    have h' : hasFreeFrom (t :: ctx).length e = true := by simpa [List.length_cons] using h
    rw [ih h']
    rfl
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_true] at h
    rw [getTyp_app]
    rcases h with h1 | h2
    · rw [ih1 h1]; rfl
    · rw [ih2 h2]
      cases getTyp ctx e1 with
      | none => rfl
      | some t1 => cases t1 <;> rfl

/-! ## Part 1 of BS: `outermostInRedex` produces an out-of-bounds variable -/

theorem outermostInRedex_true_sound (depth : Nat) (e : Expr)
    (hpos : depth > 0) (h : outermostInRedex depth true e = true) :
    hasFreeFrom (depth - 1)
      (Sb_substTop_no_shift_back.fromMaybe e (Sb_substTop_no_shift_back.pstep e)) = true := by
  match e with
  | Var n =>
    simp only [outermostInRedex, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨_, rfl⟩
    simp [Sb_substTop_no_shift_back.pstep, Sb_substTop_no_shift_back.fromMaybe, hasFreeFrom]
  | EBool _ => simp [outermostInRedex] at h
  | Abs t e1 =>
    simp only [outermostInRedex] at h
    rw [Sb_fromMaybe_pstep_abs]
    have ih := outermostInRedex_true_sound (depth + 1) e1 (by omega) h
    have hsub : (depth - 1) + 1 = depth := by omega
    simp only [hasFreeFrom, hsub]
    simpa using ih
  | App e1 e2 =>
    match e1 with
    | Abs t body =>
      simp only [outermostInRedex, Bool.true_or, Bool.or_eq_true, Bool.and_eq_true] at h
      rw [Sb_fromMaybe_pstep_app_abs]
      rcases h with hbody | ⟨huse, harg⟩
      · have ih := outermostInRedex_true_sound (depth + 1) body (by omega) hbody
        simp only [Nat.add_sub_cancel] at ih
        exact hasFreeFrom_mono (by omega) (hasFreeFrom_subst_of_lt hpos ih)
      · have ih := outermostInRedex_true_sound depth e2 hpos harg
        have hsh : hasFreeFrom depth (Sb_substTop_no_shift_back.shift 1
            (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2))) = true := by
          have h1 := hasFreeFrom_shift_one ih
          have hsub : depth - 1 + 1 = depth := by omega
          rwa [hsub] at h1
        have hocc := not_noOcc_fromMaybe_pstep_of_usesVarDirect huse
        exact hasFreeFrom_mono (by omega) (hasFreeFrom_subst_of_occ hocc hsh)
    | Var n =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [outermostInRedex, Bool.or_eq_true] at h
      simp only [hasFreeFrom, Bool.or_eq_true]
      rcases h with h1 | h2
      · exact Or.inl (outermostInRedex_true_sound depth (Var n) hpos h1)
      · exact Or.inr (outermostInRedex_true_sound depth e2 hpos h2)
    | EBool b =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [outermostInRedex, Bool.or_eq_true] at h
      simp only [hasFreeFrom, Bool.or_eq_true]
      rcases h with h1 | h2
      · exact Or.inl (outermostInRedex_true_sound depth (EBool b) hpos h1)
      · exact Or.inr (outermostInRedex_true_sound depth e2 hpos h2)
    | App f a =>
      rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [outermostInRedex, Bool.or_eq_true] at h
      simp only [hasFreeFrom, Bool.or_eq_true]
      rcases h with h1 | h2
      · exact Or.inl (outermostInRedex_true_sound depth (App f a) hpos h1)
      · exact Or.inr (outermostInRedex_true_sound depth e2 hpos h2)
termination_by sizeSTLC e
decreasing_by all_goals (simp [sizeSTLC]; try omega)

theorem outermostInRedex_false_sound (depth : Nat) (e : Expr)
    (h : outermostInRedex depth false e = true) :
    (∃ e', Sb_substTop_no_shift_back.pstep e = some e') ∧
    hasFreeFrom depth
      (Sb_substTop_no_shift_back.fromMaybe e (Sb_substTop_no_shift_back.pstep e)) = true := by
  match e with
  | Var _ => simp [outermostInRedex] at h
  | EBool _ => simp [outermostInRedex] at h
  | Abs t e1 =>
    simp only [outermostInRedex] at h
    obtain ⟨⟨e1', hs1⟩, hfree⟩ := outermostInRedex_false_sound (depth + 1) e1 h
    refine ⟨⟨Abs t e1', ?_⟩, ?_⟩
    · simp [Sb_substTop_no_shift_back.pstep, hs1]
    · rw [Sb_fromMaybe_pstep_abs]
      exact hfree
  | App e1 e2 =>
    match e1 with
    | Abs t body =>
      refine ⟨⟨_, rfl⟩, ?_⟩
      rw [Sb_fromMaybe_pstep_app_abs]
      by_cases hpos : depth > 0
      · simp only [outermostInRedex, Bool.false_or, decide_eq_true hpos, Bool.or_eq_true,
          Bool.and_eq_true] at h
        rcases h with hbody | ⟨huse, harg⟩
        · have ih := outermostInRedex_true_sound (depth + 1) body (by omega) hbody
          simp only [Nat.add_sub_cancel] at ih
          exact hasFreeFrom_subst_of_lt hpos ih
        · have ih := outermostInRedex_true_sound depth e2 hpos harg
          have hsh : hasFreeFrom depth (Sb_substTop_no_shift_back.shift 1
              (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2))) = true := by
            have h1 := hasFreeFrom_shift_one ih
            have hsub : depth - 1 + 1 = depth := by omega
            rwa [hsub] at h1
          exact hasFreeFrom_subst_of_occ (not_noOcc_fromMaybe_pstep_of_usesVarDirect huse) hsh
      · have hzero : depth = 0 := by omega
        subst hzero
        simp only [outermostInRedex, Bool.false_or, Nat.lt_irrefl, decide_false, Bool.or_eq_true,
          Bool.and_eq_true] at h
        rcases h with hbody | ⟨huse, harg⟩
        · obtain ⟨_, ih⟩ := outermostInRedex_false_sound 1 body hbody
          exact hasFreeFrom_mono (Nat.zero_le 1) (hasFreeFrom_subst_of_lt (by omega) ih)
        · obtain ⟨_, ih⟩ := outermostInRedex_false_sound 0 e2 harg
          have hsh := hasFreeFrom_shift_one ih
          exact hasFreeFrom_mono (Nat.zero_le 1)
            (hasFreeFrom_subst_of_occ (not_noOcc_fromMaybe_pstep_of_usesVarDirect huse) hsh)
    | Var n =>
      simp only [outermostInRedex, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · simp at h1
      · obtain ⟨⟨e2', hs2⟩, hf2⟩ := outermostInRedex_false_sound depth e2 h2
        refine ⟨⟨_, Sb_pstep_app_nonabs_some_right (fun _ _ => by simp) hs2⟩, ?_⟩
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp [hasFreeFrom, hf2]
    | EBool b =>
      simp only [outermostInRedex, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · simp at h1
      · obtain ⟨⟨e2', hs2⟩, hf2⟩ := outermostInRedex_false_sound depth e2 h2
        refine ⟨⟨_, Sb_pstep_app_nonabs_some_right (fun _ _ => by simp) hs2⟩, ?_⟩
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp [hasFreeFrom, hf2]
    | App f a =>
      simp only [outermostInRedex, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · obtain ⟨⟨e1', hs1⟩, hf1⟩ := outermostInRedex_false_sound depth (App f a) h1
        refine ⟨⟨_, Sb_pstep_app_nonabs_some_left (fun _ _ => by simp) hs1⟩, ?_⟩
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp [hasFreeFrom, hf1]
      · obtain ⟨⟨e2', hs2⟩, hf2⟩ := outermostInRedex_false_sound depth e2 h2
        refine ⟨⟨_, Sb_pstep_app_nonabs_some_right (fun _ _ => by simp) hs2⟩, ?_⟩
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        simp [hasFreeFrom, hf2]
termination_by sizeSTLC e
decreasing_by all_goals (simp [sizeSTLC]; try omega)

/-! ## Closed-redex preservation (`allRedexesClosed`) -/

theorem Sb_shiftGo_eq_of_hasFreeFrom_false {d : Int} {c : Nat} {e : Expr}
    (h : hasFreeFrom c e = false) :
    Sb_substTop_no_shift_back.shiftGo d (c : Int) e = e := by
  induction e generalizing c with
  | Var n =>
    simp only [hasFreeFrom, decide_eq_false_iff_not, Nat.not_le] at h
    simp [Sb_substTop_no_shift_back.shiftGo, h]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [hasFreeFrom] at h
    simp only [Sb_substTop_no_shift_back.shiftGo]
    have hcut : 1 + (c : Int) = ((c + 1 : Nat) : Int) := by omega
    rw [hcut, ih h]
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_false_iff] at h
    simp only [Sb_substTop_no_shift_back.shiftGo, ih1 h.1, ih2 h.2]

theorem Sb_subst_eq_of_hasFreeFrom_false {k n : Nat} {s e : Expr} (hle : k ≤ n)
    (h : hasFreeFrom k e = false) :
    Sb_substTop_no_shift_back.subst n s e = e := by
  induction e generalizing k n s with
  | Var m =>
    simp only [hasFreeFrom, decide_eq_false_iff_not, Nat.not_le] at h
    simp only [Sb_substTop_no_shift_back.subst]
    split
    · omega
    · rfl
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [hasFreeFrom] at h
    simp only [Sb_substTop_no_shift_back.subst, ih (k := k + 1) (n := n + 1) (by omega) h]
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_false_iff] at h
    simp only [Sb_substTop_no_shift_back.subst, ih1 hle h.1, ih2 hle h.2]

theorem hasFreeFrom_Sb_subst_closed {n : Nat} {s e : Expr}
    (he : hasFreeFrom (n + 1) e = false) (hs : hasFreeFrom 0 s = false) :
    hasFreeFrom n (Sb_substTop_no_shift_back.subst n s e) = false := by
  induction e generalizing n s with
  | Var m =>
    simp only [hasFreeFrom, decide_eq_false_iff_not, Nat.not_le] at he
    simp only [Sb_substTop_no_shift_back.subst]
    split
    · exact hasFreeFrom_false_mono (Nat.zero_le n) hs
    · simp only [hasFreeFrom, decide_eq_false_iff_not, Nat.not_le]
      omega
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [hasFreeFrom] at he
    simp only [Sb_substTop_no_shift_back.subst, hasFreeFrom]
    have hsh : Sb_substTop_no_shift_back.shift 1 s = s :=
      Sb_shiftGo_eq_of_hasFreeFrom_false hs
    rw [hsh]
    exact ih he hs
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_false_iff] at he
    simp only [Sb_substTop_no_shift_back.subst, hasFreeFrom, ih1 he.1 hs, ih2 he.2 hs]
    rfl

theorem getTyp_append_eq_of_hasFreeFrom_false (D G1 G2 : Ctx) {e : Expr}
    (h : hasFreeFrom D.length e = false) :
    getTyp (D ++ G1) e = getTyp (D ++ G2) e := by
  induction e generalizing D with
  | Var n =>
    simp only [hasFreeFrom, decide_eq_false_iff_not, Nat.not_le] at h
    simp only [getTyp_var, List.getElem?_append_left h]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [hasFreeFrom] at h
    simp only [getTyp_abs]
    have h' : hasFreeFrom (t :: D).length e = false := by simpa [List.length_cons] using h
    exact congrArg (Option.map (TFun t)) (ih (t :: D) h')
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_false_iff] at h
    simp only [getTyp_app, ih1 D h.1, ih2 D h.2]

theorem getTyp_Sb_subst_closed (D G : Ctx) {A : Typ} {s e : Expr}
    (hs0 : hasFreeFrom 0 s = false) (hs : getTyp [] s = some A)
    (he : hasFreeFrom (D.length + 1) e = false) :
    getTyp (D ++ G) (Sb_substTop_no_shift_back.subst D.length s e) = getTyp (D ++ [A]) e := by
  induction e generalizing D with
  | Var m =>
    simp only [hasFreeFrom, decide_eq_false_iff_not, Nat.not_le] at he
    simp only [Sb_substTop_no_shift_back.subst]
    split
    · rename_i hm
      subst hm
      have h1 : getTyp (D ++ G) s = getTyp [] s :=
        getTyp_append_eq_of_hasFreeFrom_false [] (D ++ G) [] hs0
      rw [h1, hs, getTyp_var, List.getElem?_append_right (Nat.le_refl _)]
      simp
    · rename_i hne
      have hlt : m < D.length := by omega
      simp only [getTyp_var, List.getElem?_append_left hlt]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [hasFreeFrom] at he
    simp only [Sb_substTop_no_shift_back.subst, getTyp_abs]
    have hsh : Sb_substTop_no_shift_back.shift 1 s = s :=
      Sb_shiftGo_eq_of_hasFreeFrom_false hs0
    rw [hsh]
    have he' : hasFreeFrom ((t :: D).length + 1) e = false := by simpa [List.length_cons] using he
    exact congrArg (Option.map (TFun t)) (ih (t :: D) he')
  | App e1 e2 ih1 ih2 =>
    simp only [hasFreeFrom, Bool.or_eq_false_iff] at he
    simp only [Sb_substTop_no_shift_back.subst, getTyp_app, ih1 D he.1, ih2 D he.2]

theorem allRedexesClosed_pstep (e : Expr) (hc : allRedexesClosed e = true) :
    (∀ k, hasFreeFrom k e = false →
      hasFreeFrom k
        (Sb_substTop_no_shift_back.fromMaybe e (Sb_substTop_no_shift_back.pstep e)) = false) ∧
    (∀ ctx T, getTyp ctx e = some T →
      getTyp ctx
        (Sb_substTop_no_shift_back.fromMaybe e (Sb_substTop_no_shift_back.pstep e)) = some T) := by
  match e with
  | Var _ => exact ⟨fun _ h => h, fun _ _ h => h⟩
  | EBool _ => exact ⟨fun _ h => h, fun _ _ h => h⟩
  | Abs t e1 =>
    simp only [allRedexesClosed] at hc
    obtain ⟨ihf, iht⟩ := allRedexesClosed_pstep e1 hc
    refine ⟨fun k hk => ?_, fun ctx T hT => ?_⟩
    · rw [Sb_fromMaybe_pstep_abs]
      exact ihf (k + 1) hk
    · obtain ⟨U, rfl, hU⟩ := getTyp_abs_some hT
      rw [Sb_fromMaybe_pstep_abs, getTyp_abs, iht (t :: ctx) U hU]
      rfl
  | App e1 e2 =>
    match e1 with
    | Abs t body =>
      rw [Sb_fromMaybe_pstep_app_abs]
      cases hb0 : hasFreeFrom 0 body with
      | false =>
        simp only [allRedexesClosed, hb0, Bool.not_false, ↓reduceIte] at hc
        obtain ⟨ihbf, ihbt⟩ := allRedexesClosed_pstep body hc
        have hb'0 : hasFreeFrom 0
            (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)) = false :=
          ihbf 0 hb0
        have hsub : Sb_substTop_no_shift_back.subst 0
            (Sb_substTop_no_shift_back.shift 1
              (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2)))
            (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)) =
            Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body) :=
          Sb_subst_eq_of_hasFreeFrom_false (Nat.le_refl 0) hb'0
        rw [hsub]
        refine ⟨fun k _ => hasFreeFrom_false_mono (Nat.zero_le k) hb'0, fun ctx T hT => ?_⟩
        obtain ⟨A, h1, _⟩ := getTyp_app_some hT
        obtain ⟨U, hfun, hbody⟩ := getTyp_abs_some h1
        injection hfun with ht hu
        subst ht; subst hu
        have hbt := ihbt (A :: ctx) T hbody
        have hctx := getTyp_append_eq_of_hasFreeFrom_false [] ctx (A :: ctx) hb'0
        simpa using hctx.trans hbt
      | true =>
        simp only [allRedexesClosed, hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨hb1, ha0⟩, hcb⟩, hca⟩ := hc
        obtain ⟨ihbf, ihbt⟩ := allRedexesClosed_pstep body hcb
        obtain ⟨ihaf, ihat⟩ := allRedexesClosed_pstep e2 hca
        have hb'1 : hasFreeFrom 1
            (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)) = false :=
          ihbf 1 hb1
        have ha'0 : hasFreeFrom 0
            (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2)) = false :=
          ihaf 0 ha0
        have hsh : Sb_substTop_no_shift_back.shift 1
            (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2)) =
            Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2) :=
          Sb_shiftGo_eq_of_hasFreeFrom_false ha'0
        rw [hsh]
        have hres0 : hasFreeFrom 0 (Sb_substTop_no_shift_back.subst 0
            (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2))
            (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body))) = false :=
          hasFreeFrom_Sb_subst_closed hb'1 ha'0
        refine ⟨fun k _ => hasFreeFrom_false_mono (Nat.zero_le k) hres0, fun ctx T hT => ?_⟩
        obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        obtain ⟨U, hfun, hbody⟩ := getTyp_abs_some h1
        injection hfun with ht hu
        subst ht; subst hu
        have hbt := ihbt (A :: ctx) T hbody
        have hat := ihat ctx A h2
        have ha_nil : getTyp []
            (Sb_substTop_no_shift_back.fromMaybe e2 (Sb_substTop_no_shift_back.pstep e2)) = some A := by
          simpa using (getTyp_append_eq_of_hasFreeFrom_false [] [] ctx ha'0).trans hat
        have hb_one : getTyp [A]
            (Sb_substTop_no_shift_back.fromMaybe body (Sb_substTop_no_shift_back.pstep body)) = some T := by
          simpa using (getTyp_append_eq_of_hasFreeFrom_false [A] [] ctx hb'1).trans hbt
        simpa using (getTyp_Sb_subst_closed [] ctx ha'0 ha_nil hb'1).trans hb_one
    | Var n =>
      simp only [allRedexesClosed, Bool.true_and] at hc
      obtain ⟨ih2f, ih2t⟩ := allRedexesClosed_pstep e2 hc
      refine ⟨fun k hk => ?_, fun ctx T hT => ?_⟩
      · have hk' := Bool.or_eq_false_iff.mp hk
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact Bool.or_eq_false_iff.mpr ⟨hk'.1, ih2f k hk'.2⟩
      · obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact getTyp_app_of_eq h1 (ih2t ctx A h2)
    | EBool b =>
      simp only [allRedexesClosed, Bool.true_and] at hc
      obtain ⟨ih2f, ih2t⟩ := allRedexesClosed_pstep e2 hc
      refine ⟨fun k hk => ?_, fun ctx T hT => ?_⟩
      · have hk' := Bool.or_eq_false_iff.mp hk
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact Bool.or_eq_false_iff.mpr ⟨rfl, ih2f k hk'.2⟩
      · obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact getTyp_app_of_eq h1 (ih2t ctx A h2)
    | App f a =>
      simp only [allRedexesClosed, Bool.and_eq_true] at hc
      obtain ⟨ih1f, ih1t⟩ := allRedexesClosed_pstep (App f a) hc.1
      obtain ⟨ih2f, ih2t⟩ := allRedexesClosed_pstep e2 hc.2
      refine ⟨fun k hk => ?_, fun ctx T hT => ?_⟩
      · have hk' := Bool.or_eq_false_iff.mp hk
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact Bool.or_eq_false_iff.mpr ⟨ih1f k hk'.1, ih2f k hk'.2⟩
      · obtain ⟨A, h1, h2⟩ := getTyp_app_some hT
        rw [Sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
        exact getTyp_app_of_eq (ih1t ctx (TFun A T) h1) (ih2t ctx A h2)
termination_by sizeSTLC e
decreasing_by all_goals (simp [sizeSTLC]; try omega)

/-! ## Part 2 of BS: `typeShift` changes the term's type -/

theorem getTyp_Sb_shiftGo_one_self (D : Ctx) (e : Expr) :
    getTyp D (Sb_substTop_no_shift_back.shiftGo 1 (D.length : Int) e) = getTyp D e := by
  induction e generalizing D with
  | Var n =>
    simp only [Sb_substTop_no_shift_back.shiftGo, Int.toNat_natCast]
    split
    · rfl
    · rename_i hge
      have hidx : ((n : Int) + 1).toNat = n + 1 := by omega
      rw [hidx, getTyp_var, getTyp_var, List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by omega)]
  | EBool _ => rfl
  | Abs t e ih =>
    simp only [Sb_substTop_no_shift_back.shiftGo, getTyp_abs]
    have hlen : 1 + (D.length : Int) = ((t :: D).length : Int) := by
      simp only [List.length_cons]
      omega
    rw [hlen]
    exact congrArg (Option.map (TFun t)) (ih (t :: D))
  | App e1 e2 ih1 ih2 =>
    simp only [Sb_substTop_no_shift_back.shiftGo, getTyp_app, ih1 D, ih2 D]

theorem getTyp_Sb_shift_one_nil (e : Expr) :
    getTyp [] (Sb_substTop_no_shift_back.shift 1 e) = getTyp [] e :=
  getTyp_Sb_shiftGo_one_self [] e

theorem typeShift_sound (ctx : Ctx) (e : Expr) {T : Typ}
    (ht : getTyp ctx e = some T) (hs : typeShift ctx e = true) :
    ∃ e', Sb_substTop_no_shift_back.pstep e = some e' ∧ getTyp ctx e' ≠ some T := by
  match e with
  | Var _ => simp [typeShift] at hs
  | EBool _ => simp [typeShift] at hs
  | Abs t e1 =>
    simp only [typeShift] at hs
    obtain ⟨U, rfl, hU⟩ := getTyp_abs_some ht
    obtain ⟨e1', hstep, hne⟩ := typeShift_sound (t :: ctx) e1 hU hs
    refine ⟨Abs t e1', ?_, ?_⟩
    · simp [Sb_substTop_no_shift_back.pstep, hstep]
    · intro heq
      obtain ⟨U', hfun, hU'⟩ := getTyp_abs_some heq
      injection hfun with _ hu
      subst hu
      exact hne hU'
  | App e1 e2 =>
    match e1 with
    | Abs t body =>
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      obtain ⟨U, hfun, hbody⟩ := getTyp_abs_some h1
      injection hfun with ht' hu
      subst ht'; subst hu
      cases body with
      | EBool _ => simp [typeShift] at hs
      | Abs _ _ => simp [typeShift] at hs
      | App _ _ => simp [typeShift] at hs
      | Var m =>
        cases m with
        | succ k =>
          simp only [typeShift, bne_iff_ne] at hs
          simp only [getTyp_var] at hbody
          have hk : ctx[k]? = some T := hbody
          refine ⟨Var (k + 1), ?_, ?_⟩
          · simp [Sb_substTop_no_shift_back.pstep, Sb_substTop_no_shift_back.fromMaybe,
              Sb_substTop_no_shift_back.substTop, Sb_substTop_no_shift_back.subst]
          · rw [getTyp_var, ← hk]
            exact Ne.symm hs
        | zero =>
          simp only [getTyp_var] at hbody
          have hAT : A = T := Option.some.inj hbody
          subst hAT
          cases e2 with
          | Var k =>
            simp only [typeShift, bne_iff_ne] at hs
            simp only [getTyp_var] at h2
            refine ⟨Var (k + 1), ?_, ?_⟩
            · simp [Sb_substTop_no_shift_back.pstep, Sb_substTop_no_shift_back.fromMaybe,
                Sb_substTop_no_shift_back.substTop, Sb_substTop_no_shift_back.subst,
                Sb_substTop_no_shift_back.shift, Sb_substTop_no_shift_back.shiftGo]
            · rw [getTyp_var, ← h2]
              exact Ne.symm hs
          | EBool b => simp [typeShift] at hs
          | Abs t2 b2 =>
            simp only [typeShift, Bool.and_eq_true, List.isEmpty_iff] at hs
            obtain ⟨rfl, harg⟩ := hs
            obtain ⟨arg', hstep, hne⟩ := typeShift_sound [] (Abs t2 b2) h2 harg
            refine ⟨Sb_substTop_no_shift_back.shift 1 arg', ?_, ?_⟩
            · change some (Sb_substTop_no_shift_back.subst 0
                (Sb_substTop_no_shift_back.shift 1
                  (Sb_substTop_no_shift_back.fromMaybe (Abs t2 b2)
                    (Sb_substTop_no_shift_back.pstep (Abs t2 b2))))
                (Var 0)) = _
              rw [hstep]
              rfl
            · rw [getTyp_Sb_shift_one_nil]
              exact hne
          | App f a =>
            simp only [typeShift, Bool.and_eq_true, List.isEmpty_iff] at hs
            obtain ⟨rfl, harg⟩ := hs
            obtain ⟨arg', hstep, hne⟩ := typeShift_sound [] (App f a) h2 harg
            refine ⟨Sb_substTop_no_shift_back.shift 1 arg', ?_, ?_⟩
            · change some (Sb_substTop_no_shift_back.subst 0
                (Sb_substTop_no_shift_back.shift 1
                  (Sb_substTop_no_shift_back.fromMaybe (App f a)
                    (Sb_substTop_no_shift_back.pstep (App f a))))
                (Var 0)) = _
              rw [hstep]
              rfl
            · rw [getTyp_Sb_shift_one_nil]
              exact hne
    | Var n =>
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      simp only [typeShift, allRedexesClosed, Bool.false_and, Bool.false_or, Bool.and_true] at hs
      obtain ⟨e2', hstep2, hne2⟩ := typeShift_sound ctx e2 h2 hs
      refine ⟨_, Sb_pstep_app_nonabs_some_right (fun _ _ => by simp) hstep2, ?_⟩
      intro heq
      obtain ⟨A', h1', h2'⟩ := getTyp_app_some heq
      have hfun : TFun A' T = TFun A T := Option.some.inj (h1'.symm.trans h1)
      injection hfun with hA _
      subst hA
      exact hne2 h2'
    | EBool b =>
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      simp only [typeShift, allRedexesClosed, Bool.false_and, Bool.false_or, Bool.and_true] at hs
      obtain ⟨e2', hstep2, hne2⟩ := typeShift_sound ctx e2 h2 hs
      refine ⟨_, Sb_pstep_app_nonabs_some_right (fun _ _ => by simp) hstep2, ?_⟩
      intro heq
      obtain ⟨A', h1', h2'⟩ := getTyp_app_some heq
      have hfun : TFun A' T = TFun A T := Option.some.inj (h1'.symm.trans h1)
      injection hfun with hA _
      subst hA
      exact hne2 h2'
    | App f a =>
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      simp only [typeShift, Bool.or_eq_true, Bool.and_eq_true] at hs
      rcases hs with ⟨hs1, hc2⟩ | ⟨hs2, hc1⟩
      · obtain ⟨e1', hstep1, hne1⟩ := typeShift_sound ctx (App f a) h1 hs1
        have h2' := (allRedexesClosed_pstep e2 hc2).2 ctx A h2
        refine ⟨_, Sb_pstep_app_nonabs_some_left (fun _ _ => by simp) hstep1, ?_⟩
        intro heq
        obtain ⟨A', h1', h2''⟩ := getTyp_app_some heq
        have hA : A' = A := Option.some.inj (h2''.symm.trans h2')
        subst hA
        exact hne1 h1'
      · obtain ⟨e2', hstep2, hne2⟩ := typeShift_sound ctx e2 h2 hs2
        have h1' := (allRedexesClosed_pstep (App f a) hc1).2 ctx (TFun A T) h1
        refine ⟨_, Sb_pstep_app_nonabs_some_right (fun _ _ => by simp) hstep2, ?_⟩
        intro heq
        obtain ⟨A', h1'', h2'⟩ := getTyp_app_some heq
        have hfun : TFun A' T = TFun A T := Option.some.inj (h1''.symm.trans h1')
        injection hfun with hA _
        subst hA
        exact hne2 h2'
termination_by sizeSTLC e
decreasing_by all_goals (subst_vars; simp [sizeSTLC]; try omega)

/-! ## Bug Soundness (BS) -/

/-- **BS**: every valid input satisfying `member` fails `prop_SinglePreserve` on the buggy code. -/
theorem bug_sound (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨T, hT⟩ := isJust_eq_true_iff.mp hv
  have hbad : ∃ e', Sb_substTop_no_shift_back.pstep x.e = some e' ∧ getTyp [] e' ≠ some T := by
    simp only [member, Bool.or_eq_true] at hm
    rcases hm with hout | hts
    · obtain ⟨⟨e', hstep⟩, hfree⟩ := outermostInRedex_false_sound 0 x.e hout
      rw [hstep] at hfree
      have hnone : getTyp [] e' = none := getTyp_eq_none_of_hasFreeFrom (ctx := []) hfree
      exact ⟨e', hstep, by simp [hnone]⟩
    · exact typeShift_sound [] x.e hT hts
  obtain ⟨e', hstep, hne⟩ := hbad
  intro hp
  apply hp
  simp only [SpecSb_substTop_no_shift_back.prop_SinglePreserve, hT, Option.some.injEq]
  cases hm_eq : mtypeCheck (Sb_substTop_no_shift_back.pstep x.e) T with
  | false => rfl
  | true =>
    exfalso
    exact hne (mtypeCheck_eq_true_iff.mp hm_eq e' hstep)

end STLC.Claims.substTop_no_shift_back
