import EtnaLean.STLC.SpecLib
/-!
# Shared typing equations and specification helpers for STLC

Equational lemmas for `STLC.SpecLib.getTyp`, free-variable non-occurrence (`NoOcc`), and
characterisations of `isJust`, `typeCheck`, and `mtypeCheck`. Shared across `Sf` and mutant claims.

Proof guide: `rocq-etna/stlc/StlcLib.v`.
-/

namespace STLC.SpecLib
open STLC Typ Expr

/-- Type-checking rule for `App`, factored over the two subterm typing results. -/
def appT : Option Typ → Option Typ → Option Typ
  | some (TFun a b), some c => if a = c then some b else none
  | _, _ => none

theorem getTyp_var (ctx : Ctx) (n : Nat) : getTyp ctx (Var n) = ctx[n]? := rfl

theorem getTyp_bool (ctx : Ctx) (b : Bool) : getTyp ctx (EBool b) = some TBool := rfl

theorem getTyp_abs (ctx : Ctx) (t : Typ) (e : Expr) :
    getTyp ctx (Abs t e) = (getTyp (t :: ctx) e).map (TFun t) := by
  simp only [getTyp, Option.bind_eq_bind]
  cases getTyp (t :: ctx) e <;> rfl

theorem getTyp_app (ctx : Ctx) (e1 e2 : Expr) :
    getTyp ctx (App e1 e2) = appT (getTyp ctx e1) (getTyp ctx e2) := by
  simp only [getTyp, Option.bind_eq_bind]
  cases getTyp ctx e1 with
  | none => rfl
  | some t1 =>
    cases t1 with
    | TBool => rfl
    | TFun a b =>
      cases getTyp ctx e2 <;> rfl

theorem getTyp_abs_some {ctx : Ctx} {t : Typ} {e : Expr} {T : Typ}
    (h : getTyp ctx (Abs t e) = some T) :
    ∃ U, T = TFun t U ∧ getTyp (t :: ctx) e = some U := by
  rw [getTyp_abs] at h
  cases h' : getTyp (t :: ctx) e with
  | none => simp [h'] at h
  | some U =>
    simp [h'] at h
    exact ⟨U, h.symm, rfl⟩

theorem getTyp_app_some {ctx : Ctx} {e1 e2 : Expr} {T : Typ}
    (h : getTyp ctx (App e1 e2) = some T) :
    ∃ A, getTyp ctx e1 = some (TFun A T) ∧ getTyp ctx e2 = some A := by
  rw [getTyp_app] at h
  cases h1 : getTyp ctx e1 with
  | none => simp [h1, appT] at h
  | some t1 =>
    cases t1 with
    | TBool => simp [h1, appT] at h
    | TFun a b =>
      cases h2 : getTyp ctx e2 with
      | none => simp [h1, h2, appT] at h
      | some c =>
        simp only [h1, h2, appT] at h
        split at h
        · rename_i heq
          injection h with hb
          subst heq; subst hb
          exact ⟨a, rfl, rfl⟩
        · contradiction

theorem getTyp_app_of_eq {ctx : Ctx} {e1 e2 : Expr} {A B : Typ}
    (h1 : getTyp ctx e1 = some (TFun A B)) (h2 : getTyp ctx e2 = some A) :
    getTyp ctx (App e1 e2) = some B := by
  rw [getTyp_app, h1, h2]
  simp [appT]

/-- `Var j` (counted at the top level of `e`) does not occur free in `e`. -/
def NoOcc (j : Nat) : Expr → Prop
  | Var i => i ≠ j
  | EBool _ => True
  | Abs _ b => NoOcc (j + 1) b
  | App f a => NoOcc j f ∧ NoOcc j a

theorem isJust_eq_true_iff {α : Type} {o : Option α} :
    isJust o = true ↔ ∃ a, o = some a := by
  cases o with
  | none => simp [isJust]
  | some a => simp [isJust]

theorem typeCheck_eq_true_iff {ctx : Ctx} {e : Expr} {t : Typ} :
    typeCheck ctx e t = true ↔ getTyp ctx e = some t := by
  unfold typeCheck
  cases h : getTyp ctx e with
  | none => simp
  | some t' =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    exact eq_comm

theorem mtypeCheck_eq_true_iff {o : Option Expr} {t : Typ} :
    mtypeCheck o t = true ↔ ∀ e', o = some e' → getTyp [] e' = some t := by
  cases o with
  | none => simp [mtypeCheck]
  | some e' =>
    simp [mtypeCheck, typeCheck_eq_true_iff]

end STLC.SpecLib
