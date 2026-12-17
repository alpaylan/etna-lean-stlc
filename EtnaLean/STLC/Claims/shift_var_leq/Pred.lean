import EtnaLean.STLC.Variants.Sb_shift_var_leq
import EtnaLean.STLC.Variants.SpecSb_shift_var_leq
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/shift_var_leq: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/shift_var_leq/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_shift_var_leq`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.shift_var_leq
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_shift_var_leq
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- True when de Bruijn index `d` occurs free in `e`. -/
def hasFreeVar (d : Nat) : Expr → Bool
  | Var m => m == d
  | EBool _ => false
  | Abs _ body => hasFreeVar (d + 1) body
  | App e1 e2 => hasFreeVar d e1 || hasFreeVar d e2

/-- True when de Bruijn index `d` occurs free in `e` beneath at least one `Abs` binder
    (when called initially with `underAbs = false`). -/
def hasFreeVarUnderAbs (underAbs : Bool) (d : Nat) : Expr → Bool
  | Var m => underAbs && (m == d)
  | EBool _ => false
  | Abs _ body => hasFreeVarUnderAbs true (d + 1) body
  | App e1 e2 => hasFreeVarUnderAbs underAbs d e1 || hasFreeVarUnderAbs underAbs d e2

/-- True when de Bruijn index `d` occurs free in `e` along a path that never enters the
    argument of a beta-redex, so single-step parallel reduction cannot erase it. -/
def mustKeepFreeVar (d : Nat) : Expr → Bool
  | Var m => m == d
  | EBool _ => false
  | Abs _ body => mustKeepFreeVar (d + 1) body
  | App (Abs _ body) _ => mustKeepFreeVar (d + 1) body
  | App e1 e2 => mustKeepFreeVar d e1 || mustKeepFreeVar d e2

/-- True when every lambda binder in `e` has domain type `t0`. -/
def noOtherAbs (t0 : Typ) : Expr → Bool
  | Var _ | EBool _ => true
  | Abs t body => decide (t = t0) && noOtherAbs t0 body
  | App e1 e2 => noOtherAbs t0 e1 && noOtherAbs t0 e2

/-- True when every beta-redex in `e` is immune to the `shift` cutoff bug, so single-step
    parallel reduction preserves the type of `e` in `ctx`. -/
def bugFree (ctx : Ctx) : Expr → Bool
  | Var _ | EBool _ => true
  | Abs t body => bugFree (t :: ctx) body
  | App (Abs t1 e1) e2 =>
    bugFree (t1 :: ctx) e1 && bugFree ctx e2 &&
    match ctx with
    | [] => true
    | t0 :: _ => !hasFreeVar 0 e2 || !hasFreeVarUnderAbs false 0 e1 || noOtherAbs t0 e1
  | App e1 e2 => bugFree ctx e1 && bugFree ctx e2

/-- True when subterm `u` (at binder depth `d` inside a triggering redex body, under innermost
    surviving binder `inner`) keeps its type under both single-step reduction and substitution
    of an argument carrying free `Var 0 : t0`. -/
def substSafe (t0 : Typ) (ctx : Ctx) (inner : Option Typ) (d : Nat) (u : Expr) : Bool :=
  bugFree ctx u &&
  (!hasFreeVar d u ||
    match inner with
    | none => (d == 0 && !hasFreeVarUnderAbs false 0 u) || noOtherAbs t0 u
    | some tk => decide (tk = t0) && noOtherAbs t0 u)

/-- True when subterm `u` (at binder depth `d` inside a triggering redex body, under innermost
    surviving binder `inner`) is guaranteed to change type or become ill-typed when an argument
    carrying free `Var 0 : t0` is substituted for variable `d` after parallel reduction. -/
def substBreaks (t0 : Typ) (ctx : Ctx) (inner : Option Typ) (d : Nat) : Expr → Bool
  | Var m =>
    m == d && match inner with
      | some tk => decide (tk ≠ t0)
      | none => false
  | EBool _ => false
  | Abs t body => substBreaks t0 (t :: ctx) (some t) (d + 1) body
  | App (Abs t body) _ =>
    !hasFreeVar 0 body && substBreaks t0 (t :: ctx) inner (d + 1) body
  | App a b =>
    (substBreaks t0 ctx inner d a && substSafe t0 ctx inner d b) ||
    (substSafe t0 ctx inner d a && substBreaks t0 ctx inner d b)

/-- True when `u` passes its parameter `Var 0` at binder depth 0 (outside all binders and
    redexes), with every sibling in a non-redex application bug-free and independent of
    `Var 0`. -/
def usesVar0AtTop (ctx : Ctx) : Expr → Bool
  | Var m => m == 0
  | EBool _ => false
  | Abs _ _ => false
  | App (Abs _ _) _ => false
  | App a b =>
    (usesVar0AtTop ctx a && bugFree ctx b && !hasFreeVar 0 b) ||
    (bugFree ctx a && !hasFreeVar 0 a && usesVar0AtTop ctx b)

/-- True when `e` (well-typed in `ctx`) is guaranteed to fail single-step type preservation
    because a beta-redex under a non-empty context captures free `Var 0` of its argument under
    an incompatible binder, and the resulting type change or error propagates to the root. -/
def breaks (ctx : Ctx) : Expr → Bool
  | Var _ | EBool _ => false
  | Abs t body => breaks (t :: ctx) body
  | App (Abs t1 e1) e2 =>
    let directBug :=
      match ctx with
      | [] => false
      | t0 :: _ =>
        bugFree ctx e2 && mustKeepFreeVar 0 e2 && substBreaks t0 (t1 :: ctx) none 0 e1
    let innerBodyBug :=
      breaks (t1 :: ctx) e1 &&
      (!hasFreeVar 0 e1 || (bugFree ctx e2 && !hasFreeVar 0 e2))
    let innerArgBug :=
      breaks ctx e2 && usesVar0AtTop (t1 :: ctx) e1
    directBug || innerBodyBug || innerArgBug
  | App e1 e2 =>
    (breaks ctx e1 && bugFree ctx e2) || (bugFree ctx e1 && breaks ctx e2)

/-- Predicate `b(x)`: closed well-typed terms guaranteed to fail single-step type preservation
    under the `shift` (`n ≤ c`) cutoff bug. -/
def member (x : Input) : Bool := breaks [] x.e


end STLC.Claims.shift_var_leq
