import EtnaLean.STLC.Variants.Sb_subst_var_all
import EtnaLean.STLC.Variants.SpecSb_subst_var_all
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/subst_var_all: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/subst_var_all/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_subst_var_all`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.subst_var_all
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_subst_var_all
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- `e` contains a variable whose type in `ctx` differs from `t`. -/
def hasVarOfOtherTyp (ctx : Ctx) (t : Typ) : Expr → Bool
  | Var m =>
    match ctx[m]? with
    | some tm => tm != t
    | none => false
  | EBool _ => false
  | Abs t' e => hasVarOfOtherTyp (t' :: ctx) t e
  | App e1 e2 => hasVarOfOtherTyp ctx t e1 || hasVarOfOtherTyp ctx t e2

/-- Every beta-redex `(λ x:t. e1) e2` inside `e` has only variables of type `t` in its body `e1`. -/
def allRedexBodiesMatchParam (ctx : Ctx) : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs t e => allRedexBodiesMatchParam (t :: ctx) e
  | App (Abs t e1) e2 =>
    !hasVarOfOtherTyp (t :: ctx) t e1 &&
    allRedexBodiesMatchParam (t :: ctx) e1 &&
    allRedexBodiesMatchParam ctx e2
  | App e1 e2 => allRedexBodiesMatchParam ctx e1 && allRedexBodiesMatchParam ctx e2

/-- `e` has only parameter-matching redexes and only variables of type `t`. -/
def bodySafeForParam (ctx : Ctx) (t : Typ) (e : Expr) : Bool :=
  allRedexBodiesMatchParam ctx e && !hasVarOfOtherTyp ctx t e

/-- `e` contains a variable occurrence outside all beta-redexes. -/
def hasExposedVar : Expr → Bool
  | Var _ => true
  | EBool _ => false
  | Abs _ e => hasExposedVar e
  | App (Abs _ _) _ => false
  | App e1 e2 => hasExposedVar e1 || hasExposedVar e2

/-- `e` is zero or more lambdas wrapping a single variable of type `t`. -/
def isLamVarOfTyp (ctx : Ctx) (t : Typ) : Expr → Bool
  | Var m =>
    match ctx[m]? with
    | some tm => tm == t
    | none => false
  | Abs t' e => isLamVarOfTyp (t' :: ctx) t e
  | _ => false

/-- In the non-redex spine of a redex body `e` (with redex parameter type `t`), a variable of
type ≠ `t` occurs in a position where replacing all variables by type `t` cannot preserve `e`'s
type. -/
def bodyHasUncancelledMismatch (ctx : Ctx) (t : Typ) : Expr → Bool
  | Var m =>
    match ctx[m]? with
    | some tm => tm != t
    | none => false
  | EBool _ => false
  | Abs t' e => bodyHasUncancelledMismatch (t' :: ctx) t e
  | App (Abs _ _) _ => false
  | App f a =>
    (bodySafeForParam ctx t f && bodyHasUncancelledMismatch ctx t a) ||
    (bodySafeForParam ctx t a && bodyHasUncancelledMismatch ctx t f) ||
    (match f, a with
     | Var _, Var _ => true
     | _, _ => false) ||
    (match f, getTyp ctx (App f a) with
     | Var _, some resTyp =>
       match t with
       | TFun _ t2 => t2 != resTyp
       | TBool => true
     | _, _ => false)

/-- In the non-redex spine of a redex body `e` (with redex parameter type `t`), replacing all
variables by type `t` forces an ill-typed application. -/
def bodyHasIllTypedApp (ctx : Ctx) (t : Typ) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs t' e => bodyHasIllTypedApp (t' :: ctx) t e
  | App (Abs _ _) _ => false
  | App f a =>
    bodyHasIllTypedApp ctx t f ||
    bodyHasIllTypedApp ctx t a ||
    (bodySafeForParam ctx t f && bodyHasUncancelledMismatch ctx t a) ||
    (match f, a with
     | Var _, Var _ => true
     | Var _, _ =>
       match t with
       | TBool => true
       | TFun t1 _ =>
         bodySafeForParam ctx t a &&
         match getTyp ctx a with
         | some aTyp => t1 != aTyp
         | none => false
     | _, _ => false)

/-- `e` contains a beta-redex that forces an ill-typed term, propagated through lambdas,
non-redex applications, and outer redexes whose body exposes a variable. -/
def hasIllTypedRedex (ctx : Ctx) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs t e => hasIllTypedRedex (t :: ctx) e
  | App (Abs t e1) e2 =>
    (allRedexBodiesMatchParam ctx e2 && bodyHasIllTypedApp (t :: ctx) t e1) ||
    (hasExposedVar e1 && hasIllTypedRedex ctx e2)
  | App e1 e2 =>
    hasIllTypedRedex ctx e1 || hasIllTypedRedex ctx e2

/-- `e` contains a beta-redex with an uncancelled variable-type mismatch (or propagates one
through a lambda, a variable-wrapper redex, an exposed-variable redex with an ill-typed
argument, or a non-redex application with a parameter-matching sibling). -/
def hasTypeBreakingRedex (ctx : Ctx) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs t e => hasTypeBreakingRedex (t :: ctx) e
  | App (Abs t e1) e2 =>
    (allRedexBodiesMatchParam ctx e2 && bodyHasUncancelledMismatch (t :: ctx) t e1) ||
    (hasExposedVar e1 && hasIllTypedRedex ctx e2) ||
    (isLamVarOfTyp (t :: ctx) t e1 && hasTypeBreakingRedex ctx e2)
  | App e1 e2 =>
    hasIllTypedRedex ctx e1 ||
    hasIllTypedRedex ctx e2 ||
    (allRedexBodiesMatchParam ctx e2 && hasTypeBreakingRedex ctx e1) ||
    (allRedexBodiesMatchParam ctx e1 && hasTypeBreakingRedex ctx e2)

/-- `b(x)`: `x.e` contains a beta-redex whose body has an uncancelled variable-type mismatch
relative to the redex parameter type, propagated to the root without erasure or cancellation. -/
def member (x : Input) : Bool := hasTypeBreakingRedex [] x.e


end STLC.Claims.subst_var_all
