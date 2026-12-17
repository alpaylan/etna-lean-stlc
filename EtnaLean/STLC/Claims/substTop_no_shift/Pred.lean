import EtnaLean.STLC.Variants.Sb_substTop_no_shift
import EtnaLean.STLC.Variants.SpecSb_substTop_no_shift
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/substTop_no_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/substTop_no_shift/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_substTop_no_shift`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.substTop_no_shift
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_substTop_no_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- Checks whether `Var d` occurs in a rigid position of `e` (reachable without entering any
    beta-redex), guaranteeing that `Var d` still occurs free after one parallel step. -/
def hasRigidVar (d : Nat) : Expr → Bool
  | Var m => m == d
  | EBool _ => false
  | Abs _ body => hasRigidVar (d + 1) body
  | App (Abs _ _) _ => false
  | App e1 e2 => hasRigidVar d e1 || hasRigidVar d e2

/-- Checks whether every beta-redex `(λ t. e1) e2` inside `e` has `e1` closed up to `t`
    (no free variables escaping the redex binder), which guarantees `e` preserves its type
    under one parallel step. -/
def preservesType : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ body => preservesType body
  | App (Abs t e1) e2 => isJust (getTyp [t] e1) && preservesType e1 && preservesType e2
  | App e1 e2 => preservesType e1 && preservesType e2

/-- Inside one or more enclosing redex bodies, checks whether `e` has a surviving variable `Var m`
    whose index is out of bounds once the enclosing redex binders are dropped (`m ≥ k`) and strictly
    above every non-redex binder inside the outermost enclosing redex (`m > kInside`), so no
    enclosing redex captures it. -/
def hasHighVarInBody (k kInside : Nat) : Expr → Bool
  | Var m => m >= k && m > kInside
  | EBool _ => false
  | Abs _ body => hasHighVarInBody (k + 1) (kInside + 1) body
  | App (Abs _ e1) _ => hasHighVarInBody k kInside e1
  | App e1 e2 => hasHighVarInBody k kInside e1 || hasHighVarInBody k kInside e2

/-- At binder depth `k` outside any redex, checks whether `e` contains a surviving redex whose
    reduction leaves an out-of-bounds variable (either via `hasHighVarInBody` in its body, or in
    its argument when the body has a rigid occurrence of `Var 0`). -/
def hasUnboundAfterStep (k : Nat) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs _ body => hasUnboundAfterStep (k + 1) body
  | App (Abs _ e1) e2 =>
    hasHighVarInBody k 0 e1 || (hasRigidVar 0 e1 && hasUnboundAfterStep k e2)
  | App e1 e2 => hasUnboundAfterStep k e1 || hasUnboundAfterStep k e2

/-- Checks whether `e` has a rigid occurrence of `Var Δ.length` whose `App` siblings along the
    path are closed in `Δ` and satisfy `preservesType`, so a type change in the substituted
    argument propagates out of `e`. -/
def hasCleanRigidVar (Δ : Ctx) : Expr → Bool
  | Var m => m == Δ.length
  | EBool _ => false
  | Abs s body => hasCleanRigidVar (s :: Δ) body
  | App (Abs _ _) _ => false
  | App e1 e2 =>
    (hasCleanRigidVar Δ e1 && isJust (getTyp Δ e2) && preservesType e2) ||
    (hasCleanRigidVar Δ e2 && isJust (getTyp Δ e1) && preservesType e1)

/-- Checks whether a sibling subterm `s` inside a redex body (at local binder context `Δ` under
    redex binder `t`) keeps its type after parallel reduction and unshifted substitution. -/
def bodySibPreserves (Δ : Ctx) (t : Typ) (argOk : Bool) (s : Expr) : Bool :=
  preservesType s && (isJust (getTyp Δ s) || (argOk && isJust (getTyp (Δ ++ [t]) s)))

/-- Inside a single redex body `(λ t. e1) e2` at outer context `ctx`, checks whether `e1` has a
    rigid free variable `Var m` (`m > Δ.length`) referring to `ctx[i]` where `ctx[i + 1]? ≠ ctx[i]?`,
    with all `App` siblings along the path preserving their types. -/
def bodyTypeMismatch (ctx : Ctx) (t : Typ) (argOk : Bool) (Δ : Ctx) : Expr → Bool
  | Var m =>
    if m > Δ.length then
      let i := m - Δ.length - 1
      ctx[i + 1]? != ctx[i]?
    else false
  | EBool _ => false
  | Abs s body => bodyTypeMismatch ctx t argOk (s :: Δ) body
  | App (Abs _ _) _ => false
  | App a b =>
    (bodyTypeMismatch ctx t argOk Δ a && bodySibPreserves Δ t argOk b) ||
    (bodyTypeMismatch ctx t argOk Δ b && bodySibPreserves Δ t argOk a)

/-- At outer context `ctx`, checks whether `e` contains a surviving redex whose missing down-shift
    changes the type of a rigid free variable (with type-preserving `App` siblings along the path
    to the root). -/
def hasSingleRedexTypeChange (ctx : Ctx) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs t body => hasSingleRedexTypeChange (t :: ctx) body
  | App (Abs t e1) e2 =>
    bodyTypeMismatch ctx t (preservesType e2) [] e1 ||
    (hasCleanRigidVar [] e1 && hasSingleRedexTypeChange ctx e2)
  | App e1 e2 =>
    (preservesType e2 && hasSingleRedexTypeChange ctx e1) ||
    (preservesType e1 && hasSingleRedexTypeChange ctx e2)

/-- b(x): `x.e` contains a surviving beta-redex where omitting the de Bruijn down-shift either
    leaves a variable out of bounds (`hasUnboundAfterStep`) or shifts a rigid free variable onto
    an outer binder of a different type (`hasSingleRedexTypeChange`). -/
def member (x : Input) : Bool :=
  hasUnboundAfterStep 0 x.e || hasSingleRedexTypeChange [] x.e


end STLC.Claims.substTop_no_shift
