import EtnaLean.STLC.Variants.Sb_subst_abs_no_incr
import EtnaLean.STLC.Variants.SpecSb_subst_abs_no_incr
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/subst_abs_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/subst_abs_no_incr/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_subst_abs_no_incr`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.subst_abs_no_incr
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_subst_abs_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- True if `e` contains any beta-redex `App (Abs _ _) _`. -/
def hasRedex : Expr → Bool
  | Abs _ body => hasRedex body
  | App (Abs _ _) _ => true
  | App f a => hasRedex f || hasRedex a
  | _ => false

/-- True if `e` contains any `Var` node. -/
def hasVar : Expr → Bool
  | Var _ => true
  | Abs _ body => hasVar body
  | App f a => hasVar f || hasVar a
  | _ => false

/-- True if `e` contains `Var 0` at any binder depth. -/
def hasVar0 : Expr → Bool
  | Var 0 => true
  | Abs _ body => hasVar0 body
  | App f a => hasVar0 f || hasVar0 a
  | _ => false

/-- True if every `Abs` in `e` outside a redex head has no `Var` in its body. -/
def flatVars : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ body => !hasVar body
  | App (Abs _ b) a => flatVars b && flatVars a
  | App f a => flatVars f && flatVars a

/-- True if, inside a redex body whose parameter has type `tArg`, at binder depth `d` with
outermost inner binder `tOuter` and innermost inner binder `tInner`, no variable under a nested
`Abs` (`d ≥ 1`) changes type under `subst_abs_no_incr`: every `Var 0` has `tInner = tArg` and
every `Var d` has `tOuter = tArg`. -/
def substClean (tArg : Typ) (d : Nat) (tOuter tInner : Typ) : Expr → Bool
  | Var m =>
    if d == 0 then true
    else if m == 0 then tInner == tArg
    else if m == d then tOuter == tArg
    else true
  | EBool _ => true
  | Abs t body =>
    let tOut := if d == 0 then t else tOuter
    substClean tArg (d + 1) tOut t body
  | App f a =>
    substClean tArg d tOuter tInner f && substClean tArg d tOuter tInner a

/-- Purely structural sufficient condition guaranteeing that `e` preserves its type under `pstep`:
every redex either has no variables in its body, has no variables inside non-redex lambdas, or
has a redex-free body whose nested binders match `tArg` at every `Var 0` and `Var d`. -/
def isSafe : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ body => isSafe body
  | App (Abs tArg e1) e2 =>
    !hasVar e1 ||
    (flatVars e1 && isSafe e2) ||
    (!hasRedex e1 && substClean tArg 0 tArg tArg e1 && isSafe e2)
  | App f a => isSafe f && isSafe a

/-- True if a subterm `e` inside a redex body (at depth `d` with parameter type `tArg` and
outermost/innermost inner binder types `tOuter`/`tInner`) keeps its exact original type after both
`pstep` and the enclosing redex's substitution. -/
def bodyPreserved (tArg : Typ) (argSafe : Bool) (d : Nat) (tOuter tInner : Typ) (e : Expr) : Bool :=
  !hasVar e || (!hasRedex e && substClean tArg d tOuter tInner e && (argSafe || !hasVar0 e))

/-- Syntactic failure strength guaranteed for a subterm after stepping:
- `unknown`: no guarantee;
- `wrongType`: result does not have the subterm's original type;
- `wrongRet`: result is neither the original type nor any function type with the same return type;
- `illTyped`: result does not typecheck at all (`none`). -/
inductive FailLevel
  | unknown
  | wrongType
  | wrongRet
  | illTyped
  deriving BEq

/-- Syntactic failure level of a redex body `e` (for redex parameter type `tArg`, with argument
safety `argSafe` and argument failure level `argFail`) at nested-`Abs` depth `d` with outermost
inner binder `tOuter` and innermost inner binder `tInner`. Stops at inner beta-redexes. -/
def bodyFail (tArg : Typ) (argSafe : Bool) (argFail : FailLevel)
    (d : Nat) (tOuter tInner : Typ) : Expr → FailLevel
  | Var m =>
    if d == 0 then
      if m == 0 then argFail else .unknown
    else if m == 0 then
      if argFail == .illTyped then .illTyped
      else if argSafe && tInner != tArg then .wrongType
      else .unknown
    else if m == d then
      if tOuter != tArg then .wrongType else .unknown
    else .unknown
  | EBool _ => .unknown
  | Abs t body =>
    let tOut := if d == 0 then t else tOuter
    match bodyFail tArg argSafe argFail (d + 1) tOut t body with
    | .illTyped => .illTyped
    | .unknown => .unknown
    | _ => .wrongRet
  | App (Abs _ _) _ => .unknown
  | App f a =>
    let fs := bodyFail tArg argSafe argFail d tOuter tInner f
    let as_ := bodyFail tArg argSafe argFail d tOuter tInner a
    if fs == .illTyped || as_ == .illTyped then .illTyped
    else if d > 0 && f == Var 0 && argSafe && tArg == TBool then .illTyped
    else if d > 0 && f == Var d && tOuter == TBool then .illTyped
    else if d == 1 && argSafe && ((f == Var 1 && a == Var 0) || (f == Var 0 && a == Var 1)) then .illTyped
    else if fs == .wrongRet then .wrongType
    else if as_ != .unknown && bodyPreserved tArg argSafe d tOuter tInner f then .illTyped
    else if fs != .unknown && bodyPreserved tArg argSafe d tOuter tInner a then .wrongType
    else .unknown

/-- Syntactic failure level of an input term `e`, propagating a guaranteed mismatch in a redex
body through enclosing `Abs`, non-redex `App`, and redex-argument `Var 0` positions without
allowing cancellation. -/
def exprFail : Expr → FailLevel
  | Var _ => .unknown
  | EBool _ => .unknown
  | Abs _ body =>
    match exprFail body with
    | .illTyped => .illTyped
    | .unknown => .unknown
    | _ => .wrongRet
  | App (Abs tArg e1) e2 =>
    bodyFail tArg (isSafe e2) (exprFail e2) 0 tArg tArg e1
  | App f a =>
    let fs := exprFail f
    let as_ := exprFail a
    if fs == .illTyped || as_ == .illTyped then .illTyped
    else if fs == .wrongRet then .wrongType
    else if as_ != .unknown && isSafe f then .illTyped
    else if fs != .unknown && isSafe a then .wrongType
    else .unknown

/-- b(x): `x.e` contains an uncancellable `subst_abs_no_incr` type mismatch. -/
def member (x : Input) : Bool :=
  exprFail x.e != .unknown


end STLC.Claims.subst_abs_no_incr
