import EtnaLean.STLC.Variants.Sb_substTop_no_shift_back
import EtnaLean.STLC.Variants.SpecSb_substTop_no_shift_back
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/substTop_no_shift_back: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/substTop_no_shift_back/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_substTop_no_shift_back`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.substTop_no_shift_back
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_substTop_no_shift_back
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- `usesVarDirect k e` holds when `Var k` occurs free in `e` outside any beta-redex. -/
def usesVarDirect (k : Nat) : Expr → Bool
  | Var n => n == k
  | EBool _ => false
  | Abs _ e => usesVarDirect (k + 1) e
  | App (Abs _ _) _ => false
  | App e1 e2 => usesVarDirect k e1 || usesVarDirect k e2

/-- `hasFreeFrom k e` holds when `e` contains a free variable with de Bruijn index `>= k`. -/
def hasFreeFrom (k : Nat) : Expr → Bool
  | Var n => n >= k
  | EBool _ => false
  | Abs _ e => hasFreeFrom (k + 1) e
  | App e1 e2 => hasFreeFrom k e1 || hasFreeFrom k e2

/-- `allRedexesClosed e` holds when every reachable beta-redex in `e` is closed (either its body
is closed and ignores the argument, or its body only uses `Var 0` and its argument is closed),
which guarantees that single-step parallel reduction preserves `e`'s type in any context. -/
def allRedexesClosed : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => allRedexesClosed e
  | App (Abs _ body) arg =>
    if !hasFreeFrom 0 body then
      allRedexesClosed body
    else
      !hasFreeFrom 1 body && !hasFreeFrom 0 arg &&
      allRedexesClosed body && allRedexesClosed arg
  | App e1 e2 => allRedexesClosed e1 && allRedexesClosed e2

/-- `outermostInRedex depth inRedex e` holds when a non-discarded variable referring to the
outermost enclosing `Abs` binder (`Var (depth - 1)`) occurs strictly inside at least one
beta-redex (in its body, or in its argument when its body directly uses `Var 0`). Because
`substTop` omits the `-1` shift back, such a variable escapes out of bounds. -/
def outermostInRedex (depth : Nat) (inRedex : Bool) : Expr → Bool
  | Var n => inRedex && depth > 0 && n == depth - 1
  | EBool _ => false
  | Abs _ e => outermostInRedex (depth + 1) inRedex e
  | App (Abs _ body) arg =>
    let inRedex' := inRedex || (depth > 0)
    outermostInRedex (depth + 1) inRedex' body ||
    (usesVarDirect 0 body && outermostInRedex depth inRedex' arg)
  | App e1 e2 =>
    outermostInRedex depth inRedex e1 || outermostInRedex depth inRedex e2

/-- `typeShift ctx e` holds when, under enclosing `Abs` binders `ctx` and non-redex applications
whose sibling subterms have only closed redexes, there is a beta-redex returning a shifted
variable (`body = Var (k + 1)`, or `body = Var 0` with `arg = Var k`) whose adjacent context
entries have different types (`ctx[k]? ≠ ctx[k + 1]?`), or a top-level identity redex whose
argument satisfies `typeShift []`. -/
def typeShift (ctx : Ctx) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs t e => typeShift (t :: ctx) e
  | App (Abs _ body) arg =>
    match body with
    | Var (k + 1) => ctx[k]? != ctx[k + 1]?
    | Var 0 =>
      match arg with
      | Var k => ctx[k]? != ctx[k + 1]?
      | _ => ctx.isEmpty && typeShift [] arg
    | _ => false
  | App e1 e2 =>
    (typeShift ctx e1 && allRedexesClosed e2) ||
    (typeShift ctx e2 && allRedexesClosed e1)

/-- b(x): `x.e` either references its outermost enclosing binder inside a non-discarded
beta-redex (producing an out-of-bounds variable), or contains an unmasked simple beta-redex
whose unshifted variable lands on a context binder of a different type. -/
def member (x : Input) : Bool :=
  outermostInRedex 0 false x.e || typeShift [] x.e


end STLC.Claims.substTop_no_shift_back
