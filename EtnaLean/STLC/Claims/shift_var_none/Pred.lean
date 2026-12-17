import EtnaLean.STLC.Variants.Sb_shift_var_none
import EtnaLean.STLC.Variants.SpecSb_shift_var_none
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/shift_var_none: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/shift_var_none/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_shift_var_none`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.shift_var_none
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_shift_var_none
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
  | App e1 e2 => hasRedex e1 || hasRedex e2
  | _ => false

/-- True if `Var 0` occurs in `e` at depth 0 along non-redex `App` nodes (never under `Abs` or
another beta-redex), so an enclosing redex cannot discard its argument and places it at depth 0. -/
def usesVar0Directly : Expr → Bool
  | Var 0 => true
  | App (Abs _ _) _ => false
  | App e1 e2 => usesVar0Directly e1 || usesVar0Directly e2
  | _ => false

/-- True if `e` (already inside a beta-redex body) contains a `Var m` on a non-discarded path
with `m ≥ d`, where `d ≥ 1` tracks surviving non-redex `Abs` binders. Such a variable is never
substituted by any enclosing redex and becomes out of bounds when unshifted. -/
def hasEscapingVar (d : Nat) : Expr → Bool
  | Var m => m >= d
  | EBool _ => false
  | Abs _ body => hasEscapingVar (d + 1) body
  | App (Abs _ body) arg =>
    hasEscapingVar d body || (usesVar0Directly body && hasEscapingVar d arg)
  | App e1 e2 => hasEscapingVar d e1 || hasEscapingVar d e2

/-- True if `e` contains a beta-redex on a non-discarded path that leaves an unshifted variable
out of bounds of the surviving (`d` non-redex `Abs`) binders. -/
def hasOobRedex (d : Nat) : Expr → Bool
  | Abs _ body => hasOobRedex (d + 1) body
  | App (Abs _ body) arg =>
    hasEscapingVar (max d 1) body ||
    (usesVar0Directly body && hasOobRedex d arg)
  | App e1 e2 => hasOobRedex d e1 || hasOobRedex d e2
  | _ => false

/-- True if `e` is `k` nested `Abs` binders around a variable `Var m` (`m > k`, bound outside
the enclosing beta-redex) whose outer binder type `ctx[m - k - 1]?` differs from the adjacent
outer binder type `ctx[m - k]?` that `Var m` lands on without shifting. -/
def shiftedVarMismatch (ctx : Ctx) (k : Nat) : Expr → Bool
  | Var m => m > k && ctx[m - k - 1]? != ctx[m - k]?
  | Abs _ body => shiftedVarMismatch ctx (k + 1) body
  | _ => false

/-- True if `e` has a beta-redex whose body is a chain of `Abs` around a free variable whose
unshifted binder has a different type, reached through `Abs` binders, identity redexes
`(λ_. Var 0) arg`, and `App` nodes whose sibling branch contains no redexes. -/
def hasTypeMismatchSpine (ctx : Ctx) : Expr → Bool
  | Abs t body => hasTypeMismatchSpine (t :: ctx) body
  | App (Abs _ body) arg =>
    shiftedVarMismatch ctx 0 body ||
    (body == Var 0 && hasTypeMismatchSpine ctx arg)
  | App e1 e2 =>
    (!hasRedex e1 && hasTypeMismatchSpine ctx e2) ||
    (!hasRedex e2 && hasTypeMismatchSpine ctx e1)
  | _ => false

/-- b(x): `x.e` triggers `shift_var_none` either because a beta-redex leaves an unshifted
variable out of bounds of the surviving binders (`hasOobRedex`), or because a beta-redex leaves
an unshifted free variable pointing to an outer binder of a different type along a spine where
no sibling reduction can compensate (`hasTypeMismatchSpine`). -/
def member (x : Input) : Bool :=
  hasOobRedex 0 x.e || hasTypeMismatchSpine [] x.e


end STLC.Claims.shift_var_none
