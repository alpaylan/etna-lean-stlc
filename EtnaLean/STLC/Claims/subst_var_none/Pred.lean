import EtnaLean.STLC.Variants.Sb_subst_var_none
import EtnaLean.STLC.Variants.SpecSb_subst_var_none
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/subst_var_none: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/subst_var_none/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_subst_var_none`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.subst_var_none
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_subst_var_none
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- `hasUnboundSurvivingVar e` holds when `e` contains a variable at a surviving position
(not inside the discarded argument of any beta-redex) outside every non-redex `Abs`. -/
def hasUnboundSurvivingVar : Expr → Bool
  | Var _ => true
  | EBool _ => false
  | Abs _ _ => false
  | App (Abs _ e1) _ => hasUnboundSurvivingVar e1
  | App e1 e2 => hasUnboundSurvivingVar e1 || hasUnboundSurvivingVar e2

/-- `hasRedex e` holds when `e` contains at least one beta-redex `App (Abs _ _) _`. -/
def hasRedex : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs _ e => hasRedex e
  | App (Abs _ _) _ => true
  | App e1 e2 => hasRedex e1 || hasRedex e2

/-- `usesVar c e` holds when de Bruijn index `c` occurs free in `e`. -/
def usesVar (c : Nat) : Expr → Bool
  | Var n => n == c
  | EBool _ => false
  | Abs _ e => usesVar (c + 1) e
  | App e1 e2 => usesVar c e1 || usesVar c e2

/-- `hasUsedRedex e` holds when `e` contains a surviving beta-redex whose body references
its own bound variable. -/
def hasUsedRedex : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs _ e => hasUsedRedex e
  | App (Abs _ e1) _ => usesVar 0 e1 || hasUsedRedex e1
  | App e1 e2 => hasUsedRedex e1 || hasUsedRedex e2

/-- `usesVarWithMismatch t outerType c firstInner e` holds when a redex-free body `e` of a
beta-redex binding type `t` (with immediately enclosing non-redex binder type `outerType`)
contains `Var c` at a position whose replacement binder (`firstInner` if inside an inner
`Abs` of `e`, otherwise `outerType`) does not have type `t`. -/
def usesVarWithMismatch (t : Typ) (outerType : Option Typ) : Nat → Option Typ → Expr → Bool
  | c, firstInner, Var n =>
    if n == c then
      let repl := match firstInner with | some ti => some ti | none => outerType
      repl != some t
    else false
  | _, _, EBool _ => false
  | c, firstInner, Abs t' e =>
    let fi := match firstInner with | some _ => firstInner | none => some t'
    usesVarWithMismatch t outerType (c + 1) fi e
  | c, firstInner, App e1 e2 =>
    usesVarWithMismatch t outerType c firstInner e1 ||
    usesVarWithMismatch t outerType c firstInner e2

/-- `hasIsolatedMismatchedRedex outerType e` holds when `e` contains a surviving beta-redex
`App (Abs t e1) _` whose body `e1` is redex-free and uses its bound variable where the binder
it gets redirected to has type `≠ t`, and every enclosing `App` has a sibling with no surviving
used redex. -/
def hasIsolatedMismatchedRedex (outerType : Option Typ) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs t e => hasIsolatedMismatchedRedex (some t) e
  | App (Abs t e1) _ =>
    !hasRedex e1 && usesVarWithMismatch t outerType 0 none e1
  | App e1 e2 =>
    (!hasUsedRedex e2 && hasIsolatedMismatchedRedex outerType e1) ||
    (!hasUsedRedex e1 && hasIsolatedMismatchedRedex outerType e2)

/-- `member x` holds when `x.e` either has a surviving variable outside all non-redex lambdas
(which becomes unbound after reduction) or has an isolated redex-free-body beta-redex whose
bound variable is used where its replacement binder has a different type. -/
def member (x : Input) : Bool :=
  hasUnboundSurvivingVar x.e || hasIsolatedMismatchedRedex none x.e


end STLC.Claims.subst_var_none
