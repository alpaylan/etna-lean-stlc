import EtnaLean.STLC.Variants.Sb_subst_abs_no_shift
import EtnaLean.STLC.Variants.SpecSb_subst_abs_no_shift
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/subst_abs_no_shift: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/subst_abs_no_shift/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_subst_abs_no_shift`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.subst_abs_no_shift
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_subst_abs_no_shift
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- Does variable `n` occur free in `e` at the current binder depth? -/
def hasVar (n : Nat) : Expr → Bool
  | Var m => m == n
  | EBool _ => false
  | Abs _ e => hasVar (n + 1) e
  | App e1 e2 => hasVar n e1 || hasVar n e2

/-- Does `e` contain any free variable with index `≥ depth`? -/
def hasFreeVar (depth : Nat) : Expr → Bool
  | Var m => m >= depth
  | EBool _ => false
  | Abs _ e => hasFreeVar (depth + 1) e
  | App e1 e2 => hasFreeVar depth e1 || hasFreeVar depth e2

/-- Does variable `n` occur under at least one `Abs` binder in `e`? -/
def hasBoundVar (n : Nat) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs _ e => hasVar (n + 1) e
  | App e1 e2 => hasBoundVar n e1 || hasBoundVar n e2

/-- Syntactic condition guaranteeing `pstep e` cannot trigger the `subst_abs_no_shift` bug:
at every β-redex in `e`, either the argument is closed or the parameter does not occur under
any `Abs` in the body. -/
def bugFree : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => bugFree e
  | App (Abs _ e1) e2 =>
    bugFree e1 && bugFree e2 && (!hasFreeVar 0 e2 || !hasBoundVar 0 e1)
  | App e1 e2 => bugFree e1 && bugFree e2

/-- Last binder type of `g :: rest`. -/
def lastTyp (g : Typ) : Ctx → Typ
  | [] => g
  | g' :: rest => lastTyp g' rest

/-- Effective context seen by free variables of `e2` when `subst` fails to shift past the
non-empty list of intervening `Abs` binder types `γ` (innermost-first) inside `e1`:
free variable `i < d - 1` lands at `γ[i + 1]`, `i = d - 1` at `γ[d - 1]`, and `i ≥ d` at `ctx[i - d]`. -/
def capturedCtx : Ctx → Ctx → Ctx
  | [], ctx => ctx
  | g :: rest, ctx => rest ++ [lastTyp g rest] ++ ctx

/-- Sufficient condition on a `bugFree` term `u` guaranteeing that `u` remains ill-typed in `ctx'`
even after any parallel reductions inside `u`. -/
def staysIllTyped (ctx' : Ctx) : Expr → Bool
  | Var n => (ctx'[n]?).isNone
  | EBool _ => false
  | Abs t e => staysIllTyped (t :: ctx') e
  | App (Abs t e1) _ => staysIllTyped (t :: ctx') e1 && !hasVar 0 e1
  | App e1 e2 =>
    staysIllTyped ctx' e1 || staysIllTyped ctx' e2 ||
    match getTyp ctx' e1, getTyp ctx' e2 with
    | some TBool, _ => true
    | some (TFun t1 _), some t2 => t1 != t2
    | _, _ => false

/-- Sufficient condition on a `bugFree` subterm `u` under `d` binders inside `e1` guaranteeing
that substituting `e2` for the outer redex parameter preserves `u`'s type. -/
def subPreserves (d : Nat) (u : Expr) : Bool :=
  !hasVar d u || (d == 0 && !hasBoundVar 0 u)

/-- Checks whether substituting `e2` (of type `tArg` in `ctx`, `bugFree`) for the redex parameter
`Var γ.length` inside a `bugFree` subterm `u` (under intervening binders `γ`) is guaranteed to
change `u`'s type or make it ill-typed. -/
def substBreaks (ctx : Ctx) (tArg : Typ) (e2 : Expr) (γ : Ctx) : Expr → Bool
  | Var m =>
    if m == γ.length && !γ.isEmpty then
      let c' := capturedCtx γ ctx
      staysIllTyped c' e2 ||
      match getTyp c' e2 with
      | some t' => t' != tArg
      | none => false
    else false
  | EBool _ => false
  | Abs t body => substBreaks ctx tArg e2 (t :: γ) body
  | App (Abs _ _) _ => false
  | App f a =>
    let d := γ.length
    (substBreaks ctx tArg e2 γ f && subPreserves d a) ||
    (substBreaks ctx tArg e2 γ a && subPreserves d f)

/-- Checks whether `e` (well-typed in `ctx`) contains a bug-triggering β-redex on a
failure-propagating spine, guaranteeing that `pstep e` fails single-step type preservation. -/
def failsInCtx (ctx : Ctx) : Expr → Bool
  | Var _ => false
  | EBool _ => false
  | Abs t body => failsInCtx (t :: ctx) body
  | App (Abs t e1) e2 =>
    (bugFree e1 && bugFree e2 && substBreaks ctx t e2 [] e1) ||
    (!hasFreeVar 0 e2 && bugFree e2 && failsInCtx (t :: ctx) e1)
  | App f a =>
    (failsInCtx ctx f && bugFree a) ||
    (failsInCtx ctx a && bugFree f)

/-- `b(x)`: `x.e` contains a β-redex `(λ:t. e1) e2` on a failure-propagating spine whose body
uses its parameter under at least one `Abs` binder `γ` where `e2` loses type `t` in the
captured context `capturedCtx γ ctx`. -/
def member (x : Input) : Bool :=
  failsInCtx [] x.e


end STLC.Claims.subst_abs_no_shift
