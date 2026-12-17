import EtnaLean.STLC.Variants.Sb_shift_abs_no_incr
import EtnaLean.STLC.Variants.SpecSb_shift_abs_no_incr
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/shift_abs_no_incr: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/shift_abs_no_incr/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_shift_abs_no_incr`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.shift_abs_no_incr
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_shift_abs_no_incr
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- True when `e` contains no `Var` anywhere. -/
def noVar : Expr → Bool
  | Var _ => false
  | EBool _ => true
  | Abs _ e => noVar e
  | App e1 e2 => noVar e1 && noVar e2

/-- True when `e` contains no beta-redex (`App (Abs _ _) _`). -/
def noRedex : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => noRedex e
  | App (Abs _ _) _ => false
  | App e1 e2 => noRedex e1 && noRedex e2

/-- True when `e` is guaranteed to keep its type under a single step: either it has no
    beta-redexes, or it has no variables at all (so shifting/substitution are identities). -/
def preservesType (e : Expr) : Bool :=
  noRedex e || noVar e

/-- True when a subterm `e` at binding depth `k` inside a redex body keeps its exact type
    after stepping, substituting `Var k`, and shifting down by 1: every non-`noVar` part
    has no redexes and only references `Var 0` (when `k > 0`) or outer free variables `> k`. -/
def safeDown (k : Nat) : Expr → Bool
  | Var m => m > k || (m == 0 && k > 0)
  | EBool _ => true
  | Abs _ e => safeDown (k + 1) e
  | App (Abs _ e1) e2 => noVar e1 && noVar e2
  | App e1 e2 => safeDown k e1 && safeDown k e2

/-- True when a subterm `e` at binding depth `j` inside a redex argument keeps its exact type
    after stepping and shifting up by `k`: every non-`noVar` part has no redexes and no
    locally bound variables (`v < j`). -/
def safeUp (j : Nat) : Expr → Bool
  | Var v => v >= j
  | EBool _ => true
  | Abs _ e => safeUp (j + 1) e
  | App (Abs _ e1) e2 => noVar e1 && noVar e2
  | App e1 e2 => safeUp j e1 && safeUp j e2

/-- If `e` is a pure lambda spine `Abs t_1 (... (Abs t_d (Var m)) ...)`, return
    `(t_d :: ... :: t_1 :: acc, m)` (innermost binder at index 0). -/
def absSpineVar (acc : Ctx) : Expr → Option (Ctx × Nat)
  | Var m => some (acc, m)
  | Abs t e => absSpineVar (t :: acc) e
  | _ => none

/-- True when replacing a function variable of type `orig` by one of type `shifted` makes
    `App (Var _) arg` ill-typed: either `shifted` is `TBool`, or `shifted` has a different
    domain type while `arg` is guaranteed to keep its original type (`argSafe`). -/
def appHeadMismatch (orig shifted : Option Typ) (argSafe : Bool) : Bool :=
  match orig, shifted with
  | _, some TBool => true
  | some (TFun t1 _), some (TFun t1' _) => t1 != t1' && argSafe
  | _, _ => false

/-- True when `e` (under `inner` inside a redex body) is a lambda spine ending in a local
    variable `Var m` (`0 < m < bs.length`) whose adjacent inner binder `m - 1` has a different
    type, with at least `apps` lambdas in `e` itself. -/
def changedSpineDown (inner : Ctx) (apps : Nat) (e : Expr) : Bool :=
  match absSpineVar inner e with
  | some (bs, m) =>
    0 < m && m < bs.length && apps + inner.length <= bs.length && bs[m]? != bs[m - 1]?
  | none => false

/-- True when `e` (under `loc` inside a redex argument, substituted under `inner` with
    `inner.length ≥ 1`) is a lambda spine ending in a bound variable `Var v` (`v < bs.length`)
    whose type differs from the binder `inner.length` positions further out, with at least
    `apps` combined lambdas from `e` and `inner`. -/
def changedSpineUp (loc inner : Ctx) (apps : Nat) (e : Expr) : Bool :=
  !inner.isEmpty &&
  match absSpineVar loc e with
  | some (bs, v) =>
    v < bs.length && apps + loc.length <= bs.length + inner.length &&
    bs[v]? != (bs ++ inner)[v + inner.length]?
  | none => false

/-- True when `e1` (under `inner` inside a redex body) is a lambda spine ending in the
    substituted parameter `Var bs.length` (`bs.length ≥ 1`), and the redex argument `e2` is a
    lambda spine whose bound variable changes type under shifting by `bs.length`. -/
def changedSubstSpine (inner : Ctx) (apps : Nat) (e2 e1 : Expr) : Bool :=
  match absSpineVar inner e1 with
  | some (bs, m) => m == bs.length && changedSpineUp [] bs apps e2
  | none => false

/-- True when a redex argument `e2` (under `loc`, shifted by `inner.length ≥ 1` into
    `loc ++ inner ++ ctx`) contains a non-discarded application guaranteed to become ill-typed
    because a bound variable of `e2` shifts onto a binder of an incompatible type. -/
def illAfterShiftUp (loc inner : Ctx) : Expr → Bool
  | Abs w body => illAfterShiftUp (w :: loc) inner body
  | App (Abs _ _) _ => false
  | App f a =>
    illAfterShiftUp loc inner f ||
    illAfterShiftUp loc inner a ||
    (safeUp loc.length f && changedSpineUp loc inner 0 a) ||
    (match f with
     | Var v =>
       !inner.isEmpty && v < loc.length &&
       appHeadMismatch loc[v]? (loc ++ inner)[v + inner.length]? (safeUp loc.length a)
     | _ => false)
  | _ => false

/-- True when a redex body `e1` (under `inner`, with argument `e2`) contains a non-discarded
    occurrence guaranteed to become ill-typed after beta-substitution: either the substituted
    parameter occurs under `inner` (`≥ 1` binder) where `e2` becomes ill-typed under shifting,
    or a non-redex application mismatches because a local variable `0 < m < inner.length` is
    decremented or a lambda-spine argument changes type while its function sibling is safe. -/
def illAfterSubstDown (inner : Ctx) (e2 : Expr) : Expr → Bool
  | Var m => m == inner.length && !inner.isEmpty && illAfterShiftUp [] inner e2
  | Abs u body => illAfterSubstDown (u :: inner) e2 body
  | App (Abs _ _) _ => false
  | App f a =>
    illAfterSubstDown inner e2 f ||
    illAfterSubstDown inner e2 a ||
    (safeDown inner.length f && (changedSpineDown inner 0 a || changedSubstSpine inner 0 e2 a)) ||
    (match f with
     | Var m =>
       0 < m && m < inner.length &&
       appHeadMismatch inner[m]? inner[m - 1]? (safeDown inner.length a)
     | _ => false)
  | _ => false

/-- True when `e` is guaranteed to fail single-step type preservation under `apps` enclosing
    left-spine applications (or, when `mustBeIll = true`, guaranteed to become ill-typed). -/
def failsStep (mustBeIll : Bool) (apps : Nat) : Expr → Bool
  | Abs _ body => (mustBeIll || apps == 0) && failsStep mustBeIll 0 body
  | App (Abs _ e1) e2 =>
    illAfterSubstDown [] e2 e1 ||
    (!mustBeIll && (changedSpineDown [] apps e1 || changedSubstSpine [] apps e2 e1))
  | App f a =>
    failsStep mustBeIll (apps + 1) f ||
    (preservesType f && failsStep false 0 a) ||
    failsStep true 0 a
  | _ => false

/-- b(x): `x.e` contains a non-discarded beta-redex where unguarded variable shifting
    (decrementing a local variable `0 < m < k` in the body, or incrementing a bound variable
    of the argument substituted under `k ≥ 1` inner lambdas) provably changes the stepped
    term's type or makes it ill-typed, with no possibility of sibling compensation. -/
def member (x : Input) : Bool :=
  failsStep false 0 x.e


end STLC.Claims.shift_abs_no_incr
