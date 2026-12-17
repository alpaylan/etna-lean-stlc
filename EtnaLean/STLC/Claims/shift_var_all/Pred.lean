import EtnaLean.STLC.Variants.Sb_shift_var_all
import EtnaLean.STLC.Variants.SpecSb_shift_var_all
import EtnaLean.STLC.Variants.SpecSf
/-!
# STLC/shift_var_all: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `tools/import_pred.py` from the blind packet `blind-lean/STLC/shift_var_all/`
(`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is the property on the buggy code
(`SpecSb_shift_var_all`), `Pf` the same property on the correct code (`SpecSf`). b is `member`.
-/

namespace STLC.Claims.shift_var_all
open STLC Typ Expr STLC.SpecLib Etna

structure Input where
  e : Expr
  deriving Repr

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := isJust (mt x.e) = true

section
open STLC.SpecSb_shift_var_all
/-- The property P, on the buggy code. -/
def P (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

section
open STLC.SpecSf
/-- The property P, on the correct code. -/
def Pf (x : Input) : Prop := Holds (prop_SinglePreserve x.e)
end

/-! ## The blind predicate (verbatim) -/

/-- Guaranteed typing failure of a subterm after one parallel step. -/
inductive TypeBreak where
  | none
  | wrongType
  | illTyped
  deriving DecidableEq

/-- True when `e` contains no `Var` nodes (hence is invariant under shifting and substitution,
and preserves its type under any parallel step). -/
def noVars : Expr → Bool
  | Var _ => false
  | EBool _ => true
  | Abs _ e => noVars e
  | App e1 e2 => noVars e1 && noVars e2

/-- Strip `n` function arrows from a type, returning its codomain after `n` applications. -/
def stripArrows : Nat → Typ → Option Typ
  | 0, t => some t
  | n + 1, TFun _ t2 => stripArrows n t2
  | _ + 1, TBool => none

/-- Guaranteed typing break when `e` (typed under inner binders `sCtx`) is shifted up by `k ≥ 1`
into `sCtx ++ extCtx`, inspecting only non-redex structure. -/
def shiftBreak (extCtx : Ctx) (k : Nat) (sCtx : Ctx) : Expr → TypeBreak
  | Var j =>
    if j < sCtx.length && (sCtx ++ extCtx)[j + k]? != sCtx[j]? then .wrongType else .none
  | EBool _ => .none
  | Abs t body => shiftBreak extCtx k (t :: sCtx) body
  | App (Abs _ _) _ => .none
  | App f a =>
    let bf := shiftBreak extCtx k sCtx f
    let ba := shiftBreak extCtx k sCtx a
    if bf == .illTyped || ba == .illTyped then .illTyped
    else if noVars f && ba != .none then .illTyped
    else if match f with
      | Var j => j < sCtx.length && (sCtx ++ extCtx)[j + k]? == some TBool
      | _ => false then .illTyped
    else if noVars a && bf != .none then .wrongType
    else .none

/-- Guaranteed typing break in the body `sub` of a beta-redex `(λ_. e1) e2` under inner binders
`innerCtx`, either from an inner-bound variable `1 ≤ m < k` shifted down by 1 or from a redex
parameter `m = k ≥ 1` receiving `e2` shifted up by `k`. Inspects only non-redex structure. -/
def bodyBreak (ctx : Ctx) (e2 : Expr) (innerCtx : Ctx) : Expr → TypeBreak
  | Var m =>
    let k := innerCtx.length
    if 1 ≤ m && m < k then
      if innerCtx[m - 1]? != innerCtx[m]? then .wrongType else .none
    else if m == k && k ≥ 1 then
      shiftBreak (innerCtx ++ ctx) k [] e2
    else .none
  | EBool _ => .none
  | Abs t body => bodyBreak ctx e2 (t :: innerCtx) body
  | App (Abs _ _) _ => .none
  | App f a =>
    let bf := bodyBreak ctx e2 innerCtx f
    let ba := bodyBreak ctx e2 innerCtx a
    if bf == .illTyped || ba == .illTyped then .illTyped
    else if noVars f && ba != .none then .illTyped
    else if match f with
      | Var m => 1 ≤ m && m < innerCtx.length && innerCtx[m - 1]? == some TBool
      | _ => false then .illTyped
    else if noVars a && bf != .none then .wrongType
    else .none

/-- True when `e2` is a pure `Abs` spine ending in a bound variable `Var j` (`j < d`) whose
type after shifting up by `k` into `extCtx` changes the codomain after `n` outer applications. -/
def shiftSpineChanges (extCtx : Ctx) (k n : Nat) (sCtx : Ctx) : Expr → Bool
  | Abs t body => shiftSpineChanges extCtx k n (t :: sCtx) body
  | Var j =>
    let d := sCtx.length
    if j < d then
      match (sCtx ++ extCtx)[j + k]?, sCtx[j]? with
      | some tNew, some tOld =>
        if n ≤ k + d then tNew != tOld
        else stripArrows (n - (k + d)) tNew != stripArrows (n - (k + d)) tOld
      | _, _ => false
    else false
  | _ => false

/-- True when `e1` is a pure `Abs` spine ending either in an inner-bound variable `1 ≤ m < k`
or in the redex parameter `m = k ≥ 1` (with `e2` a pure `Abs` spine), such that the shifted
result changes the codomain after `n` outer applications. -/
def spineCodomainChanges (ctx : Ctx) (e2 : Expr) (n : Nat) (innerCtx : Ctx) : Expr → Bool
  | Abs t body => spineCodomainChanges ctx e2 n (t :: innerCtx) body
  | Var m =>
    let k := innerCtx.length
    if 1 ≤ m && m < k then
      match innerCtx[m - 1]?, innerCtx[m]? with
      | some tNew, some tOld =>
        if n ≤ k then tNew != tOld
        else stripArrows (n - k) tNew != stripArrows (n - k) tOld
      | _, _ => false
    else if m == k && k ≥ 1 then
      shiftSpineChanges (innerCtx ++ ctx) k n [] e2
    else false
  | _ => false

/-- Guaranteed typing break of `e` in context `ctx` when applied to `n` outer arguments,
walking only non-redex `Abs` and `App` nodes down to a buggy beta-redex. -/
def exprBreak (ctx : Ctx) (n : Nat) : Expr → TypeBreak
  | Var _ => .none
  | EBool _ => .none
  | Abs t body =>
    if n == 0 then exprBreak (t :: ctx) 0 body else .none
  | App (Abs _ e1) e2 =>
    let b := bodyBreak ctx e2 [] e1
    if b == .illTyped then .illTyped
    else if (n == 0 && b == .wrongType) || spineCodomainChanges ctx e2 n [] e1 then .wrongType
    else .none
  | App f a =>
    let bf := exprBreak ctx (n + 1) f
    let ba := exprBreak ctx 0 a
    if bf == .illTyped || ba == .illTyped then .illTyped
    else if noVars f && ba != .none then .illTyped
    else if bf == .wrongType then .wrongType
    else if n == 0 && noVars a && exprBreak ctx 0 f != .none then .wrongType
    else .none

/-- `b(x)`: true when `x.e` has a reachable beta-redex whose non-redex structure guarantees a
variable-shift type error that propagates to the root without being masked. -/
def member (x : Input) : Bool :=
  exprBreak [] 0 x.e != .none


end STLC.Claims.shift_var_all
