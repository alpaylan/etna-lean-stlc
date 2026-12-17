import EtnaLean.STLC.Base
/-!
# ETNA STLC: the implementation, with its mutants

A line-by-line port of `etna-rocq-stlc/Src/Impl.v` (`workloads/Coq/STLC/Src/Impl.v` of
github.com/jwshii/etna), with all 10 mutants (`shift_*`, `subst_*`, `substTop_*`).
`Int.toNat` matches Coq's `Z.to_nat` (negative integers saturate to `0`).

Mutants are marauders variations (github.com/alpaylan/marauders, Lean syntax; markers are
comments with the `|` marker). The correct code is active; `marauders set <mutant>` activates a
mutant in place and `marauders reset` restores the correct code.
-/

namespace STLC.Impl
open STLC Typ Expr

def shiftGo (d c : Int) : Expr → Expr
  | Var n =>
    /-| shift_var -/
    if n < c.toNat then Var n
    else Var ((n : Int) + d).toNat
    /-|| shift_var_none -/
    /-|
    Var n
    -/
    /-|| shift_var_all -/
    /-|
    Var ((n : Int) + d).toNat
    -/
    /-|| shift_var_leq -/
    /-|
    if (n : Int) ≤ c then Var n
    else Var ((n : Int) + d).toNat
    -/
    /- |-/
  | EBool b => EBool b
  | Abs t e =>
    /-| shift_abs -/
    Abs t (shiftGo d (1 + c) e)
    /-|| shift_abs_no_incr -/
    /-|
    Abs t (shiftGo d c e)
    -/
    /- |-/
  | App e1 e2 => App (shiftGo d c e1) (shiftGo d c e2)

def shift (d : Int) (ex : Expr) : Expr := shiftGo d 0 ex

def subst (n : Nat) (s : Expr) : Expr → Expr
  | Var m =>
    /-| subst_var -/
    if m = n then s
    else Var m
    /-|| subst_var_all -/
    /-|
    s
    -/
    /-|| subst_var_none -/
    /-|
    Var m
    -/
    /- |-/
  | EBool b => EBool b
  | Abs t e =>
    /-| subst_abs -/
    Abs t (subst (n + 1) (shift 1 s) e)
    /-|| subst_abs_no_shift -/
    /-|
    Abs t (subst (n + 1) s e)
    -/
    /-|| subst_abs_no_incr -/
    /-|
    Abs t (subst n (shift 1 s) e)
    -/
    /- |-/
  | App e1 e2 => App (subst n s e1) (subst n s e2)

def substTop (s e : Expr) : Expr :=
  /-| substTop -/
  shift (-1) (subst 0 (shift 1 s) e)
  /-|| substTop_no_shift -/
  /-|
  subst 0 s e
  -/
  /-|| substTop_no_shift_back -/
  /-|
  subst 0 (shift 1 s) e
  -/
  /- |-/

def fromMaybe {α : Type} (a : α) : Option α → α
  | some v => v
  | none => a

def pstep : Expr → Option Expr
  | Abs t e => do
    let e' ← pstep e
    some (Abs t e')
  | App (Abs _ e1) e2 =>
    let e1' := fromMaybe e1 (pstep e1)
    let e2' := fromMaybe e2 (pstep e2)
    some (substTop e2' e1')
  | App e1 e2 =>
    match pstep e1, pstep e2 with
    | none, none => none
    | me1, me2 =>
      let e1' := fromMaybe e1 me1
      let e2' := fromMaybe e2 me2
      some (App e1' e2')
  | _ => none

def multistep : Nat → (Expr → Option Expr) → Expr → Option Expr
  | 0, _, _ => none
  | f' + 1, step, e =>
    match step e with
    | none => some e
    | some e' => multistep f' step e'

def isNF : Expr → Bool
  | Var _ => true
  | EBool _ => true
  | Abs _ e => isNF e
  | App (Abs _ _) _ => false
  | App e1 e2 => isNF e1 && isNF e2

end STLC.Impl
