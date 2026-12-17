import EtnaLean.STLC.Base
-- STLC/Impl.lean with marauders variant `substTop_no_shift_back` active, in namespace STLC.Sb_substTop_no_shift_back; kept for the proofs.
set_option linter.unusedVariables false
/-!
# ETNA STLC: the implementation, with its mutants

A line-by-line port of `etna-rocq-stlc/Src/Impl.v` (`workloads/Coq/STLC/Src/Impl.v` of
github.com/jwshii/etna), with all 10 mutants (`shift_*`, `subst_*`, `substTop_*`).
`Int.toNat` matches Coq's `Z.to_nat` (negative integers saturate to `0`).
-/

namespace STLC.Sb_substTop_no_shift_back
open STLC Typ Expr

def shiftGo (d c : Int) : Expr → Expr
  | Var n =>
    if n < c.toNat then Var n
    else Var ((n : Int) + d).toNat
  | EBool b => EBool b
  | Abs t e =>
    Abs t (shiftGo d (1 + c) e)
  | App e1 e2 => App (shiftGo d c e1) (shiftGo d c e2)

def shift (d : Int) (ex : Expr) : Expr := shiftGo d 0 ex

def subst (n : Nat) (s : Expr) : Expr → Expr
  | Var m =>
    if m = n then s
    else Var m
  | EBool b => EBool b
  | Abs t e =>
    Abs t (subst (n + 1) (shift 1 s) e)
  | App e1 e2 => App (subst n s e1) (subst n s e2)

def substTop (s e : Expr) : Expr :=
  subst 0 (shift 1 s) e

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

end STLC.Sb_substTop_no_shift_back
