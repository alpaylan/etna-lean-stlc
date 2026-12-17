/-
Copyright (c) 2026 Harrison Goldstein & Ernest Ng. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Harrison Goldstein & Ernest Ng
-/
import Basalt.Combinators
import EtnaLean.STLC.Base
/-!
# ETNA STLC: Basalt generators for types and well-typed terms

Ported from Basalt's STLC example, https://github.com/hgoldstein95/basalt at commit `ffca97e`
(`ffca97ec79534b2f75b50058cfb8655a24416920`; MIT license, Copyright (c) 2026 Harrison Goldstein &
Ernest Ng, notice above): `BasaltExamples/STLC/GenType.lean` (`genType`) and
`BasaltExamples/STLC/GenTerm.lean` (`Bool.arbitrary`, `genBool`, `varsWithType`, `genZero`,
`genTerm`), to this workload's `STLC.Typ` and `STLC.Expr`. Only the definitions are ported, not the
theorems about them. The code is those files', in namespace `BasaltStlc`, with Basalt's `Ty.Bool` /
`Ty.Fun` written `TBool` / `TFun` and `Term.Bool` / `Var` / `App` / `Abs` written `EBool` / `Var` /
`App` / `Abs` (`BasaltExamples/STLC/Syntax.lean`'s `Ty`, `Term` and `Ctx` are this workload's
`Typ`, `Expr` and `Ctx`, constructor for constructor).

- `genType`: `TBool` or (weight 1 each) `TFun` of two recursive draws.
- `genTerm Γ τ`: a term of type `τ` in `Γ`, uniformly among `genZero Γ τ`, a variable of `Γ` of
  type `τ` (when there is one), an application at an argument type drawn by `genType`, and the
  introduction form of `τ`.

Neither takes a size or fuel: both are critical (almost surely terminating, with no finite bound on
the expected cost; `GenType.lean`, `Termination.lean`, `Cost.lean` there). Neither calls the
implementation under test, so the inputs do not depend on the active mutant.
-/

namespace BasaltStlc
open STLC Typ Expr

/-- Generates an arbitrary type. -/
def genType [Gen G] : G Typ :=
  oneOf! [
    fun _ => pure TBool,
    fun _ => do
      let τ1 ← genType
      let τ2 ← genType
      return TFun τ1 τ2]
partial_fixpoint

/-- Generates an arbitrary `Bool`. -/
def Bool.arbitrary [Gen G] : G Bool :=
  oneOf! [fun _ => pure true, fun _ => pure false]

/-- Generates a Boolean literal. -/
def genBool [Gen G] : G Expr :=
  EBool <$> Bool.arbitrary

/-- Finds all variables in `Γ` that have type `τ` -/
def varsWithType (Γ : Ctx) (τ : Typ) : List Expr :=
  Γ.zipIdx.filterMap (fun (τ', i) => if τ' == τ then some (Var i) else none)

/-- Generates the smallest terms of type `τ`: a Boolean literal under as many abstractions as `τ`
has arrows. -/
def genZero [Gen G] (Γ : Ctx) (τ : Typ) : G Expr :=
  match τ with
  | TBool => genBool
  | TFun τ1 τ2 => do
    let e ← genZero (τ1 :: Γ) τ2
    return Abs τ1 e

/-- Generates a well-typed term at type `τ` in context `Γ`, choosing uniformly between `genZero`, a
variable when `Γ` has one of type `τ`, an application at an arbitrary argument type, and the
introduction form of `τ`. -/
def genTerm [Gen G] (Γ : Ctx) (τ : Typ) : G Expr :=
  let vars := varsWithType Γ τ
  if hne : vars ≠ [] then
    oneOf! [
      fun _ => genZero Γ τ,
      fun _ => elements vars hne,
      fun _ => do
        let argTy ← genType
        let e1 ← genTerm Γ (TFun argTy τ)
        let e2 ← genTerm Γ argTy
        return App e1 e2,
      fun _ =>
        match τ with
        | TBool => genBool
        | TFun τ1 τ2 => do
          let e ← genTerm (τ1 :: Γ) τ2
          return Abs τ1 e
    ]
  else
    oneOf! [
      fun _ => genZero Γ τ,
      fun _ => do
        let argTy ← genType
        let e1 ← genTerm Γ (TFun argTy τ)
        let e2 ← genTerm Γ argTy
        return App e1 e2,
      fun _ =>
        match τ with
        | TBool => genBool
        | TFun τ1 τ2 => do
          let e ← genTerm (τ1 :: Γ) τ2
          return Abs τ1 e
    ]
partial_fixpoint

/-- A closed well-typed term: a type from `genType`, then a term of that type in the empty
context from `genTerm`. -/
def genTyped [Gen G] : G Expr := do
  let τ ← genType
  genTerm [] τ

end BasaltStlc
