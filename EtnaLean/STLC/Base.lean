/-!
# ETNA STLC: the declarations every variant shares

Port of `etna-rocq-stlc/Src/Impl.v` (`workloads/Coq/STLC/Src/Impl.v` of github.com/jwshii/etna).
`Typ`, `Expr` and `Ctx` are shared by `Sf` and every mutant `Sb_<m>`.
-/

namespace STLC

/-- Simple types: booleans and function arrows. -/
inductive Typ where
  | TBool
  | TFun : Typ → Typ → Typ
  deriving Repr, DecidableEq, Inhabited

/-- Simply typed lambda-calculus terms in de Bruijn notation (`EBool` is Coq's `Bool`, renamed
to avoid clashing with Lean's `Bool`). -/
inductive Expr where
  | Var : Nat → Expr
  | EBool : Bool → Expr
  | Abs : Typ → Expr → Expr
  | App : Expr → Expr → Expr
  deriving Repr, DecidableEq, Inhabited

abbrev Ctx := List Typ

end STLC
