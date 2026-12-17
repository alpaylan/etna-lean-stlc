import Plausible
import EtnaLean.Test
import EtnaLean.STLC.Props
/-!
# ETNA STLC: generator strategies and the property tests

Ports of `workloads/Coq/STLC/Strategies/`:
- `bespoke`: `BespokeGenerator.v`'s `gSized` (`genExpr [] typ 5`), generating well-typed closed
  terms via weighted backtracking over variables of type `tau`, applications, and introductions;
- `typeBased`: `TypeBasedGenerator.v`, derived `Arbitrary` for `Typ` and `Expr`.
-/

namespace STLC.Strategies
open Plausible STLC Typ Expr Etna

deriving instance Arbitrary for Typ
deriving instance Arbitrary for Expr

/-- All de Bruijn indices in `ctx` whose type equals `t`. -/
def genVar' (ctx : Ctx) (t : Typ) (p : Nat) (r : List Nat) : List Nat :=
  match ctx with
  | [] => r
  | t' :: ctx' =>
    if t = t' then genVar' ctx' t (p + 1) (p :: r)
    else genVar' ctx' t (p + 1) r

def genVar (env : Ctx) (tau : Typ) : Gen Expr :=
  match genVar' env tau 0 [] with
  | [] => throw Gen.genericFailure
  | xs => Gen.oneOfWithDefault (throw Gen.genericFailure) (xs.map fun x => pure (Var x))

/-- Always produces a closed value of type `tau` (used at depth 0). -/
def genZero (env : Ctx) : Typ → Gen Expr
  | TBool => EBool <$> Arbitrary.arbitrary
  | TFun t1 t2 => Abs t1 <$> genZero (t1 :: env) t2

/-- Depth-bounded generator of well-typed terms in `env` of type `tau`. -/
def genExpr (env : Ctx) (tau : Typ) : Nat → Gen Expr
  | 0 => Gen.backtrack [(1, genVar env tau), (1, genZero env tau)]
  | sz' + 1 =>
    Gen.backtrack
      [(1, genVar env tau),
       (1, do
         let t1 : Typ ← Arbitrary.arbitrary
         let e1 ← genExpr env (TFun t1 tau) sz'
         let e2 ← genExpr env t1 sz'
         pure (App e1 e2)),
       (1, match tau with
         | TBool => EBool <$> Arbitrary.arbitrary
         | TFun t1 t2 => Abs t1 <$> genExpr (t1 :: env) t2 sz')]

def gSized : Gen Expr := do
  let typ : Typ ← Arbitrary.arbitrary
  genExpr [] typ 5

def bespoke : Strategy Expr := ⟨"bespoke", gSized⟩
def typeBased : Strategy Expr := ⟨"typeBased", Arbitrary.arbitrary⟩

def strategies : List (Strategy Expr) := [bespoke, typeBased]

def tests (s : Strategy Expr) (p : Props) : List (String × Test) :=
  let gE := s.gen
  [("SinglePreserve", forAll gE fun e => check (p.SinglePreserve e)),
   ("MultiPreserve", forAll gE fun e => check (p.MultiPreserve e))]

end STLC.Strategies
