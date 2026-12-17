import EtnaLean.Prop
import EtnaLean.STLC.Base
/-!
# ETNA STLC: the shared type checker and specification helpers

The unmutated functions of `etna-rocq-stlc/Src/{Impl,Spec}.v`: `getTyp`, `typeCheck`, `mt`,
`isJust`, `mtypeCheck`, `sizeSTLC`. Shared by every variant so claims about `Sb` and `Sf` speak
about the same type checker.
-/

namespace STLC.SpecLib
open STLC Typ Expr Etna

def getTyp (ctx : Ctx) : Expr → Option Typ
  | Var n => ctx[n]?
  | EBool _ => some TBool
  | Abs t e => do
    let t' ← getTyp (t :: ctx) e
    some (TFun t t')
  | App e1 e2 => do
    let t1' ← getTyp ctx e1
    match t1' with
    | TFun t11 t12 =>
      let t2 ← getTyp ctx e2
      if t11 = t2 then some t12 else none
    | _ => none

def typeCheck (ctx : Ctx) (e : Expr) (t : Typ) : Bool :=
  match getTyp ctx e with
  | some t' => decide (t = t')
  | none => false

def mt (e : Expr) : Option Typ := getTyp [] e

def isJust {α : Type} : Option α → Bool
  | some _ => true
  | none => false

def mtypeCheck (e : Option Expr) (t : Typ) : Bool :=
  match e with
  | some e' => typeCheck [] e' t
  | none => true

def sizeSTLC : Expr → Nat
  | Abs _ e => 1 + sizeSTLC e
  | App e1 e2 => 1 + sizeSTLC e1 + sizeSTLC e2
  | _ => 1

end STLC.SpecLib
