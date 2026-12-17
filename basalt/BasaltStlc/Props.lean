import Basalt.PBT.Property
import EtnaLean.Runner
import EtnaLean.STLC.Props
import BasaltStlc.Gen
/-!
# ETNA STLC: the workload's properties as Basalt properties

`tests gE p` is `EtnaLean/STLC/Strategies.lean`'s `tests` with Basalt in place of Plausible: each
property draws its one `Expr` argument from `gE`, then evaluates the workload's property `p.X`:
`none` is `assume false` (a discard), `some b` is `check b`. A failure's message is the JSON array
of the input's `repr`, written as `Etna.runMain` writes its `counterexample`.
-/

namespace BasaltStlc
open STLC Basalt.PBT

/-- A Basalt term generator, usable at any interpretation. -/
abbrev ExprGen := (G : Type → Type) → [Gen G] → G Expr

/-- A strategy: a named term generator, and the `size` the runner reports for it. -/
structure Strategy where
  name : String
  gen : ExprGen
  size : Nat

/-- `genTyped` takes no size; its reported `size` is the root runner's default `--size`, 10. -/
def basaltTyped : Strategy := ⟨"basaltTyped", fun _ _ => genTyped, 10⟩

/-- The size `basaltTypedSized` runs at: the depth of the workload's `bespoke` (`genExpr [] typ 5`). -/
def sizedDepth : Nat := 5

def basaltTypedSized : Strategy :=
  ⟨"basaltTypedSized", fun G _ => (genTypedSized : WithSize G Expr).run sizedDepth, sizedDepth⟩

def strategies : List Strategy := [basaltTyped, basaltTypedSized]

/-- The property's result as a Basalt test: `none` discards, `some b` checks `b`. -/
def verdict [Gen G] (r : Option Bool) (inputs : Unit → List String) : PropM G Unit :=
  match r with
  | none => assume false
  | some b => check b ⟨fun _ => "[" ++ ", ".intercalate ((inputs ()).map Etna.jsonStr) ++ "]"⟩

/-- The property tests of one variant's properties `p`, under the term generator `gE`. -/
def tests (gE : ExprGen) (p : Props) : List (String × Property) :=
  let r {α : Type} [Repr α] (x : α) : String := reprStr x
  [("SinglePreserve", fun G _ => do
      let e ← generate (gE G)
      verdict (p.SinglePreserve e) fun _ => [r e]),
   ("MultiPreserve", fun G _ => do
      let e ← generate (gE G)
      verdict (p.MultiPreserve e) fun _ => [r e])]

end BasaltStlc
