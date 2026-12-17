import Basalt.IO
import EtnaLean.Runner
import EtnaLean.STLC.Spec
import BasaltStlc.Props
/-!
# `etna_basalt`: the workload's runner, with Basalt strategies

    lake exe etna_basalt STLC active <property|all> <strategy> [--seed N] [--attempts N]

The same JSON line per (property, strategy) run as etna-lean-lib's `Etna.runMain`. A run is a
Basalt property at the `IO` interpretation (SplitMix), with `ioGen` reseeded with
`SplitMix.ofSeed seed` before each property, for at most `attempts` attempts (discards included)
or until the first failure, as `Etna.run` does. The generators take no size, so `size` is printed as
10, the root runner's default `--size`, and does not affect the run; `gen_errors` is always 0 (a
Basalt `IO` draw cannot fail).
-/

open Basalt.PBT

namespace BasaltStlc

def size : Nat := 10

structure RunResult where
  tests : Nat
  discards : Nat
  counterexample : Option String
  nanos : Nat

def run (t : Property) (seed attempts : Nat) : IO RunResult := do
  let t0 ← IO.monoNanosNow
  ioGen.set (SplitMix.ofSeed seed.toUInt64)
  let step := runProp (t IO)
  let mut tests := 0
  let mut discards := 0
  for _ in [0:attempts] do
    match ← step with
    | .ok () => tests := tests + 1
    | .error .discard => discards := discards + 1
    | .error (.fail cex) =>
      let t1 ← IO.monoNanosNow
      return ⟨tests + 1, discards, some cex, t1 - t0⟩
  let t1 ← IO.monoNanosNow
  return ⟨tests, discards, none, t1 - t0⟩

def runMain (args : List String) : IO UInt32 := do
  match args with
  | w :: v :: p :: s :: rest =>
    if w != "STLC" then IO.eprintln s!"unknown workload {w}"; return 2
    if v != "active" then IO.eprintln s!"unknown variant {v}"; return 2
    let some st := strategies.find? (·.name == s) | IO.eprintln s!"unknown strategy {s}"; return 2
    let ts := tests st.gen STLC.Spec.props
    let sel := if p == "all" then ts else ts.filter (·.1 == p)
    if sel.isEmpty then IO.eprintln s!"unknown property {p}"; return 2
    let seed := Etna.flag rest "--seed" 0
    let attempts := Etna.flag rest "--attempts" 200000
    for (name, t) in sel do
      let r ← run t seed attempts
      let status :=
        if r.counterexample.isSome then "FoundBug" else if r.tests == 0 && r.discards > 0 then "GaveUp" else "Passed"
      let secs := (Float.ofNat r.nanos) / 1e9
      IO.println s!"\{\"workload\": {Etna.jsonStr w}, \"variant\": {Etna.jsonStr v}, \"property\": {Etna.jsonStr name}, \"strategy\": {Etna.jsonStr s}, \"seed\": {seed}, \"size\": {size}, \"attempts\": {attempts}, \"tests\": {r.tests}, \"discards\": {r.discards}, \"gen_errors\": 0, \"status\": {Etna.jsonStr status}, \"foundbug\": {r.counterexample.isSome}, \"time_s\": {secs}, \"counterexample\": {r.counterexample.getD "null"}}"
    return 0
  | _ =>
    IO.eprintln "usage: etna_basalt STLC active <property|all> <strategy> [--seed N] [--attempts N]"
    return 2

end BasaltStlc

def main (args : List String) : IO UInt32 := BasaltStlc.runMain args
