# etna-lean-stlc

Simply Typed Lambda Calculus property-based testing workload for
[Etna](https://github.com/alpaylan/etna-cli) (Lean 4, [Plausible](https://github.com/leanprover-community/plausible)).

A native Lean 4 port (no extraction) of ETNA's STLC workload: github.com/jwshii/etna,
`workloads/Coq/STLC` (line-by-line port, via
[etna-rocq-stlc](https://github.com/alpaylan/etna-rocq-stlc)) and `workloads/Haskell/STLC`.
`Expr.Bool` is named `EBool` to avoid clashing with Lean's `Bool`. The shared runner, test loop
and property combinators come from [etna-lean-lib](https://github.com/alpaylan/etna-lean-lib).
Part of [ephyra](https://github.com/datadog-labs/ephyra) (bug quantification).

## Usage

```
etna experiment create my-exp
etna workload add https://github.com/alpaylan/etna-lean-stlc
```

By hand (Lean `v4.36.0` via elan):

```
lake build
lake exe etna list
lake exe etna STLC active <property|all> <strategy> [--seed N] [--size N] [--attempts N]
                [--shrink] [--shrink-steps N]
```

The runner prints one JSON line per (property, strategy) run: `workload`, `variant`, `property`,
`strategy`, `seed`, `size`, `attempts`, `tests`, `discards`, `gen_errors`, `status` (etna-cli's
`FoundBug`, `GaveUp` or `Passed`), `foundbug`, `time_s`, `counterexample` (the inputs' `repr`s, or
`null`), and with `--shrink` also `shrunk`: the counterexample greedily shrunk (only candidates that
still fail are kept, so it is a failing input). Runs are deterministic per seed, and `--shrink` does
not change the run itself.

Shrinking: `Typ` uses Plausible's derived `Shrinkable`; `Expr` has a hand-written one in
`Strategies.lean`, the derived candidates plus type-directed ones (a redex `App (Abs t b) a` also
tries `App (Abs t' b) (zeroValue t')` for each smaller type `t'`), because derived shrinking gets
stuck on typed terms: its type-changing candidates are ill-typed and get discarded.

### Mutants

Mutants are [marauders](https://github.com/alpaylan/marauders) variations in
`EtnaLean/STLC/Impl.lean` (Lean syntax: `/-| name -/` starts a variation and is followed by the
correct code, `/-|| m -/` introduces variant `m` whose code sits in a `/-|` ... `-/` comment, and
`/- |-/` ends the variation). The workload has a single runner variant, **`active`**: whatever code
is currently active in `Impl.lean`. The correct code is active in the checked-in file.

```
marauders list                        # 5 variations, 10 mutants
marauders set subst_var_none          # activate a mutant in place
lake build && lake exe etna STLC active all bespoke
marauders reset                       # back to the correct code
```

etna-cli does the same: it runs marauders `reset_all` + `set_variant` for the task's mutation,
then the build steps (`lake build`), then the `solve` step
(`lake exe etna STLC active ${property} ${strategy} --seed ${seed}`, run in `${workload_path}`).

## Contents

```
EtnaLean/STLC/Base.lean        Typ, Expr, Ctx (shared by the correct code and every mutant)
EtnaLean/STLC/Impl.lean        shift, subst, substTop, pstep, multistep, with the 10 mutants
EtnaLean/STLC/SpecLib.lean     the unmutated type checker (getTyp, typeCheck, mt, mtypeCheck, ...)
EtnaLean/STLC/Props.lean       the properties' record
EtnaLean/STLC/Spec.lean        SinglePreserve, MultiPreserve (over the active Impl)
EtnaLean/STLC/Strategies.lean  bespoke and typeBased generators, the property tests
EtnaLean/STLC/Registry.lean    the workload value for the runner (variant `active`)
Main.lean                      the runner (`Etna.runMain [STLC.workload]`)
etna.toml, steps.json, marauder.toml   Etna metadata
results/stlc-seed0.jsonl       the seed-0 campaign (below)
```

- **Properties**: `SinglePreserve` (one parallel reduction step preserves the type) and
  `MultiPreserve` (40 steps of `multistep pstep` preserve the type). Inputs that do not type-check
  are discarded.
- **Strategies**: `bespoke` (`BespokeGenerator.v`'s `gSized`: well-typed closed terms by weighted
  backtracking over variables, applications and introductions, `genExpr [] typ 5`) and
  `typeBased` (`TypeBasedGenerator.v`: derived `Arbitrary` for `Typ` and `Expr`).
- **Mutations** (10): `shift_var_none`, `shift_var_all`, `shift_var_leq`, `shift_abs_no_incr`,
  `subst_var_all`, `subst_var_none`, `subst_abs_no_shift`, `subst_abs_no_incr`,
  `substTop_no_shift`, `substTop_no_shift_back`.

## Campaign results

From the port's status report (2026-12-15):

Ported from `etna-rocq-stlc`: 10 mutants (`shift_*`, `subst_*`, `substTop_*`), 2 properties
(`SinglePreserve`, `MultiPreserve`), `bespoke` (well-typed backtracking) and `typeBased`.
`Expr.Bool` is named `EBool` to avoid clashing with Lean's `Bool`. `Sf` passes both properties.
- **Campaign** (`results/stlc-seed0.jsonl`, 44 runs, 10^5 attempts): **20/20** tasks found by
  `bespoke` (0.04–20.4 s); `typeBased` missed `shift_var_leq` and `subst_abs_no_shift`.

In `results/stlc-seed0.jsonl` the variant `Sf` is the correct code and the other variants are the
mutants (the campaign ran on per-mutant modules; this repo runs the same code as `active` after
`marauders set`). The etna.toml tasks are exactly the 20 found (mutation, property) pairs; each
witness is that campaign row's counterexample shrunk (the row rerun after `marauders set`, same
property, strategy, seed, size and attempts, plus `--shrink`), written as `(arg1 ...)`: the input
`repr`s with whitespace collapsed, each non-atomic one in parentheses (the Rocq workloads' form).
The 20 witnesses are 164-266 bytes (the unshrunk ones were 18-67 KB).

`etna.toml` starts with a baseline group (`mutations = []`, both properties, no witnesses), so
etna-cli runs the correct code too. Each mutation group has a `[tasks.injection]` block (`kind =
"marauders"`, the line of the variant's header in `EtnaLean/STLC/Impl.lean` and the function it
is in) and a `[tasks.bug]` block (the invariant the mutant breaks, and how).

## Findings about ETNA's STLC workload

No defect in ETNA's STLC workload itself was found (unlike BST, where the Coq metamorphic
properties compare trees by shape, and the `union_6` task cannot be found). The findings are about
quantifying the mutants (proofs on the `bug-quantification-proofs` branch):

- Every STLC mutant has only a **partial** blind bug predicate `b` on unrestricted terms (8 partial,
  2 exact on the 30,000-term checker population: `shift_var_leq` and `subst_abs_no_shift`, and even
  those have proved `incompWitness` terms in `B ∖ b` under nested parallel beta-reductions).
- Every STLC mutant's claims are **2.5×–5.3× larger** than the correct-code library `STLC/Lib`
  (1,148–2,438 vs 456 lines), because ruling out non-local cancellation across parallel
  beta-reductions from a static input predicate is much harder than proving type preservation
  directly.

## Proofs

The branch [`bug-quantification-proofs`](https://github.com/alpaylan/etna-lean-stlc/tree/bug-quantification-proofs)
adds the correct-code library (`EtnaLean/STLC/Lib/`), the per-mutant blind predicates and claims
(`EtnaLean/STLC/Claims/<m>/`) and `PROOFS.md`.

## Open questions

- **Seeds.** The `solve` step passes etna-cli's per-trial `${seed}`; the campaign in `results/` used
  seed 0 (`--seed 0`), so etna-cli trials do not reproduce the campaign rows unless run with that
  seed by hand.
- **Attempts.** The `solve` step uses the runner's default `--attempts 200000` and relies on
  etna-cli's timeout; the campaign used `--attempts 100000`.
- **Base runs.** With no mutation, etna-cli runs the correct code (marauders `reset_all`), which is
  also `active`; no separate `Sf` variant exists.
- **Witnesses are not consumed yet:** no `test`/`shrink` capability reads them.
