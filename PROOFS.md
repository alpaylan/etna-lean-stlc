# STLC: bug-quantification proofs

This branch adds, on top of the workload (`main`):

```
EtnaLean/STLC/Lib/          correct-code library: Sf satisfies both properties (Typing, Sf, Axioms)
EtnaLean/STLC/Claims/<m>/   per mutant: Pred.lean (the blind predicate b), Claims.lean (+ helpers),
                            Axioms.lean (#print axioms of every main theorem), CLAIMS.md
EtnaLean/STLC/Gen/          the per-mutant modules the claims import (Sf, Sb_<m>, SpecSf, SpecSb_<m>)
axioms.txt                  the output of `lake lean` on the 11 Axioms.lean files
```

The `Gen/` modules are the marauders variants of `Impl.lean` expanded one per namespace (`STLC.Sf`
is the correct code, `STLC.Sb_<m>` is mutant `m`, `STLC.Spec<variant>` the properties over it),
copied verbatim from the port (their header still names the port's generator, which is not part
of this repo). The claims need every mutant side by side, which a single marauders-activated
`Impl.lean` cannot give.

Build: `lake build` (targets `EtnaLean`, `etna` and `STLCProofs`; each claim module builds on its
own). Axioms: `lake lean EtnaLean/STLC/Claims/<m>/Axioms.lean` (and `EtnaLean/STLC/Lib/Axioms.lean`).
(`lake env lean`, which the copied `Lib/Axioms.lean` header mentions, does not work here: the
search path puts etna-lean-lib's `EtnaLean/` first, so it cannot find this package's oleans.)

Glossary (from the port): `b` is the blind bug predicate (`member` in `Pred.lean`), written from
inputs only by an author who never saw the fixed code; `P` is the property on the mutant `Sb`,
`Pf` on the correct code `Sf`. **BS** (bug soundness): `b x → ¬P x`. **FC** (fix correctness):
`b x → Pf x`. **FS** (fix soundness): `¬b x → Sb x = Sf x`. When FS is refuted, **FS quantified**
describes the difference outside `b` (projections, footprints).

## Summary (from the port's status report, 2026-12-15)

- **Blind packets** (`../blind-lean/STLC/<m>/`, `tools/blind_stlc.py`): 30,000 well-typed
  closed terms per packet. All 10 authors finished (**8 partial, 2 exact** on the checker
  population: `shift_var_leq` and `subst_abs_no_shift`), 0 out-of-packet accesses, 0 `Impl` calls.
  - **No-simulation audit flag**: 2 of the 10 predicates (`shift_var_all` with `inductive
    TypeBreak`, `subst_abs_no_incr` with `inductive FailLevel`) propagate a 3–4 level abstract
    typing-failure lattice upward through `App`/`Abs`, crossing into abstract-typing simulation
    (`S`), as `stlc_8` did in `blind-v2/AUDIT.md`.
- **Correct-code library** (`EtnaLean/STLC/Lib/`): **456 lines** (`Typing` 105, `Sf` 319,
  `Axioms` 32; axioms ⊆ `{propext, Quot.sound}`).
- **Claims** (`EtnaLean/STLC/Claims/<m>/`, **14,821 lines** total, median 1,388 / min 1,148 /
  max 2,438):
  - **BS**: **10/10 PROVED**.
  - **FC**: **10/10 PROVED**.
  - **FS**: **10/10 REFUTED** (minimal witnesses size 5–6).
  - **FS quantified**: all 10 proved the `α = Option.map (getTyp [])` factoring lemma,
    **impossibility** of any factoring projection on all of `¬b` (since `b` is partial on
    unrestricted STLC terms), impossibility of refinement, and the `F ∖ b` split into predicate
    incompleteness (`B ∖ b`) and collateral type-preserving change (`F ∖ B`). 9/10 proved clean
    pure-input exact footprints on `substTop` and flat-redex `pstep`, plus concrete nested-redex
    drop/cancellation witnesses; `shift_var_leq` proved an exact **control-flow footprint**
    (explicitly labeled as such).
  - **BS+FS vs `P(Sf)`**: every STLC mutant is **2.5×–5.3× larger** than `STLC/Lib` (1,148–2,438
    vs 456 lines), because ruling out non-local cancellation across parallel beta-reductions from
    a static input predicate is much harder than proving type preservation directly.

In the port's exact-vs-partial split, all 10 STLC mutants are **partial-`b`** scenarios (excluded
from the headline numbers): "even the 2 with 0 misses on the 30k checker population,
`shift_var_leq` and `subst_abs_no_shift`, have proved `incompWitness` terms in `B ∖ b` under
nested parallel beta-reductions". "All 4 audit flags (2 abstract-typing predicates, 2 control-flow
footprints) and the BS proof-size blowups (> `P(Sf)`) occur exclusively in this partial-`b` group";
the STLC ones are the 2 abstract-typing predicates and the `shift_var_leq` control-flow footprint.

## Per mutant

`b` on the checker population (30,000 well-typed closed terms); every `b` is partial on
unrestricted terms. Theorems: the `#print axioms` lines in the mutant's `Axioms.lean`
(`axioms.txt`). Lines: all `.lean` files of `Claims/<m>/`. Details, theorem names, effort and
"what was hard": `Claims/<m>/CLAIMS.md`.

| mutant | b (checker) | BS | FC | FS | FS quantified | audit flag | theorems | lines |
|---|---|---|---|---|---|---|---|---|
| shift_var_none | partial | PROVED | PROVED | REFUTED | α factoring, no projection on ¬b, no refinement, B∖b / F∖B split, pure-input footprint | | 19 | 1,667 |
| shift_var_all | partial | PROVED | PROVED | REFUTED | same | `b` abstract-typing simulation (`inductive TypeBreak`) | 14 | 1,648 |
| shift_var_leq | exact | PROVED | PROVED | REFUTED | same, but the exact footprint is a **control-flow footprint** (labeled) | control-flow footprint | 14 | 2,608 |
| shift_abs_no_incr | partial | PROVED | PROVED | REFUTED | same as shift_var_none | | 19 | 1,600 |
| subst_var_all | partial | PROVED | PROVED | REFUTED | same | | 17 | 1,411 |
| subst_var_none | partial | PROVED | PROVED | REFUTED | same | | 18 | 1,439 |
| subst_abs_no_shift | exact | PROVED | PROVED | REFUTED | same | | 16 | 1,316 |
| subst_abs_no_incr | partial | PROVED | PROVED | REFUTED | same | `b` abstract-typing simulation (`inductive FailLevel`) | 20 | 1,944 |
| substTop_no_shift | partial | PROVED | PROVED | REFUTED | same | | 18 | 1,406 |
| substTop_no_shift_back | partial | PROVED | PROVED | REFUTED | same | | 17 | 1,494 |
| `Lib` (P(Sf)) | | | | | | | 19 | 456 |

(The line counts here include the `Axioms.lean` files and blank lines, so they differ slightly
from the port's 1,148–2,438 range, which counts the claims proper.)

## Checks

- `lake build` (fresh clone of this branch): builds `EtnaLean`, `etna` and `STLCProofs` (176 jobs),
  0 errors, 0 warnings.
- No `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `opaque`, `implemented_by`,
  `extern` in any `.lean` file (the only `axiom` occurrences are `#print axioms` commands).
- `axioms.txt`: 191 theorems (19 `Lib` + 172 claims), each depending only on axioms within
  `{propext, Classical.choice, Quot.sound}`.
