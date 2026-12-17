# stlc-lean — Injected Bugs

Simply Typed Lambda Calculus property-based testing workload (Lean 4, Plausible and Basalt).

Total mutations: 10

## Bug Index

| # | Variant | Name | Location | Injection | Fix Commit |
|---|---------|------|----------|-----------|------------|
| 1 | `shift_abs_no_incr` | `shift_abs_no_incr` | `EtnaLean/STLC/Impl.lean:40` | `marauders` | — |
| 2 | `shift_var_all` | `shift_var_all` | `EtnaLean/STLC/Impl.lean:26` | `marauders` | — |
| 3 | `shift_var_leq` | `shift_var_leq` | `EtnaLean/STLC/Impl.lean:30` | `marauders` | — |
| 4 | `shift_var_none` | `shift_var_none` | `EtnaLean/STLC/Impl.lean:22` | `marauders` | — |
| 5 | `substTop_no_shift` | `substTop_no_shift` | `EtnaLean/STLC/Impl.lean:81` | `marauders` | — |
| 6 | `substTop_no_shift_back` | `substTop_no_shift_back` | `EtnaLean/STLC/Impl.lean:85` | `marauders` | — |
| 7 | `subst_abs_no_incr` | `subst_abs_no_incr` | `EtnaLean/STLC/Impl.lean:71` | `marauders` | — |
| 8 | `subst_abs_no_shift` | `subst_abs_no_shift` | `EtnaLean/STLC/Impl.lean:67` | `marauders` | — |
| 9 | `subst_var_all` | `subst_var_all` | `EtnaLean/STLC/Impl.lean:54` | `marauders` | — |
| 10 | `subst_var_none` | `subst_var_none` | `EtnaLean/STLC/Impl.lean:58` | `marauders` | — |

## Property Mapping

| Variant | Property | Witness(es) |
|---------|----------|-------------|
| `shift_abs_no_incr` | `SinglePreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))` |
| `shift_abs_no_incr` | `MultiPreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))` |
| `shift_var_all` | `SinglePreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))` |
| `shift_var_all` | `MultiPreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))` |
| `shift_var_leq` | `SinglePreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))` |
| `shift_var_leq` | `MultiPreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))` |
| `shift_var_none` | `SinglePreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))` |
| `shift_var_none` | `MultiPreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))` |
| `substTop_no_shift` | `SinglePreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))` |
| `substTop_no_shift` | `MultiPreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))` |
| `substTop_no_shift_back` | `SinglePreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))` |
| `substTop_no_shift_back` | `MultiPreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))` |
| `subst_abs_no_incr` | `SinglePreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 0))) (STLC.Expr.EBool false)))` |
| `subst_abs_no_incr` | `MultiPreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 0))) (STLC.Expr.EBool false)))` |
| `subst_abs_no_shift` | `SinglePreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))` |
| `subst_abs_no_shift` | `MultiPreserve` | `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))` |
| `subst_var_all` | `SinglePreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 0))) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.EBool false))))` |
| `subst_var_all` | `MultiPreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 0))) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.EBool false))))` |
| `subst_var_none` | `SinglePreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1))) (STLC.Expr.EBool false)))` |
| `subst_var_none` | `MultiPreserve` | `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1))) (STLC.Expr.EBool false)))` |

## Framework Coverage

| Property | bespoke | typeBased | basaltTyped | basaltTypedSized |
|----------|--------:|----------:|------------:|-----------------:|
| `SinglePreserve` | ✓ | ✓ | ✓ | ✓ |
| `MultiPreserve` | ✓ | ✓ | ✓ | ✓ |

## Bug Details

### 1. unnamed

- **Property**: `SinglePreserve`, `MultiPreserve`

### 2. shift_abs_no_incr

- **Variant**: `shift_abs_no_incr`
- **Location**: `EtnaLean/STLC/Impl.lean:40` (inside `STLC.Impl.shiftGo`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))`
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))`
- **Invariant violated**: shift d e must add d to exactly the free variables of e (indices at or above the cutoff, which starts at 0 and grows by one under each Abs), so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under Abs, shiftGo recurses with the same cutoff c instead of 1 + c, so a variable bound by the Abs is shifted as if it were free; a beta step whose body contains a binder that uses its own variable renumbers it and the reduct's type changes.

### 3. shift_var_all

- **Variant**: `shift_var_all`
- **Location**: `EtnaLean/STLC/Impl.lean:26` (inside `STLC.Impl.shiftGo`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))`
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1)))) (STLC.Expr.EBool true)))`
- **Invariant violated**: shift d e must add d to exactly the free variables of e (indices at or above the cutoff, which starts at 0 and grows by one under each Abs), so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: The variable case of shiftGo ignores the cutoff and always returns Var (n + d), so shift also renumbers bound variables; substTop's shifts then move variables bound inside the argument or the body (e.g. under a nested Abs), and the reduct's type changes.

### 4. shift_var_leq

- **Variant**: `shift_var_leq`
- **Location**: `EtnaLean/STLC/Impl.lean:30` (inside `STLC.Impl.shiftGo`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))`
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))`
- **Invariant violated**: shift d e must add d to exactly the free variables of e (indices at or above the cutoff, which starts at 0 and grows by one under each Abs), so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: The cutoff test is n <= c instead of n < c, so a variable whose index equals the cutoff is left alone when it should be shifted; the failure needs a term deep enough (several nested binders) for a free variable to land exactly on the cutoff during a beta step.

### 5. shift_var_none

- **Variant**: `shift_var_none`
- **Location**: `EtnaLean/STLC/Impl.lean:22` (inside `STLC.Impl.shiftGo`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))`
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))`
- **Invariant violated**: shift d e must add d to exactly the free variables of e (indices at or above the cutoff, which starts at 0 and grows by one under each Abs), so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: The variable case of shiftGo returns Var n unchanged, so shift is the identity. In substTop neither shift happens, so after a beta step under a binder the body's free variables keep indices that point one binder too far, and the reduct no longer has the term's type.

### 6. substTop_no_shift

- **Variant**: `substTop_no_shift`
- **Location**: `EtnaLean/STLC/Impl.lean:81` (inside `STLC.Impl.substTop`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))`
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))`
- **Invariant violated**: substTop s e must be shift (-1) (subst 0 (shift 1 s) e): substitute s for variable 0 of e and lower e's other free variables by one, so that a beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: substTop s e is subst 0 s e: the argument is not shifted up before substitution and the body is not shifted down afterwards, so after a beta step under a binder the body's other free variables point one binder too far and the reduct's type changes.

### 7. substTop_no_shift_back

- **Variant**: `substTop_no_shift_back`
- **Location**: `EtnaLean/STLC/Impl.lean:85` (inside `STLC.Impl.substTop`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))`
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 3)))) (STLC.Expr.EBool true))))`
- **Invariant violated**: substTop s e must be shift (-1) (subst 0 (shift 1 s) e): substitute s for variable 0 of e and lower e's other free variables by one, so that a beta step of pstep preserves the type of a closed well-typed term.
- **How the mutation triggers**: substTop s e is subst 0 (shift 1 s) e: the argument is shifted up correctly but the final shift (-1) is missing, so the body's other free variables (and the substituted argument's) stay one too high and point one binder too far after a beta step under a binder.

### 8. subst_abs_no_incr

- **Variant**: `subst_abs_no_incr`
- **Location**: `EtnaLean/STLC/Impl.lean:71` (inside `STLC.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 0))) (STLC.Expr.EBool false)))`
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 0))) (STLC.Expr.EBool false)))`
- **Invariant violated**: subst n s e must replace exactly the occurrences of variable n in e by s, incrementing n and shifting s up by one under each Abs, so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under Abs, subst keeps looking for variable n instead of n + 1, so in the body of a beta-redex it replaces the variable bound by an inner Abs instead of the redex's own variable (the classic wrong-variable capture), and the reduct's type changes.

### 9. subst_abs_no_shift

- **Variant**: `subst_abs_no_shift`
- **Location**: `EtnaLean/STLC/Impl.lean:67` (inside `STLC.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))`
  - `((STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 2)))) (STLC.Expr.Var 0))))`
- **Invariant violated**: subst n s e must replace exactly the occurrences of variable n in e by s, incrementing n and shifting s up by one under each Abs, so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: Under Abs, subst passes s instead of shift 1 s, so the argument's free variables are not lifted past the binder and get captured by it (they now refer to the new binder instead of their original one) when the argument is substituted under an Abs.

### 10. subst_var_all

- **Variant**: `subst_var_all`
- **Location**: `EtnaLean/STLC/Impl.lean:54` (inside `STLC.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 0))) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.EBool false))))`
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Var 0))) (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.EBool false))))`
- **Invariant violated**: subst n s e must replace exactly the occurrences of variable n in e by s, incrementing n and shifting s up by one under each Abs, so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: The variable case of subst returns s for every Var m, whether or not m = n, so a beta step also replaces variables bound inside the body by the argument, which can have a different type (e.g. a function argument put where a TBool variable was).

### 11. subst_var_none

- **Variant**: `subst_var_none`
- **Location**: `EtnaLean/STLC/Impl.lean:58` (inside `STLC.Impl.subst`)
- **Property**: `SinglePreserve`, `MultiPreserve`
- **Witness(es)**:
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1))) (STLC.Expr.EBool false)))`
  - `((STLC.Expr.App (STLC.Expr.Abs (STLC.Typ.TBool) (STLC.Expr.Abs (STLC.Typ.TFun (STLC.Typ.TBool) (STLC.Typ.TBool)) (STLC.Expr.Var 1))) (STLC.Expr.EBool false)))`
- **Invariant violated**: subst n s e must replace exactly the occurrences of variable n in e by s, incrementing n and shifting s up by one under each Abs, so that a beta step (substTop, used by pstep) preserves the type of a closed well-typed term.
- **How the mutation triggers**: The variable case of subst returns Var m unchanged, so subst does nothing: a beta step never puts the argument in place of the bound variable, and substTop's final shift (-1) renumbers that variable to another binder or leaves it free, so the reduct's type changes.
