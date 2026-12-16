## The split operator in LiSA

My Bachelor's thesis in Computer Science (University of Parma,
2023–2024, supervisor Prof. Vincenzo Arceri): an implementation of the
**split operator** for abstract domains in
[LiSA](https://lisa-analyzer.github.io/), a Java framework for static
analysis by abstract interpretation.

> **Scope of this repository.** LiSA is developed by the LiSA team
> (Ca' Foscari University of Venice and others) and is released under the MIT
> license. The split operator was proposed by Arceri, Dolcetti and Zaffanella
> (see [References](#references)). This repository contains **only the files
> I added or changed** during the thesis, extracted from my working branch of
> LiSA, together with the thesis and the slides of the defence. It does not
> build on its own: the full framework is at
> [github.com/lisa-analyzer/lisa](https://github.com/lisa-analyzer/lisa).

**Stack:** Java 11+ · Gradle · JUnit · Apache Commons Lang3<br>
**Topics:** static analysis · abstract interpretation · abstract domains · control-flow graphs

### 1. The problem

A static analyzer based on abstract interpretation runs the program on
abstract states instead of concrete values. At every `if`, it has to follow
both branches. LiSA did this with a **filter** operation, applied twice:

```
filter(state, p)     → the state for the true branch
filter(state, ¬p)    → the state for the false branch
```

Each call copies the abstract state and evaluates the condition again. For
cheap domains, such as intervals, the duplicated work does not matter. For
expensive ones, such as convex polyhedra, it does.

The **split** operator computes both branches in one step:

```
split(state, p)  → (state where p holds, state where ¬p holds)
```

so that any work shared by the two branches is done only once.

### 2. What I implemented

| Component | File | What it does |
|---|---|---|
| `split` contract | `SemanticDomain`, `ValueDomain`, `HeapDomain` | Default `split` returning a `Pair` of states. It finds the opposite branch in the CFG and builds the second state from the negated condition. |
| Analysis state | `AnalysisState`, `SimpleAbstractState` | Propagates `split` through the heap, value and type components of the state, so the condition is applied consistently to all three. |
| Non-relational values | `ValueEnvironment` | Splits a whole variable environment by delegating to the underlying domain. |
| Interval domain | `Interval` | A dedicated `split` for comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`). It takes the binary expression apart, builds the opposite operator, and narrows the environment once for each branch. Non-binary conditions are negated with a `LogicalNegation`. |
| Cache | `Cache` (new class) | Stores the pair of states computed for a condition at a given program point and input state, so the second branch can reuse it instead of splitting again. |
| CFG edges | `TrueEdge`, `FalseEdge` | When an edge is traversed, it looks the condition up in the cache. If the pair is there it takes its own half, otherwise it calls `split` and stores the result for the other edge. |
| Tests | `IntervalTest#testSplitOnInterval` | Checks both resulting environments against expected ones for all six comparison operators. |

The core idea, from `TrueEdge`:

```java
if (expr instanceof BinaryExpression) {
    BinaryExpression binary = (BinaryExpression) expr;
    key = Cache.createKey(binary);

    if (Cache.containsKeyAndState(key, state)) {
        trueState = Cache.getAnalysisStates(key, state).getLeft();
    } else {
        splitResult = state.split(binary, getSource(), getDestination());
        Cache.putAnalysisStates(key, state, splitResult);
        trueState = splitResult.getLeft();
    }
} else {
    trueState = state.assume(expr, getSource(), getDestination());
}
```

`FalseEdge` is symmetric: it takes `getRight()`, so whichever edge is
traversed first pays for the split and the other one reads the result.

### 3. Experiments

After the change, I re-ran LiSA's numeric analysis test suite
(`NumericAnalysesTest`) on several domains: constant propagation, intervals,
non-redundant powerset of intervals, parity, pentagons and signs. All existing
results stayed correct, and for some programs the analysis converged faster.
The measurements are in chapter 4.2 of the thesis.

Chapter 4.1 of the thesis summarises the larger-scale benchmarks from the
original paper (PAGAI and SV-COMP Linux drivers, PPLite polyhedra). Those
experiments are by the paper's authors, not mine. They are reported there as
context.

### 4. Known limitations

Looking back at the code, these are the things I would change:

- **The cache is global and static.** Its map lives in a `static` field, and so
  does the key in `TrueEdge` and `FalseEdge`. Two analyses running in the same
  JVM, or in parallel, would share it. A cache owned by each analysis, for
  example held by the fixpoint, would be safer.
- **The cache is never emptied automatically.** `clearCache()` exists but
  nothing calls it, so memory grows with the number of conditions and states
  seen.
- **The cache only covers binary conditions.** Other conditions fall back to
  `assume`, so the two edges still evaluate them separately.
- **Only intervals have a dedicated `split`.** Other domains use the default,
  which is correct but does not save work. The natural next step is an
  expensive relational domain, such as polyhedra, where split pays off most.

### 5. Contents

```
docs/
├── tesi_Kokou_Germain_Noumekpo.pdf    the thesis (Italian)
└── presentazione_tesi.pdf             slides of the defence (Italian)
lisa-sdk/        files changed or added in LiSA's core module
lisa-analyses/   files changed in LiSA's analyses module, plus the test
```

The paths match LiSA's own layout, so each file can be compared with the
upstream version.

### References

- V. Arceri, G. Dolcetti, E. Zaffanella. *Speeding up static analysis with the
  split operator.* International Journal on Software Tools for Technology
  Transfer, 2024. [doi:10.1007/s10009-024-00761-2](https://doi.org/10.1007/s10009-024-00761-2)
- V. Arceri, I. Mastroeni, E. Zaffanella. *Decoupling the ascending and
  descending phases in abstract interpretation.* APLAS 2022.
  [doi:10.1007/978-3-031-21037-2_2](https://doi.org/10.1007/978-3-031-21037-2_2)
- L. Negrini, P. Ferrara, V. Arceri, A. Cortesi. *LiSA: A generic framework
  for multilanguage static analysis.* [lisa-analyzer.github.io](https://lisa-analyzer.github.io/)

### License

The source files come from LiSA and keep its MIT license (see `LICENSE`).
The thesis and the slides are my own work.
