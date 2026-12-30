# Verification of version 1.0.0

I state the two limits in [`Barrier.flagship`](Main.lean). For a second formulation, [Literature.lean](Literature.lean) imports only Mathlib and defines the colouring problems directly. In `Literature.Strong` the threshold precedes the choice of hypergraph, graph and lists. [Bridge.lean](Bridge.lean) proves that both minima are attained and derives the finite colouring statements, eventual strict inequalities and limits from `Barrier.flagship`.

## Build and kernel replay

All 406 project modules compiled from source in a fresh output directory. The command `leanchecker --fresh --verbose Validation` then replayed the entire import closure in a fresh kernel environment. Both commands succeeded. The compiler issued 316 warnings, including deprecations and unused variables.

The build used Lean 4.37.0-rc1 on Windows x86-64 with precompiled external packages, including Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The [source hashes](evidence/source-hashes.txt) identify the modules and the [import graph](evidence/core-imports.txt) lists the 560 local import edges. All modules are reachable from [Validation](Validation.lean).

## Axioms and dependencies

The ten principal theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The [axiom table](evidence/axioms.tsv) lists the transitive axiom dependencies of each declaration. No proof placeholders or additional axioms were found.

| Source | Entries | Theorem entries | Distinct names | Distinct theorem names |
|---|---:|---:|---:|---:|
| [Audit](Audit.lean) | 4,965 | 3,582 | 4,959 | 3,576 |
| [ExtraAudit](reference/ExtraAudit.txt) | 28 | 18 | 28 | 18 |
| Combined | 4,993 | 3,600 | 4,987 | 3,594 |

Six generated names occur in two modules each. The [duplicate check](reference/Duplicates.txt) confirms that the types and bodies agree in all six pairs.

The [dependency closure of `Barrier.flagship`](evidence/closure.txt) contains 3,151 local names. It includes `Barrier.two_tests` and `Barrier.of_two_tests`. The proof does not depend on `ErdosAsymptotic.flagship`, the fixed-coefficient result from my earlier work.

## Proof terms

The export of the ten theorems and their dependencies contains 23,432 declaration records. Nanoda, con-ron, con-leche, Lean's paranoid checker and Lean4Lean all accepted the same export. Its SHA-256 digest is

```text
af6466fa8893f3694ef194e6101475708e5783f7cced7efc5aafa8dec953fdfc
```

The [export inspector](tools/inspect_export.py) checks that each theorem has both a type and a proof expression. The [statement comparison](tools/check_claim.py) applies `Independent.simultaneous` to a separately written [Boolean formulation](reference/Claim.txt) and compares the exported types up to binder names and expansion of a numeral helper. The correspondence with the set formulation is proved in Lean.

All checks ran on one host with the same toolchain distribution. The five checkers share an export format, and the paranoid checker uses Lean's own kernel. The export covers the ten theorems and their dependencies. The kernel replay covers the full project. These results do not include a hosted CI run, a second-machine build or independent human peer review.

[Reproduction instructions](REPRODUCIBILITY.md) · [Machine-readable results](evidence/results.json) · [Executable hashes](evidence/tools.sha256)
