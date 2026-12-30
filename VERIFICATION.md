# Verification of version 1.0.0

The release supplies the proof source, [reproduction commands](REPRODUCIBILITY.md) and [machine-readable results](evidence/results.json). Begin with [Main.lean](Main.lean), [Literature.lean](Literature.lean) and [Bridge.lean](Bridge.lean). The specification file imports Mathlib alone. Its entry `Literature.Strong` puts the shared threshold before all instances. `Literature.attained` supplies actual obstructions of minimum sizes. `Literature.review` proves the finite guarantees, strict eventual inequalities and limits.

## Compilation and kernel replay

The release check used Lean 4.37.0-rc1 on Windows x86-64 with the pinned external packages already compiled. Mathlib was at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The [Lean source hashes](evidence/source-hashes.txt) identify every module. The [import graph](evidence/core-imports.txt) has 406 modules and 560 local edges. Every module is reached from `Validation`.

The source build compiled every local module in a new output tree. The command `leanchecker --fresh --verbose Validation` replayed the full import closure in a fresh kernel environment. Both processes completed successfully. The build emitted 316 warnings including deprecations and unused variables. No proof placeholder or unapproved axiom was found. A source scan checks forbidden proof forms and cycles. The proof checks do not depend on that scan alone.

| Scope | Entries | Theorem entries | Distinct names | Distinct theorem names |
|---|---:|---:|---:|---:|
| Main audit | 4,965 | 3,582 | 4,959 | 3,576 |
| Additional review | 28 | 18 | 28 | 18 |
| Combined | 4,993 | 3,600 | 4,987 | 3,594 |

[Audit.lean](Audit.lean) enumerates the original 402 local imports. Two are import-only. [ExtraAudit](reference/ExtraAudit.txt) checks the review declarations as well as the two drivers, which introduce no mathematical declarations. Six generated names occur twice across modules. [The duplicate check](reference/Duplicates.txt) compares their types and bodies. All six pairs agree.

The [axiom table](evidence/axioms.tsv) records transitive dependencies. Each of the ten principal declarations uses only `propext`, `Classical.choice` and `Quot.sound`. The [local dependency closure](evidence/closure.txt) of `Barrier.flagship` has 3,151 names, including `Barrier.two_tests` and the application `Barrier.of_two_tests`. The earlier fixed-coefficient theorem `ErdosAsymptotic.flagship` is absent from this closure.

## Exported proofs

A separate export of the ten roots in [Validation.lean](Validation.lean) contains 23,432 declaration records. Its SHA-256 is

```text
af6466fa8893f3694ef194e6101475708e5783f7cced7efc5aafa8dec953fdfc
```

Nanoda, con-ron, con-leche, Lean's paranoid checker and Lean4Lean all exited successfully on that same stream. [Tool hashes](evidence/tools.sha256) identify the executables used. The [export inspector](tools/inspect_export.py) verifies that each target is a theorem with type and value indices. The [reference comparison](tools/check_claim.py) applies `Independent.simultaneous` to a separate [Boolean formulation](reference/Claim.txt) and compares the exported type structurally, ignoring binder names and expanding a numeral helper. The set-based statement is related by a proof in Lean.

These are local software checks. The tools share a host, a toolchain distribution and an export format. The paranoid checker uses Lean's own kernel. Proof-export checks cover the chosen roots and their transitive dependencies. The complete development is covered by kernel replay. The manual CI workflow, independent installation on another computer and human peer review are outside these verification claims.
