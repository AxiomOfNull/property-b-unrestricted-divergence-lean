# Version 1.0.0

**Harsha Antham** · Undergraduate, Carnegie Mellon University

I prove two lower bounds in Lean 4. For every real C > 0, both conclusions hold for all sufficiently large n.

* Every n-uniform hypergraph with at most C·2ⁿ√n edges has Property B.
* Every bipartite graph on at most C·2ⁿ√n vertices admits a proper colouring from every assignment of n-element lists.

The same threshold works for all ground sets and colour palettes. The proof gives no explicit rate of divergence or matching upper bound.

[Main.lean](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/Main.lean) states both limits. [Literature.lean](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/Literature.lean) formulates the problems using only Mathlib, and [Bridge.lean](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/Bridge.lean) relates these statements to the formal proof.

All 406 project modules compiled and passed fresh kernel replay. The principal theorems use only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/main/VERIFICATION.md) and [reproduction instructions](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/main/REPRODUCIBILITY.md).

To reproduce version 1.0.0, download `property-b-v1.0.0.zip` and `property-b-v1.0.0.zip.sha256` from the [release](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/releases/tag/v1.0.0). The checksum applies to the attached ZIP. GitHub packages its automatic source downloads separately.
