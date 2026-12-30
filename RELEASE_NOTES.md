# Beyond the Square-Root Lower Bound for Property B and Bipartite List Colouring

**Harsha Antham** · Undergraduate, Carnegie Mellon University

This Lean 4 development proves that for every fixed real C > 0 and all sufficiently large n, every n-uniform hypergraph with at most C·2ⁿ√n edges has Property B. At the same threshold, every bipartite graph with at most C·2ⁿ√n vertices admits a proper colouring from every assignment of n-element lists. Both normalized minimum obstruction sizes therefore tend to infinity. No explicit rate or matching upper bound is asserted.

Start with [the theorem](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/Main.lean), [the independent specification](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/Literature.lean) and [the bridge](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/Bridge.lean).

The [verification record](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/VERIFICATION.md) documents kernel replay and proof-export checks. The only axioms found for the principal results were `propext`, `Classical.choice` and `Quot.sound`. See [reproduction instructions](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/REPRODUCIBILITY.md). Download `property-b-v1.0.0.zip` and its matching SHA-256 file for the verified source archive. The GitHub-generated source archives have different packaging.

The result and Lean formalization were AI-assisted. OpenAI Codex contributed substantially to the mathematics, implementation, verification and exposition. See [authorship and related work](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/blob/v1.0.0/PROVENANCE.md). No independent human peer review is claimed.

