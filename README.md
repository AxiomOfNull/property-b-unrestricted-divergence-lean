# Beyond the Square-Root Lower Bound for Property B and Bipartite List Colouring

**Harsha Antham** · Undergraduate, Carnegie Mellon University

The result and Lean formalization were AI-assisted.

[Theorem](Main.lean#L20) · [Independent definitions](Literature.lean) · [Proof guide](PROOF.md) · [Verify the proof](REPRODUCIBILITY.md) · [Release v1.0.0](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/releases/tag/v1.0.0)

## Result

Let $m(n)$ be the fewest edges in an $n$-uniform hypergraph without Property B. A family has Property B if some subset of its ground set meets every edge and contains none. Equivalently, one can give each vertex one of two colours so that both occur on every edge.

Let $N_{\mathrm{list}}(n)$ be the fewest vertices in a bipartite graph for which some assignment of $n$-element lists admits no proper colouring from the lists. We count both parts of the graph.

```math
\lim_{n\to\infty}\frac{m(n)}{2^n\sqrt n}
=\lim_{n\to\infty}\frac{N_{\mathrm{list}}(n)}{2^n\sqrt n}=+\infty.
```

For **every** real $C>0$ there is one integer $n_0(C)$ such that for every integer $n\ge n_0(C)$ both conclusions hold.

* Every family of at most $C\,2^n\sqrt n$ distinct $n$-sets has Property B.
* Every bipartite graph on at most $C\,2^n\sqrt n$ vertices admits a proper choice from every assignment of $n$-element lists.

Ground sets and palettes have no size bound. Lists can repeat at different vertices. The theorem imposes no degree, codegree or intersection restriction.

### Relation to the two problems

For $n\ge2$, a smallest obstruction to Property B has chromatic number exactly three, as in [Erdős #901](https://www.erdosproblems.com/901). The second minimum is the function in [Erdős #629](https://www.erdosproblems.com/629). The [Erdős–Rubin–Taylor comparison](https://www.renyi.hu/~p_erdos/1980-07.pdf) gives $m(n)\le N_{\mathrm{list}}(n)\le 2m(n)$, so either limit implies the other.

[Radhakrishnan and Srinivasan](https://www.cs.umd.edu/~srin/PDF/Older/hypercol-jou.pdf) proved a lower bound of order $2^n\sqrt{n/\log n}$. The [rounds argument of OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-901-property-b/rounds/) and [Antham's previous Lean release](https://github.com/AxiomOfNull/property-b-square-root-bound-lean/releases/tag/v1.0.0) give a fixed positive multiple of $2^n\sqrt n$. The present theorem eventually exceeds every fixed multiple. It gives no explicit rate of divergence or matching upper bound. The exact growth questions remain open in this work. See [sources and related results](PROVENANCE.md).

## Reading the formal proof

| Mathematical question | Lean entry point |
|---|---|
| What do the limits say? | [`Barrier.flagship` and `Barrier.target_meaning`](Main.lean) |
| Where are the probability estimates discharged? | [`Barrier.two_tests` and `Barrier.unrestricted`](Barrier/Finish.lean) |
| What are the unrestricted finite conclusions? | [`Barrier.erdos901` and `Barrier.erdos629`](Barrier/Finish.lean) with [definitions](Barrier/Targets.lean) |
| Do the numbered conventions agree? | [`Independent.simultaneous`, `Independent.strict_minima` and `Independent.numbered_divergence`](IndependentSemanticAudit.lean) |
| Can the claims be stated independently? | [Mathlib-only definitions](Literature.lean), [`Literature.attained` and `Literature.review`](Bridge.lean) |
| How do I check the axioms? | [Audit](Audit.lean) and [Validation](Validation.lean) |

The proof starts from a putative counterexample. A partial colouring preserves the obstruction while controlling the weights of the residual edges. An optimal repair in a random ordering forces many simultaneous singleton intersections. The proof counts these adaptively selected witnesses on the same sample, then uses a deletion estimate to rule out the resulting concentration of intersections. The [proof guide](PROOF.md) explains the reduction. The [probability estimates](ESTIMATES.md) give the discrete clock bounds and summations.

The `Asymptotic` directory supplies earlier probability and combinatorial lemmas. `EXPERIMENTS` contains proved auxiliary results on deletion, distance, prediction and signs. `Barrier` contains the main argument. The independent statements and final checks are at the repository root.

## Reproduction and citation

Use Lean 4.37.0-rc1, Python 3.10 or later and the [pinned packages](lake-manifest.json). From a clean checkout, `python3 -BS tools/scan.py` checks the manifest and import graph. Follow the [Windows or Linux instructions](REPRODUCIBILITY.md) to compile the proof and replay the kernel.

The [verification record](VERIFICATION.md) distinguishes the local build, replay and proof-export checks. These checks share a host and toolchain. No independent human peer review or institutional endorsement is claimed. [Authorship, AI involvement and reuse](PROVENANCE.md) · [CITATION.cff](CITATION.cff) · [BibTeX](CITATION.bib) · [Release notes](RELEASE_NOTES.md)

