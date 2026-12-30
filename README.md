# Beyond the Square-Root Lower Bound for Property B and Bipartite List Colouring

**Harsha Antham** · Undergraduate, Carnegie Mellon University

I prove in Lean 4 that the minimum number of edges in an $n$-uniform hypergraph without Property B eventually exceeds every fixed multiple of $2^n\sqrt n$. The same lower bound holds for the minimum order of a bipartite graph that is not $n$-choosable.

[Lean theorem](Main.lean#L20) · [Proof outline](PROOF.md) · [Probability estimates](ESTIMATES.md) · [Reproduction instructions](REPRODUCIBILITY.md) · [Release v1.0.0](https://github.com/AxiomOfNull/property-b-unrestricted-divergence-lean/releases/tag/v1.0.0)

## Theorem

A hypergraph has **Property B** if its vertices can be coloured with two colours so that every edge contains both. Write $m(n)$ for the minimum number of edges in an $n$-uniform hypergraph without Property B.

A graph is $n$-choosable if every assignment of a list of $n$ distinct colours to each vertex admits a proper colouring from the lists. Write $N_{\mathrm{list}}(n)$ for the minimum number of vertices in a bipartite graph that fails this condition, counting both parts.

In this notation, the theorem reads

```math
\lim_{n\to\infty}\frac{m(n)}{2^n\sqrt n}
=\lim_{n\to\infty}\frac{N_{\mathrm{list}}(n)}{2^n\sqrt n}=+\infty.
```

Equivalently, for every real $C>0$ there is an integer $n_0(C)$ such that for every $n\ge n_0(C)$ both statements hold.

* Every family of at most $C\,2^n\sqrt n$ distinct $n$-element sets has Property B.
* Every bipartite graph on at most $C\,2^n\sqrt n$ vertices is $n$-choosable.

The threshold is uniform over all ground sets and colour palettes. Lists may repeat at different vertices. There are no restrictions on degrees, codegrees or intersections.

## Relation to the Erdős problems

For $n\ge2$, an $n$-uniform hypergraph without Property B and with exactly $m(n)$ edges has chromatic number exactly three. This identifies $m(n)$ with the minimum in [Erdős #901](https://www.erdosproblems.com/901). The minimum in [Erdős #629](https://www.erdosproblems.com/629) is $N_{\mathrm{list}}(n)$. By [Erdős, Rubin and Taylor](https://www.renyi.hu/~p_erdos/1980-07.pdf),

```math
m(n)\le N_{\mathrm{list}}(n)\le 2m(n).
```

Thus either limit implies the other.

[Radhakrishnan and Srinivasan](https://www.cs.umd.edu/~srin/PDF/Older/hypercol-jou.pdf) proved a lower bound of order $2^n\sqrt{n/\log n}$. The [adaptive rounds argument in *A square-root lower bound for Property B*](https://itsdavis.com/solved-conjectures/results/erdos-901-property-b/rounds/) and [my earlier formalization](https://github.com/AxiomOfNull/property-b-square-root-bound-lean/releases/tag/v1.0.0) give a fixed positive multiple of $2^n\sqrt n$. Here the multiplier can be arbitrarily large. My proof gives no explicit rate of divergence and leaves the exact orders of growth open.

## The argument

I start with a hypothetical counterexample and partially colour its vertices. The remaining constraints still have no solution. I then try to repair a random colouring at minimum cost. With positive probability this forces many pairs of residual edges to meet in a single vertex.

The choice of pairs can depend on the entire random ordering. I count the choices compatible with each history of the experiment. A deletion estimate gives an upper bound on the same count, contradicting the lower bound from the repair argument. The [proof outline](PROOF.md) explains this step and its [relation to earlier work](PROOF.md#related-work).

## Formalization

| Statement | Lean source |
|---|---|
| The two limits and their interpretation | [`Barrier.flagship` and `Barrier.target_meaning`](Main.lean) |
| Uniform probability estimates and finite colouring theorems | [`Barrier.two_tests`, `Barrier.unrestricted`, `Barrier.erdos901` and `Barrier.erdos629`](Barrier/Finish.lean) |
| Definitions and comparison of the minima | [`Barrier.minima`](Barrier/Targets.lean) |
| Conventions for the numbered problems | [`Independent.simultaneous`, `Independent.strict_minima` and `Independent.numbered_divergence`](IndependentSemanticAudit.lean) |
| Formulation using only Mathlib | [`Literature.Strong`, `Literature.EventuallyStrict` and `Literature.Limits`](Literature.lean) |
| Attainment of both minima and proof of the Mathlib formulation | [`Literature.attained` and `Literature.review`](Bridge.lean) |

The [verification record](VERIFICATION.md) gives the scope of the kernel replay and proof checks. To reproduce them, follow the [Windows or Linux instructions](REPRODUCIBILITY.md) with Lean 4.37.0-rc1 and the [pinned dependencies](lake-manifest.json).

## Citation and reuse

Please cite the version or commit you use. [CITATION.cff](CITATION.cff) · [BibTeX](CITATION.bib) · [Release notes](RELEASE_NOTES.md)

I have not granted a blanket licence for this work. Please contact me if you need permission to reuse it. Lean, the external proof checkers and the Lake dependencies are distributed separately under their own terms. Mathlib, plausible, LeanSearchClient, importGraph, ProofWidgets, aesop, Qq and Batteries carry Apache-2.0 licences. Cli carries an MIT licence.

## Acknowledgment

I used OpenAI Codex extensively to assist with the mathematical research, development of the proof, and Lean formalization.
