# Proof outline

I prove the two bounds by contradiction. If either fails, a fixed $C>0$ gives arbitrarily large counterexamples to the Property B bound. After partially colouring such a counterexample, I obtain two incompatible estimates for the frequency of a configuration of residual edges. The main difficulty is that the edges witnessing the configuration are chosen after the random ordering is known.

## Comparing the two minima

Suppose a bipartite graph has a list assignment that admits no proper colouring. If a set of colours split every list, vertices on one side could choose from the set and vertices on the other side from its complement. Thus the family of distinct lists fails Property B. There are at most as many distinct lists as vertices.

Conversely, take a family without Property B and put a copy of each edge as a list on each side of a complete bipartite graph. In a proper colouring, the colours used on the left would meet every list. They could contain no entire list, since each vertex on the right needs a colour unused on the left. This would split the family. The two constructions give [`Barrier.minima`](Barrier/Targets.lean).

For $n\ge2$, remove one edge from a smallest obstruction to Property B and properly two-colour the remaining edges. The removed edge must be monochromatic. Giving one of its vertices a third colour makes every edge nonmonochromatic. This proves the connection with the chromatic formulation in [Chromatic](Barrier/Chromatic.lean) and [Numbered](Barrier/Numbered.lean).

## Restriction and random ordering

Only vertices belonging to an edge matter, so I can work on the finite union of the edges without imposing a bound on its size. The same observation applies to the union of the lists.

I fix some vertex colours while preserving the obstruction. Each remaining constraint is a row, with a sign specifying the colour it cannot take throughout. Two rows can now have the same underlying set. I keep their original indices so that sums over rows retain the correct multiplicities. Weighted incidence bounds control the contribution from marked vertices. See [Restriction](Barrier/Restriction.lean), [SignedRestriction](Barrier/SignedRestriction.lean) and [Preparation](Barrier/Preparation.lean).

A single sample of ranks determines the initial colouring for both orientations of the cut. In a given orientation, I look for a minimum-cost assignment of vertices to rows that need a change of colour. Local exchanges restrict the possible choices. A *contact* is a pair of oppositely signed rows meeting in a single vertex. Outside the exceptional events, failure of the repair forces contacts with specific constraints on their ranks. The definitions appear in [Arena](Barrier/Arena.lean) and [FixedCut](Barrier/FixedCut.lean).

## Counting contacts chosen after sampling

An optimal assignment can depend on the entire outcome. Conditioning on the selected rows as if they had been fixed in advance would bias the distribution. Instead, I group outcomes by the history they reveal and sum over the choices compatible with each history.

Three potentials control this sum. The first measures the load, the second a bounded fraction of the load, and the third the distance from a fixed tail. For the third, keep a tail $P$ present and give each active tail $A_i$ weight

```math
d_i=\sum_{x\in A_i\setminus P}r_x,
```

where $r_x$ is the speed at vertex $x$. Deleting any one vertex of $A_i\setminus P$ removes that tail's contribution $d_i$. The total loss from this tail, weighted by the speeds of the deleted vertices, is therefore $d_i^2$. Summing over rank cuts controls a second moment even when the tails overlap. See [Integral](Barrier/Integral.lean), [MasterCount](Barrier/MasterCount.lean), [ContactIntegral](Barrier/ContactIntegral.lean) and [ScreenIntegral](Barrier/ScreenIntegral.lean).

## Uniformity of the estimates

I choose the two level cutoffs in terms of $C$ alone. Once the restriction parameters are fixed, the time horizon and the threshold for $n$ are uniform. The grid can be refined after the finite instance is given because only the existence of a colouring of that instance is at issue. The [probability estimates](ESTIMATES.md) give the bounds for growing and terminal events. [`Barrier.two_tests`](Barrier/Finish.lean) proves the estimates required in [TwoTests](Barrier/TwoTests.lean).

Averaging in [FullRate](Barrier/FullRate.lean) gives a common cut for the two orientations. In an obstructed instance their active probabilities sum to at least $1/2$, so one is at least $1/4$. After the exceptional events are accounted for, the required witness event has probability at least $1/16$.

## The contradiction

I use a first-crossing bound to control histories at which an adverse continuation has high conditional probability. For a suitable history, continuing the outside coordinates and independently resampling the inside coordinates produces many contacts against one common list. [History](Barrier/History.lean) and [Posterior](Barrier/Posterior.lean) give the two ingredients. In the other direction, a finite approximation by inclusion arrays and a deletion argument bound the same statistic from above. See [Statistic](Barrier/Statistic.lean), [Localization](Barrier/Localization.lean) and [ListTheorem](Barrier/ListTheorem.lean).

In the notation of [`Rows.no_supply`](Barrier/Exclusion.lean), suppose the probability is at least $p>0$ and the cost is at most $\alpha p$, where $\alpha>0$. Set $\delta=(4\alpha)^2p/96$. At $4\alpha$ the lower bound is at least

```math
\frac{(4\alpha)^2}{24}\left(p-\frac{2\alpha p}{4\alpha}\right)
=\frac{(4\alpha)^2p}{48}=2\delta.
```

The upper bound in [Success](Barrier/Success.lean) is strictly less than $2\delta$. This excludes the configuration in [Realization](Barrier/Realization.lean) and rules out the counterexample. [Main](Main.lean) gives both limits.

The definitions in [Literature](Literature.lean) use only Mathlib. In [Bridge](Bridge.lean), `Literature.attained` proves that both minima are attained, and `Literature.review` takes the larger of the two thresholds to obtain a single threshold for both conclusions. [IndependentSemanticAudit](IndependentSemanticAudit.lean) gives the corresponding statements in the conventions of the two numbered problems.

## Related work

* [Erdős, *On a combinatorial problem II* (1964)](https://users.renyi.hu/~p_erdos/1964-08.pdf) gives the set formulation of Property B. [Erdős and Lovász (1975), p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf) discuss the chromatic formulation. The comparison of the two minima is due to [Erdős, Rubin and Taylor, *Choosability in graphs* (1980)](https://www.renyi.hu/~p_erdos/1980-07.pdf).
* The [record for Problem 901](https://www.erdosproblems.com/901) describes the contributions of Beck and Pluhár. [Radhakrishnan and Srinivasan (2000)](https://www.cs.umd.edu/~srin/PDF/Older/hypercol-jou.pdf) obtained the bound with a logarithmic loss. [Cherkashin and Kozik](https://arxiv.org/abs/1310.1368) gave a random greedy argument.
* [OpenAI Codex and Cinna Davis, *A square-root lower bound for Property B*](https://itsdavis.com/solved-conjectures/results/erdos-901-property-b/rounds/) use adaptive rounds. Their argument and my earlier formalization share an identity relating the change in an expected potential to deletion of a single point. I discuss this overlap in an [earlier comparison](https://github.com/AxiomOfNull/property-b-square-root-bound-lean/blob/13e08f0252f7b81f0dcc238bdbc473a329ab3f15/PROOF_COMPARISON.md). I also drew on their notes on [neighbour overlap](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/NOISE-TRANSFER.md), [time windows](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/WINDOW.md), [biased cuts](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/BIASED-CUTS.md) and [prescribed universes](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/FINITE-PALETTE.md) in studying recolouring, grids and singleton contacts. The logarithmic gain for biased cuts requires additional hypotheses. The prescribed-universe estimate depends on the ground-set size. Neither restriction occurs in the theorem here.
* [Thomas Shanahan, *A Uniform Lower Bound for Fractional, Multicolour, Panchromatic, and Equitable Hypergraph Colouring*](https://github.com/tee-20190/multicolor-fractional-property-b/blob/67119c657d85c0e9f8e104f2dccb6d90ae7ec2c3/paper.md) treats several related colouring models. The ordinary two-colour case gives a fixed multiplier.

## Lean sources

I use the 50 modules under [`Asymptotic/`](Asymptotic/) and [`Asymptotic.lean`](Asymptotic.lean) unchanged from [my earlier formalization](https://github.com/AxiomOfNull/property-b-square-root-bound-lean/tree/13e08f0252f7b81f0dcc238bdbc473a329ab3f15) for probability, support and counting arguments. The proof of divergence does not invoke the earlier fixed-coefficient theorem. [Hall](Barrier/Hall.lean) adapts [Disjoint](Asymptotic/Disjoint.lean).

The main argument is in [`Barrier/`](Barrier/). The auxiliary results on deletion, distance, prediction and signs are in [`EXPERIMENTS/`](EXPERIMENTS/). The [import graph](evidence/core-imports.txt) lists the formal dependencies.
