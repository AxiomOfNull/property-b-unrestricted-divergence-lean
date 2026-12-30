# Reading the proof

[The source import graph](evidence/core-imports.txt) is mechanically generated. The mathematical dependencies below need not be read in file order.

1. **Extremal reduction.** Start with [Targets](Barrier/Targets.lean). The natural infima are attained. The image of the list assignment gives a hypergraph on the palette. A bad hypergraph supplies two copies of its edge set on a complete bipartite graph. The representation at chromatic number exactly three follows by recolouring a single point of an edge removed from an optimal obstruction. See [Chromatic](Barrier/Chromatic.lean) and [Numbered](Barrier/Numbered.lean).
2. **Preserving badness.** [Preparation](Barrier/Preparation.lean) reduces failure to arbitrarily large pruned signed instances. [Restriction](Barrier/Restriction.lean) and [SignedRestriction](Barrier/SignedRestriction.lean) retain row identities while fixing some signs and marking vertices. Weighted incidence bounds control contacts at marked vertices.
3. **One experiment.** [Arena](Barrier/Arena.lean) and [the common cut](Barrier/FixedCut.lean) relate a failed assignment to witnesses on a single rank sample. Local exchanges constrain available partners. The selection can use the whole outcome. [MasterCount](Barrier/MasterCount.lean), [ContactIntegral](Barrier/ContactIntegral.lean) and [ScreenIntegral](Barrier/ScreenIntegral.lean) integrate the resulting trace counts. A union bound treating selected winners as fixed would lose the essential estimate.
4. **Two tails.** [Final estimates](ESTIMATES.md) explain the truncated clock, summable growing levels, terminal failures and parameter order. [Finish](Barrier/Finish.lean) constructs every input of [TwoTests](Barrier/TwoTests.lean). [FullRate](Barrier/FullRate.lean) averages both signs on the same cut. Under a counterexample, a sign of mass at least 1/4 supplies the event of mass at least 1/16 needed for exclusion.
5. **Continuation and contradiction.** [History](Barrier/History.lean) controls excessive disjoint rows by a global maximal inequality. Successful histories give a common list by a continuation and independent inside redraw. [Posterior](Barrier/Posterior.lean) handles synchronization. Inclusion-array estimates and deletion obstruct frequent success. [Success](Barrier/Success.lean), [Exclusion](Barrier/Exclusion.lean) and [Realization](Barrier/Realization.lean) contradict the prepared event. The conclusion in [Main](Main.lean) follows for both extremal functions.

The Lean sources are the complete proof. This reading guide describes their organization.

## Where unrestrictedness enters

The quantifiers in [`Goal901` and `Goal629`](Barrier/Targets.lean) put the integer threshold after the multiplier and before the ground set, family, graph or lists. Only the union of the finitely many edges matters. Passing to this support introduces no bound on its size. The same reasoning applies to the union of all the lists. For a graph with a bad list assignment, the distinct lists must form a family without Property B. Otherwise one shore could choose from a splitting set and the other from its complement. For the converse place a copy of every obstructing edge as a list on each shore of a complete bipartite graph. The colours used on the left would meet every list and contain no entire list, since a vertex on the right also needs a colour. This proves the comparison in [`Barrier.minima`](Barrier/Targets.lean).

The proof of [`Barrier.two_tests`](Barrier/Finish.lean) first fixes the levels in terms of a multiplier alone. Its time horizon and threshold are uniform after the restriction parameters are fixed. The mesh can depend on the finite instance because it is chosen **inside** the proof that the instance is colourable. The two bounds in [`Literature.review`](Bridge.lean) use the maximum of the hypergraph and graph thresholds. [`Literature.attained`](Bridge.lean) excludes an empty minimum. The exact graph and chromatic-number conventions are handled in [IndependentSemanticAudit.lean](IndependentSemanticAudit.lean).

## Why adaptive selection matters

After the partial colouring, residual rows may be identical as sets. They retain their indices throughout the counting argument. In the orientation under consideration, a contact consists of a central row and an opposite row meeting it at one label. A minimum-cost assignment can use the entire outcome to select the rows and their last vertices. Conditioning as though the winning rows had been specified in advance would bias their distribution.

The proof records a history and sums the compatible choices over its fibres. It bounds the resulting weighted count with three potentials. One controls ordinary load. A second controls a bounded fraction of that load. For the third, keep a tail $P$ present and weight each active tail $A_i$ by its distance $d_i$ outside $P$. The distance is the sum of vertex speeds on $A_i\setminus P$. In the speed-weighted sum over one-point deletions, the total loss of that tail's contribution is exactly $d_i^2$. The integral over rank cuts therefore controls a second moment even for overlapping tails. [Integral.lean](Barrier/Integral.lean) supplies the single-step and integrated estimates. [ContactIntegral.lean](Barrier/ContactIntegral.lean) applies them to the counting problem.

## Why the two estimates contradict each other

The common cut yields a positive supply of witnesses. For a suitable history, continuing the outside coordinates and resampling inside produces many contacts against **one common list**. The first-crossing estimate controls the histories where an adverse continuation has high conditional probability. In the reverse direction, the finite inclusion-array approximation and deletion argument bound the same statistic from above. See [the product statistic](Barrier/Statistic.lean), [localization](Barrier/Localization.lean) and [the list obstruction](Barrier/ListTheorem.lean).

For the notation of [`Rows.no_supply`](Barrier/Exclusion.lean), take positive mass $p$, cost at most $\alpha p$ and tolerance $\delta=(4\alpha)^2p/96$. The lower estimate at $4\alpha$ is at least

```math
\frac{(4\alpha)^2}{24}\left(p-\frac{2\alpha p}{4\alpha}\right)
=\frac{(4\alpha)^2p}{48}=2\delta.
```

The upper estimate is strictly below $2\delta$. This closes the contradiction without a strict lower estimate. See the [probability estimates](ESTIMATES.md) for the separate early-time contribution when integer subtraction truncates at zero.
