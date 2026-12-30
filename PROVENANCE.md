# Authorship, sources and related work

**Harsha Antham** · Undergraduate, Carnegie Mellon University

The result and Lean formalization were AI-assisted. Antham directed the research project, specified the mathematical goals and verification criteria, and authorized this publication. OpenAI Codex contributed substantially to mathematical discovery, exploration of candidate arguments, identification and repair of errors, proof design, Lean implementation, verification software and exposition. The development records do not assign each idea to an individual. No independent human review or endorsement by Carnegie Mellon University, OpenAI, Lean, Mathlib or any other organization is claimed.

## Mathematical sources

* [Erdős, *On a combinatorial problem II* (1964)](https://users.renyi.hu/~p_erdos/1964-08.pdf) gives the set formulation of Property B. [Erdős and Lovász (1975), p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf) discuss the chromatic formulation.
* [Erdős, Rubin and Taylor, *Choosability in graphs* (1980)](https://www.renyi.hu/~p_erdos/1980-07.pdf) relate the two minima by the factor-two comparison. [Targets.lean](Barrier/Targets.lean) includes a formal proof.
* [Radhakrishnan and Srinivasan (2000)](https://www.cs.umd.edu/~srin/PDF/Older/hypercol-jou.pdf) proved the lower bound with a logarithmic loss. [Cherkashin and Kozik](https://arxiv.org/abs/1310.1368) give a random greedy approach. The [problem record](https://www.erdosproblems.com/901) describes earlier contributions by Beck and Pluhár.
* [OpenAI Codex and Cinna Davis, *A square-root lower bound for Property B*](https://itsdavis.com/solved-conjectures/results/erdos-901-property-b/rounds/) prove a fixed-coefficient estimate by adaptive rounds. Their work and the earlier Antham formalization share an identity relating a change in an expected potential to deletion of a single point. See the [earlier comparison](https://github.com/AxiomOfNull/property-b-square-root-bound-lean/blob/13e08f0252f7b81f0dcc238bdbc473a329ab3f15/PROOF_COMPARISON.md).
* Related arguments on recolouring, time windows, grids and singleton contacts informed the present investigation. See the Codex and Davis research notes on [neighbour overlap](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/NOISE-TRANSFER.md), [windows](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/WINDOW.md), [biased cuts](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/BIASED-CUTS.md) and [prescribed universes](https://github.com/1337isnot1337/solved-conjectures/blob/0490ca38524dbf84ae137d1b45c1d47a6b56ade5/research/erdos-901-property-b/FINITE-PALETTE.md). The logarithmic gain in the biased-cut note uses additional hypotheses. The prescribed-universe estimate depends on the ground-set size. The Lean theorem here assumes neither condition.
* [Thomas Shanahan, *A Uniform Lower Bound for Fractional, Multicolour, Panchromatic, and Equitable Hypergraph Colouring*](https://github.com/tee-20190/multicolor-fractional-property-b/blob/67119c657d85c0e9f8e104f2dccb6d90ae7ec2c3/paper.md) treats related colouring models. Its ordinary two-colour specialization has a fixed multiplier.

The comparison with this literature motivates the lower-bound statement. It does not establish priority.

## Source history and terms

The 50 files under `Asymptotic/` and `Asymptotic.lean` are byte-identical to the corresponding files in [Antham's earlier Lean formalization](https://github.com/AxiomOfNull/property-b-square-root-bound-lean/tree/13e08f0252f7b81f0dcc238bdbc473a329ab3f15). The earlier work supplies probability, support and counting tools. The divergence proof does not assume the earlier fixed-coefficient flagship theorem. The present repository contains the additional Lean arguments, independent formulations, verification tools and reading guides. [Hall.lean](Barrier/Hall.lean) adapts this project's earlier [Disjoint.lean](Asymptotic/Disjoint.lean).

Lean, the external proof checkers and the Lake dependencies are obtained separately. The [dependency manifest](lake-manifest.json) fixes the source revisions. Mathlib, plausible, LeanSearchClient, importGraph, ProofWidgets, aesop, Qq and Batteries carry Apache-2.0 licences. Cli carries an MIT licence. Their own terms apply to them.

As in the preceding repository, the author has not granted a separate blanket licence for this work. Please contact the author for reuse permissions where needed. Cite the exact version or revision using [CITATION.cff](CITATION.cff) or [CITATION.bib](CITATION.bib).

