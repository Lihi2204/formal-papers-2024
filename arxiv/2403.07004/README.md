# Convergence of Some Convex Message Passing Algorithms to a Fixed Point

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Václav Voráček and Tomáš Werner, *"Convergence of Some Convex Message Passing Algorithms to a Fixed Point"* (`arXiv:2403.07004v2`).

## Formalization Notes

1. **Conserved potential sum in the proof of Lemma 3.2 (`main.tex`, line 639)**:
   - **Note**: In the proof of Lemma 3.2, the displayed expression
     $$\sum_{(i,j,x) \in P} \Bigl( |L|\theta^\delta_{i,x} + \sum_{y \in L} \theta^\delta_{ij,xy} \Bigr)$$
     sums the unary term $|L|\theta^\delta_{i,x}$ over all $(i,j,x) \in P$, which repeats each $(i,x) \in V \times L$ once for every neighbor $j \in N_i$ ($\deg(i)$ times). Consequently, the net coefficient of $\delta_{ij,x}$ in this expression is $(2 - \deg(i))|L|$, so the expression is invariant under reparameterizations $\delta$ only when $\deg(i) = 2$ for every vertex incident to an edge, and depends on $\delta$ whenever a vertex has degree $\neq 2$.
   - **Counterexample**: On the single-edge graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`, where $\deg(0) = \deg(1) = 1$) with label set $L = \mathrm{Fin}\,1$ and $\theta = 0$, setting $\delta_{(0,1),0} = 1$ and $\delta_{(1,0),0} = 0$ changes the dart-indexed sum from $0$ to $1$. Formalized in `Papers/arxiv_2403_07004/ErrataCounterexamples.lean` (`dartIndexedPotentialSum_not_invariant`).
   - **Resolution**: Summation over $V \times L$ without the extra degree multiplicity gives the genuinely invariant linear combination
     $$|L|\sum_{i \in V}\sum_{x \in L} \theta^\delta_{i,x} + \sum_{\{i,j\} \in E}\sum_{x,y \in L} \theta^\delta_{ij,xy},$$
     which cancels $\delta$ identically on every finite undirected graph (`msdInvariant_eq` in `Papers/arxiv_2403_07004/MaxSumDiffusion.lean`) and establishes Lemma 3.2 (`msd_weights_bddBelow`) in full generality.

2. **Edge-index set notation in Eq. (18) (`main.tex`, line 792)**:
   - **Note**: The summation ranges in Eq. (18) are written as $t \mid (s,t) \in S_i$ and $t \mid (t,s) \in S_i$, where $S_i = \{s \in S \mid i \in I_s\} \subseteq S$ is a set of vertices rather than directed pairs, whereas the surrounding text (lines 780, 796–797, 825) specifies $(s,t) \in E_i \subseteq S_i \times S_i$.
   - **Resolution**: Formalized using the directed edge sets $E_i \subseteq S_i \times S_i$ (`mmaReparam` in `Papers/arxiv_2403_07004/MaxMarginalAveraging.lean`).

## Source & Attribution

- **Title**: *Convergence of Some Convex Message Passing Algorithms to a Fixed Point*
- **Author(s)**: Václav Voráček, Tomáš Werner
- **Copyright**: Copyright © 2024 Václav Voráček, Tomáš Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07004 (`arXiv:2403.07004v2`); arXiv cs.AI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, lemmas, propositions, examples, and main theorems from `main.tex` (`arXiv:2403.07004v2`) are formalized in `namespace Papers.arxiv_2403_07004` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coordinate Descent on Pointwise Maxima of Affine Functions (`Section 2`)**:
   - Sign consistency (`SignConsistent`), active-slope surrogate $g_j(x)$, existence and uniqueness of coordinate minimizers $x^*_j$, and closed-form update for $\{-1, 0, +1\}$ slope matrices.
   - Lexicographic exponential energy $E_k(y) = \max_\pi \sum_{i} k^i y_{\pi(i)}$, single-step decrease inequality (`lexExpEnergy_sub_ge_of_step`), per-update and per-sweep energy decrease (`lexExpEnergy_coordStep_sub`, `lexExpEnergy_coordSweep_sub`), $\mathcal{O}(1/\varepsilon)$ finite termination (`maxAffine_coordDescent_terminates_O_inv_eps`, `maxAffine_coordDescent_isBigO`), and asymptotic convergence of iterates and residuals to a fixed point (`maxAffine_coordDescent_converges_to_fixedPoint`).
   - Concrete examples of sign-consistency reduction, non-unique coordinate minimizers with flat objective updates, message-free offset updates, and unbounded divergence when energy lower-boundedness fails.
2. **Max-Sum Diffusion (`Section 3.1`)**:
   - Pairwise MAP inference on finite `SimpleGraph`s, reparameterization invariance (`mapMaxValue_reparam`), upper bounds $U_1(\theta)$ and $U_2(\theta)$, exact reduction of Algorithm 2 to coordinate descent on pointwise maxima of affine functions, uniform lower boundedness of reparameterized potentials (`msd_weights_bddBelow`), $\mathcal{O}(1/\varepsilon)$ termination (`msd_terminates_O_inv_eps`, `msd_isBigO`), and convergence to a max-sum diffusion fixed point (`msd_converges_to_fixedPoint`).
3. **Max-Marginal Averaging (`Section 3.2`)**:
   - Lagrangian decomposition of combinatorial linear objectives over $\{0, 1\}^I$, max-marginals $F_i(\theta)$, reparameterization along feature-incidence digraphs, reduction of pairwise max-marginal averaging (Algorithm 3) to Section 2, lower boundedness of inner products (`mma_inner_bddBelow`), $\mathcal{O}(1/\varepsilon)$ termination (`mma_terminates_O_inv_eps`, `mma_isBigO`), and convergence to a max-marginal averaging fixed point (`mma_weights_converge_to_fixedPoint`).
4. **Mid-Point Rule Cycling (`Section 4`)**:
   - Explicit 12-vertex polytope $M \subset \mathbb{R}^3$ (`cycleVertices`, `cyclePolytope`), proof that all 12 vertices are extreme points via strict supporting halfspaces (`cycleVertices_mem_extremePoints`), and explicit 6-step periodic cycling of coordinate descent with the interval mid-point rule for both constrained minimization on $\mathrm{conv}(M)$ (`midpoint_constrained_cycles`) and unconstrained minimization of $\max\{0, \max_i (Ax - b)_i\}$ (`midpoint_unconstrained_cycles`).

## Module Map

- [`Papers/arxiv_2403_07004.lean`](Papers/arxiv_2403_07004/): Top-level umbrella importing all modules of the formalization.
- [`Papers/arxiv_2403_07004/Defs.lean`](Papers/arxiv_2403_07004/Defs.lean): Core definitions (`maxAffineObj`, `SignConsistent`, `activeMaxAffineObj`, `coordMin`, `coordStep`, `coordSweep`, `sweepEta`, `coordDescentIter`, `minNonzeroSlope`, `maxSlope`, `lexExpEnergy`).
- [`Papers/arxiv_2403_07004/AffineConvergence.lean`](Papers/arxiv_2403_07004/AffineConvergence.lean): Convergence analysis (`Lemma 2.8`, `Proposition 2.7`, `Theorem 2.9`), closed-form unit-slope update, and iterate convergence.
- [`Papers/arxiv_2403_07004/Section2Examples.lean`](Papers/arxiv_2403_07004/Section2Examples.lean): Concrete Section 2 examples (`Example 2.2`, `Example 2.3`, bounded-below divergence extension) and message-free equivalence (`Remark 2.4`).
- [`Papers/arxiv_2403_07004/MaxSumDiffusion.lean`](Papers/arxiv_2403_07004/MaxSumDiffusion.lean): Pairwise MAP inference, reparameterization, Max-Sum Diffusion (`Algorithm 2`), lower bound (`Lemma 3.2`), and convergence theorem.
- [`Papers/arxiv_2403_07004/MaxMarginalAveraging.lean`](Papers/arxiv_2403_07004/MaxMarginalAveraging.lean): Lagrangian decomposition, max-marginals, Max-Marginal Averaging (`Algorithm 3`), lower bound (`Lemma 3.4`), and convergence theorem.
- [`Papers/arxiv_2403_07004/MidpointCycling.lean`](Papers/arxiv_2403_07004/MidpointCycling.lean): Extreme-point verification and 6-step cycling counterexamples (`Proposition 4.1`) for coordinate descent with the mid-point rule.
- [`Papers/arxiv_2403_07004/ErrataCounterexamples.lean`](Papers/arxiv_2403_07004/ErrataCounterexamples.lean): Concrete counterexample verifying the corrected invariant weight in the proof of `Lemma 3.2`.
- `## Formalization Notes`: Formalization notes on minor proof-formula discrepancies in `arXiv:2403.07004v2`.
