# Dynamical Properties of Random Boolean Hypernetworks (`arXiv:2408.17388`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2408.17388`, 2024-08-30).

### 1. Sign/Complement Omission in Equation (1) for Trajectory Overlap (Section 4)

- **Source location**: `main.tex`, Section 4, Equation (1) and surrounding text (lines 176–183).
- **Note**: Equation (1) writes
  $$O = \frac{1}{(n+m)T} \sum_{t=1}^{T} \sum_{z=1}^{n+m} |s^{bt}_z - s^{ht}_z|,$$
  and immediately afterward (lines 179 and 183) states that *"When $O = 1$, the two state space trajectories are identical, whereas $O = 0.5$ implies nearly totally independent trajectories"* and *"As expected, $O = 1$ when $l = 1$ for all values of $k$."* Because $|s^{bt}_z - s^{ht}_z| \in \{0, 1\}$ equals $0$ whenever $s^{bt}_z = s^{ht}_z$, the formula written in Equation (1) is normalized Hamming distance: it evaluates to $0$ (not $1$) on identical trajectories and on $l = 1$ networks matching their base $BBN$.
- **Lean counterexample**: `Papers.arxiv_2408_17388.rawTrajectoryDiff_sample_eq_zero_ne_one` in `Papers/arxiv_2408_17388/DynamicsAndMeasures.lean` constructs a non-degenerate $n = 3, k = 2$ Boolean network `sampleBN3`, its derived bipartite network `sampleBBN3`, and the $l = 1$ hypernetwork `(bhOneEquivBbn (Fin 3) sampleBN3.Arc 2).symm sampleBBN3`, showing that for $T = 5$ both trajectories agree everywhere while literal Equation (1) (`rawTrajectoryDiff`) evaluates to `0 ≠ 1`.
- **Amended formalization**: `Papers.arxiv_2408_17388.trajectoryOverlap` replaces the summand $|s^{bt}_z - s^{ht}_z|$ with $1 - |s^{bt}_z - s^{ht}_z|$ (i.e. $1 - \mathrm{rawTrajectoryDiff}$ for $T > 0$ on nonempty finite vertex sets), for which `trajectoryOverlap_eq_one_iff` proves $O = 1$ if and only if the trajectories agree for all $1 \le t \le T$, and `trajectoryOverlap_eq_one_of_l_one` establishes $O = 1$ for $l = 1$ extensions preserving edge rules.

### Routine Formalization Notes

- **Nonempty vertex set and positive observation horizon**: Definition 4 states explicitly that $V$ is finite and nonempty, whereas several subsequent definitions (such as Equations (1)–(3) and `edgeVertexProportion_eq`) implicitly assume $T > 0$ and $|V| > 0$. In Lean these routine hypotheses (`[Nonempty W]`, `0 < T`) are stated explicitly where needed.
- **Definition 3 vs. Section 4–5 edge indices**: Definition 3 indexes $\mathcal{E}$ from $n + 1$ to $n + m$ with fixed in-degree $l = 1$, while Definition 6 generalizes the edge-node in-degree to $l \ge 1$. Formalizing vertex and edge parts via general disjoint sum `V ⊕ E` (using `BN.Arc` for `E` in `BN.toBipartite`) handles both uniformly while preserving the cardinality law `|E| = k |V|`.
- **Entropy convention at probability boundaries**: Equation (2) uses $-p \log_2 p$, which requires the standard information-theoretic convention $0 \log_2 0 = 0$; Mathlib's `Real.log 0 = 0` matches this convention (`vertexEntropy_eq_binEntropy_div_log_two`).

## Source & Attribution

- **Title**: *Dynamical Properties of Random Boolean Hypernetworks*
- **Author(s)**: Kevin M. Stoltz, Cliff A. Joslyn
- **Copyright**: Copyright © 2024 Kevin M. Stoltz, Cliff A. Joslyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17388 (`arXiv:2408.17388v1`, 2024-08-30); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization translates the mathematical definitions, structural bijections, dynamical
equivalence theorems, and information-theoretic observables of Stoltz and Joslyn (`arXiv:2408.17388`)
into Lean 4 within `namespace Papers.arxiv_2408_17388`. Every declaration is proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scoped / unformalized material**: Sections 4–5 of the preprint also report empirical Monte Carlo
averages over ensembles of 200 random networks (simulated via NetworkX and PyBoolNet, including
mean attractor periods, mean complexity plots, and random 20-vertex perturbation fragility
simulations). Those statistical simulation experiments are not deductive theorems and are not
formalized; instead, the exact mathematical definitions and structural theorems underlying those
experiments—together with deterministic non-degenerate witnesses in the $(n = 3, k = 2)$ and
$(n = 50, k = 2, l = 2)$ regimes—are proved formally.

**Formalization note**: Equation (1) in `arXiv:2408.17388` writes normalized Hamming distance
$|s^{bt}_z - s^{ht}_z|$ rather than similarity $1 - |s^{bt}_z - s^{ht}_z|$; see
`## Formalization Notes` for the verified counterexample and repair.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2408_17388.lean`](Papers/arxiv_2408_17388/) | All | Top-level umbrella re-exporting all formal modules |
| [`Papers/arxiv_2408_17388/Hypergraphs.lean`](Papers/arxiv_2408_17388/Hypergraphs.lean) | Section 3.1 | Undirected and directed hypergraph–bipartite bijections (`undirectedHypergraphEquivBipartiteGraph`, `directedHypergraphEquivBipartiteDigraph`), `2`-cycle overlap criterion, B-networks, and `|E| = k |V|` |
| [`Papers/arxiv_2408_17388/BooleanNetworks.lean`](Papers/arxiv_2408_17388/BooleanNetworks.lean) | Sections 3.2, 4 | `BooleanNetwork`, `BipartiteBooleanNetwork`, `BipartiteBooleanHypernetwork`, `bipartiteAltSchedule`, `l = 1` equivalence `bhOneEquivBbn`, `BN → BBN` construction `toBipartite`, and `toBipartite_altTrajectory_two_mul` |
| [`Papers/arxiv_2408_17388/DynamicsAndMeasures.lean`](Papers/arxiv_2408_17388/DynamicsAndMeasures.lean) | Sections 4, 5 | Literal/amended Equation (1) (`rawTrajectoryDiff`, `trajectoryOverlap`), attractor periodicity and `BN → BBN` period preservation (`attractorPeriod_toBipartite_twoStep_eq`), Shannon entropy & complexity (Equations 2–3), `k / (k + 1)` fraction, and `(n = 3, k = 2)` / `(n = 50, k = 2, l = 2)` witnesses (`sampleBH3_transient_and_complexity_witness`, `sampleBH3_attractorPeriod_ne_sampleBBN3`, `sampleBH50_regime_witness`) |
| `## Formalization Notes` | Section 4 | Equation (1) discrepancy, counterexample, and repair |
