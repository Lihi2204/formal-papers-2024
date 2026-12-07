# Formalization of *Online Matching: A Brief Survey* (`arXiv:2407.05381`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Online Matching: A Brief Survey*
- **Author(s)**: Zhiyi Huang, Zhihao Gavin Tang, David Wajc
- **Copyright**: Copyright © 2024 Zhiyi Huang, Zhihao Gavin Tang, David Wajc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05381 (`arXiv:2407.05381v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Sections 1–5 (`main.tex:80-510`) of `arXiv:2407.05381` are a literature survey summarizing prior results in online matching without formal proofs. Appendix A (*ADDENDUM: A Teachable Moment*, `main.tex:519-626`) contains all formal mathematical definitions, lemmas, theorems, and self-contained proofs in the paper:

1. The vertex-weighted online bipartite matching problem, its primal fractional LP relaxation `(P)`, and dual LP `(D)` (`main.tex:523-535`).
2. The continuous water-filling `BALANCE` algorithm (`g(x) = (e^x - 1) / (e - 1)`), its dual-fitting assignment `(y, z)`, **Lemma A.1**, **Lemma A.2**, and **Theorem A.3** establishing `(1 - 1 / e)`-competitiveness for vertex-weighted online bipartite matching (`main.tex:537-602`).
3. **Theorem A.4**, proving that no causal fractional online bipartite (unweighted) matching algorithm achieves competitive ratio better than `1 - 1 / e + o(1)` (specifically `≤ 1 - 1 / e + 1 / n` on `n × n` upper-triangular instances, hence `≤ 1 - 1 / e` asymptotically) (`main.tex:604-625`).

Every compiled lemma and theorem in Appendix A is proved in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2407_05381` unconditionally under standard Lean axioms with zero `sorry`.

## Module Structure

- [`Papers/arxiv_2407_05381.lean`](Papers/arxiv_2407_05381/): thin root re-export umbrella.
- [`Papers/arxiv_2407_05381/Defs.lean`](Papers/arxiv_2407_05381/Defs.lean): vertex-weighted bipartite instances (`BipartiteInstance`), integral matchings reusing `Cslib.Algorithms.Lean.MaxFlow.IsMatching`, primal/dual LPs `(P)` and `(D)` with weak duality, causal history-dependent fractional online algorithms (`OnlineAlgorithm`), and the exponential potential `balancePotential`.
- [`Papers/arxiv_2407_05381/Balance.lean`](Papers/arxiv_2407_05381/Balance.lean): continuous water-filling step `balanceStep` (constructed via the Intermediate Value Theorem and uniqueness of the equilibrium threshold `balanceThreshold`), equivalence to unweighted `WATER LEVEL` (`balanceStep_unweighted_waterLevel`), causal `balanceAlgorithm`, dual fitting `(balanceDualY, balanceDualZ)`, Lemmas A.1–A.2, and Theorem A.3.
- [`Papers/arxiv_2407_05381/Impossibility.lean`](Papers/arxiv_2407_05381/Impossibility.lean): adaptive upper-triangular adversarial instance `adversaryInstance`, perfect-matching optimality (`Cslib.Circuits.BipartiteMatching.HasPerfectMatching` and `optMatching = n`), average-load harmonic budget invariant for arbitrary (not necessarily greedy) causal fractional algorithms, Theorem A.4, and unconditional non-degenerate joint-hypothesis witnesses.

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_05381` | Notes |
| :--- | :--- | :--- |
| LP `(P)` & Dual `(D)` (`main.tex:530-535`) | `BipartiteInstance`, `IsPrimalFeasible`, `primalObj`, `optFractional`, `IsDualFeasible`, `dualObj`, `primalObj_le_dualObj`, `optMatching_le_dualObj` | Bridges integral matchings directly to `Cslib.Algorithms.Lean.MaxFlow.IsMatching`. |
| `BALANCE` algorithm (`main.tex:539-546`) | `balancePotential`, `waterFillDelta`, `balanceThreshold`, `balanceStep`, `balanceStep_argmax`, `balanceStep_stopping_of_pos_weights`, `balanceStep_unweighted_waterLevel`, `balanceAlgorithm` | Packaged as a genuine causal `OnlineAlgorithm` with IVT threshold existence and uniqueness. |
| **Lemma A.1** (`\label{WF:dual-feasible}`, `main.tex:557-568`) | `balance_dual_feasible`, `balance_dual_ge_optFractional`, `balance_dual_ge_optMatching` | Proves `y_i, z_t ≥ 0`, `y_i + z_t ≥ w_i` on all edges, and `∑ y_i + ∑ z_t ≥ OPT_LP ≥ OPT`. |
| **Lemma A.2** (`\label{WF:PD}`, `main.tex:571-586`) | `balance_deltaDual_le`, `balance_deltaPrimal_ge`, `balance_primal_dual_ratio` | Proves `(1 - 1 / e) · ΔD_t ≤ ΔP_t` unconditionally and `ΔP_t / ΔD_t ≥ 1 - 1 / e` when `ΔD_t > 0`. |
| **Theorem A.3** (`main.tex:589-602`) | `balance_competitive_fractional`, `balance_competitive_matching`, `balanceAlgorithm_isCompetitiveFractional`, `balanceAlgorithm_isCompetitive` | Proves `BALANCE` achieves `≥ (1 - 1 / e) · OPT_LP ≥ (1 - 1 / e) · OPT`. |
| **Theorem A.4** (`\label{thm:adversarial_lb}`, `main.tex:610-624`) | `adversaryInstance_upper_triangular`, `adversaryInstance_hasPerfectMatching`, `adversary_harmonic_budget_le`, `fractional_online_adversarial_value_le_sharp`, `fractional_online_adversarial_value_le`, `fractional_online_adversarial_ratio_le`, `fractional_online_competitive_ratio_le_o1`, `fractional_online_competitive_ratio_le` | Proves `ALG ≤ (n + 1)(1 - 1 / e) ≤ n(1 - 1 / e) + 1`, ratio `≤ 1 - 1 / e + 1 / n` (`1 - 1 / e + o(1)`), and asymptotic bound `c ≤ 1 - 1 / e` for arbitrary causal fractional algorithms without assuming greediness. |
| Joint non-vacuity witnesses | `nonvacuity_balance_weighted`, `nonvacuity_impossibility_witness` | Non-degenerate `3 × 3` weighted (`w = (1, 2, 3)`, `OPT = 6`) and unweighted (`n = 3`, `OPT = 3`) witnesses. |

## Modeling Choices

- **Empty neighborhoods and zero dual increments:** When an arriving online vertex has empty neighborhood `N(t) = ∅`, the online dual `z_t = max_{i ∈ N(t)} w_i (1 - g(∑_{t' ≤ t} x_{i, t'}))` defaults to `0`, preserving dual feasibility and `ΔP_t = ΔD_t = 0`. In Lemma A.2, `balance_deltaPrimal_ge` gives the multiplicative form `(1 - 1 / e) · ΔD_t ≤ ΔP_t` for all rounds, while `balance_primal_dual_ratio` guards the totalized real division with `0 < ΔD_t`.
- **Arbitrary (possibly non-greedy) algorithms in Theorem A.4:** Rather than restricting to greedy algorithms via a preprocessing reduction, `adversary_harmonic_budget_le` tracks the exact per-round allocation totals `a_t = ∑_i x_{i, t} ∈ [0, 1]` directly to obtain `∑ t, a_t / (n - t) ≤ 1`, and a dual-multiplier fractional-knapsack argument yields `∑ t, a_t ≤ (n + 1)(1 - 1 / e) ≤ n(1 - 1 / e) + 1` for all `n ≥ 1` uniformly without integer rounding issues.
