# Lipschitz-free Projected Subgradient Method with Time-varying Step-size

Lean 4 formalization of Yong Xia, Yanhao Zhang, and Zhihan Zhu, *"Lipschitz-free Projected Subgradient Method with Time-varying Step-size"* (`arXiv:2410.22336v1`, published in *Journal of the Operations Research Society of China*, 2025, DOI `10.1007/s40305-025-00629-5`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [Papers/arxiv_2410_22336.lean](Papers/arxiv_2410_22336/) — root export module importing all formalization leaves.
- [Defs.lean](Papers/arxiv_2410_22336/Defs.lean) — constrained convex optimization setup (`IsMinimizerOn`, `InClosedBallOn`), Hilbert-space convex subdifferentials (`convexSubdiff`, built on `TauCeti.subdifferential`), Assumption 1 (`HasBoundedSubgradientsOn`), metric projection (`projOn`, built on `Metric.nearestPointProj`), projected subgradient trajectories (`IsPSGTrajectory`), recursive and closed-form cumulative gradient scales (`cumGradScale`, `maxWeightedSubgradNorm`), step-size families (`lipschitzFreeStepSize`, `classicStepSize`, `nesterovStepSize`), weak ergodic weights (`weakErgodicWeight`), and ergodic averages (`weightedErgodicAvg`, `ergodicAvg`).
- [StepSizeBounds.lean](Papers/arxiv_2410_22336/StepSizeBounds.lean) — upper and lower bounds on `cumGradScale`, non-increasing step-size monotonicity (`lipschitzFreeStepSize_anti`), monotonicity of `w_s^{(k)} / η_s` (`weakErgodicWeight_div_stepSize_mono`), one-step descent (`subgrad_proj_step_le`), weighted telescoping descent (`weighted_telescoping_bound`), and discrete power-sum / harmonic inequalities.
- [WeakErgodicConvergence.lean](Papers/arxiv_2410_22336/WeakErgodicConvergence.lean) — Theorem 2 (`weak_ergodic_convergence_hilbert` in real Hilbert spaces and `weak_ergodic_convergence` in `EuclideanSpace ℝ (Fin n)`) and Theorem 1 (`ergodic_convergence_hilbert` and `ergodic_convergence`, including its derivation as the `k = 0` case of Theorem 2).
- [ExamplesAndCorollaries.lean](Papers/arxiv_2410_22336/ExamplesAndCorollaries.lean) — Example 1 (`f(x) = -√x` on `[0, 1]`: convexity, global minimizer `x^* = 1`, failure of Assumption 1 for every `L > 0`, and Remark 1 ergodic convergence from any `x_1 ∈ (0, 1]`), Remark 2 (optimality when `‖g_s‖ = 0` and minimal-norm subgradient selection), Remark 4 (recovering `3RL / (2√t)` under Assumption 1), Remark 5 (sub-`√s` subgradient growth `‖g_s‖ ≤ C s^α` for `α < 1/2`), Remark 6 (`k = -1` specialization recovering Nesterov's sub-optimal rate `(2RL + RL log t) / (4(√(t + 1) - 1))`), Remark 7 (`k = 0` specialization recovering Theorem 1), Remark 8 (optimal `O(1/√t)` rate for every `k > -1` and convergence of the weak ergodic average to `x_t` as `k → +∞`), and a concrete joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Scope

All mathematical definitions, assumptions, examples, theorems, and remarks in Sections 1–2 of `arXiv:2410.22336v1` (`JORSC-article.tex`) are formalized and proved under standard Lean axioms. Section 3 of the paper consists solely of numerical experiments and empirical figures (`fig1.png`–`fig4.png`) on random ball-constrained Lasso instances rather than mathematical theorems.

## Formalization Notes

- **Well-definedness guard for `k < 0` in Theorem 2 (`weak_ergodic_convergence` / `weak_ergodic_convergence_hilbert`)**: When `-1 ≤ k < 0`, the weak ergodic weights `w_s^{(k)} = 1 / η_s^k` require positive step-sizes `η_s = R / (G_s s^{a/2}) > 0` to avoid `0 / 0` degeneracy under Lean's total division. The formalization states this implicit non-degeneracy condition explicitly via `hk_neg : k < 0 → 0 < R ∧ g 1 ≠ 0`, which guarantees `G_s > 0` and `η_s > 0` for all `s ≥ 1` (aligning with Remark 2, where encountering `‖g_s‖ = 0` already certifies optimality).
- **Base case `G_0 = 0` for `cumGradScale`**: The paper initializes the recursive scale `G_s = max(G_{s-1}, ‖g_s‖ s^{(1-a)/2})` with `G_0 = -∞`, whereas `cumGradScale` uses the real-valued base case `G_0 = 0`. Since `‖g_s‖ s^{(1-a)/2} ≥ 0` for all `s ≥ 1`, `cumGradScale_eq_maxWeightedSubgradNorm` proves `G_s = max_{j = 1, ..., s} ‖g_j‖ j^{(1-a)/2}` for every `s ≥ 1`, agreeing identically with the paper on all iteration indices `s ≥ 1`.
- **Hilbert-space generalization**: Both Theorem 1 (`ergodic_convergence_hilbert`) and Theorem 2 (`weak_ergodic_convergence_hilbert`) are proved in any complete real inner product space with a closed convex feasible set `𝒳`, and specialized to compact convex subsets of `EuclideanSpace ℝ (Fin n)` in `ergodic_convergence` and `weak_ergodic_convergence`.

## Source & Attribution

- **Title**: Lipschitz-free Projected Subgradient Method with Time-varying Step-size
- **Authors / Creators**: Yong Xia, Yanhao Zhang, Zhihan Zhu
- **Copyright Notice**: Copyright © 2025 Yong Xia, Yanhao Zhang, Zhihan Zhu
- **Source Identifiers**: `arXiv:2410.22336v1` (<https://arxiv.org/abs/2410.22336>), DOI: <https://doi.org/10.1007/s40305-025-00629-5>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work and this adapted formalization are provided without warranties of any kind (as-is, without express or implied representations or warranties).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX source (`JORSC-article.tex`), translating the definitions, theorem statements, remarks, and proofs into formal Lean 4 code.
- **Non-Endorsement Notice**: Adaptation into Lean 4 does not imply endorsement by the original authors or publisher.
