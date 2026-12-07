# Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems (`arXiv:2409.09334v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zishun Liu, Saber Jafarpour, and Yongxin Chen, *"Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems"* (`arXiv:2409.09334v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified while formalizing `main.tex` (`arXiv:2409.09334v1`). Each item is amended in the main theorems and accompanied by a formal counterexample satisfying all standing paper assumptions in `Papers/arxiv_2409_09334/Errata.lean`.

### E1. Zero Lipschitz Constants in $\Psi_t = \psi_{t-1} \sum_{k=0}^{t-1} \sigma_k^2 \psi_k^{-1}$ (`eq: Psi val`, `main.tex:360`)

- **Source statement**: Assumption `ass: Lipschitz f` (`main.tex:189-192`) allows $L_t \ge 0$, including $L_t = 0$. Equation `eq: Psi val` (`main.tex:360`) defines $\Psi_t = \psi_{t-1} \sum_{k=0}^{t-1} \sigma_k^2 \psi_k^{-1}$ with $\psi_t = \prod_{k=0}^t L_k^2$, and the proof of Theorem `thm: high-prob` (`main.tex:593-620`) rescales trajectories by $\prod_{k=0}^{t-1} L_k$.
- **Note**: Whenever $L_k = 0$ for at least one $k < t$, $\psi_j = 0$ for all $j \ge k$, so $\psi_k^{-1}$ divides by zero and the rescaling factor $\prod_{k=0}^{t-1} L_k$ vanishes.
- **Resolution**: `capPsi` defines $\Psi_t = \sum_{k=0}^{t-1} \sigma_k^2 \prod_{j=k+1}^{t-1} L_j^2$, satisfying $\Psi_0 = 0$ and $\Psi_{t+1} = L_t^2 \Psi_t + \sigma_t^2$ for all $L_t \ge 0$, and `integral_amgf_stochDev_le` proves Theorem `thm: high-prob` directly by induction without dividing by $L_k$. Theorem `capPsi_eq_capPsiLiteral` proves agreement with `capPsiLiteral` whenever $L_k \ne 0$ for all $k < t$. In `Errata.lean`, `errata_E1_zero_lipschitz_counterexample` constructs a 1D system satisfying all standing assumptions (`ass: Lipschitz f` and `ass: bounded sigma` with independent zero-mean Rademacher noise $w_0 \in \{-e_0, e_0\}$, $w_1 = 0$, $\sigma_0 = 1, \sigma_1 = 0$, $L_0 = 0, L_1 = 1$, and $t = 2$) where $\psi_0 = 0$ makes $\psi_0^{-1}$ divide by zero, while `capPsi L σ 2 = 1` and $\mathbb{E}[\|X_2 - x_2\|^2] = 1$ (with $\|X_2(\omega) - x_2\| = 1$ everywhere).

### E2. Geometric Series Exponent, Input-Set Convexity, and System Reference in Lipschitz Bound Reachability (`eq:over-c` & `prop: case 1`, `main.tex:771-797`)

- **Source statement**: Equation `eq:over-c` (`main.tex:787`) and Proposition `prop: case 1` (`main.tex:794`) state the over-approximation radius $L_d^t r_1 + \rho \left(\frac{L_d^{t-1} - 1}{L_d - 1}\right) r_2$ under Assumption `assum:1` (`main.tex:771-778`) over $x \in \mathbb{R}^n, u \in \mathcal{U}$, and Proposition `prop: case 1` (`main.tex:792`) refers to $t \mapsto X_t$ as a trajectory of `\eqref{sys: d-t ds}`.
- **Discrepancies**:
  1. Unrolling $\|x_{k+1} - x^*_{k+1}\|_{\mathbb{X}} \le L_d \|x_k - x^*_k\|_{\mathbb{X}} + \rho r_2$ for $t$ steps yields $\sum_{k=0}^{t-1} L_d^k = \frac{L_d^t - 1}{L_d - 1}$ (and $t$ when $L_d = 1$), not $\frac{L_d^{t-1} - 1}{L_d - 1}$. At $t = 1$ with $r_1 = 0, r_2 = 1, \rho = 1$, the source formula gives $0$ whereas the true radius is $1$.
  2. Applying the mean-value inequality between $u_t$ and $u^*_t$ in $\mathcal{U}$ requires convexity of $\mathcal{U}$ (or working directly on the convex ball $\mathcal{B}_{\mathbb{U}}(r_2, u^*_t) \subseteq \mathcal{U}$). On a disconnected input set $\mathcal{U} = \{-1, 1\}$, $f(x, u, t) = \sin(\frac{\pi}{2} u)$ satisfies $D_u f(x, u, t) = 0$ on $\mathcal{U}$ ($\rho = 0$), yet $|f(x, 1, t) - f(x, -1, t)| = 2 > 0$.
  3. In `main.tex:792`, `\eqref{sys: d-t ds}` is a typo for the stochastic system `\eqref{sys: d-t ss}`.
- **Resolution**: `lipschitzBound_isOverApproxDRS` and `lipschitzBound_isDeltaPRS` use `geomSum L_d t = ∑ k ∈ Finset.range t, L_d ^ k` with convexity of `Uset`, and `Errata.lean` (`errata_E2_geometric_exponent_t1`, `errata_E2_nonconvex_input_counterexample`) verifies both counterexamples.

## Source & Attribution

- **Title**: *Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems*
- **Author(s)**: Zishun Liu, Saber Jafarpour, Yongxin Chen
- **Copyright**: Copyright © 2024 Zishun Liu, Saber Jafarpour, Yongxin Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09334 (`arXiv:2409.09334v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Architecture

All theoretical definitions, lemmas, propositions, and theorems in Sections 2–5 and Appendices A.1–A.2 of `arXiv:2409.09334v1` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `Dynamics.stateRollout`, `ProbabilityTheory.IsSubgaussianVec`, `TauCeti.Probability.uniformSphereMeasure`, `Convex.orthogonalHaarMeasure`, `Matrix.weightedNorm`, and Minkowski sums `Rbar + Metric.closedBall 0 r`) inside `namespace Papers.arxiv_2409_09334`:

- `Papers/arxiv_2409_09334/Defs.lean`: discrete-time deterministic and stochastic rollouts (`detTrajectory`, `stochTrajectory`), step-wise Lipschitz drift (`IsDriftLipschitz`), directional zero-mean sub-Gaussian random vectors (`IsSubGaussianVec`, with equivalence to `ProbabilityTheory.IsSubgaussianVec`), deterministic and $\delta$-probabilistic reachable sets (`detReachableSet`, `IsOverApproxDRS`, `IsDeltaPRS`), cumulative squared-Lipschitz and disturbance-accumulation factors (`psi`, `psiFactor`, `capPsi`, `capPsiLiteral`), and concentration constants (`eps1`, `eps2`, `stochDevRadius`).
- `Papers/arxiv_2409_09334/ConcentrationAndExpectation.lean`: $\varepsilon$-net sub-Gaussian Euclidean norm concentration (`subGaussian_norm_concentration`, `subGaussian_norm_tail_le`), coordinate second-moment bounds (`IsSubGaussianVec.integral_norm_sq_le`), mean-squared nonlinear stochastic deviation bound $\mathbb{E}[\|X_t - x_t\|^2] \le n \Psi_t$ (`stochDev_sq_integral_le`), Markov tail bounds (`stochDev_markov_bound`), and linear dynamics error expansion and variance-proxy recovery (`linear_stochDev_eq_sum`, `linear_stochDev_isSubGaussianVec`, `linear_stochDev_prob_bound`).
- `Papers/arxiv_2409_09334/Amgf.lean`: Averaged Moment Generating Function (`amgf`), orthogonal rotation invariance (`amgf_linearIsometryEquiv`, `amgf_mulVec_of_mem_orthogonal`), unit lower bound and radial monotonicity (`one_le_amgf`, `amgf_le_amgf_of_norm_le`), sub-Gaussian decoupling (`integral_amgf_add_le`), Haar-orthogonal pushforward to the uniform sphere law (`map_orthogonalHaarMeasure_toHomeomorphSphere`), and Haar-rotation product sub-Gaussianity (`isSubGaussianVec_haar_prod_of_amgf_le`).
- `Papers/arxiv_2409_09334/StochasticDeviation.lean`: AMGF-to-norm-concentration transfer (`amgf_norm_concentration`), inductive AMGF evolution without division by $L_k$ (`integral_amgf_stochDev_le`), main high-probability stochastic deviation bound $\mathbb{P}(\|X_t - x_t\| \le r_{\delta,t}) \ge 1 - \delta$ (`stochDev_prob_bound`), time-invariant and linear specializations (`stochDev_prob_bound_time_invariant`, `stochDev_prob_bound_linear_recovery`), worst-case union-bound analysis (`worstCase_union_noise_bound`, `worstCase_stochDev_prob_bound`), and dominance comparison `stochDevRadius ≤ worstCaseRadius` (`stochDevRadius_le_worstCaseRadius`).
- `Papers/arxiv_2409_09334/ReachableSet.lean`: separation strategy (`separation_strategy_isDeltaPRS`), Minkowski-ball membership characterization (`mem_add_closedBall_zero_iff`), main $\delta$-PRS construction (`reachable_set_isDeltaPRS`), weighted-norm coordinate-transformation extension (`stochDev_weighted_prob_bound`), Lipschitz-bound reachability (`HasDiffDriftBounds`, `lipschitzBound_isOverApproxDRS`, `lipschitzBound_isDeltaPRS`), interval-based embedding reachability (`IsInclusionFun`, `embeddingTrajectory`, `intervalReachability_isDeltaPRS`), deterministic model instantiations from Section 6 (including the Cobweb supply-demand Lipschitz bound `isDriftLipschitz_cobweb`), and joint intended-domain non-vacuity witnesses on a nonlinear two-dimensional stochastic system (`nonlinear_reachability_joint_witness`).
- `Papers/arxiv_2409_09334/Errata.lean`: formal counterexamples documenting the statement discrepancies listed in `## Formalization Notes`.
- `Papers/arxiv_2409_09334.lean`: root umbrella module re-exporting all formalization submodules.

Section 6 numerical Monte Carlo simulations (5,000–$10^7$ random trajectory trials and empirical $\psi_2$-norm plots in Figures 3–6) are empirical validation experiments rather than mathematical theorems; the underlying deterministic system dynamics and Lipschitz bounds are formalized in `ReachableSet.lean`.
