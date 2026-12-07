# Minimal L2-Consistent Data-Transmission (`arXiv:2408.04012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Antoine Aspeel, Laurent Bako, and Necmiye Ozay,
*"Minimal L2-Consistent Data-Transmission"* (`arXiv:2408.04012v1`).

## Formalization Notes

1. **Initial-state energy term and disturbance horizon in `\eqref{eq:l2:def}` (`arxiv.tex:119`)**:
   In `arXiv:2408.04012v1`, Section II (`arxiv.tex:119`) writes the finite-horizon $\ell_2$-gain condition as
   $$\sum_{t=0}^{T} x_t^\top Q x_t + u_t^\top R u_t \le \gamma^2 \sum_{t=0}^{T} w_t^\top w_t \quad \text{for all } x_0, w_t,$$
   omitting the initial-state energy $x_0^\top x_0$ on the right-hand side and summing $w_t^\top w_t$ over $t = 0, \dots, T$ rather than $t = 0, \dots, T - 1$. In Section III-B (`arxiv.tex:195`), the stacked disturbance vector is defined as $\mathbf{w} = [x_0^\top\ w_0^\top\ \dots\ w_{T-1}^\top]^\top$ with $\mathcal{D} = \mathrm{blkdiag}(I_{n_x}, I_T \otimes D)$, and `\eqref{eq:l2:sls}` (`arxiv.tex:216`) states that `\eqref{eq:l2:def}` is equivalent to the induced 2-norm bound
   $$\left\| \begin{bmatrix} \mathcal{Q}^{1/2} & 0 \\ 0 & \mathcal{R}^{1/2} \end{bmatrix} \begin{bmatrix} \Phi_x \\ \Phi_u \end{bmatrix} \mathcal{D} \right\| \le \gamma,$$
   which expands to
   $$\sum_{t=0}^{T} (x_t^\top Q x_t + u_t^\top R u_t) \le \gamma^2 \left( x_0^\top x_0 + \sum_{t=0}^{T-1} w_t^\top w_t \right).$$
   Without $x_0^\top x_0$ on the right-hand side, the literal inequality at `arxiv.tex:119` is infeasible whenever $x_0^\top Q x_0 > 0$ and $w_t = 0$ for all $t$, even when `\eqref{eq:l2:sls}` holds. In `Papers/arxiv_2408_04012/Defs.lean`, `HasL2GainBound` uses the complete right-hand side $x_0^\top x_0 + \sum_{t=0}^{T-1} w_t^\top w_t$ (matching `\eqref{eq:system_response}` and `\eqref{eq:l2:sls}`), and `erratum_literal_l2_def_infeasible` in `Papers/arxiv_2408_04012/Verification.lean` verifies the discrepancy on $T = 0, n_x = n_u = n_w = 1, Q = I_1, R = I_1, \gamma = 1$.

2. **Horizon index in the lifted cost matrices $\mathcal{Q}$ and $\mathcal{R}$ (`arxiv.tex:214`)**:
   In `arXiv:2408.04012v1`, Section III-B (`arxiv.tex:214`) writes $\mathcal{Q} \coloneqq I_T \otimes Q$ and $\mathcal{R} \coloneqq I_T \otimes R$ as a typographical slip for $I_{T+1} \otimes Q$ and $I_{T+1} \otimes R$, matching the $(T+1)n_x$ and $(T+1)n_u$ row dimensions of $\Phi_x$ and $\Phi_u$ over $t = 0, \dots, T$ in `\eqref{eq:l2:sls}` (`arxiv.tex:216`). In `Papers/arxiv_2408_04012/Robustness.lean`, `slsPerfWeightMatrix` uses `Matrix.perfLiftMatrix T (CFC.sqrt Q)` ($I_{T+1} \otimes Q^{1/2}$) and `Matrix.perfLiftMatrix T (CFC.sqrt R)` ($I_{T+1} \otimes R^{1/2}$).

## Source & Attribution

- **Title**: *Minimal L2-Consistent Data-Transmission*
- **Author(s)**: Antoine Aspeel, Laurent Bako, Necmiye Ozay
- **Copyright**: Copyright © 2024 Antoine Aspeel, Laurent Bako, Necmiye Ozay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04012 (`arXiv:2408.04012v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, constraint, algorithm, lemma, proposition, theorem, and corollary in Sections II–IV of `arXiv:2408.04012v1` (along with the concrete 2D double-integrator system specification in Section V) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Supporting finite-horizon System Level Synthesis (SLS) parameterization and perturbation identities are proved in `PaperLib.Optimization.Control.SystemLevelSynthesis`.

Empirical simulation runtimes and numerical plots in Section V (Figures 2–4) are outside the scope of theorem-proving formalization. See `## Formalization Notes` for minor typographical discrepancies in `arXiv:2408.04012v1` resolved in the formal statements.

## Module Map

- [`Papers/arxiv_2408_04012.lean`](Papers/arxiv_2408_04012/): root umbrella module exporting all paper declarations under `namespace Papers.arxiv_2408_04012`.
- [`Papers/arxiv_2408_04012/Defs.lean`](Papers/arxiv_2408_04012/Defs.lean): discrete-time state dynamics (`IsStateTrajectory`), encoder-decoder controllers (`EncoderDecoderController`), finite-horizon $\ell_2$-gain bounds (`HasL2GainBound`), minimal-transmission scheduling (`IsOptimalTransmissionCount`, Problem 1), periodic $\ell_2$-consistency (`IsL2ConsistentForPeriod`, Remark 1), causality (`CausalConstraint`, Constraint 1), causal and $\varepsilon$-causal factorizations (`IsCausalFactorization`, `IsEpsCausalFactorization`, Definitions 1–2), and induced 2-norm block-matrix lemmas.
- [`Papers/arxiv_2408_04012/ApproxCausalFactorization.lean`](Papers/arxiv_2408_04012/ApproxCausalFactorization.lean): existence of optimal row-approximation weights (`exists_row_approx_minimizer`), greedy row-by-row approximate causal factorization (`approxCausalBand`, `approxCausalDec`, `approxCausalEnc`, Algorithm 1), and Theorem 2 (`theorem2_approx_causal_factorization`), including exact-rank causal factorization at $\varepsilon = 0$ (`exists_exact_causal_factorization`) and zero-band truncation for $\varepsilon \ge \|\mathbf{X}\|$.
- [`Papers/arxiv_2408_04012/Robustness.lean`](Papers/arxiv_2408_04012/Robustness.lean): equivalence between the finite-horizon $\ell_2$-gain bound and the SLS induced 2-norm constraint (`sls_norm_le_iff_l2GainBound`), exact causal factorization of $\mathbf{K} = \mathbf{D}_{\Phi_u}\mathbf{E}_{\Phi_u}\Phi_x^{-1}$ (`lemma3_causal_factorization_SLS`, Lemma 3), and closed-loop $\ell_2$-gain degradation bound (`theorem3_robustness_bound`, Theorem 3).
- [`Papers/arxiv_2408_04012/RankMinimizationSLS.lean`](Papers/arxiv_2408_04012/RankMinimizationSLS.lean): rank-minimization equivalence over block-lower-triangular feedback gains (`lemma1_rank_minimization_equivalence`, Lemma 1), finite-horizon SLS parameterization (`lemma2_sls_parameterization`, Lemma 2), convex SLS rank-minimization reformulation (`theorem1_min_rank_SLS`, Theorem 1), and the four-step approximate synthesis procedure (`four_step_synthesis_procedure`).
- [`Papers/arxiv_2408_04012/Verification.lean`](Papers/arxiv_2408_04012/Verification.lean): non-vacuity instantiation on the Section V 2D double-integrator plant (`doubleIntegrator_joint_sls_nonvacuity`) and a compiling counterexample (`erratum_literal_l2_def_infeasible`) for the initial-state energy term documented in `## Formalization Notes`.
- [`PaperLib/Optimization/Control/SystemLevelSynthesis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/SystemLevelSynthesis.lean): reusable finite-horizon System Level Synthesis parameterization and closed-loop perturbation theorems (`Matrix.IsSLSAchievable`, `Matrix.sls_achievable_of_feedback`, `Matrix.sls_feedback_of_achievable`, `Matrix.sls_perturbed_closedLoop`).
