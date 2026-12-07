# `arxiv-2409.09208`: A Unified Funnel Restoration SQP Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of David Kiessling, Sven Leyffer, and Charlie Vanaret, *A Unified Funnel Restoration SQP Algorithm* (`arXiv:2409.09208`).

Built directly on `Mathlib` and reusable NLP infrastructure (`PaperLib.Optimization.NonlinearProgramming.{FritzJohn, MeritFunction, QuadraticProgram, QuadraticAttainment}`), with all formalization notes documented, counterexemplified where verbatim statements have gaps, and repaired.

## Formalization Notes

Each formalization note below records: (1) the exact source location in `arXiv:2409.09208`, (2) the mathematical explanation and minimal counterexample, (3) the compiling Lean counterexample satisfying all remaining unpatched hypotheses (`Papers/arxiv-2409.09208/ErrataCounterexamples.lean`), and (4) the sharp amended theorems proved alongside valid general cases.

---

### Note 1: Convergence to Feasibility — Omitted Parameter Positivity, Overstated Two-Index Funnel Bound, and Telescoping Index Typo

1. **Source location**: `05-convergence.tex`, Theorem 1 (`\label{theorem:convergence_to_feasibility}`, lines 47–62) and proof display (line 87).
2. **Counterexamples**:
   - **Omitted `0 < σ` and `0 < δ`**: Equation (17) uses `σ` and `δ`, yet Theorem 1 never requires `0 < σ` or `0 < δ` (in contrast with `03-unified-abstraction.tex`, lines 209 and 223). Setting `σ = 0` or `δ = 0` allows constant sequences `h^{(k)} = 1`, `τ^{(k)} = 2`, `f^{(k)} = 0` satisfying every remaining condition (including nonnegativity, boundedness below of `f`, funnel acceptance, and `f`-type steps) while `h^{(k)} ↛ 0`.
   - **Overstated two-index bound `h^{(k+n)} \le \beta \tau^{(k)}`**: Line 49 states `h^{(k+n)} \le \beta \tau^{(k)}` for all `k, n \in \mathbb{N}` instead of the actual funnel invariant `h^{(k)} \le \tau^{(k)}` (`03-unified-abstraction.tex:187`). On any run taking `f`-type steps with `\tau^{(k+1)} = \tau^{(k)}`, `h^{(k)}` is only constrained by `\tau^{(k)}` and may lie in `(\beta \tau^{(k)}, \tau^{(k)}]`. Indeed, `\beta = \kappa = \sigma = \delta = 1/2`, `\tau^{(k)} = 1`, `h = (3/4, 3/4, 0, 0, \dots)` is an accepted `f`-step sequence with `h^{(k)} \to 0` that violates `h^{(k+n)} \le \beta \tau^{(k)}` at `(k, n) = (0, 0)` and `(0, 1)`.
   - **Telescoping endpoint typo**: Line 87 writes
     `f^{(\overline{k})} - f^{(\overline{k}+N)} \ge \sigma \delta \sum_{k=\overline{k}}^{\overline{k}+N} (h^{(k)})^2`,
     omitting `+ 1` on the upper index `f^{(\overline{k}+N+1)}`. For `N = 0`, `h_0 = 1`, `f_0 = 1`, `f_1 = 0`, the LHS is `0` while the RHS is `1`.
3. **Compiling Lean counterexamples** (`ErrataCounterexamples.lean`):
   - `Optimization.exists_funnel_not_tendsto_zero_of_sigma_zero`
   - `Optimization.exists_funnel_not_tendsto_zero_of_delta_zero`
   - `Optimization.exists_funnel_f_step_seq_not_le_beta_mul_width`
   - `Optimization.exists_telescoping_typo_counterexample`
4. **Amended Lean theorems** (`FunnelMechanism.lean`):
   - `Optimization.tendsto_violation_zero_of_funnel_sequence` (requires `0 < β < 1`, `0 < κ < 1`, `0 < σ`, `0 < δ`, and the true funnel invariant `∀ k, h k ≤ τ k`)
   - `Optimization.tendsto_violation_zero_of_ls_funnel_sequence` (line-search variant with `0 < αMin`)
   - `Optimization.telescoping_sq_sum_le_sub` (exact sum bound `≤ f kBar - f (kBar + N + 1)`)
   - `Optimization.tendsto_violation_zero_of_optimality_accepted_seq` (direct bridge from `funnelOptimalityAccepted` and `funnelInitWidth`)

---

### Note 2: Second-Order Taylor Reduction Bounds — Omitted Line-Segment Containment and Model-Hessian Bound

1. **Source location**: `05-convergence.tex`, Lemma 2 and Eqs. (18)–(19) (lines 110–136).
2. **Counterexamples**:
   - **Omitted `segment ℝ x (x + d) ⊆ X`**: Assumption 1 only assumes `X` is a nonempty compact set (not convex), so `x^{(k)} ∈ X` and `x^{(k)} + d ∈ X` do not keep intermediate Taylor points `y, z ∈ segment(x^{(k)}, x^{(k)} + d)` inside `X`. On `X = {!₂[0], !₂[1]}` with the Hermite quintic `hermiteQuintic(y) = 10(6 y₀⁵ - 15 y₀⁴ + 10 y₀³)` for both `f` and `c`, endpoint values `q(0) = 0`, `q(1) = 10`, vanishing gradients/Hessians at both points of `X`, and `W = 0`, Eqs. (18) and (19) fail (`10 > 1`).
   - **Omitted model-Hessian bound `‖W₁^{(k)}‖₂ ≤ M`**: Even on convex `X = closedBall 0 2` with `f = c = 0`, setting `W = -10 I`, `x₀ = 0`, `d = !₂[1]` gives `|Δf - Δm_f| = 5 > 1`, giving a counterexample to Eq. (18).
3. **Compiling Lean counterexamples** (`ErrataCounterexamples.lean`):
   - `Optimization.exists_disconnected_compact_taylor_errata_fin1`
   - `Optimization.exists_unbounded_model_hessian_ared_errata_fin1`
4. **Amended Lean theorems** (`LocalReduction.lean`):
   - `Optimization.funnelActualObjRed_sub_predObjRed_abs_le`, `Optimization.funnelActualObjRed_ge_predObjRed_sub` (explicit `segment ℝ x (x + d) ⊆ X` / `U` and `‖W₁‖ ≤ M_W`)
   - `Optimization.abs_con_add_le_of_segment_bound`, `Optimization.abs_con_add_le_of_isTRQPFeasible`, `Optimization.ncoInfeasibility_add_le_of_segment_bound`, `Optimization.ncoInfeasibility_add_le_of_isTRQPFeasible`

---

### Note 3: Funnel Sufficient Reduction (`Lemma 3`) — Inherited Missing Line-Segment Containment

1. **Source location**: `05-convergence.tex`, Lemma 3 (`\label{lemma:sufficient_reduction}`, lines 151–159).
2. **Counterexample**: Because Lemma 3 directly sums Eq. (19) without assuming `segment ℝ x (x + d) ⊆ X`, on the two-point compact domain `X = {!₂[0], !₂[1]}` with `f(y) = -y₀`, `c(y) = hermiteQuintic(y)`, `W = 0`, `M = 1`, `β = 1/2`, `τ = 2`, `Δ = 1`, the hypothesis `Δ² ≤ 2 β τ / (m n M)` holds and `d = !₂[1]` uniquely minimizes `(TR-QP)`, yet `h(x₀ + d) = 10 > 2 = τ > 1 = β τ`. Also, the division formula implicitly requires `0 < m` and `0 < n` (since `a / 0 = 0` in Lean/mathematics when `m = 0` or `n = 0`).
3. **Compiling Lean counterexample** (`ErrataCounterexamples.lean`):
   - `Optimization.exists_tr_qp_funnel_unacceptable_disconnected_fin1`
4. **Amended Lean theorems** (`LocalReduction.lean`):
   - `Optimization.funnelAcceptable_of_isTRQPFeasible_local`, `Optimization.funnelAcceptable_of_isTRQPFeasible_mul` (division-free, handles `m = 0 ∨ n = 0`), and `Optimization.funnelAcceptable_of_isTRQPFeasible` (`0 < m`, `0 < n`, `segment ℝ x (x + d) ⊆ X`)

---

### Note 4: Feasibility Restoration Subproblem `(FQP)` — Full Equality Rank vs. Full `HasLICQ`

1. **Source location**: `03-unified-abstraction.tex`, line 131 (following `(FQP)`).
2. **Counterexample**: The text states that introducing elastic variables `(u, v)` "makes the constraint Jacobian full rank, which guarantees linear independence constraint qualification." While the equality Jacobian `[J(x), -I_m, I_m]` (`fqpEqJacobian`) unconditionally has full row rank `m` and surjective `mulVecLin`, full NLP LICQ includes active bound gradients from `x + d \ge 0`, `u \ge 0`, `v \ge 0`. For `c(y) = y` in `ℝ¹` at `x_0 = 0` and `(d, u, v) = (0, 0, 0)`, all three bounds are active (`activeSet 0 = univ`) and `(1, -1, 1, -1)` gives a nontrivial linear dependence of the active constraint and bound gradients, so `NonlinearProgram.HasLICQ` fails.
3. **Compiling Lean counterexample** (`ErrataCounterexamples.lean`):
   - `Optimization.exists_fqp_full_rank_eq_jac_fails_licq_fin1`
4. **Amended Lean theorems** (`Subproblems.lean`):
   - `Optimization.linearIndependent_fqpEqJacobian`, `Optimization.range_mulVecLin_fqpEqJacobian` (establishing unconditional full row rank and surjectivity strictly for `[J(x), -I_m, I_m]`)

---

### Note 5: Local Sufficient Reduction Near Feasible MFCQ Non-KKT Points (`Lemma 4`) — Three Missing Hypotheses

1. **Source location**: `05-convergence.tex`, Lemma 4 (`\label{lemma:sufficient_reduction_at_feasible_point}`, lines 191–212).
2. **Counterexamples**: Three hypotheses are omitted in the statement:
   - **Omitted `x \in \mathrm{nonnegOrthant}(n)` (`x \ge 0`)**: For `f(y) = -y_0`, `c = 0`, `x_0 = 0`, any open neighborhood `N_0` of `0` contains `x = -t < 0`, where `\mu h(x) = 0 \le \Delta = \min(\kappa, t/2) \le \kappa` leaves `(TR-QP)` infeasible (`x + d \ge 0` requires `d_0 \ge t > t/2`).
   - **Omitted `\sigma < 1`**: When `\sigma = 1` with `f(y) = -y_0 + y_0^3`, `c = 0`, exact Hessian `W_1(0) = 0`, every feasible `d` with positive predicted reduction has `\Delta f(d) = d_0 - d_0^3 < d_0 = \sigma \Delta m_f(d)`.
   - **Omitted uniform model-Hessian bound `\Vert W_1(x) \Vert \le M_W`**: With `f(y) = -y_0`, `c = 0`, `X = \overline{B}(0, 1)`, and `W_1(x) = -4 / x_0^4` for `x_0 \ne 0`, quadratic overestimation breaks Armijo arbitrarily close to `x_0 = 0`.
3. **Compiling Lean counterexamples** (`ErrataCounterexamples.lean`):
   - `Optimization.exists_lemma4_fails_without_nonneg_fin1`
   - `Optimization.exists_lemma4_fails_sigma_one_fin1`
   - `Optimization.exists_lemma4_fails_unbounded_model_hessian_fin1`
4. **Amended Lean theorems** (`LocalReduction.lean`):
   - `Optimization.exists_local_trqp_bounds_near_mfcq_non_kkt`, `Optimization.exists_local_sufficient_reduction_near_mfcq_non_kkt` (adding `x ∈ nonnegOrthant n`, `σ ∈ (0, 1)`, and `∀ x ∈ X, ‖W₁ x‖ ≤ M_W`)

---

### Note 6: Finite Inner-Loop Termination (`Lemma 5`) — Indefinite Hessian Stalling at KKT Points

1. **Source location**: `05-convergence.tex`, Lemma 5 (`\label{lemma:finite_inner_loop}`, line 225).
2. **Counterexample**: Line 225 claims unconditionally that if `x^{(k)}` is a KKT point of `(NCO)`, then `d = 0` is the global solution of `(TR-QP)` and the inner loop terminates. Without positive semidefiniteness of `W_1^{(k)}`, this does not hold even for the exact Lagrangian Hessian. On `f(y) = -y_1`, `c(y) = y_0^2 - (y_1 - 1)` in `ℝ²`, `x = (0, 1)` is a feasible MFCQ KKT point with `\lambda = 1`, `\mu = 0`, where `W_1 = \nabla_{xx}^2 \mathcal{L}(x, 1, 1) = \mathrm{diag}(-2, 0)`. For every `\Delta > 0`, `d = (\Delta, 0)` is `(TR-QP)`-feasible with objective `-\Delta^2 < 0 = q(0)`, so `d = 0` is not `(TR-QP)`-optimal; every global minimizer `d` satisfies `\Delta m_f(d) \ge \Delta^2 > 0 = \Delta f(d)` and `h(x + d) > 0`, failing `funnelOptimalityAccepted` for all `\sigma, \delta > 0`, `\beta \in (0, 1)`, `\tau > 0`.
3. **Compiling Lean counterexample** (`ErrataCounterexamples.lean`):
   - `Optimization.exists_lemma5_kkt_indefinite_stalls_fin2`
4. **Amended Lean theorems** (`LocalReduction.lean`, `TrustRegionConvergence.lean`):
   - `Optimization.isTRQPPrimalOpt_zero_of_isNCOKKT_posSemidef` and `Optimization.isTRQPPrimalOpt_zero_iff_exists_isNCOKKT` (adding sharp hypothesis `W₁.PosSemidef`)
   - `Optimization.exists_finite_inner_loop_termination` (combining KKT termination when `W₁.PosSemidef`, infeasible `h(x) > 0` restoration termination, and feasible non-KKT `f`-step acceptance)
   - `Optimization.isNCOKKT_of_zero_solves_trqp_general` (the converse direction for Theorem 2 Outcome (2): if `d = 0` solves `(TR-QP)` at any symmetric or non-symmetric `W₁`, `x` is KKT)

---

### Note 7: Global Trust-Region Convergence (`Theorem 2`) — Missing Minimum Initial Radius, Contraction Lower Bound, Uniform Bounds, and Typographical/Scope Slips

1. **Source location**: `05-convergence.tex`, Theorem 2 (lines 264–303), specifically lines 267, 285, 289, 291, 300.
2. **Counterexamples**:
   - **Omitted `0 < \Delta_{\mathrm{TR}}^\circ`**: At the feasible MFCQ non-KKT point `x_0 = 0` for `f(y) = -y_0`, `c = 0`, `X = [0, 2]`, setting `\Delta^{(k,0)} = \Delta_{\mathrm{TR}}^\circ = 0` forces `(TR-QP)`'s feasible set to be `\{0\}`, so `d = 0` solves `(TR-QP)` (`x^{(k)} = x_0` constantly) and violates all three stated outcomes.
   - **Omitted `1/2 \le \gamma_1` lower bound on trust-region radius contraction**: Line 291 asserts the contracting trust-region sequence must land in `[U/2, U]` because the upper bound `U` exceeds twice the lower bound. If the contraction factor can satisfy `\gamma_1 < 1/2` (e.g., `\gamma_1 = 1/8`), `(1/8)^l \cdot 2` skips directly from `2 > U = 1` to `1/4 < 1/3 = L < U/2` without ever landing in `[L, U]`.
   - **Inherited Lemma 4 / Theorem 1 hypotheses & notation slips**: Uniform `‖W_1(x)‖ \le M_W`, `0 < \sigma < 1`, `0 < \delta`, `0 < \beta, \kappa < 1`, `0 < \bar{\tau}`, `1 \le \bar{\kappa}` are required for Lemma 4 / Theorem 1; line `05:285,289` misprints `h_{\max}^{(k)}` for `\tau^{(k)}` (cf. `05:298`); and Outcome (1) on `05:267` is guaranteed strictly infeasible whenever MFCQ holds on `X`, whereas in full generality a failed restoration sequence in `X \cap \mathbb{R}_{\ge 0}^n` accumulates at either an infeasible point or a feasible point failing MFCQ (`\rho = 0` Fritz-John).
3. **Compiling Lean counterexamples** (`ErrataCounterexamples.lean`):
   - `Optimization.exists_tr_zero_radius_stalls_at_non_kkt_fin1`
   - `Optimization.exists_tr_interval_skip_of_contraction_lt_half`
4. **Amended Lean theorems** (`TrustRegionConvergence.lean`):
   - `Optimization.exists_mem_Icc_of_contraction_ge_half`
   - `Optimization.local_mfcq_non_kkt_forced_f_step`
   - `Optimization.tr_funnel_sqp_restoration_failure_limit`
   - `Optimization.tr_funnel_sqp_infinite_run_convergence`
   - `Optimization.tr_funnel_sqp_global_convergence`

---

### Note 8: `maratos` Example Display Typo and Multiplier Sign Convention Slip

1. **Source location**: `06-results.tex`, lines 203, 205, 208.
2. **Counterexamples**:
   - **Line 203 typo**: Displays the constraint `x_1^2 + x_1^2 - 1 = 0` instead of the unit circle `x_1^2 + x_2^2 - 1 = 0` from Fletcher, Leyffer, and Toint (2006) (confirmed by `06:202, 205` and the initial point `(\sqrt{2}/2, \sqrt{2}/2)` in `06:208`). At `(\cos(\pi/6), \sin(\pi/6))`, `x_1^2 + x_1^2 - 1 = 1/2 \ne 0`.
   - **Lines 205, 208 multiplier sign slip**: Cites Fletcher et al.'s `\lambda = 3/2` as `-3/2` under Section 2's convention `\mathcal{L}(x, \rho, \lambda, \mu) = \rho f(x) - \lambda^T c(x) - \mu^T x` (`02-preliminary.tex:8, 23`). With that convention, the true KKT multiplier at `x^* = (1, 0)` is `+\lambda = +3/2` (giving `W_1(x, +3/2) = I_2`, matching the numerical solver logs in Tables 2–3 where `‖\nabla \mathcal{L}‖ = 7.65 \times 10^{-1}`), whereas `\lambda = -3/2` yields `W_1(x, -3/2) = 7 I_2` and satisfies KKT for no `\mu`. (The numerical iteration logs in Tables 2–3 are internally consistent and verified independently in `NumericalExamples.lean`.)
3. **Compiling Lean verifications** (`ErrataCounterexamples.lean`, `NumericalExamples.lean`):
   - `Optimization.maratos_constraint_typo_at_pi_div_six`
   - `Optimization.scaledLagrangianHessian_maratos_sign_erratum`
4. **Repaired / exact Lean theorems** (`NumericalExamples.lean`):
   - `Optimization.scaledLagrangianHessian_maratos_three_halves`, `Optimization.isNCOKKT_maratos_opt`
   - `Optimization.maratosInit_fullStep_values`, `Optimization.maratosInit_dyadic_accepted_iff`, `Optimization.maratosInit_regularized_halfStep_accepted`

---

### Note 9: Infeasible-Stationary Termination Criterion — Missing `(FQP)` Primal Feasibility `c(x^*) - u^* + v^* = 0`

1. **Source location**: `06-results.tex`, Section 6.1 (`\subsection{Implementation Details}`, lines 54–68).
2. **Mathematical issue**: The infeasible-stationary termination display checks stationarity of the `(FQP)` Lagrangian, `‖c(x^*)‖ > ε`, and complementarity `(x^* ⊙ μ^*, u^* ⊙ μ_u^*, v^* ⊙ μ_v^*)`, but omits the `(FQP)` linearized primal-feasibility condition `c(x^*) - u^* + v^* = 0` (at `d = 0`). Without `‖c(x^*) - u^* + v^*‖ ≤ ε`, the remaining conditions are vacuously satisfiable for any infeasible `x^* ≥ 0` with `‖c(x^*)‖ > ε` even at `ε = 0` by taking `u^* = v^* = 0`, `λ^* = 0`, `μ^* = 0`, and `μ_u^* = μ_v^* = 1`.
3. **Repaired Lean definition** (`Subproblems.lean`):
   - `unoTermInfeasibleStationary` (explicitly includes `‖c x - u + v‖ ≤ ε`, matching `unoTermInfeasibleStationary_of_fqpKKT`).

## Source & Attribution

- **Title**: *A Unified Funnel Restoration SQP Algorithm*
- **Author(s)**: David Kiessling, Sven Leyffer, Charlie Vanaret
- **Copyright**: Copyright © 2024 David Kiessling, Sven Leyffer, Charlie Vanaret (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09208 (`arXiv:2409.09208v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Build & Verification

Run from repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2409_09208'
```

## Module Overview

- **[`Papers/arxiv-2409.09208.lean`](Papers/arxiv_2409_09208/)**: Top-level umbrella module re-exporting all 8 sub-modules.
- **[`ProblemFormulation.lean`](Papers/arxiv_2409_09208/ProblemFormulation.lean)**: Vector norms (`allOnesVec`, `hadamardProd`, `l1VecNorm`, `linfVecNorm`), `EuclideanSpace` calculus and second-order Taylor bounds, `(NCO)` formulation (`ncoProgram`, `IsNCOFeasible`, `ncoInfeasibility`, `nonnegOrthant`), scaled Lagrangian calculus (`scaledLagrangian`, `scaledLagrangianGrad`, `scaledLagrangianHessian`), MFCQ/KKT/Fritz-John optimality (`IsNCOMFCQ`, `IsNCOKKT`, `IsNCOFritzJohn`), standard assumptions (`HasNCOAssumptions`), and `Fin 2` witnesses.
- **[`FunnelMechanism.lean`](Papers/arxiv_2409_09208/FunnelMechanism.lean)**: Progress measures (`funnelViolation`, `funnelConstraintModel`, `funnelObjModel`, predicted/actual reductions), unified funnel acceptance and updates (`FunnelPhase`, `funnelInitWidth`, `funnelUpdateWidth`, `gouldFunnelUpdateWidth`, `funnelSwitching`, `funnelOptimalityAccepted`, `funnelStepAccepted`, `funnelNextWidth`), filter connection (`filterAcceptable`, `filterHMaxAcceptable`), amended Theorem 1 feasibility convergence (`tendsto_violation_zero_of_funnel_sequence`, `tendsto_violation_zero_of_ls_funnel_sequence`, `tendsto_violation_zero_of_optimality_accepted_seq`), and `Fin 2` witnesses.
- **[`Subproblems.lean`](Papers/arxiv_2409_09208/Subproblems.lean)**: Constraint Jacobian `ncoJacobian`, equality/bound QP subproblem `(QP)` (`IsQPSubproblemFeasible`, `IsQPSubproblemOpt`, `IsQPSubproblemKKT`), trust-region subproblem `(TR-QP)` (`IsTRQPFeasible`, `IsTRQPPrimalOpt`, `IsTRQPKKT`, unconditional attainment & KKT existence), backtracking line-search geometry (`lsStepSize`), feasibility restoration `(FQP)` (`IsFeasibilityProblemSol`, `fqpObj`, `IsFQPLsOpt`, `IsFQPTrOpt`, full row rank of `fqpEqJacobian`), Algorithms 3–5 transitions (`directionPhaseAfterSwitch`), `Uno` termination criteria (`unoTermKKT`, `unoTermInfeasibleStationary`, `unoTermMaxIter`, `unoTermUnbounded`, `unoTermSmallStep`), and `Fin 2` witnesses.
- **[`LocalReduction.lean`](Papers/arxiv_2409_09208/LocalReduction.lean)**: Lemma 1 (`isMinOn_quad1D_one_iff`, `quad1D_drop_ge_of_add_nonpos`), repaired second-order Taylor bounds (`funnelActualObjRed_sub_predObjRed_abs_le`, `abs_con_add_le_of_isTRQPFeasible`, `ncoInfeasibility_add_le_of_isTRQPFeasible`), amended Lemma 3 (`funnelAcceptable_of_isTRQPFeasible`), amended Lemma 4 near feasible MFCQ non-KKT points (`exists_local_trqp_bounds_near_mfcq_non_kkt`, `exists_local_sufficient_reduction_near_mfcq_non_kkt`), amended Lemma 5 finite inner-loop termination (`isTRQPPrimalOpt_zero_iff_exists_isNCOKKT`, `exists_finite_inner_loop_termination`), and `Fin 2` witnesses.
- **[`TrustRegionConvergence.lean`](Papers/arxiv_2409_09208/TrustRegionConvergence.lean)**: Upper trust-region cap `trUpperCap`, radius interval landing `exists_mem_Icc_of_contraction_ge_half` (`1/2 ≤ γ₁ ≤ γ₂ < 1`), forced `f`-step reduction `local_mfcq_non_kkt_forced_f_step`, abnormal Fritz-John existence (`exists_isNCOFritzJohn_zero_of_isNCOFeasible_not_isNCOMFCQ`), generalized Outcome (2) `d = 0` KKT bridge (`isNCOKKT_of_zero_solves_trqp_general`), outer Algorithm 3 loop (`IsTROuterStep`, `trOuterStep_invariants`), Outcome (1) (`tr_funnel_sqp_restoration_failure_limit`), Case (3) infinite-run convergence (`tr_funnel_sqp_infinite_run_convergence`), and amended Theorem 2 (`tr_funnel_sqp_global_convergence`).
- **[`TrustRegionConvergenceWitnesses.lean`](Papers/arxiv_2409_09208/TrustRegionConvergenceWitnesses.lean)**: Concrete active Algorithm 3 `Fin 2` trajectory converging to `(1, 0)` (`exists_tr_funnel_sqp_convergence_witness_fin2`) and restoration-failure `Fin 2` witness (`exists_tr_funnel_sqp_restoration_witness_fin2`).
- **[`NumericalExamples.lean`](Papers/arxiv_2409_09208/NumericalExamples.lean)**: Default `Uno` parameters (`unoTauBar`, `unoKappaBar`, `unoKappa`, `unoDelta`, `unoSigma`, `unoBeta`, `unoFilterBeta`), unconstrained `m = 0` equivalence (`funnel_iff_filter_armijo_fin_zero`), and complete formal analysis of the `powellbs` and `maratos` problems including exact iteration-table values (`maratosInit_dyadic_accepted_iff`, `maratosInit_regularized_halfStep_accepted`).
- **[`ErrataCounterexamples.lean`](Papers/arxiv_2409_09208/ErrataCounterexamples.lean)**: Machine-checked counterexamples refuting every documented formalization note under the paper's exact unpatched hypotheses.
- **`## Formalization Notes`**: Detailed formalization notes documentation linking each source location, mathematical counterexample, Lean counterexample, and repaired formal theorem.

## Source-to-Lean Correspondence

| Source location (`arXiv:2409.09208`) | Source item | Primary Lean module & declaration(s) |
|:--- |:--- |:--- |
| `01-intro.tex:13-19` (`(NCO)`) | Problem `(NCO)` | `ProblemFormulation`: `ncoProgram`, `IsNCOFeasible`, `ncoFeasibleSet`, `nonnegOrthant` |
| `02-preliminary.tex:6-41` (Eqs. (2)–(3)) | Scaled Lagrangian, MFCQ, KKT | `ProblemFormulation`: `scaledLagrangian`, `scaledLagrangianGrad`, `scaledLagrangianHessian`, `IsNCOMFCQ`, `IsNCOKKT`, `exists_isNCOKKT_of_isLocalMinOn_hasNCOMFCQ` |
| `03-unified-abstraction.tex:37-58` (`(QP)`) | Subproblem `(QP(x))` | `Subproblems`: `IsQPSubproblemFeasible`, `IsQPSubproblemOpt`, `IsQPSubproblemKKT`, `existsUnique_isQPSubproblemOpt_of_posDef` |
| `03-unified-abstraction.tex:66-88` (`(TR-QP)`) | Trust-region & line-search SQP | `Subproblems`: `IsTRQPFeasible`, `IsTRQPPrimalOpt`, `IsTRQPKKT`, `exists_isTRQPPrimalOpt`, `lsStepSize` |
| `03-unified-abstraction.tex:90-132` (`(FQP)`) | Feasibility restoration & `(FQP)` | `Subproblems`: `IsFeasibilityProblemSol`, `fqpObj`, `IsFQPLsOpt`, `IsFQPTrOpt`, `linearIndependent_fqpEqJacobian`; `ErrataCounterexamples`: `exists_fqp_full_rank_eq_jac_fails_licq_fin1` |
| `03-unified-abstraction.tex:153-388` (Algorithm 2) | Funnel mechanism & acceptance test | `FunnelMechanism`: `funnelViolation`, `funnelInitWidth`, `funnelUpdateWidth`, `gouldFunnelUpdateWidth`, `funnelSwitching`, `funnelOptimalityAccepted`, `funnelStepAccepted`, `funnelNextWidth` |
| `03-unified-abstraction.tex:389-422` | Filter connection | `FunnelMechanism`: `filterAcceptable`, `filterHMaxAcceptable`, `filterHMaxAcceptable_iff_eventually_singleton` |
| `04-funnel-sqp-algorithm.tex:71-184` (Algs. 3–5) | Unified Funnel Restoration SQP | `Subproblems`: `directionPhaseAfterSwitch`; `TrustRegionConvergence`: `IsTROuterStep`, `trOuterStep_invariants` |
| `05-convergence.tex:15-24` (Assumption 1) | Standard assumptions | `ProblemFormulation`: `HasNCOAssumptions` |
| `05-convergence.tex:47-92` (Theorem 1) | Theorem 1 (Feasibility convergence) | `FunnelMechanism`: `tendsto_violation_zero_of_funnel_sequence`, `tendsto_violation_zero_of_ls_funnel_sequence`; `ErrataCounterexamples` |
| `05-convergence.tex:105-108` (Lemma 1) | Lemma 1 (1D minimization) | `LocalReduction`: `isMinOn_quad1D_one_iff`, `quad1D_drop_ge_of_add_nonpos` |
| `05-convergence.tex:110-136` (Lemma 2, Eqs. (18)–(19)) | Second-order Taylor bounds | `LocalReduction`: `funnelActualObjRed_sub_predObjRed_abs_le`, `abs_con_add_le_of_isTRQPFeasible`, `ncoInfeasibility_add_le_of_isTRQPFeasible`; `ErrataCounterexamples` |
| `05-convergence.tex:151-159` (Lemma 3) | Lemma 3 (Funnel acceptability) | `LocalReduction`: `funnelAcceptable_of_isTRQPFeasible`, `funnelAcceptable_of_isTRQPFeasible_mul`; `ErrataCounterexamples` |
| `05-convergence.tex:191-212` (Lemma 4) | Lemma 4 (Local MFCQ non-KKT reduction) | `LocalReduction`: `exists_local_trqp_bounds_near_mfcq_non_kkt`, `exists_local_sufficient_reduction_near_mfcq_non_kkt`; `ErrataCounterexamples` |
| `05-convergence.tex:214-258` (Lemma 5) | Lemma 5 (Finite inner loop) | `LocalReduction`: `isTRQPPrimalOpt_zero_iff_exists_isNCOKKT`, `exists_finite_inner_loop_termination`; `ErrataCounterexamples` |
| `05-convergence.tex:264-303` | Theorem 2 (Global convergence) | `TrustRegionConvergence`: `tr_funnel_sqp_restoration_failure_limit`, `tr_funnel_sqp_infinite_run_convergence`, `tr_funnel_sqp_global_convergence`; `TrustRegionConvergenceWitnesses`; `ErrataCounterexamples` |
| `06-results.tex:7, 20-76` (Table 1) | `Uno` defaults, `m = 0`, termination | `Subproblems`: `unoTermKKT`, `unoTermInfeasibleStationary`; `NumericalExamples`: `unoTauBar`–`unoFilterBeta`, `funnel_iff_filter_armijo_fin_zero` |
| `06-results.tex:179-256` (Tables 2–3) | `powellbs` & `maratos` examples | `NumericalExamples`: `powellbs_*`, `maratos_*`; `ErrataCounterexamples`: `maratos_constraint_typo_at_pi_div_six`, `scaledLagrangianHessian_maratos_sign_erratum` |
