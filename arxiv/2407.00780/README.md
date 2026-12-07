# Unified Control Framework: A Novel Perspective on Constrained Optimization, Optimization-based Control, and Parameter Estimation (`arXiv:2407.00780`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and equation references below refer to the compiled body of `main.tex` (`arXiv:2407.00780v2`, submitted `2024-06-30`). Each entry pairs the compiled source statement with a Lean counterexample satisfying the source's standing assumptions and the amended theorem proved under standard Lean axioms.

---

### 1. Section 2.2 (Lemma 2, lines 288–323): Target-Dynamics Stability Rate and Parameter Condition

- **Source location**: `main.tex`, Section 2.2, Lemma 2 (for the target dynamics Eq. (18)) and its proof (lines 288–323), specifically Eq. (23) (line 314) and Eq. (24) with lines 316–322.
- **Note**:
  1. In the proof of Lemma 2, Eq. (23) (line 314) writes `\dot{V} \le -\gamma V(x)` with `\gamma = \nabla^2 f(x) - k \nabla^T g(x) \nabla g(x)` (a matrix-valued state-dependent expression rather than a scalar decay rate), whereas `\dot{V} = \dot{x}^T \ddot{x}` from Eq. (22) yields `\dot{V} \le -2(\mu - k q_2) V`.
  2. Eq. (24) (line 320) requires `\mu - k q_2 > 0`, and line 322 paraphrases this as `k \ll q_2`; however, `0 < k < q_2` neither implies `0 < \mu - k q_2` nor guarantees exponential stability, and without `0 < \mu - k q_2` the target system Eq. (18) can diverge exponentially.
- **Lean counterexamples**:
  - [`counterexample_without_pos_gap`](Papers/arxiv_2407_00780/ControlledPDGD.lean): on `EuclideanSpace ℝ (Fin 1)` with `f(x) = (1/2)‖x‖²` (`μ = 1`), `g(x) = x` (`q₂ = 1`), and `k = 2` (`μ - k q₂ = -1 ≤ 0`), the trajectory `x(t) = exp(t) x₀` solves the target dynamics with `‖x(t)‖ → +∞`.
  - [`counterexample_k_lt_q2_insufficient`](Papers/arxiv_2407_00780/ControlledPDGD.lean): with `f(x) = (1/2)‖x‖²` (`μ = 1`), `g(x) = 10 x` (`q₂ = 100`), and `k = 1`, one has `0 < k < q₂` yet `μ - k q₂ = -99 < 0` and `x(t) = exp(99 t) x₀` diverges exponentially.
- **Amended statements**: [`hasDerivAt_krasovskiiLyapunov`](Papers/arxiv_2407_00780/ControlledPDGD.lean), [`norm_deriv_target_le_exp`](Papers/arxiv_2407_00780/ControlledPDGD.lean), [`target_exp_stable`](Papers/arxiv_2407_00780/ControlledPDGD.lean), and [`target_exp_stable_matrix`](Papers/arxiv_2407_00780/ControlledPDGD.lean) prove unique equilibrium existence and exponential decay of `‖x'(t)‖` and `‖x(t) - x^*‖` at rate `\mu - k q_2` under the sharp hypotheses `0 \le k` and `0 < \mu - k q_2`.

---

### 2. Section 2.3 (line 331): Parameter Choice `\alpha_x = \beta = 0` in Projected Primal Dynamics

- **Source location**: `main.tex`, Section 2.3, Eq. (25) (line 329) and line 331.
- **Note**: Line 329 (following Eq. (25)) requires `\alpha_x, \beta > 0`, while line 331 sets `"For the sake of simplicity, we set \alpha_x = \beta = 0"`. With `\alpha_x = \beta = 0`, the projected primal field vanishes identically (`\dot{x} = 0`), leaving every initial state stationary rather than evolving toward an optimizer.
- **Lean witness**: [`projectedPrimalField_zero_zero`](Papers/arxiv_2407_00780/ControlledPDGD.lean) and [`const_of_projectedPrimalField_zero_zero`](Papers/arxiv_2407_00780/ControlledPDGD.lean) show `projectedPrimalField ... 0 0 f g x lam = 0` and `x(t) = x(t₀)` for all `t \ge t₀`.
- **Amended statements**: [`norm_sub_projConvex_le_exp_projectedPrimalField`](Papers/arxiv_2407_00780/ControlledPDGD.lean) and [`forward_invariant_projectedPrimalField`](Papers/arxiv_2407_00780/ControlledPDGD.lean) formalize distance decay and feasibility invariance for arbitrary `0 \le \beta` and `α_x : ℝ` (with nontrivial evolution for `α_x, β > 0`).

---

### 3. Section 2.4, Example 1 (lines 348–386): Gradient Factor of `2` and Sign of `b` in Control Law

- **Source location**: `main.tex`, Section 2.4, Example 1: line 348 (`f(x) = x^T W x`), Eq. (28) (line 362), and Eq. (32) (line 386).
- **Note**:
  1. For `f(x) = x^T W x` with symmetric `W`, `\nabla f(x) = 2 W x` rather than `W x` (the latter corresponds to `f(x) = \frac{1}{2} x^T W x`).
  2. Eq. (32) writes `u = -Ax - b + k A W x + k A A^T \lambda - \frac{\alpha}{2}(\lambda + k A x - k b)` with `-b` instead of `+b` from `-(Ax - b) = -Ax + b` (and correspondingly `2 k A W x` for `f(x) = x^T W x`). Substituting the literal `-b` term yields `\dot{S} = (\lambda + k(Ax - b))^T (-2b - \frac{\alpha}{2}(\lambda + k(Ax - b)))`, which can be strictly positive.
- **Lean counterexamples**:
  - [`ex1Cost_one_gradient_ne`](Papers/arxiv_2407_00780/Examples.lean): for `f(x) = x^T I x` and `x ≠ 0`, `\nabla f(x) = 2x ≠ x`.
  - [`ex1LiteralControl_storage_erratum`](Papers/arxiv_2407_00780/Examples.lean): for `n = 3, m = 2`, `W = I_3`, `A = [I_2 \; 0]`, `b = (1, 0)^T`, `k = 1`, `α = 10`, `x₀ = 0`, and `λ₀ = (4/5, 0)^T \in \mathbb{R}^2_{\ge 0}`, the literal control [`ex1LiteralControl`](Papers/arxiv_2407_00780/Examples.lean) produces `S(0) = 1/50` and `S'(0) = 1/5 > 0 > -1/5 = -\alpha S(0)`.
- **Amended statements**: [`hasGradientAt_ex1Cost`](Papers/arxiv_2407_00780/Examples.lean), [`hasGradientAt_ex1HalfCost_of_isSymm`](Papers/arxiv_2407_00780/Examples.lean), [`ex1_pdgdPrimalField`](Papers/arxiv_2407_00780/Examples.lean), [`ex1_pdgdControl`](Papers/arxiv_2407_00780/Examples.lean), [`ex1_pdgdStorage_le_exp`](Papers/arxiv_2407_00780/Examples.lean), and [`ex1_mem_pdgdManifold_of_mem`](Papers/arxiv_2407_00780/Examples.lean) prove the exact formulas and exponential storage decay on `f(x) = \frac{1}{2} x^T W x` (and symmetric `W`).

---

### 4. Section 2.4, Example 4 (lines 555–563): Manifold Constant and Sign of `k`-Term in `u₁`

- **Source location**: `main.tex`, Section 2.4, Example 4: line 555 and Eq. (42) (line 561).
- **Note**:
  1. Line 555 writes `\Psi(x, \lambda) = \lambda_1 + k((x_1 - 1)^3 - x_2 - 1) = 0` with `-1` instead of `+1` from `g_1(x) = (x_1 - 1)^3 - x_2 + 1` in Eq. (40) and Eq. (42).
  2. Line 561 in Eq. (42) writes `-k(200 x_1^2 - 200 x_2 + \lambda_1 - \lambda_2)` whereas `(\partial g_1 / \partial x_2) \dot{x}_2 = -\dot{x}_2` yields `+k \dot{x}_2 = +k(200 x_1^2 - 200 x_2 + \lambda_1 - \lambda_2)`. With the literal `-k` sign, `S'(t)` need not satisfy `\dot{S} \le -\alpha S`.
- **Lean counterexample**: [`ex4_literal_control_erratum`](Papers/arxiv_2407_00780/Examples.lean) evaluates the literal first-coordinate control [`ex4LiteralU1`](Papers/arxiv_2407_00780/Examples.lean) (paired with `pdgdControl` in coordinate `1`) at `k = 1`, `α = 5`, `x₀ = (0, 1)`, and `λ₀ = (2, 0) \in \mathbb{R}^2_{\ge 0}`, obtaining `S(0) = 1` and `S'(0) = 391 > 0 > -5 = -\alpha S(0)`.
- **Amended statements**: [`ex4_pdgdControl_zero`](Papers/arxiv_2407_00780/Examples.lean), [`ex4_pdgdControl_one`](Papers/arxiv_2407_00780/Examples.lean), and [`ex4_pdgdStorage_le_exp`](Papers/arxiv_2407_00780/Examples.lean) verify the corrected sign `+k(200 x_1^2 - 200 x_2 + \lambda_1 - \lambda_2)` and exponential decay `S(t) \le S(t_0) \exp(-\alpha(t - t_0))`.

---

### 5. Section 3 (lines 585–614): Dual Nonnegativity on the Quadratic CBF Manifold

- **Source location**: `main.tex`, Section 2.4–3.2, line 585, Eq. (44) (line 597), and Eqs. (45)–(46) (lines 603–612).
- **Note**: Line 585 asserts that `\Psi(x, \lambda) = \lambda^2 + k g(x) = 0` satisfies both Eq. (8) (`\lambda_i \ge 0`) and Eq. (9) (`g_i(x) \le 0`). While `k > 0` implies `g_i(x) \le 0`, the equation `\lambda_i^2 + k g_i(x) = 0` is invariant under `\lambda_i \mapsto -\lambda_i` and thus admits negative multipliers; moreover, Eqs. (45) and (46) divide by `2 \lambda_i` and require `\lambda_i \ne 0` along the trajectory.
- **Lean counterexample**: [`not_dualOrthant_of_mem_cbfManifold`](Papers/arxiv_2407_00780/CBFControlledPDGD.lean) exhibits `n = m = 1`, `k = 1`, smooth affine `g(x) = x - 1`, `x = 0`, and `λ = -1` satisfying `(x, λ) ∈ cbfManifold g k` and `x ∈ feasibleSet g`, yet `λ ∉ dualOrthant 1`.
- **Amended statements**: [`mem_dualOrthant_of_continuousOn_of_ne_zero_of_pos_init`](Papers/arxiv_2407_00780/CBFControlledPDGD.lean) and [`pos_and_mem_dualOrthant_cbf_of_pos_init`](Papers/arxiv_2407_00780/CBFControlledPDGD.lean) prove that if `\lambda_i(t_0) > 0` and `\lambda_i(s) \ne 0` along a continuous trajectory on `[t_0, \infty)`, then `\lambda_i(t) > 0` and `\lambda(t) \in \mathbb{R}^m_{\ge 0}` persist for all `t \ge t_0`; storage dissipation and manifold invariance (`hasDerivAt_cbfStorage`, `cbfStorage_le_exp`, `mem_cbfManifold_of_mem`) hold under the explicit non-vanishing guard `∀ i, λ t i ≠ 0`.

---

### 6. Section 4.1 (lines 699–943): Update-Law Signs, `q = 2` Manifold Invariance, and `\beta` Stability Condition

- **Source location**: `main.tex`, Section 4.1: Eq. (52) (line 699), the unnumbered filtered GE (line 744), the `q = 2` manifold/storage/CGE equations (lines 762, 768, 795, 840), the `q = 3` CGE estimator update law (line 892), and the general `n`-parameter CGE (lines 928–943).
- **Discrepancies**:
  1. **Sign discrepancies in estimator update laws**: Eq. (52) (`\dot{\hat{\theta}} = -\gamma \phi(y - \phi^T \hat{\theta})`), line 744 (`\dot{\hat{\theta}} = -\gamma(Y - \Omega \hat{\theta})`), the `q = 2` CGE estimator update law (line 795, `\dot{\hat{\theta}} = -\gamma \mathcal{P}[Y - \Omega \hat{\theta}]`), the `q = 3` CGE estimator update law (line 892), and line 928 carry an extraneous minus sign when paired with `\tilde{\theta} = \theta - \hat{\theta}` (`\dot{\tilde{\theta}} = -\dot{\hat{\theta}}`), reversing convergence into exponential blow-up and contradicting the positive-sign componentwise formulas in lines 788–789 and 883–885.
  2. **`q = 2` manifold and `S` notation discrepancy**: Line 762 writes `\Psi(\tilde{\theta}) = \tilde{\theta}_1 - \beta \tilde{\theta}_2 = 0` and line 768 writes `\dot{S} = \frac{1}{2}(\tilde{\theta}_1 - \beta \tilde{\theta}_2)^2`, whereas the control `u` at line 771 yields `\dot{\tilde{\theta}}_2 = \beta \dot{\tilde{\theta}}_1` (keeping `\tilde{\theta}_2 - \beta \tilde{\theta}_1` constant before doubling to `\mathcal{P}`, matching the `q = 3` and general-`n` manifolds `\tilde{\theta}_i - \beta \tilde{\theta}_1 = 0`). Moreover, the final `q = 2` CGE PEE (line 840) preserves neither `\tilde{\theta}_1 - \beta \tilde{\theta}_2 = 0` nor `\tilde{\theta}_2 - \beta \tilde{\theta}_1 = 0` for positive-definite diagonal `\Omega = \mathrm{diag}(1, 2)`.
  3. **Unstated smallness condition on `\beta`**: The general CGE PEE `\dot{\tilde{\theta}} = -\gamma \mathcal{P} \Omega \tilde{\theta}` is unconditionally globally exponentially stable for every constant `\Omega > 0` when `(n - 1)\beta^2 < 8` (and `\gamma > 0`), whereas for large `\beta` (such as `\beta = 6` or `\beta = 10` at `n = 2`) there exist symmetric positive-definite matrices `\Omega > 0` whose CGE PEE solutions blow up exponentially.
- **Lean counterexamples**:
  - [`erratum_gdpe_sign_divergence`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean), [`erratum_filteredGE_and_cge_sign_divergence_one`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean), [`erratum_cge_sign_divergence_ge_two`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean), and [`erratum_cge_sign_divergence_zero_init_two`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean) construct explicit diverging trajectories (`‖θ - θHat(t)‖ → +∞`) for the literal minus-sign update laws at `q = 1`, general `n ≥ 2` with `\Omega = I_n`, and `n = 2` starting from zero filter state `Y(0) = 0`, `\Omega(0) = 0`.
  - [`manifoldPreservingControl_q2_leaves_S_alt_const`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean) and [`erratum_cge_q2_manifold_not_invariant`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean) prove that the intermediate control keeps `\tilde{\theta}_2 - \beta \tilde{\theta}_1` constant while every solution of the `q = 2` CGE PEE (line 840) from `\tilde{\theta}(0) = (1, 1)` with `\beta = 1`, `\gamma = 1`, `\Omega = \mathrm{diag}(1, 2)` leaves both `\tilde{\theta}_1 - \beta \tilde{\theta}_2 = 0` and `\tilde{\theta}_2 - \beta \tilde{\theta}_1 = 0` immediately.
  - [`erratum_cge_q2_large_beta_blowup`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean) and [`erratum_cge_q2_beta6_unbounded`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean) show that for `n = 2`, `\gamma = 1`, and `\Omega = [[1, 1], [1, 2]]` (`\Omega > 0`), the CGE PEE has exponentially growing trajectories at `\beta = 10` (rate `(5 + \sqrt{17})/2 > 0`) and `\beta = 6` (growing oscillatory amplitude `\exp(t/2)`).
- **Amended statements**: [`classicalPEE_of_correctedGE`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean), [`cgePEE_of_correctedEstimator`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean), [`cgeScalingMatrix_symmPart_posDef`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean), [`cgePEE_lyapunov_exp_decay`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean), and [`cgePEE_posDef_exp_decay`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean) establish exact equivalence with the corrected `+\gamma` update laws and global exponential convergence under `0 < \gamma`, `\Omega.PosDef`, and `(n - 1)\beta^2 < 8`.

## Source & Attribution

- **Title**: *Unified Control Framework: A Novel Perspective on Constrained Optimization, Optimization-based Control, and Parameter Estimation*
- **Author(s)**: Revati Gunjal, Syed Shadab Nayyer, Sushama Wagh, Navdeep Singh
- **Copyright**: Copyright © 2024 Revati Gunjal, Syed Shadab Nayyer, Sushama Wagh, Navdeep Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00780 (`arXiv:2407.00780v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the continuous-time mathematical frameworks, invariant-manifold constructions, stability theorems, and benchmark optimization/control/estimation models of `main.tex` (`arXiv:2407.00780v2`, submitted `2024-06-30`) inside `namespace Papers.arxiv_2407_00780`.

- **Axioms and verification**: All definitions, lemmas, and theorems compile `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external pillar axioms and zero open-conjecture hypotheses.
- **Mathematical scope**: Systems are modeled in continuous time on finite-dimensional real Euclidean spaces (`EuclideanSpace ℝ (Fin n)`, `Fin q → ℝ`, and real matrices `Matrix (Fin m) (Fin n) ℝ`), with Fréchet gradients (`gradient`), derivatives (`fderiv`, `HasDerivAt`), Hilbert-space adjoints (`ContinuousLinearMap.adjoint`), and Hessian matrices/operators (`TauCeti.hessianMatrix`, `TauCeti.hessianOperator`).
- **CGE time-varying regressor scope**: In Sections 4.1–4.2, CGE exponential stability (`cgePEE_lyapunov_exp_decay`, `cgePEE_posDef_exp_decay`, `ex2_cge_stability`, `ex3_cge_stability`) is proved for constant positive-definite `Ω` and `(n - 1) * β^2 < 8`. For the Section 4.2 non-PE regressors (`ex2Regressor`, `ex3Regressor`), uniform boundedness and non-PE decay are proved separately (`ex2Regressor_not_pe`, `ex3Regressor_not_pe`), while convergence of the coupled time-varying filtered `Ω(t)` ODE is not claimed.
- **Numerical experiments and figures**: Discrete-time Euler/RK simulation plots referenced in `main.tex` (`figures/*.png` and `spliting_R1.pdf`) are omitted from the bundled preprint files and discrete simulation traces lie outside the deductive scope; every benchmark objective, constraint, regressor, vector field, control law, Hessian spectrum, and stability certificate from Sections 2.4, 3.3, and 4.2 is formalized analytically.
- **Amended statements**: Where literal equations in the source TeX require sharpened hypotheses, sign corrections, or non-negativity/non-vanishing guards, both verified counterexamples to the literal text and proved amended theorems are included (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Contents |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2407_00780.lean`](Papers/arxiv_2407_00780/) | Re-exports all five section modules |
| Appendix: The P&I Approach (lines 988–1097) | [`PassivityImmersion.lean`](Papers/arxiv_2407_00780/PassivityImmersion.lean) | Steps `(S_1)`–`(S_4)`, tangent splitting `H_p ⊕ V_p`, PR metric `R`, integrability `-\nabla\varphi = \nabla q`, passive output integral, storage decay, manifold invariance, closed-loop stabilization, multi-input extension, 2D nonlinear witness |
| Section 2.1–2.3: Controlled & Projected PDGD (lines 117–341) | [`ControlledPDGD.lean`](Papers/arxiv_2407_00780/ControlledPDGD.lean) | Feasible set, Lagrangian saddle points & KKT, strong monotonicity / Hessian equivalence, controlled PDGD manifold invariance & storage decay, repaired Krasovskii target stability + counterexamples, global Euclidean projection `P_X` & projected PDGD |
| Section 3: CBF-Inspired Controlled PDGD (lines 586–672) | [`CBFControlledPDGD.lean`](Papers/arxiv_2407_00780/CBFControlledPDGD.lean) | Quadratic CBF manifold `\lambda^2 + k g(x) = 0`, sign persistence, dual-orthant counterexample, CBF storage decay & target dynamics, logarithmic CBF manifold `\log(\lambda) + k g(x) = 0` (Remark 5), closed-loop decay witnesses |
| Section 4.1: Controlled Gradient Estimator (lines 687–943) | [`ControlledGradientEstimator.lean`](Papers/arxiv_2407_00780/ControlledGradientEstimator.lean) | LRE, Persistent Excitation (PE) & Loewner equivalence, classical PEE exponential decay, first-order filtered LRE identity, `n`-parameter CGE scaling matrix `P`, Schur-complement coercivity for `(n - 1)\beta^2 < 8`, global CGE exponential stability (for constant positive-definite `Ω`), sign/manifold/`\beta` counterexamples |
| Sections 2.4, 3.3, 4.2: Numerical Examples (lines 342–585, 615–661, 944–983) | [`Examples.lean`](Papers/arxiv_2407_00780/Examples.lean) | Instantiations & counterexamples for Examples 1–4, Remark 4 (Rosenbrock Hessian spectrum & condition number `2508 < \kappa < 2508.01`), Section 3.3 CBF example, and Section 4.2 `q = 2, 3` non-PE CGE examples (for constant positive-definite `Ω`) |
