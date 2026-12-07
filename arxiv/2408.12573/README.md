# Population Control of *Giardia lamblia* (`arXiv:2408.12573v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the dynamical model, norm observer, and closed-loop output-feedback drug dosage control results from *Population Control of Giardia lamblia* (`arXiv:2408.12573v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `IFAC2023_giardia_arxiv.tex` of `arXiv:2408.12573v1`.

### 1. Denominator Sign in the Bernoulli/Riccati Comparison Solution (`eq:barY2-0`) and Output Bound (`eq:yUpperBound2`, `theorem:drugDelivery`)

- **Source location**: `IFAC2023_giardia_arxiv.tex:189, 195, 227-238` (`eq:yUpperBound2`, `theorem:drugDelivery`, `eq:dotBarY2-0`–`eq:barY2-0`).
- **Note**: From the differential inequality $\dot{y}(t) \le -\delta y(t)(1 - y(t)/K)$ (`eq:dotY2-0`), the comparison ODE (`eq:dotBarY2-0`) is
  $$\dot{\bar{y}}(t) = -\delta \bar{y}(t)\left(1 - \frac{\bar{y}(t)}{K}\right), \qquad \bar{y}(0) = y(0) \in [0, K).$$
  The exact solution of this Bernoulli ODE is
  $$\bar{y}(t) = \frac{y(0) e^{-\delta t}}{1 - \frac{y(0)}{K}(1 - e^{-\delta t})} = \frac{y(0)}{1 + \frac{y(0)}{K}(e^{-\delta t} - 1)} e^{-\delta t},$$
  whereas `eq:barY2-0` (line 231) writes $1 - \frac{y(0)}{K}[e^{-\delta t} - 1] = 1 + \frac{y(0)}{K}[1 - e^{-\delta t}]$ in the denominator (solving $\dot{\bar{y}} = -\delta \bar{y}(1 + \bar{y}/K)$ instead). Because $0 < 1 - \frac{y(0)}{K}(1 - e^{-\delta t}) < 1$ whenever $0 < y(0) < K$ and $t > 0$, the true comparison trajectory satisfies $\bar{y}(t) > y(0) e^{-\delta t}$ rather than $\bar{y}(t) \le y(0) e^{-\delta t}$. Consequently, the unscaled bound $y(t) \le y(0) e^{-\delta t}$ (`eq:yUpperBound2`) does not hold in general on $(0, \infty)$ (for instance, at $y(0) = K$ the solution is $y(t) \equiv K > K e^{-\delta t}$, and for $y(0) = K/2$ with admissible gains near the stability boundary one has $\dot{y}(0) > -\delta y(0)$).
- **Resolution and formal witnesses**:
  - `drug_delivery_output_stabilization` (`Papers/arxiv_2408_12573/MainResults.lean`) proves the exact amended bounds for all $y(0) \in [0, K)$ and $t \ge 0$:
    $$y(t) \le \frac{y(0) e^{-\delta t}}{1 - \frac{y(0)}{K}(1 - e^{-\delta t})} \le \frac{y(0)}{1 - y(0)/K} e^{-\delta t}, \qquad y(t) \le y(0) e^{-\delta(1 - y(0)/K) t}.$$
  - `riccati_comparison_sign_discrepancy`, `carrying_capacity_equilibrium_witness`, and `interior_unscaled_exp_bound_violation` (`Papers/arxiv_2408_12573/Errata.lean`) formalize the strict inequality between the true comparison trajectory and `eq:barY2-0`, an explicit global closed-loop steady-state trajectory at $y(0) = K$ ($x_2(t) \equiv x_2^* \in [0, \sqrt{w_m/2}]$), and a local violation for admissible parameters at $y(0) = K/2$.

### 2. Unreferenced Assumption Label `(A4)` and Positivity of $\underline{\beta}_d$

- **Source location**: `IFAC2023_giardia_arxiv.tex:96-109, 186, 195, 245`.
- **Note**: Section 2 enumerates three assumptions `(A1)`, `(A2)`, and `(A3)`, whereas `theorem:drugDelivery` (line 195) and Corollary 1 (line 245) refer to `(A1)--(A4)`. In addition, line 186 specifies only $\underline{\beta}_d < \beta_d$, while $0 < \underline{\beta}_d < \beta_d$ is needed so that the control law (`eq:increaseDosage`) satisfies $u(t) \ge 0$ (`(A3)`) and $-\beta_d u(t) \le -\underline{\beta}_d u(t)$.
- **Resolution**: `ControlParams` (`Papers/arxiv_2408_12573/Model.lean`) includes `hbetaUnderd_pos : 0 < betaUnderd`, and the main theorems assume `(A1)`–`(A3)` together with the biological initial-population condition $x_1(0) \in [0, K)$.

### 3. Differentiability of $|x_2(t)|$ at Zeros in Lemma 1 (`lemma:normObserver`)

- **Source location**: `IFAC2023_giardia_arxiv.tex:141, 154` (`eq:dotV1_2`, `eq:dotAbsX2`).
- **Note**: The proof of `lemma:normObserver` differentiates $|x_2(t)|$ directly, whereas $t \mapsto |x_2(t)|$ is not differentiable at instants where $x_2(t) = 0$. In `norm_observer_signed_bound` (`Papers/arxiv_2408_12573/MainResults.lean`), the bound $|x_2(t)| \le \hat{x}_2(t) + e^{-\lambda t}(|x_2(0)| - \hat{x}_2(0))$ is proved without differentiating $|x_2(t)|$ by applying a barrier comparison principle separately to $x_2(t) - z(t)$ and $-x_2(t) - z(t)$ along the smooth upper trajectory $z(t) = \hat{x}_2(t) + e^{-\lambda t}(|x_2(0)| - \hat{x}_2(0))$.

### 4. Minor Notation and Simulation Parameter Notes in Section 5

- **Source location**: `IFAC2023_giardia_arxiv.tex:250, 270`.
- **Notes**:
  - In `eq:u2` (line 270), the denominator is printed as $\beta_b$ instead of the drug efficiency parameter $\beta_d$ (`constant_dosage_output_stabilization` uses $\beta_d$).
  - In the numerical simulation setup (line 250), the plant and observer gains satisfy all parametric bounds (`simulationObserverParams_validFor`, `simulationControlParams_validFor` in `Papers/arxiv_2408_12573/Errata.lean`), while $\eta = \delta = 0.024$ is chosen smaller than the Theorem 1 gain threshold $\bar{\beta}_m(|x_2(0)| + |\hat{x}_2(0)|) = 0.05 \times (4.80 + 11.25) = 0.8025$.

## Source & Attribution

- **Title**: *Population Control of Giardia lamblia*
- **Author(s)**: Victor Hugo Pereira Rodrigues, Maria Fantinatti, Tiago Roux Oliveira, Wilton dos Santos Freitas
- **Copyright**: Copyright © 2024 Victor Hugo Pereira Rodrigues, Maria Fantinatti, Tiago Roux Oliveira, Wilton dos Santos Freitas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12573 (`arXiv:2408.12573v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Summary

The formalization covers all analytical definitions, lemmas, theorems, and corollaries in the compiled TeX source (`IFAC2023_giardia_arxiv.tex`, Sections 2–5):

- **`Papers/arxiv_2408_12573/Model.lean`**:
  - Two-state nonlinear uncertain *Giardia lamblia* population and metronidazole-resistance ODE model (`eq:dotX1`–`eq:r`), represented on `EuclideanSpace ℝ (Fin 2)` (`stateVec`).
  - First-order approximation filter / norm observer (`eq:hatX2_1`), admissibility conditions (`(A1)`), and exponentially decaying initial-condition transient `π(t) = e^{-λ t}(|x₂(0)| + |x̂₂(0)|)` (`eq:dotAbsX4`).
  - Output-feedback metronidazole dosage control law (`eq:increaseDosage`) and nonnegativity verification (`(A3)`).
- **`Papers/arxiv_2408_12573/Comparison.lean`**:
  - Scalar differential-inequality comparison principles (`nonpos_of_hasDerivAt_le_mul_on_Ici`, `nonpos_of_hasDerivAt_nonpos_where_pos`), integrating-factor variation of constants (`linear_ode_explicit_formula`), input-to-state stability (`linear_ode_iss_bound`), exponential input-to-state decay (`linear_ode_exp_decay_of_input_decay`), forward invariance of `[0, K]` (`logistic_invariance_Icc`), and exact Bernoulli/logistic comparison (`bernoulliUpper`, `bernoulli_decay_bound`).
- **`Papers/arxiv_2408_12573/MainResults.lean`**:
  - **Lemma 1** (`norm_observer_bound`, `lemma:normObserver`): instantaneous upper bound `|x₂(t)| ≤ |x̂₂(t)| + π(t)` for all `t ≥ 0`.
  - **Theorem 1** (`drug_delivery_output_stabilization`, `theorem:drugDelivery` / `theorem:increaseDosage`): closed-loop exponential stabilization of the output population `y(t) = x₁(t)` (with the repaired Bernoulli prefactor; see `## Formalization Notes`) and uniform boundedness of the full state `x(t) ∈ EuclideanSpace ℝ (Fin 2)`.
  - **Corollary 1** (`norm_observer_iss`, `closed_loop_full_state_exp_convergence`): input-to-state stability of `x̂₂(t)` with respect to `x₁(t)` and exponential convergence of both `x₁(t)` and `x₂(t)` to zero.
  - **Constant-dosage stabilization** (`constant_dosage_output_stabilization`, `eq:u2`): exponential stabilization under known parameters.
- **`Papers/arxiv_2408_12573/Errata.lean`**:
  - Formal witnesses documenting the denominator sign discrepancy in `eq:barY2-0`, counterexamples to the unscaled bound `y(t) ≤ y(0) e^{-δ t}`, and admissibility verification for the numerical parameters in Section 5.
- **`Papers/arxiv_2408_12573.lean`**:
  - Root export module re-exporting all declarations under `Papers.arxiv_2408_12573`.

Empirical simulation figures and laboratory cultivation protocols (Sections 5–6) are experimental narrative outside the scope of theorem proving, though the numerical parameter set in Section 5 is formally checked.
