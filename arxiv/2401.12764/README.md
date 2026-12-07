# Fast Nonlinear Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor statement discrepancies identified while formalizing Thinh T. Doan, *Fast Nonlinear Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity* (`arXiv:2401.12764v3`, updated 2024-03-22). Each item cites its exact compiled TeX location in `arXiv:2401.12764v3`, points to a compiling counterexample on genuine Euclidean and probability carriers in `Papers/arxiv_2401_12764/Errata.lean`, and points to the amended theorem proved under standard Lean axioms.

---

### 1. Omitted Exponent $2$ on Fast Noise Norm in Theorem 1 (`thm:rate:Ineq`, `prelim.tex:277`)

- **Compiled source location (`arXiv:2401.12764v3`)**: Section 3.2, Theorem 1 (`thm:rate`), equation `thm:rate:Ineq` (`prelim.tex:277`), and repeated on the first line of the proof of Lemma 6 (`prelim.tex:324`).
- **Note**: Equation `thm:rate:Ineq` writes
  \[
  \mathbb{E}[V_{k+1}] \le (1 - \mu_G \beta_k)\mathbb{E}[V_k] + 2\lambda_k^2 \mathbb{E}\big[\|\epsilon_k\| + \|\psi_k\|^2\big],
  \]
  omitting the exponent $2$ on $\|\epsilon_k\|$ (where $\epsilon_k$ denotes the fast-scale noise $\xi_k$). Note that the proof of Theorem 1 itself (`thm:rate:Eq1`, `prelim.tex:285`) writes the squared quantity $2\lambda_k^2 \mathbb{E}\big[\|\epsilon_k\|^2 + \|\psi_k\|^2 \mid \mathcal{Q}_k\big]$, and Lemma 2 (`prelim.tex:50`) likewise bounds $\|\Delta f_{k+1}\|^2$ using $2\lambda_k^2 \|\epsilon_k\|^2$. When $\|\xi_k\| > 2$ with positive probability, $\|\xi_k\|$ is strictly smaller than $\frac{1}{2}\|\xi_k\|^2$, so the displayed bound with unsquared $\|\epsilon_k\|$ does not hold.
- **Compiling counterexample**: `Papers.arxiv_2401_12764.thm_rate_unsquared_noise_counterexample` (`Papers/arxiv_2401_12764/Errata.lean`) constructs an infinite-horizon fair-coin product probability space over `ℕ → Bool` (`Measure.infinitePi`), linear identity operators $F(x, y) = x$, $G(x, y) = y$, $H(y) = 0$ on `EuclideanSpace ℝ (Fin 1)` ($L = \mu_F = \mu_G = 1$), zero-mean mutually and temporally independent i.i.d. Rademacher noise $\xi_k = \pm 3 e_0$ ($\Gamma_{11} = 9$ for all $k \ge 0$), $\psi_k \equiv 0$ ($\Gamma_{22} = 0$ for all $k \ge 0$), initial iterate $s_0 = (0, 0, 0, 0)$ ($V_0 = 0$), and positive harmonic step-size constants satisfying every inequality of `thm:rate:stepsizes` (`prelim.tex:268-274`), for which $\mathbb{E}[V_1] = 9\lambda_0^2 > 6\lambda_0^2 = (1 - \mu_G \beta_0)\mathbb{E}[V_0] + 2\lambda_0^2 \mathbb{E}[\|\xi_0\| + \|\psi_0\|^2]$.
- **Amended statements**: `Papers.arxiv_2401_12764.condExp_lyapunov_succ_le` and `Papers.arxiv_2401_12764.expected_lyapunov_succ_le` (`Papers/arxiv_2401_12764/ConvergenceRates.lean`) prove the squared-norm bound
  \[
  \mathbb{E}[V_{k+1}] \le (1 - \mu_G \beta_k)\mathbb{E}[V_k] + 2\lambda_k^2 \mathbb{E}\big[\|\xi_k\|^2 + \|\psi_k\|^2\big],
  \]
  and `condExp_lyapunov_succ_le_tight` / `expected_lyapunov_succ_le_tight` further sharpen the noise prefactor from $2\lambda_k^2$ to $\lambda_k^2$ by using the conditional orthogonality of $\xi_k, \psi_k$ against the $\mathcal{F}_k$-measurable drift terms.

---

### 2. Step-Size Shift Lower Bound in Lemma 6 (`lem:rate:stepsizes`, `prelim.tex:304-319`)

- **Compiled source location (`arXiv:2401.12764v3`)**: Section 3.2, Lemma 6 (`prelim.tex:304-319`), specifically the shift condition in `lem:rate:stepsizes` (`prelim.tex:310`) and equation `lem:rate:Ineq` (`prelim.tex:317`).
- **Note**: Equation `lem:rate:stepsizes` (`prelim.tex:310`) specifies
  \[
  h \ge \frac{C_\alpha}{\min\Bigl\{\frac{1}{4};\; \frac{\mu_F}{32 L^2 (1 + L)^2};\; \frac{\mu_G}{L^4 (1 + L)^2}\Bigr\}},
  \]
  and the first sentence of the proof (`prelim.tex:322`) states that `lem:rate:stepsizes` implies `thm:rate:stepsizes` (which requires $\lambda_k = \frac{C_\lambda}{k + h + 1} \le \frac{1}{4}$). Because $C_\lambda$ is larger than $C_\alpha$ by at least $24 L$ (`prelim.tex:309`), bounding $h$ in terms of $C_\alpha$ rather than $C_\lambda$ allows $\lambda_0 = \frac{C_\lambda}{h + 1} > 1$, violating both $\lambda_0 \le \frac{1}{4}$ and the finite-time bound `lem:rate:Ineq` (`prelim.tex:317`). (In addition, passing from $2\lambda_k^2$ in `thm:rate:Ineq` to $C_\lambda^2 (\Gamma_{11} + \Gamma_{22}) / (k + h + 1)^2$ on `prelim.tex:324-325` drops the factor of $2$; using conditional orthogonality of the martingale-difference noise against the $\mathcal{F}_k$-measurable drift recovers the exact unit factor $1$ stated in `lem:rate:Ineq`.)
- **Compiling counterexample**: `Papers.arxiv_2401_12764.lem_rate_stepsizes_counterexample` (`Papers/arxiv_2401_12764/Errata.lean`) instantiates $L = \mu_F = \mu_G = 1$ on `EuclideanSpace ℝ (Fin 1)` with noiseless operators ($\Gamma_{11} = \Gamma_{22} = 0$), $C_\beta = 2$, $C_\alpha = 1024$, $C_\lambda = 786432$, and $h = 131072$, satisfying all conditions of `lem:rate:stepsizes` (`prelim.tex:308-310`) with exact equality, and initial iterate $s_0 = (e_0, 0, 0, 0)$ ($V_0 = 1$). Then $\lambda_0 = \frac{786432}{131073} > \frac{1}{4}$ and $\mathbb{E}[V_1] > 24 > \frac{h^2}{(h + 1)^2} \mathbb{E}[V_0]$.
- **Amended statements**: `Papers.arxiv_2401_12764.harmonic_stepSize_satisfies_rate_conditions` (`Papers/arxiv_2401_12764/ConvergenceRates.lean`) proves that imposing $4 C_\lambda \le h$ implies both $\lambda_k \le \frac{1}{4}$ for all $k \ge 0$ and the original lower bound `prelim.tex:310` (together with all inequalities of `thm:rate:stepsizes`), and `Papers.arxiv_2401_12764.expected_lyapunov_harmonic_rate` proves the exact unit-coefficient bound
  \[
  \mathbb{E}[V_{k+1}] \le \frac{h^2 \mathbb{E}[V_0]}{(k + h + 1)^2} + \frac{C_\lambda^2 (\Gamma_{11} + \Gamma_{22})}{k + h + 1}
  \]
  via `expected_lyapunov_succ_le_tight`.

---

### 3. Illustrative $2 \times 2$ Matrix $\mathbf{A}_{11}$ in Remark 2 (`remark:assumption`, `AccTSA.tex:87-90`)

- **Compiled source location (`arXiv:2401.12764v3`)**: Section 2.1, Remark 2 (`remark:assumption`, `AccTSA.tex:65-112`), specifically the $2 \times 2$ block matrix
  \[
  \mathbf{A}_{11} = \begin{bmatrix} -3.5 & -8.5 \\ 1 & 0 \end{bmatrix}
  \]
  on `AccTSA.tex:87-90`.
- **Note**: Remark 2 explains that coupled strong monotonicity (Assumption 2, `assump:sm`) does not imply strong monotonicity of the stacked operator $W = (F, G)$, and illustrates this with a $2 \times 2$ linear example. While the eigenvalues of $\mathbf{A}_{11}$ have negative real parts ($-1.75 \pm \frac{\sqrt{21.75}}{2} i$, so $\mathbf{A}_{11}$ is Hurwitz), its $(2, 2)$ entry is $0$, giving $v^\top \mathbf{A}_{11} v = 0$ at $v = (0, 1)^\top$. Consequently, neither $\mathbf{A}_{11}$ nor $-\mathbf{A}_{11}$ satisfies the inner-product definiteness inequality $\langle x - z, F(x, y) - F(z, y) \rangle \ge \mu_F \|x - z\|^2$ for all $x, z \in \mathbb{R}^2$ required by `assump:sm:F:ineq` (`AccTSA.tex:52`) (and `AccTSA.tex:69, 82` also contain minor block-subscript typos writing $\mathbf{A}_{12}$ in place of $\mathbf{A}_{21}$).
- **Compiling counterexample**: `Papers.arxiv_2401_12764.remark_assumption_matrix_not_definite` (`Papers/arxiv_2401_12764/Errata.lean`) verifies on `EuclideanSpace ℝ (Fin 2)` that for $v = e_1 = (0, 1)$, $\langle v, F(v, 0) - F(0, 0) \rangle = 0$, ruling out uniform strong monotonicity of both $F(\cdot, y)$ and $-F(\cdot, y)$.
- **Formalized statement**: The mathematical point of Remark 2 itself holds cleanly: `Papers.arxiv_2401_12764.exists_coupled_stronglyMonotone_not_jointly_monotone` (`Papers/arxiv_2401_12764/Examples.lean`) exhibits linear operators on `EuclideanSpace ℝ (Fin 1)` satisfying `IsCoupledRoot`, `IsCoupledLipschitz`, and `IsCoupledStronglyMonotone` whose stacked operator $W(x, y) = (F(x, y), G(x, y))$ on `WithLp 2 (E × E)` fails to be monotone (having strictly negative inner product $\langle z - 0, W(z) - W(0) \rangle < 0$), and `linear_coupled_root_schur` proves the Schur-complement root formula for general block operators $(\mathbf{A}_{11}, \mathbf{A}_{12}, \mathbf{A}_{21}, \mathbf{A}_{22})$.

## Source & Attribution

- **Title**: *Fast Nonlinear Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity*
- **Author(s)**: Thinh T. Doan
- **Copyright**: Copyright © 2024 Thinh T. Doan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12764 (`arXiv:2401.12764v3`, submitted 2024-01-23, updated 2024-03-22); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This directory formalizes the mathematical theory of Thinh T. Doan, *Fast Nonlinear Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity* (`arXiv:2401.12764v3`, updated 2024-03-22), inside `namespace Papers.arxiv_2401_12764` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper studies the coupled root-finding problem $F(x^\star, y^\star) = 0$, $G(x^\star, y^\star) = 0$ via a Ruppert–Polyak operator-averaging two-time-scale stochastic approximation recurrence:
\[
\begin{aligned}
f_{k+1} &= (1 - \lambda_k) f_k + \lambda_k (F(x_k, y_k) + \xi_k), & x_{k+1} &= x_k - \alpha_k f_k,\\
g_{k+1} &= (1 - \gamma_k) g_k + \gamma_k (G(x_k, y_k) + \psi_k), & y_{k+1} &= y_k - \beta_k g_k.
\end{aligned}
\]

- **Generality of state and noise carriers**: Whereas the source states the theory on $\mathbb{R}^d$ under i.i.d. noise, all core definitions and convergence theorems in `Defs.lean`, `OneStepBounds.lean`, and `ConvergenceRates.lean` are proved on an arbitrary complete real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`, specializing directly to `EuclideanSpace ℝ (Fin d)`) under general $L^2$ martingale-difference noise (`MeasureTheory.IsMartingaleDifference`).
- **Scope boundary**: Every mathematical definition, assumption, lemma, theorem, corollary, and mathematical remark in Sections 1–3 and the Appendix (`intro.tex`, `AccTSA.tex`, `results.tex`, `prelim.tex`, `appendix.tex`) is formalized. Section 1.2 (`motivating_applications.tex`) surveys motivating applications from the prior literature without proving new theorems, and Section 4 (`simulations.tex`) reports empirical reinforcement-learning numerical experiments (random finite MDP policy evaluation and online LQR simulation plots), which are outside the mathematical formalization scope.
- **Statement discrepancies**: Three minor statement discrepancies in `arXiv:2401.12764v3` (an omitted exponent $2$ on $\|\epsilon_k\|$ in Theorem 1, a step-size shift bound in Lemma 6 written with $C_\alpha$ instead of $4 C_\lambda$, and a zero diagonal entry in the $2 \times 2$ illustrative matrix $\mathbf{A}_{11}$ of Remark 2) are documented with compiling counterexamples and amended statements in `## Formalization Notes` and `Errata.lean`.

## Section-to-Module Mapping

| Compiled Source Section / Label | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`intro.tex:5-18`, `prob:FG`, `alg:xy`) | Coupled root problem and baseline two-time-scale reduction at $\lambda_k = \gamma_k = 1$ | `Defs.lean`: `IsCoupledRoot`, `fastTSAStep_one_one` |
| Section 2 (`AccTSA.tex:4-18`, `alg:x-accelerated`, `alg:y-accelerated`) | Operator-averaging two-time-scale SA recurrence | `Defs.lean`: `Iterate`, `fastTSAStep`, `fastTSAIter` |
| Section 2.1 (`AccTSA.tex:32-58`, `assump:smooth`, `assump:sm`) | Global Lipschitz zero-section assumption, coupled strong monotonicity, and uniqueness of $(x^\star, y^\star)$ | `Defs.lean`: `IsCoupledLipschitz`, `IsCoupledStronglyMonotone`, `eq_H_of_F_eq_zero`, `IsCoupledRoot.unique` |
| Section 2.1, Remark 2 (`AccTSA.tex:60-112`, `remark:assumption`) | Linear growth of $H$, Schur-complement solution of linear coupled systems, and non-monotonicity of stacked $W = (F, G)$ | `Examples.lean`: `norm_H_le_linear_growth`, `linear_coupled_root_schur`, `exists_coupled_stronglyMonotone_not_jointly_monotone` |
| Section 2.1 (`AccTSA.tex:113-124`, `assump:noise`) | Martingale-difference noise and conditional second-moment bounds $\Gamma_{11}, \Gamma_{22}$ | `ConvergenceRates.lean` (reusing `MeasureTheory.IsMartingaleDifference`) |
| Section 3 (`results.tex:4-23`, `alg:xyhat`, `step-sizes`, `prelim.tex:261-263`, `Lyapunov`) | Residual variables $(\Delta f_k, \Delta g_k, \hat{x}_k, \hat{y}_k)$, harmonic step sizes, and candidate Lyapunov function $V_k$ | `Defs.lean`: `deltaF`, `deltaG`, `xHat`, `yHat`, `lyapunov`, `harmonicStep`, `harmonicStep_eq_polyStepSize` |
| Section 3.1 & Appendix (`prelim.tex:7-211`, `appendix.tex:10-200`, Lemmas 1–5) | Single-step norm inequalities and one-step squared-norm drift bounds for $\Delta f_k, \Delta g_k, \hat{x}_k, \hat{y}_k$ | `OneStepBounds.lean`: `norm_bounds_inequalities`, `deltaF_sq_one_step_bound`, `deltaG_sq_one_step_bound`, `xHat_sq_one_step_bound`, `yHat_sq_one_step_bound` |
| Section 3.2, Theorem 1 (`prelim.tex:265-301`, `thm:rate`, `thm:rate:stepsizes`, `thm:rate:Ineq`) | Nonnegativity of damping coefficients $A_1, \dots, A_4$ and one-step conditional/expected Lyapunov contraction | `OneStepBounds.lean`: `stepSize_lyapunov_coeffs_nonneg`, `lyapunov_one_step_pointwise`; `ConvergenceRates.lean`: `condExp_lyapunov_succ_le`, `expected_lyapunov_succ_le`, `expected_lyapunov_succ_le_tight` |
| Section 3.2, Lemma 6 (`prelim.tex:304-335`, `lem:rate:stepsizes`, `lem:rate:Ineq`) & Section 3 MSE claims | Harmonic step-size verification, explicit $O(1/k)$ finite-time bound on $\mathbb{E}[V_{k+1}]$, and $O(1/k)$ MSE convergence of $(x_k, y_k)$ | `ConvergenceRates.lean`: `harmonic_stepSize_satisfies_rate_conditions`, `expected_lyapunov_harmonic_rate`, `expected_x_sub_star_sq_rate`, `expected_y_sub_star_sq_rate`, `tendsto_expected_mse_zero` |
| Joint intended-domain instantiation | Genuine 2D nonlinear coupled operators with infinite-horizon i.i.d. Rademacher noise on `Measure.infinitePi` | `Examples.lean`: `nonlinearH`, `nonlinearF`, `nonlinearG`, `nonlinearH_not_linear`, `nonlinear_iid_stochastic_instantiation` |
| Statement discrepancies | Compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)` | `Errata.lean`: `thm_rate_unsquared_noise_counterexample`, `lem_rate_stepsizes_counterexample`, `remark_assumption_matrix_not_definite` |
