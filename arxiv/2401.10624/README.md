# Proximal Gradient Methods with Inexact Oracle of Degree `q` for Composite Optimization

## Formalization Notes

Read against `sn-article.tex` (`arXiv:2401.10624v1`, Yassine Nabou, François Glineur, and Ion Necoara, *Proximal gradient methods with inexact oracle of degree $q$ for composite optimization*).

---

### 1. Missing factor of `2` in `L(δ)` for weakly smooth objectives (Section 3, Example 4, lines 262 and 281)

- **Source location**: `sn-article.tex`, Section 3, Example 4, lines 262 and 281 (`arXiv:2401.10624v1`).
- **Note**: In the weighted arithmetic-geometric mean derivation on line 281, substituting $\lambda = \frac{1 + \nu - q}{2 - q}$ into
  $$L(\delta) = 2\lambda \left(\frac{H_\nu}{1 + \nu}\right)^{\frac{1}{\lambda}} \left(\frac{1 - \lambda}{\delta}\right)^{\frac{1}{\lambda} - 1}$$
  drops the leading factor of $2$ in the product $2\lambda$, printing
  $$L_{\mathrm{printed}}(\delta) = \frac{1 + \nu - q}{2 - q} \left(\frac{H_\nu}{1 + \nu}\right)^{\frac{2 - q}{1 + \nu - q}} \left(\frac{1 - \nu}{\delta(2 - q)}\right)^{\frac{1 - \nu}{1 + \nu - q}}$$
  instead of
  $$L(\delta) = \frac{2(1 + \nu - q)}{2 - q} \left(\frac{H_\nu}{1 + \nu}\right)^{\frac{2 - q}{1 + \nu - q}} \left(\frac{1 - \nu}{\delta(2 - q)}\right)^{\frac{1 - \nu}{1 + \nu - q}}.$$
- **Counterexample**: Formalized in `Papers.arxiv_2401_10624.not_isInexactOracleOfDegree_paperHolderOracleLip_counterexample` (`Papers/arxiv_2401_10624/Examples.lean`). On `EuclideanSpace ℝ (Fin 1)` with $F(x) = \max(x_0, 0)^{3/2}$, $h = 0$, $\nu = 1/2$, $H_\nu = 3/2$, $q = 0$, and $\delta = 1/4$, the function $F$ is convex, $C^1$, and globally $(1/2, 3/2)$-Hölder smooth, and $L_{\mathrm{printed}}(1/4) = 3/4$. At $y = 0$ and $x = e_0$, Definition 2 requires $1 \le \frac{3}{8} + \frac{1}{4} = \frac{5}{8}$, which fails.
- **Formalized statement**: Using the exact value $L(\delta) = 2 L_{\mathrm{printed}}(\delta)$ (`Papers.arxiv_2401_10624.holderOracleLip`, giving $L(1/4) = 3/2$ in the example above), `Papers.arxiv_2401_10624.isInexactOracleOfDegree_of_hasHolderGradOn` and `Papers.arxiv_2401_10624.isConvexInexactOracleOfDegree_of_hasHolderGradOn` prove that $\nabla F$ (and any limiting-subdifferential selection in `isInexactOracleOfDegree_of_holder_innerLimitingSubdiff`) is a valid $(\delta, L(\delta))$-oracle of degree $q$.

---

### 2. Omitted factor of `1 / 2` on the left-hand sum of Theorem 1 (Section 4.1, Theorem 1, Eq. (10), lines 351–353, and Section 4.2, Remark 7, lines 712–714)

- **Source location**: `sn-article.tex`, Section 4.1, Theorem 1 (Eq. (10)), lines 351–353, and Section 4.2, Remark 7, lines 712–714 (`arXiv:2401.10624v1`).
- **Note**: The proof of Theorem 1 (lines 374–376) correctly derives
  $$\sum_{j=0}^{k} \frac{\alpha_j}{2} \|g_j + p_{j+1}\|^2 \le f(x_0) - f_\infty + \frac{\sum_{j=0}^{k} (2 - q)\delta_j^{\frac{2}{2 - q}}}{2\rho^{\frac{q}{2 - q}}},$$
  whereas the displayed theorem statement in Eq. (10) (and its inexact zeroth-order counterpart in Remark 7, line 713) omits the factor $1/2$ on the left-hand side, writing $\sum_{j=0}^k \alpha_j \|g_j + p_{j+1}\|^2$ without multiplying the right-hand side by $2$.
- **Counterexample**: Formalized in `Papers.arxiv_2401_10624.not_unhalved_sum_ipgm_gradMapping_sq_le_counterexample` (`Papers/arxiv_2401_10624/NonconvexConvergence.lean`). On `EuclideanSpace ℝ (Fin 1)` with $F(x) = \frac{1}{2}\|x\|^2$, $h = 0$, $f_\infty = 0$, $q = 0$, $\delta_j = 0$, $L_j = 1$, $\rho = 1$, $\alpha_j = 1$, exact gradient $g_j(x) = x$, $x_0 = e_0$, and $k = 0$, the unique limiting subgradient is $p_1 = 0$, so the un-halved left-hand side equals $1$ while the right-hand side equals $1/2$.
- **Formalized statement**: Formalized in `Papers.arxiv_2401_10624.sum_half_mul_norm_ipgm_gradMapping_sq_le` (with $\alpha_j / 2$ on the left-hand side) and `Papers.arxiv_2401_10624.sum_mul_norm_ipgm_gradMapping_sq_le` (with $\alpha_j$ on the left-hand side and $2(f(x_0) - f_\infty) + \rho^{-q/(2-q)} \sum_{j=0}^k (2 - q)\delta_j^{2/(2-q)}$ on the right-hand side), as well as `sum_half_mul_norm_ipgm_gradMapping_sq_le_of_zerothInexact` for Remark 7.

---

### 3. Omitted factor of `q` in the middle numerator of Corollary 1, Item 2 (Section 4.1, Corollary 1, lines 457–461 and 472–476)

- **Source location**: `sn-article.tex`, Section 4.1, Corollary 1, Item 2, lines 457–461 and 472–476 (`arXiv:2401.10624v1`).
- **Note**: In the proof of Corollary 1 (line 469), the second term of the right-hand side is $\frac{2q\rho\Delta_0}{k+1}$. Substituting the optimal choice $\rho = \frac{L^{\frac{2-q}{2}}\delta}{(2\Delta_0)^{\frac{2-q}{2}}}(k+1)^{\frac{2-q}{2}}$ yields $\frac{q L^{\frac{2-q}{2}}(2\Delta_0)^{\frac{q}{2}}\delta}{(k+1)^{\frac{q}{2}}}$, whereas lines 460 and 474 omit the leading factor $q$, printing $L^{\frac{2-q}{2}}(2\Delta_0)^{\frac{q}{2}}\delta + (2 - q)\delta L^{1 - \frac{q}{2}}(2\Delta_0)^{\frac{q}{2}}$ in the numerator.
- **Counterexample**: Formalized in `Papers.arxiv_2401_10624.not_minIpgmGradMappingSq_le_paper_col1_item2_counterexample` (`Papers/arxiv_2401_10624/NonconvexConvergence.lean`). On `EuclideanSpace ℝ (Fin 1)` with $F(x) = \frac{1}{2} - \frac{18711}{10000} x_0 + \frac{1}{2} x_0^2 + \max(x_0, 0)^{3/2}$, $h = 0$, $f_\infty = 0$, $x_0 = 0$, $q = 3/2$, $L = 1$, $\delta = 1$, exact gradient $g_j(x) = \nabla F(x)$, and $k = 0$, all hypotheses hold ($F(x) \ge 0$, $\Delta_0 = 1/2$, and $F$ admits a $(1, 1)$-oracle of degree $3/2$), while $\min_{j=0} \|g_j + p_{j+1}\|^2 = (18711/10000)^2 = 3.50101521 > 13/4 = 3.25$, exceeding the printed expression without the factor $q$.
- **Formalized statement**: Formalized in `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho_expanded` (with numerator $q L^{\frac{2-q}{2}}(2\Delta_0)^{\frac{q}{2}}\delta + (2 - q)\delta L^{1 - \frac{q}{2}}(2\Delta_0)^{\frac{q}{2}}$) and `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_const_step_opt_rho` (simplified to $2 L^{\frac{2-q}{2}}(2\Delta_0)^{\frac{q}{2}}\delta$).

---

### 4. Transposed convex-combination weights and implicit `A_k` weight in Algorithm 3 (Section 4.2, Algorithm 3, Steps 4 and 6)

- **Source location**: `sn-article.tex`, Section 4.2, Algorithm 3 (Fast inexact proximal gradient method), Step 4 (line 669) and Step 6 (line 671), and Corollary 3 (Eq. (16)) (`arXiv:2401.10624v1`).
- **Note**:
  - In Step 6, with $\tau_k = \frac{\theta_{k+1}}{A_{k+1} L_{k+1}} = \frac{2}{k + 3}$ (for Nesterov weights $\theta_k = \frac{k + 1}{2}$), the algorithm prints
    $$x_{k+1} = \tau_k y_k + (1 - \tau_k) z_k,$$
    transposing the weights on $y_k$ and $z_k$ relative to the standard Nesterov estimate-sequence update
    $$x_{k+1} = (1 - \tau_k) y_k + \tau_k z_k.$$
    Under the transposed update, the inertia weight $1 - \tau_k = \frac{k + 1}{k + 3} \to 1$ is placed on the dual-averaging point $z_k$ rather than on the proximal-gradient iterate $y_k$.
  - In Step 4, the printed dual-averaging subproblem $\arg\min_x \frac{1}{2}\|x - x_0\|^2 + \sum_{i=0}^k \frac{\theta_i}{L_i} \langle g_{\delta_k, L_k, q}(x_i), x - x_i \rangle + h(x)$ implicitly groups $h(x)$ inside the weighted sum $\sum_{i=0}^k \frac{\theta_i}{L_i}\bigl(\langle g_{\delta_i, L_i, q}(x_i), x - x_i \rangle + h(x)\bigr)$, giving $h(x)$ the cumulative weight $A_k = \sum_{i=0}^k \frac{\theta_i}{L_i}$ as in Nesterov's estimate-sequence analysis.
- **Counterexample**: Formalized in `Papers.arxiv_2401_10624.not_compositeObj_fipgmY_sub_le_paper_algo2_counterexample` (`Papers/arxiv_2401_10624/ConvexConvergence.lean`). On `EuclideanSpace ℝ (Fin 1)` with $F(x) = \frac{1}{2}\|x\|^2$, $h = 0$, $g(x) = x$, $L = 1$, $\delta = 0$, $q = 1$, $\rho = 1/10$, $x_0 = e_0$, and $x^* = 0$ ($R = 1$), all hypotheses of Corollary 3 hold, yet at $k = 13$ the transposed Step 6 update gives $y_{13} \approx 0.254$ (with $y_{13} > 1/4$) and hence $f(y_{13}) - f^* = \frac{1}{2} y_{13}^2 \approx 0.0323 > \frac{1}{32} = 0.03125$, whereas the right-hand side of Corollary 3 (Eq. (16)) evaluates to $\frac{4(1 + 1/10) \cdot 1^2}{14 \cdot 15} = \frac{44}{2100} = \frac{11}{525} \approx 0.02095$.
- **Formalized statement**: Under the standard convex combination $x_{k+1} = (1 - \tau_k) y_k + \tau_k z_k$ and cumulative weight $A_k$ on $h(x)$ (`Papers.arxiv_2401_10624.fipgmRepairedState`), `Papers.arxiv_2401_10624.compositeObj_fipgmRepairedY_sub_le` and `Papers.arxiv_2401_10624.compositeObj_fipgmRepairedY_sub_le_opt_rho` prove the accelerated $O(k^{-2} + \delta k^{1 - 3q/2})$ convergence bounds of Corollary 3 (Eq. (16)).

---

### 5. Leading constant in Remark 4 for degree `q = 0` (Section 4.1, Remark 4)

- **Source location**: `sn-article.tex`, Section 4.1, Remark 4 (`arXiv:2401.10624v1`).
- **Note**: Substituting $q = 0$, $L = L_F$, and $\delta = 2D\Delta$ into Corollary 1, Item 1 yields $\min_{j=0:k} \|g_j + p_{j+1}\|^2 \le \frac{2 L_F \Delta_0}{k + 1} + 4 D L_F \Delta$ (since $2(q+1) = 2$ at $q = 0$), whereas Remark 4 prints $\frac{4 L_F \Delta_0}{k + 1} + 4 D L_F \Delta$ (carrying over the $q = 1$ leading factor of $4$; the printed inequality remains a valid upper bound since $2 \le 4$, and on a domain of diameter $D$ the tighter $\delta = D\Delta$ yields $2 D L_F \Delta$ in the second term).
- **Formalized statement**: Formalized in `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_approx_grad_degree_zero_diam` (`Papers/arxiv_2401_10624/StationarityAndRates.lean`).

---

### 6. Exponents on `C_3` in the optimal-`δ` Hölder nonconvex rate (Section 4.1, between Remarks 5 and 6)

- **Source location**: `sn-article.tex`, Section 4.1, optimal-$\delta$ derivation for Example 4 (`arXiv:2401.10624v1`).
- **Note**: Substituting $\delta = C_3 (k + 1)^{-\frac{1 + \nu - q}{1 + \nu}}$ into $\frac{C_1}{k + 1} \delta^{-\frac{1 - \nu}{1 + \nu - q}} + C_2 \delta^{\frac{2\nu}{1 + \nu - q}}$ yields
  $$\frac{C_1 C_3^{-\frac{1 - \nu}{1 + \nu - q}} + C_2 C_3^{\frac{2\nu}{1 + \nu - q}}}{(k + 1)^{\frac{2\nu}{1 + \nu}}},$$
  whereas the displayed simplification omits the exponents on $C_3$, writing $\frac{C_3(C_1 + C_2)}{(k + 1)^{\frac{2\nu}{1 + \nu}}}$. The asymptotic rate $\mathcal{O}\bigl((k + 1)^{-\frac{2\nu}{1 + \nu}}\bigr)$ is unaffected.
- **Formalized statement**: Formalized with the exact exponents on $C_3$ in `Papers.arxiv_2401_10624.minIpgmGradMappingSq_le_holder_opt_delta` (`Papers/arxiv_2401_10624/StationarityAndRates.lean`).

---

### 7. Factor of `2` in the gradient Lipschitz constant of the Section 5 log-quadratic objective (Section 5, Eq. (17))

- **Source location**: `sn-article.tex`, Section 5, Eq. (17) (`arXiv:2401.10624v1`).
- **Note**: For $F(x) = \sum_{i=1}^N \log\bigl((a_i^T x - b_i)^2 + 1\bigr)$, the scalar profile $\phi(t) = \log(t^2 + 1)$ satisfies $\phi''(t) = \frac{2(1 - t^2)}{(t^2 + 1)^2}$ with $\sup_{t \in \mathbb{R}} |\phi''(t)| = \phi''(0) = 2$. Consequently, the tight gradient Lipschitz constant bound is $L_F = 2 \sum_{i=1}^N \|a_i\|^2$ rather than $\sum_{i=1}^N \|a_i\|^2$ as stated in Section 5.
- **Formalized statement**: Formalized with the exact constant $2 \sum_{i=1}^N \|a_i\|^2$ for `Papers.arxiv_2401_10624.imageRestorationLogObj` in `Papers/arxiv_2401_10624/StationarityAndRates.lean`.

## Source & Attribution

- **Title**: *Proximal gradient methods with inexact oracle of degree q for composite optimization*
- **Author(s)**: Yassine Nabou, François Glineur, Ion Necoara
- **Copyright**: Copyright © 2024 Yassine Nabou, François Glineur, Ion Necoara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10624 (`arXiv:2401.10624v1`); Optimization Letters, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers the theoretical definitions, oracle examples, nonconvex convergence analysis, stationarity guarantees, and convex/accelerated convergence analysis of `arXiv:2401.10624v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), working directly on a real Hilbert space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) and modeling the composite objective $f(x) = F(x) + h(x)$ via `TauCeti.erealCompositeObj` and `TauCeti.compositeObj`.

- **Formalized**: All mathematical definitions (Definitions 1–3), concrete oracle constructions (Examples 1–4 and Remarks 1–3), Inexact Proximal Gradient Method (`I-PGM`, Algorithm 1), nonconvex convergence theorems and complexity corollaries (Theorems 1–3, Corollary 1, Remarks 4–7, and the adaptive doubling scheme of Algorithm 2 when $f_\infty$ is unknown), convex convergence analysis (`I-PGM` Cesàro-averaged rates in Corollary 2, Fast Inexact Proximal Gradient Method `FI-PGM` in Algorithm 3, and accelerated convergence rates in Corollary 3), and the analytical properties of the Section 5 nonconvex image-restoration objective.
- **Omitted**: Empirical runtime plots and numerical experiments from Section 5 (`Figures 1(a)–(d)`).

---

## Module Map

| Source section (`sn-article.tex`, `arXiv:2401.10624v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1–2 (Eq. (1), Definition 1, Eq. (3), Eq. (4)) | `Papers/arxiv_2401_10624/Preliminaries.lean` | Subdifferential coincidence on convex epigraphs, composite Fréchet/limiting subgradient rules, two-sided quadratic smoothness bound (`abs_sub_add_inner_le_div_norm_sq`), and weighted AM–GM inequality (`inexactOracle_rpow_le_quad_add`). |
| Section 3 (Definition 2, Eq. (5)), Section 4 (Algorithm 1, Eq. (9)), Section 4.2 (Definition 3, Eq. (13)) | `Papers/arxiv_2401_10624/Defs.lean` | `IsInexactOracleOfDegree`, `IsConvexInexactOracleOfDegree`, `ipgmIter`, `ipgmSubgrad`, proximal optimality inclusion (`ipgmSubgrad_mem_subdifferential`), and non-vacuity/sharpness witnesses. |
| Section 3 (Examples 1–4, Remarks 1–3) & Section 5 (Eq. (17) bounded-norm interpolation) | `Papers/arxiv_2401_10624/Examples.lean` | Approximate and mini-batch gradient oracles (`isInexactOracleOfDegree_of_approx_grad`, `isInexactOracleOfDegree_mean_miniBatchGrad`), bounded-diameter/norm degree reduction (`of_degree_one_on_diam_le`, `of_degree_one_on_norm_le`), shifted-point oracles (`isInexactOracleOfDegree_of_shifted_grad`), Danskin max-type oracles (`isInexactOracleOfDegree_danskinMaxObj`), Hölder-smooth oracles (`holderOracleLip`, `isInexactOracleOfDegree_of_hasHolderGradOn`, `isInexactOracleOfDegree_of_holder_innerLimitingSubdiff`), and automatic differentiability for $\nu > 0$. |
| Section 4.1 (Theorem 1, Theorem 2, Corollary 1, Algorithm 2) & Section 4.2 (Remark 7) | `Papers/arxiv_2401_10624/NonconvexConvergence.lean` | One-step descent (`compositeObj_ipgmIter_succ_le`), telescoping gradient-mapping bounds (`sum_half_mul_norm_ipgm_gradMapping_sq_le`), polynomial-decay rates (`minIpgmGradMappingSq_le_poly_rate`), constant-stepsize rates (`minIpgmGradMappingSq_le_const_step_rho_eq_L`, `minIpgmGradMappingSq_le_const_step_opt_rho`), adaptive doubling (`exists_pow_two_mul_eps_ge_sub_inf`, `adaptiveDelta_le_add_min_sub_inf`), and zeroth-order inexactness (`IsZerothInexactOracleOfDegree`). |
| Section 4.1 (Remark 4, Remark 6, Theorem 3) & Section 5 (Eq. (17)) | `Papers/arxiv_2401_10624/StationarityAndRates.lean` | Degree `q = 1` vs. `q = 0` rate comparison (`minIpgmGradMappingSq_le_approx_grad_degree_one`, `minIpgmGradMappingSq_le_approx_grad_degree_zero_diam`), optimal-`δ` Hölder nonconvex rate (`minIpgmGradMappingSq_le_holder_opt_delta`), limiting-subdifferential stationarity bounds (`infDist_zero_innerLimitingSubdiff_le_of_approx_grad`, `infDist_zero_innerLimitingSubdiff_le_of_holder_frechet`), and smoothness of the Section 5 log-quadratic image-restoration objective (`imageRestorationLogObj`). |
| Section 4.2 (Corollary 2, Algorithm 3, Corollary 3) | `Papers/arxiv_2401_10624/ConvexConvergence.lean` | Cesàro-averaged `I-PGM` rates (`compositeObj_ipgmAvgIter_sub_le`, `compositeObj_ipgmAvgIter_sub_le_opt_rho`), `FI-PGM` recurrences and subproblem optimality (`fipgmRepairedState`, `fipgmRepairedZ_isMinOn`), and accelerated rates (`compositeObj_fipgmRepairedY_sub_le`, `compositeObj_fipgmRepairedY_sub_le_opt_rho`). |
| Top-level re-export | `Papers/arxiv_2401_10624.lean` | Re-exports all six submodules under `namespace Papers.arxiv_2401_10624`. |

---
