# Fractional $\alpha$-Bernstein-Kantorovich Operators of Order $\beta$: A New Construction and Approximation Results

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jaspreet Kaur, Meenu Goyal, and Khursheed J. Ansari, *"Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new construction and approximation results"*, `arXiv:2409.17594v1` (`https://arxiv.org/abs/2409.17594`).

## Source & Attribution

- **Title**: *Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new construction and approximation results*
- **Author(s)**: Jaspreet Kaur, Meenu Goyal, Khursheed J. Ansari
- **Copyright**: Copyright © 2024 Jaspreet Kaur, Meenu Goyal, Khursheed J. Ansari (licensed under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17594 (`arXiv:2409.17594v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module & Theorem Map

| Paper Section (`arXiv:2409.17594v1`) | Lean 4 Module | Main Formalized Declarations (`namespace Papers.arxiv_2409_17594`) |
| :--- | :--- | :--- |
| **Section 1**: Gamma, Beta & Riemann–Liouville preliminaries (`main.tex:69-83`); $\alpha$-Bernstein basis $b_{n, k}^\alpha$ & operator $T_{n, \alpha}$ (Eqs. (1.2)–(1.3), `main.tex:50-58`, `main.tex:330`) | [`AlphaBernstein.lean`](Papers/arxiv_2409_17594/AlphaBernstein.lean) | `gamma_eq_integral_rpow_exp`, `complex_gamma_eq_integral`, `beta_integral_eq_gamma_mul_div`, `riemannLiouvilleIntegral_cell_eq`, `alphaBernsteinBasisPoly`, `alphaBernsteinBasis`, `alphaBernsteinBasis_eq_eq13`, `alphaBernsteinOp`, `alphaBernsteinOp_one`, `alphaBernsteinOp_id`, `alphaBernsteinOp_sq`, `tendsto_alphaBernsteinOp`, `sum_fourth_central_alphaBernsteinBasis_le` |
| **Section 1, Section 2 & Section 3**: Operators $K_n$ (Eq. (1.1), `main.tex:42-44`), $K_{n, \alpha}^\beta$ (Eq. (1.4), `main.tex:63-66`), $A_{n, \alpha}^\beta$ (Eq. (2.1), `main.tex:294-302`), $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$ (Eq. (3.1), `main.tex:340-345`), & Lemma 2 (`main.tex:346-356`) | [`KantorovichOperators.lean`](Papers/arxiv_2409_17594/KantorovichOperators.lean) | `bernsteinKantorovichOp`, `bernsteinKantorovichOp_eq_sum_cell_integral`, `fracAlphaBernsteinKantorovichOp`, `fracAlphaBernsteinKantorovichOp_one_one`, `fracAlphaBernsteinKantorovichOp_sq`, `fracAlphaBernsteinKantorovichOp_sq_deg_one`, `tendsto_fracAlphaBernsteinKantorovichOp`, `fracAlphaBernsteinKantorovichOp_centralMoment_four_le`, `affineScaleFactor`, `affineFracKantorovichOp`, `bivariateFracKantorovichOp`, `bivariateFracKantorovichOp_tensor`, `bivariateFracKantorovichOp_beta_one_one`, `bivariateFracKantorovichOp_all_one`, `bivariateFracKantorovichOp_all_one_tensor`, `bivariateFracKantorovichOp_one`, `bivariateFracKantorovichOp_coordX`, `bivariateFracKantorovichOp_coordY`, `bivariateFracKantorovichOp_coordX_sq`, `bivariateFracKantorovichOp_coordX_sq_deg_one`, `bivariateFracKantorovichOp_coordY_sq`, `bivariateFracKantorovichOp_coordY_sq_deg_one`, `bivariateDeltaSqX`, `bivariateDeltaSqY` |
| **Section 2 & Section 3**: Lemma 1 (`main.tex:313-319`), Theorem 1 (`main.tex:320-332`), Corollary 1 (`main.tex:333-335`); Theorem 2 (`main.tex:358-363`), Def. 4 & Thm. 3 (`main.tex:364-395`), Def. 5 & Thm. 4 (`main.tex:396-418`), Def. 6 & Thm. 6 (`main.tex:461-484`) | [`AffineAndConvergence.lean`](Papers/arxiv_2409_17594/AffineAndConvergence.lean) | `affineFracKantorovichOp_one`, `affineFracKantorovichOp_id`, `affineFracKantorovichOp_sq`, `affineFracKantorovichOp_sq_deg_one`, `affineFracKantorovichOp_affine`, `tendsto_affineFracKantorovichOp_Icc_two`, `tendsto_affineFracKantorovichOp_sq`, `tendsto_affineFracKantorovichOp_of_eqOn`, `tendsto_affineFracKantorovichOp_extendUnitInterval`, `tendsto_bivariateFracKantorovichOp`, `tendsto_bivariateFracKantorovichOp_diag`, `abs_bivariateFracKantorovichOp_sub_le_completeModulus`, `abs_bivariateFracKantorovichOp_sub_le_partialModulus`, `IsBivariateLipschitz`, `isBivariateLipschitz_const`, `isBivariateLipschitz_iff_exists_const`, `abs_bivariateFracKantorovichOp_sub_le_of_bivariateLipschitz`, `IsAdditiveBivariateLipschitz`, `isAdditiveBivariateLipschitz_affine`, `abs_bivariateFracKantorovichOp_sub_le_of_additiveBivariateLipschitz`, `additiveBivariateLipschitz_midpoint_witness` |
| **Section 3 & Section 4**: Theorem 5 (`main.tex:419-459`, Voronovskaya), Def. 7, Eq. (3.4) & Thm. 7 (`main.tex:485-551`), Theorem 8 (`main.tex:552-586`, product Voronovskaya), & Examples 1–3 (`main.tex:588-632`) | [`BivariateRates.lean`](Papers/arxiv_2409_17594/BivariateRates.lean) | `tendsto_bivariateFracKantorovichOp_voronovskaya`, `auxBivariateFracKantorovichOp`, `abs_auxBivariateFracKantorovichOp_sub_c2_le`, `abs_bivariateFracKantorovichOp_sub_le_peetreK2`, `bivariatePeetreK2Functional_le_omega2_add_min_norm`, `abs_bivariateFracKantorovichOp_sub_le_secondModulus_pure`, `abs_bivariateFracKantorovichOp_sub_le_thm7`, `abs_bivariateFracKantorovichOp_sub_le_thm7_norm`, `tendsto_bivariateFracKantorovichOp_mul_voronovskaya`, `example1_voronovskaya_and_rate`, `example1_green_voronovskaya_and_rate`, `example2_voronovskaya_and_rate`, `example2_step_thirty_lt_twenty`, `example3_voronovskaya_and_rate`, `example3_green_voronovskaya_and_rate`, `example2_midpoint_voronovskaya_pos` |
| **Source Discrepancies**: Formal counterexamples on shared carriers for Items 1–5 of `## Formalization Notes` | [`Counterexamples.lean`](Papers/arxiv_2409_17594/Counterexamples.lean) | `bernsteinKantorovichOp_literal_prefactor_fails_one`, `gamma_literal_exp_sub_one_not_integrable`, `affineScaleFactor_iff_moment_eq2`, `literal_affineScaleFactor_fails_moment_eq2`, `affineScaledArg_gt_one_at_top_cell`, `affineFracKantorovichOp_id_zero_ne_id`, `alphaBernsteinOp_sq_counterexample_deg_one`, `affineFracKantorovichOp_sq_counterexample_deg_one`, `bivariateFracKantorovichOp_coordX_sq_counterexample_deg_one`, `bivariateFracKantorovichOp_coordY_sq_counterexample_deg_one`, `theorem3_literal_unrooted_false`, `theorem4_literal_unrooted_false`, `not_isBivariateLipschitz_bivariateCoordX`, `additiveLipschitz_multiplicative_bound_false` |

## Formalization Notes

All counterexamples below are proved with `0` `sorry`s under standard Lean axioms on the shared paper carriers in [`Counterexamples.lean`](Papers/arxiv_2409_17594/Counterexamples.lean).

### 1. Section 1, Eq. (1.1) (`main.tex:42-43`) and Definition 1 (`main.tex:71`): Classical Kantorovich Prefactor and Gamma Integrand

- **Compiled source location**: `main.tex`, Section 1, Eq. (1.1) (`main.tex:42`, `main.tex:43`) and Definition 1 (`main.tex:71`).
- **Discrepancy**:
  1. In Eq. (1.1), `main.tex:42` writes cell limits $[k/n, (k+1)/n]$ instead of $[k/(n+1), (k+1)/(n+1)]$, and `main.tex:43` retains the $(n + 1)$ prefactor after changing variables to $\int_0^1 f(\frac{k + t}{n + 1})\,dt$, which evaluates to $2 \ne 1$ on $f = 1$ at $n = 1$ (whereas Eq. (1.4) on `main.tex:64` at $\alpha = \beta = 1$ omits the extra $(n + 1)$ prefactor and satisfies $K_n(1) = 1$).
  2. In Definition 1 (`main.tex:71`), the Euler Gamma integrand is printed as $t^{\beta - 1} e^{t - 1}$ instead of $t^{\beta - 1} e^{-t}$; at $\beta = 1$, $t^{1 - 1} e^{t - 1} = e^{t - 1} \ge 1$ on $[1, \infty)$ is non-integrable on $(0, \infty)$ and its Bochner integral equals $0 \ne 1 = \Gamma(1)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_17594.bernsteinKantorovichOp_literal_prefactor_fails_one`,
  - `Papers.arxiv_2409_17594.gamma_literal_exp_sub_one_not_integrable`.
- **Repaired statements**: `Papers.arxiv_2409_17594.bernsteinKantorovichOp`, `Papers.arxiv_2409_17594.bernsteinKantorovichOp_eq_sum_cell_integral`, `Papers.arxiv_2409_17594.gamma_eq_integral_rpow_exp`, and `Papers.arxiv_2409_17594.complex_gamma_eq_integral`.

### 2. Section 2, Eq. (2.1) (`main.tex:294-296`) and Lines 300–302 (`main.tex:300`, `main.tex:302`): Scaling Factor $a_{n, k}$ Formula, Degree $n \ge 1$, and $[0, 1]$ Domain Exit

- **Compiled source location**: `main.tex`, Section 2, Eq. (2.1) (`main.tex:294`, `main.tex:295`) and moment conditions (1)–(2) with solution (`main.tex:300`, `main.tex:302`).
- **Discrepancy**:
  1. Solving condition (2) on `main.tex:300`,
     $$\Gamma(\beta + 1) \int_0^1 \frac{(1 - t)^{\beta - 1}}{\Gamma(\beta)} a_{n, k} \frac{k + t}{n + 1}\,dt = \frac{k}{n},$$
     uniquely yields $a_{n, k} = \frac{k(n + 1)(\beta + 1)}{n [k(\beta + 1) + 1]}$ (consistent with the denominator $(n t (\beta + 1) + 1)^2$ in Lemma 1(3) on `main.tex:317`), where $n \in \mathbb{N} = \{1, 2, \dots\}$ (`main.tex:44`, `main.tex:51`; at $n = 0$ in $0$-based `ℕ`, $A_{0, 1}^1(e_1; 1) = 0 \ne 1$). On `main.tex:302`, the printed denominator reads $n[k(\beta) + 1]$ instead of $n[k(\beta + 1) + 1]$; at $n = 1, k = 1, \beta = 1$, the printed ratio equals $2$, giving first cell moment $\frac{3}{2} \ne 1$.
  2. With $a_{n, k} = \frac{k(n + 1)(\beta + 1)}{n [k(\beta + 1) + 1]}$, at the top index $k = n$ ($n \ge 1$, $\beta \in (0, 1]$) the sampled evaluation point satisfies
     $$a_{n, n} \frac{n + t}{n + 1} = \frac{(\beta + 1)(n + t)}{n(\beta + 1) + 1} > 1 \quad \text{for all } t \in \Bigl(\frac{1}{\beta + 1},\, 1\Bigr],$$
     while remaining inside $[0, 2]$ for all $0 \le k \le n$ and $t \in [0, 1]$. At $n = 1, k = 1, \beta = 1, t = \frac{3}{4}$, the evaluation point is $\frac{7}{6} > 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_17594.literal_affineScaleFactor_fails_moment_eq2`, `Papers.arxiv_2409_17594.affineScaleFactor_iff_moment_eq2`, and `Papers.arxiv_2409_17594.affineScaleFactor_satisfies_moment_eq2`.
  - `Papers.arxiv_2409_17594.affineScaledArg_gt_one_at_top_cell`, `Papers.arxiv_2409_17594.affineScaledArg_top_cell_witness`, and `Papers.arxiv_2409_17594.affineFracKantorovichOp_id_zero_ne_id`.
- **Repaired statements**: `Papers.arxiv_2409_17594.affineScaleFactor` uses $a_{n, k} = \frac{k(n + 1)(\beta + 1)}{n [k(\beta + 1) + 1]}$, and `Papers.arxiv_2409_17594.affineFracKantorovichOp` is typed as a positive linear operator `C(Set.Icc (0 : ℝ) 2, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)`, with uniform convergence to $f|_{[0, 1]}$ proved in `Papers.arxiv_2409_17594.tendsto_affineFracKantorovichOp_Icc_two`, for arbitrary continuous extensions of $f \in C([0, 1], \mathbb{R})$ in `Papers.arxiv_2409_17594.tendsto_affineFracKantorovichOp_of_eqOn`, and for clamped extensions in `Papers.arxiv_2409_17594.tendsto_affineFracKantorovichOp_extendUnitInterval`.

### 3. Section 2, Lemma 1(3) (`main.tex:317`) and Section 3, Lemma 2 (`main.tex:351`, `main.tex:353`): Degree Hypothesis $n \ge 2$ ($m \ge 2$) for Second Moments

- **Compiled source location**: `main.tex`, Section 1 (`main.tex:55`, `main.tex:58`), Section 2, Lemma 1(3) (`main.tex:317`), and Section 3, Lemma 2 (`main.tex:351`, `main.tex:353`).
- **Discrepancy**: At degree $n = 1$, the $\alpha$-Bernstein basis functions are defined on `main.tex:58` as $b_{1, 0}^\alpha(x) = 1 - x$ and $b_{1, 1}^\alpha(x) = x$, which do not depend on $\alpha$. Consequently $T_{1, \alpha}(e_2; x) = x$, whereas the general formula $x^2 + \frac{n + 2(1 - \alpha)}{n^2} x(1 - x)$ derived from Eq. (1.3) (`main.tex:55`, where $n \ge 2$ is explicitly required) evaluates at $n = 1$ to $x^2 + (3 - 2\alpha) x(1 - x)$, differing from $x$ whenever $\alpha \ne 1$ and $x \in (0, 1)$. For $n = m = 1$, $\alpha_1 = \alpha_2 = 0$, $\beta_1 = \beta_2 = 1$, and $(x, y) = (\frac{1}{2}, \frac{1}{2})$:
  - $A_{1, 0}^1(e_2; \frac{1}{2}) = \frac{14}{27}$, while the expression on `main.tex:317` evaluates to $\frac{55}{54}$.
  - $K_{1, 1, 0, 0}^{1, 1}(e_{20}; \frac{1}{2}, \frac{1}{2}) = K_{1, 1, 0, 0}^{1, 1}(e_{02}; \frac{1}{2}, \frac{1}{2}) = \frac{1}{3}$, while the expressions on `main.tex:351` and `main.tex:353` evaluate to $\frac{11}{24}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_17594.alphaBernsteinOp_sq_counterexample_deg_one`,
  - `Papers.arxiv_2409_17594.affineFracKantorovichOp_sq_counterexample_deg_one`,
  - `Papers.arxiv_2409_17594.bivariateFracKantorovichOp_coordX_sq_counterexample_deg_one`,
  - `Papers.arxiv_2409_17594.bivariateFracKantorovichOp_coordY_sq_counterexample_deg_one`.
- **Repaired statements**: The $n \ge 2$ ($m \ge 2$) second-moment identities are proved in `Papers.arxiv_2409_17594.alphaBernsteinOp_sq`, `Papers.arxiv_2409_17594.fracAlphaBernsteinKantorovichOp_sq`, `Papers.arxiv_2409_17594.affineFracKantorovichOp_sq`, `Papers.arxiv_2409_17594.bivariateFracKantorovichOp_coordX_sq`, and `Papers.arxiv_2409_17594.bivariateFracKantorovichOp_coordY_sq`, while the exact degree-$1$ identities are proved in `Papers.arxiv_2409_17594.alphaBernsteinOp_sq_deg_one_eq_id`, `Papers.arxiv_2409_17594.fracAlphaBernsteinKantorovichOp_sq_deg_one`, `Papers.arxiv_2409_17594.affineFracKantorovichOp_sq_deg_one`, `Papers.arxiv_2409_17594.bivariateFracKantorovichOp_coordX_sq_deg_one`, and `Papers.arxiv_2409_17594.bivariateFracKantorovichOp_coordY_sq_deg_one`.

### 4. Section 3, Theorem 3 (`main.tex:374`) and Theorem 4 (`main.tex:406`): Square Roots in First-Order Modulus Arguments

- **Compiled source location**: `main.tex`, Section 3, Theorem 3 (`main.tex:374`, `main.tex:391`, `main.tex:394`) and Theorem 4 (`main.tex:406`, `main.tex:417`).
- **Discrepancy**: In the proof of Theorem 3, Cauchy–Schwarz gives $K(|t - x|; x, y) \le \sqrt{\delta_{n, \alpha_1, \beta_1}^2(x)}$ on `main.tex:386`, `main.tex:387`, but `main.tex:391` drops the square root in the numerator and `main.tex:394` chooses $\delta_1 = \delta_{n, \alpha_1, \beta_1}^2(x)$ rather than $\sqrt{\delta_{n, \alpha_1, \beta_1}^2(x)}$; similarly, `main.tex:415` retains the square root in the numerator while `main.tex:417` substitutes $\delta_1 = \delta_{n, \alpha_1, \beta_1}^2(x)$ into Theorem 4 (`main.tex:406`). For $f(t, s) = t$ on $I^2$ at $(x, y) = (0, 0)$ with $n = m = 10$ and $\alpha_1 = \alpha_2 = \beta_1 = \beta_2 = 1$:
  - $|K_{10, 10, 1, 1}^{1, 1}(f; 0, 0) - f(0, 0)| = \frac{1}{22}$,
  - $\delta_{10, 1, 1}^2(0) = \frac{1}{363}$ and $\omega(f; \delta_1, \delta_2) \le \delta_1$, $\omega^1(f; \delta_1) \le \delta_1$, $\omega^2(f; \delta_2) = 0$,
  - so the unrooted right-hand sides satisfy $4\,\omega(f; \frac{1}{363}, \frac{1}{363}) \le \frac{4}{363} < \frac{1}{22}$ and $2[\omega^1(f; \frac{1}{363}) + \omega^2(f; \frac{1}{363})] \le \frac{2}{363} < \frac{1}{22}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_17594.theorem3_literal_unrooted_false`,
  - `Papers.arxiv_2409_17594.theorem4_literal_unrooted_false`.
- **Repaired statements**: Choosing $\delta_1 = \sqrt{\delta_{n, \alpha_1, \beta_1}^2(x)}$ and $\delta_2 = \sqrt{\delta_{m, \alpha_2, \beta_2}^2(y)}$ yields the bounds proved in `Papers.arxiv_2409_17594.abs_bivariateFracKantorovichOp_sub_le_completeModulus` and `Papers.arxiv_2409_17594.abs_bivariateFracKantorovichOp_sub_le_partialModulus`.

### 5. Section 3, Definition 6 (`main.tex:463`) and Theorem 6 (`main.tex:468`): Multiplicative vs. Additive Bivariate Lipschitz Class

- **Compiled source location**: `main.tex`, Section 3, Definition 6 (`main.tex:463`) and Theorem 6 (`main.tex:468`).
- **Discrepancy**: Definition 6 (`main.tex:463`) defines $\mathrm{Lip}_M(\gamma_1, \gamma_2)$ via the multiplicative bound $|f(t, s) - f(x, y)| \le M |t - x|^{\gamma_1} |s - y|^{\gamma_2}$ for $\gamma_1, \gamma_2 \in (0, 1]$ and $M > 0$. Setting $s = y$ and then $t = x$ shows that for $\gamma_1, \gamma_2 > 0$ and $M \ge 0$, a function on $I^2$ belongs to this multiplicative class if and only if it is constant (in particular, $e_{10}(t, s) = t$ is excluded for all $\gamma_1, \gamma_2 > 0$). Moreover, for the standard non-degenerate additive Hölder–Lipschitz class $|f(t, s) - f(x, y)| \le M (|t - x|^{\gamma_1} + |s - y|^{\gamma_2})$, the multiplicative right-hand side $M [\delta_n^2(x)]^{\gamma_1 / 2} [\delta_m^2(y)]^{\gamma_2 / 2}$ on `main.tex:468` fails on $f = e_{10}$ at $n = m = 10$, $\alpha_i = \beta_i = 1$, $(x, y) = (0, 0)$ ($\frac{1}{363} < \frac{1}{22}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2409_17594.isBivariateLipschitz_iff_exists_const`,
  - `Papers.arxiv_2409_17594.not_isBivariateLipschitz_bivariateCoordX`,
  - `Papers.arxiv_2409_17594.additiveLipschitz_multiplicative_bound_false`.
- **Repaired statements**: Both the literal Definition 6 / Theorem 6 (`Papers.arxiv_2409_17594.IsBivariateLipschitz`, `Papers.arxiv_2409_17594.abs_bivariateFracKantorovichOp_sub_le_of_bivariateLipschitz`) and the non-degenerate additive bivariate Hölder–Lipschitz class and rate $M([\delta_n^2(x)]^{\gamma_1/2} + [\delta_m^2(y)]^{\gamma_2/2})$ (`Papers.arxiv_2409_17594.IsAdditiveBivariateLipschitz`, `Papers.arxiv_2409_17594.abs_bivariateFracKantorovichOp_sub_le_of_additiveBivariateLipschitz`) are formalized.
