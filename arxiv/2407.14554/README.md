# Distributions of Product and Quotient of Two Independent $\hat{I}$-Function Variates (`arXiv:2407.14554v1`)

Lean 4 formalization of Vilma D'Souza, Shantha Kumari Kurumujji, and Arjun K. Rathie, *"On the Distributions of Product and Quotient of two Independent $\hat{I}$-function variates"*, `arXiv:2407.14554v1` (`math.CA`, 2024).

## Formalization Notes

All line numbers and equation labels below refer to `main.tex` in `arXiv:2407.14554v1` (Vilma D'Souza, Shantha Kumari Kurumujji, Arjun K. Rathie, *"On the Distributions of Product and Quotient of two Independent $\hat{I}$-function variates"*, 2024). Each item is paired with a machine-checked counterexample in [`Counterexamples.lean`](Papers/arxiv_2407_14554/Counterexamples.lean) and a sharp amended statement in [`MellinTransform.lean`](Papers/arxiv_2407_14554/MellinTransform.lean).

---

### 1. Missing Minus Sign in $\theta(-s/\sigma)$ in the Mellin Transform of $\hat{I}(z x^\sigma)$

- **Source location (`arXiv:2407.14554v1`)**: `main.tex`, Section 2, lines 133, 137, and 143 (equations `(15)`–`(17)`).
- **Note**: Starting from the Mellin–Barnes representation (equation `(14)`, line 129),
  $$\hat{I}(z x^\sigma) = \frac{1}{2\pi i} \int_{\mathcal{L}} \theta(u) (z x^\sigma)^{-u}\,du,$$
  making the substitution $t = -\sigma u$ so that $(z x^\sigma)^{-u} = x^t z^{t/\sigma}$ yields the inverse Mellin integral
  $$\hat{I}(z x^\sigma) = \frac{1}{2\pi i} \int_{\mathcal{L}} x^{-s} \frac{\theta(-s/\sigma)}{\sigma z^{s/\sigma}}\,ds,$$
  so $\mathcal{M}\{\hat{I}(z x^\sigma)\}(s) = \theta(-s/\sigma) / (\sigma z^{s/\sigma})$. Equations `(15)`–`(17)` in `main.tex` (lines 133, 137, 143) omit the minus sign inside $\theta$, writing $\theta(s/\sigma) / (\sigma z^{s/\sigma})$ (with $\Gamma(b_j - f_j s/\sigma)$ and $\Gamma(1 - a_j + e_j s/\sigma)$ in line 143 rather than $\Gamma(b_j + f_j s/\sigma)$ and $\Gamma(1 - a_j - e_j s/\sigma)$). Note that Section 3 (line 195) and Section 4 (equations `(30)`–`(31)`, lines 258 and 263) use the sign-consistent shifted kernel evaluation when deriving Theorem 1 and Theorem 2.
- **Counterexample**: [`erratum1_counterexample`](Papers/arxiv_2407_14554/Counterexamples.lean) instantiates the standard Exponential parameter bundle `expParams` ($(p, q, m, n) = (0, 1, 1, 0)$, $(b_1, f_1, B_1) = (0, 1, 1)$, so $\hat{I}(u) = e^{-u}$) with $\sigma = 1$, $z = 1$, and $s = 1/2$. The true Mellin transform $\int_0^\infty x^{-1/2} e^{-x}\,dx$ equals $\Gamma(1/2)$, whereas the expression $\theta(s/\sigma)/(\sigma z^{s/\sigma})$ evaluates to $\Gamma(-1/2) = -2\,\Gamma(1/2) \ne \Gamma(1/2)$.
- **Formalized statement**: [`hasMellin_hatIFunction_rpow`](Papers/arxiv_2407_14554/MellinTransform.lean) and [`mellin_hatIFunction_rpow`](Papers/arxiv_2407_14554/MellinTransform.lean) establish
  $$\mathcal{M}\{x \mapsto \hat{I}(z x^\sigma)\}(s) = \frac{\theta(-s/\sigma)}{\sigma z^{s/\sigma}}.$$

---

### 2. Reversed Upper Convergence-Strip Inequality in Sections 2 and 3

- **Source location (`arXiv:2407.14554v1`)**: `main.tex`, Section 2, line 148, and Section 3, line 213.
- **Note**: As stated in Section 1 (lines 94–96), $\hat{I}(u) = O(u^c)$ as $u \to 0^+$ with $c = \min_{1 \le j \le m} \mathrm{Re}(b_j/f_j)$ and $\hat{I}(u) = O(u^d)$ as $u \to +\infty$ with $d = \max_{1 \le j \le n} \mathrm{Re}((a_j - 1)/e_j)$. Consequently, $x^{s-1} \hat{I}(z x^\sigma)$ is integrable at $x \to +\infty$ when $\mathrm{Re}(s) + \sigma d < 0$, i.e.,
  $$\mathrm{Re}(s) < \sigma \min_{1 \le j \le n} \frac{1 - \mathrm{Re}(a_j)}{e_j} \quad \Longleftrightarrow \quad \mathrm{Re}\!\left[s + \sigma \max_{1 \le j \le n}\!\left(\frac{a_j - 1}{e_j}\right)\right] < 0.$$
  Line 148 of `main.tex` reverses the inequality sign (and uses $\min$ rather than $\max$), writing $\mathrm{Re}[s + \sigma \min_{1 \le j \le n} (a_j - 1)/e_j] > 0$, and line 213 repeats the same reversed inequality for the two-factor integral in Section 3.
- **Counterexample**: [`erratum2_counterexample`](Papers/arxiv_2407_14554/Counterexamples.lean) instantiates the Stieltjes parameter bundle `stieltjesParams` ($(p, q, m, n) = (1, 1, 1, 1)$, $(a_1, e_1, A_1) = (0, 1, 1)$, $(b_1, f_1, B_1) = (0, 1, 1)$, whose Mellin–Barnes integral realizes $(1 + u)^{-1}$) with $\sigma = 1$. At $s = 2$, both inequalities on lines 147–148 hold ($\mathrm{Re}(2 + 0) = 2 > 0$ and $\mathrm{Re}(2 + (-1)) = 1 > 0$), yet $s = 2$ lies outside the convergence strip $\mathrm{Re}(s) < 1$ (and similarly at $s = 3$ for the two-factor condition on line 213).
- **Formalized statement**: [`RathieParams.IsValidAbscissa`](Papers/arxiv_2407_14554/Defs.lean) encodes the two-sided strip bounds $-\mathrm{Re}(b_j)/f_j < \mathrm{Re}(s) < (1 - \mathrm{Re}(a_j))/e_j$, which are used in [`mellin_hatIFunction_rpow`](Papers/arxiv_2407_14554/MellinTransform.lean) and [`mellin_hatIFunction_rpow_mul`](Papers/arxiv_2407_14554/MellinTransform.lean).

---

### 3. Exponent Sign on $z_1^{\pm \mu/\sigma}$ in the Mellin Transform of a Product of Two $\hat{I}$-Functions

- **Source location (`arXiv:2407.14554v1`)**: `main.tex`, Section 3, lines 200 and 207 (equations `(23)`–`(24)`).
- **Note**: In line 195 of `main.tex`, substituting the Mellin transform of $\hat{I}(z_1 x^\sigma)$ into the contour integral for $\mathcal{M}\{\hat{I}(z_1 x^\sigma)\hat{I}(z_2 x^\mu)\}(s)$ yields the factor
  $$z_2^{-s_2} \frac{1}{\sigma z_1^{(s - \mu s_2)/\sigma}} = \frac{1}{\sigma z_1^{s/\sigma}} \left(z_2 z_1^{-\mu/\sigma}\right)^{-s_2}.$$
  Because the Mellin–Barnes convention in equations `(6)` and `(20)`–`(21)` uses $(w)^{-s_2}$, the argument of the composite $\hat{I}$-function is $w = z_2 z_1^{-\mu/\sigma}$. Equations `(23)`–`(24)` in `main.tex` (lines 200 and 207) write $z_2 / z_1^{-\mu/\sigma} = z_2 z_1^{+\mu/\sigma}$ instead.
- **Counterexample**: [`erratum3_counterexample`](Papers/arxiv_2407_14554/Counterexamples.lean) takes `expParams` for both factors ($\hat{I}(u) = e^{-u}$) with $\sigma = \mu = 1$, $z_1 = 2$, $z_2 = 1$, and $s = 1$. The true Mellin transform $\int_0^\infty e^{-2x} e^{-x}\,dx$ (obtained with argument $z_2 z_1^{-\mu/\sigma} = 1/2$) equals $1/3$, whereas evaluating the right-hand side of equations `(23)`–`(24)` with argument $z_2 z_1^{+\mu/\sigma} = 2$ yields $\int_0^\infty e^{-2x} e^{-4x}\,dx = 1/6 \ne 1/3$.
- **Formalized statement**: [`mellin_hatIFunction_rpow_mul`](Papers/arxiv_2407_14554/MellinTransform.lean) proves the identity with argument $z_2 z_1^{-\mu/\sigma}$:
  $$\mathcal{M}\{x \mapsto \hat{I}_1(z_1 x^\sigma)\hat{I}_2(z_2 x^\mu)\}(s) = \frac{1}{\sigma z_1^{s/\sigma}} \hat{I}_{\text{prod}}\!\left(z_2 z_1^{-\mu/\sigma}\right).$$

## Source & Attribution

- **Title**: *On the Distributions of Product and Quotient of two Independent $\hat{I}$-function variates*
- **Author(s)**: Vilma D'Souza, Shantha Kumari Kurumujji, Arjun K. Rathie
- **Copyright**: Copyright © 2024 Vilma D'Souza, Shantha Kumari Kurumujji, Arjun K. Rathie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14554 (`arXiv:2407.14554v1`); arXiv `math.CA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, auxiliary identity, Mellin transform evaluation, probability density theorem, and specialization corollary in `arXiv:2407.14554v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_14554`.

The formalization builds directly on canonical upstream libraries rather than local duplicates:

- **Complex Gamma & Stirling asymptotics (`TauCeti`)**: `TauCeti.logGamma`, `TauCeti.exp_logGamma`, `TauCeti.logGamma_re`, `TauCeti.differentiableOn_logGamma`, `TauCeti.abs_log_norm_Gamma_sub_stirling_le`, and `Complex.mellinInv_Gamma`.
- **Mellin transform & Mellin inversion (`Mathlib` & `PaperLib`)**: `_root_.mellin`, `_root_.MellinConvergent`, `_root_.HasMellin`, `_root_.mellinInv`, `MeasureTheory.holomorphicMellinInv`, `MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv`, `MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay`, and `MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq` (`PaperLib.Analysis.MellinTransform.Inversion` and `PaperLib.Analysis.MellinTransform.Strip`).
- **Probability densities, independence & change of variables (`Mathlib`)**: `MeasureTheory.HasPDF`, `MeasureTheory.pdf`, `MeasureTheory.hasPDF_of_map_eq_withDensity`, `MeasureTheory.map_eq_withDensity_pdf`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.gammaPDFReal`, and `ProbabilityTheory.gammaMeasure`.

Three sign/inequality discrepancies in Section 2 and Section 3 of `arXiv:2407.14554v1` are documented in `## Formalization Notes`, accompanied by machine-checked counterexamples in `Counterexamples.lean` and sharp amended statements in `MellinTransform.lean`.

## Module Structure

- [`Papers/arxiv-2407.14554.lean`](Papers/arxiv_2407_14554/): Root module re-exporting all submodules.
- [`Papers/arxiv-2407.14554/Defs.lean`](Papers/arxiv_2407_14554/Defs.lean): Rathie's $I$- and $\hat{I}$-function parameter bundle (`RathieParams`), Mellin–Barnes integrand (`rathieKernel`, `hatIKernel`, `foxHKernel`), contour integral (`hatIFunction`, `foxHFunction`), parameter-bundle transformations (`scaleDiv`, `shift`, `reflect`, `concat`, `prodParams`, `quotParams`, `selfQuotParams`), and scaling/power identities `(10)`–`(11)`.
- [`Papers/arxiv-2407.14554/VerticalBounds.lean`](Papers/arxiv_2407_14554/VerticalBounds.lean): Holomorphicity of `hatIKernel` on vertical strips (`differentiableOn_hatIKernel_neg`), Stirling vertical exponential decay (`norm_hatIKernel_neg_le_exp`), vertical line integrability (`verticalIntegrable_hatIKernel_neg`), horizontal strip vanishing (`tendsto_hatIKernel_neg_horizontal`), and Cauchy contour-shift invariance (`hatIFunction_eq_of_isValidAbscissa`).
- [`Papers/arxiv-2407.14554/Asymptotics.lean`](Papers/arxiv_2407_14554/Asymptotics.lean): Section 1 residue-shift power asymptotics of $\hat{I}(z)$ as $z \to 0^+$ (`hatIFunction_small_zero_asymptotic`) and as $z \to +\infty$ (`hatIFunction_large_infty_asymptotic`).
- [`Papers/arxiv-2407.14554/MellinTransform.lean`](Papers/arxiv_2407_14554/MellinTransform.lean): Section 2 Mellin transform of $\hat{I}(z x^\sigma)$ (`hasMellin_hatIFunction_rpow`, `mellin_hatIFunction_rpow`) and Section 3 Mellin transform of $\hat{I}(z_1 x^\sigma)\hat{I}(z_2 x^\mu)$ (`prodMellinParams`, `mellin_hatIFunction_rpow_mul`) via Fubini interchange and Mellin inversion.
- [`Papers/arxiv-2407.14554/MellinConvolution.lean`](Papers/arxiv_2407_14554/MellinConvolution.lean): $\hat{I}$-function probability density (`hatIPDF`, `IsHatIDistributed`), its Mellin transform (`hasMellin_hatIPDF`, `mellin_hatIPDF`), reciprocal distribution law (`isHatIDistributed_inv`), multiplicative Mellin convolution (`hatIMulConv`), and Mellin transform of the product density (`hasMellin_hatIMulConv`).
- [`Papers/arxiv-2407.14554/ProductQuotient.lean`](Papers/arxiv_2407_14554/ProductQuotient.lean): Section 4 main distribution theorems — **Theorem 1** (`pdf_mul_eq_hatIPDF`) for $Y = X_1 X_2$ and **Theorem 2** (`pdf_div_eq_hatIPDF`) for $Y = X_1 / X_2$.
- [`Papers/arxiv-2407.14554/Corollaries.lean`](Papers/arxiv_2407_14554/Corollaries.lean): Section 5 specializations — **Corollary 1** (`foxH_product_pdf`, `foxH_quotient_pdf`) for Fox's $H$-function variates, **Corollary 2** (`self_quotient_hatIPDF`, `self_quotient_foxH_pdf`) for same-family quotients, and an explicit non-vacuity instantiation on independent Exponential distributions (`expParams`, `isHatIDistributed_gammaMeasure_one`, `exp_prod_and_quot_nonvacuous`).
- [`Papers/arxiv-2407.14554/Counterexamples.lean`](Papers/arxiv_2407_14554/Counterexamples.lean): Machine-checked counterexamples (`erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample`) supporting `## Formalization Notes`.

## Source-to-Lean Correspondence (`arXiv:2407.14554v1`)

| Source Location (`main.tex`) | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, eqs. `(1)`–`(9)` | Rathie's $I$-function, Fox's $H$-function, $\hat{I}$-function kernel $\theta(s)$, convergence $\Delta_1 > 0$ | `RathieParams`, `rathieKernel`, `hatIKernel`, `foxHKernel`, `hatIFunction`, `foxHFunction`, `RathieParams.delta` |
| Sec. 1, eq. `(10)` | $\hat{I}(z^\sigma) = \sigma^{-1} \hat{I}[\dots (a_j, e_j/\sigma) \dots]$ for $\sigma > 0$ | `hatIFunction_rpow` (`Defs.lean`) |
| Sec. 1, eq. `(11)` | $z^\sigma \hat{I}(z) = \hat{I}[\dots (a_j + \sigma e_j, e_j) \dots]$ | `rpow_mul_hatIFunction` (`Defs.lean`) |
| Sec. 1, eqs. `(12)`–`(13)` | Power asymptotics $\hat{I}(z) = O(\|z\|^\alpha)$ as $z \to 0$ and $\hat{I}(z) = O(\|z\|^\beta)$ as $z \to \infty$ | `hatIFunction_small_zero_asymptotic`, `hatIFunction_large_infty_asymptotic` (`Asymptotics.lean`) |
| Sec. 2, eqs. `(16)`–`(17)` | Mellin transform $\mathcal{M}\{\hat{I}(z x^\sigma)\}(s) = \theta(-s/\sigma) / (\sigma z^{s/\sigma})$ (repaired) | `hasMellin_hatIFunction_rpow`, `mellin_hatIFunction_rpow` (`MellinTransform.lean`) |
| Sec. 3, eqs. `(23)`–`(24)` | Mellin transform $\mathcal{M}\{\hat{I}(z_1 x^\sigma)\hat{I}(z_2 x^\mu)\}(s)$ (repaired) | `prodMellinParams`, `mellin_hatIFunction_rpow_mul` (`MellinTransform.lean`) |
| Sec. 4, eqs. `(25)`–`(28)`, `(30)`–`(31)` | $\hat{I}$-function PDF $f_i(x)$ and Mellin transform $\mathbb{E}[X_i^{s-1}]$ | `hatIPDF`, `IsHatIDistributed`, `hasMellin_hatIPDF`, `mellin_hatIPDF` (`MellinConvolution.lean`) |
| Sec. 4, **Theorem 1**, eq. `(29)` | PDF of $Y = X_1 X_2$ for independent $\hat{I}$-function variates | `pdf_mul_eq_hatIPDF` (`ProductQuotient.lean`) |
| Sec. 4, **Theorem 2**, eq. `(34)` | PDF of $Y = X_1 / X_2$ for independent $\hat{I}$-function variates | `pdf_div_eq_hatIPDF` (`ProductQuotient.lean`) |
| Sec. 5, **Corollary 1**, eqs. `(39)`–`(40)` | Specialization of Theorems 1 and 2 to Fox's $H$-function variates | `foxH_product_pdf`, `foxH_quotient_pdf` (`Corollaries.lean`) |
| Sec. 5, **Corollary 2**, eq. `(44)` | Specialization of Theorem 2 to same-family $\hat{I}$- and $H$-function variates | `self_quotient_hatIPDF`, `self_quotient_foxH_pdf` (`Corollaries.lean`) |
