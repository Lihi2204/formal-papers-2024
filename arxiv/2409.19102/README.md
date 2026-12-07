# Weighted Orlicz–Poincaré Inequalities in Product Spaces (`arXiv:2409.19102`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Lucas Yong, *"Weighted Orlicz-Poincaré inequalities in product spaces"* (`arXiv:2409.19102`, `main.tex`) in Lean 4 under standard Lean axioms.

### 1. Exponent of $\nu_1(I)$ in the Second Term of Theorem 1 and Equation (1)

- **Source location**: `main.tex` (`arXiv:2409.19102`), Theorem 1 (line 100) and Equation (1) (line 123).
- **Printed statement**: The second term on the right-hand side of the two-dimensional weighted Orlicz–Poincaré inequality is printed as
  $$C_2 \cdot \frac{2\left[\Phi^{-1}\left(\frac{1}{\mu_1(I)}\right)\right]^{-1}}{\nu_1(I)^{s_1}} \cdot \left\|\frac{\partial f}{\partial x_2}\right\|_{L_{\nu_1 \times w_2}^{(\widehat{s_1, p_2})}(I \times J)}$$
  with denominator $\nu_1(I)^{s_1}$ (and a missing $+$ sign between the two terms in Theorem 1, line 99–100).
- **Note**: In the proof of Theorem 1 (`main.tex`, lines 385–398), applying Hölder's inequality in $y_1 \in I$ yields
  $$\frac{1}{\nu_1(I)} \int_I \left\|\frac{\partial f}{\partial x_2}\right\|_{L_{w_2}^{p_2}(J)} \, d\nu_1(y_1) \leq \frac{\nu_1(I)^{1 - 1/s_1}}{\nu_1(I)} \left\|\frac{\partial f}{\partial x_2}\right\|_{L_{\nu_1 \times w_2}^{(\widehat{s_1, p_2})}(I \times J)} = \frac{1}{\nu_1(I)^{1/s_1}} \left\|\frac{\partial f}{\partial x_2}\right\|_{L_{\nu_1 \times w_2}^{(\widehat{s_1, p_2})}(I \times J)},$$
  so the denominator is $\nu_1(I)^{1/s_1}$ (as written on line 397 of the proof), rather than $\nu_1(I)^{s_1}$. When $s_1 > 1$ and $\nu_1(I) > 1$, $\nu_1(I)^{-s_1} < \nu_1(I)^{-1/s_1}$, so the printed inequality fails.
- **Formal counterexample**: [`Papers.arxiv_2409_19102.printed_secondTermFactor_unsound`](Papers/arxiv_2409_19102/Errata.lean) constructs an explicit instance on $I \times J = [0,1] \times [0,1]$ with $\Phi(t) = t^2$, $p_1 = p_2 = s_1 = 2$, $\mu_1 = \mu_2 = \nu_2 = \mathrm{Leb}$, $\nu_1 = 20\,\mathrm{Leb}$, $w_1 = w_2 = 1$, and $f(x_1, x_2) = x_2$, showing that for every $C_1 \geq 0$ and every $C_2 \leq C_0(\Phi) K_{2,\Phi}(\mu_2, \nu_2, w_2)$, the printed upper bound is strictly smaller than $\|f - f_{I \times J}\|_{L_\mu^\Phi(I \times J)}$.
- **Amended formalization**: [`Papers.arxiv_2409_19102.twoDimSecondTermFactor`](Papers/arxiv_2409_19102/Constants.lean) uses $\nu_1(I)^{1/s_1}$ (agreeing with the printed factor when $s_1 = 1$ or $\nu_1(I) = 1$, as proved in [`twoDimSecondTermFactor_eq_printed_of_one`](Papers/arxiv_2409_19102/Constants.lean) and [`twoDimSecondTermFactor_eq_printed_of_measure_one`](Papers/arxiv_2409_19102/Constants.lean)), and [`Papers.arxiv_2409_19102.two_dim_sufficiency`](Papers/arxiv_2409_19102/ProductPoincare.lean) proves the full inequality with this factor.

### 2. Submultiplicativity Hypothesis in Remark 1 ($K_{p_1,\Phi} \geq \widetilde{K}_{p_1,\Phi}$)

- **Source location**: `main.tex` (`arXiv:2409.19102`), Remark 1 (lines 80–84).
- **Printed statement**: Without stating a submultiplicativity assumption on $\Phi$, Remark 1 asserts that it is always the case that
  $$K_{p_1,\Phi}(\mu_1, \nu_1, w_1) \geq \widetilde{K}_{p_1,\Phi}(\mu_1, \nu_1, w_1).$$
- **Note**: Comparing $\left[\Phi^{-1}\left(\mu_1(E)^{-1/p_1}\right)\right]^{-p_1}$ against $\left[\Phi^{-1}\left(\mu_1(E)^{-1}\right)\right]^{-1}$ requires $\Phi(u)^{p_1} \leq \Phi(u^{p_1})$ (or submultiplicativity $\Phi(ab) \leq \Phi(a)\Phi(b)$ for integer exponents, and for general $p_1 \geq 1$ the inequality $\Phi(u)^{p_1} \leq \Phi(u^{p_1})$). For rapidly growing Young functions such as $\Phi(t) = e^t - 1$, $\Phi(u)^2 > \Phi(u^2)$ for large $u$, reversing the inequality between the two constants.
- **Formal counterexample**: [`Papers.arxiv_2409_19102.remark1_comparison_unsound_without_submultiplicativity`](Papers/arxiv_2409_19102/Errata.lean) exhibits the invertible Young function $\Phi(t) = e^t - 1$ on $I = [0,1]$ with $p_1 = 2$, $\nu_1 = \mathrm{Leb}$, $w_1 = 1$, and $\mu_1 = e^{-20}\,\mathrm{Leb}$, proving $0 < K_{2,\Phi}(\mu_1, \nu_1, w_1) < \widetilde{K}_{2,\Phi}(\mu_1, \nu_1, w_1)$.
- **Amended formalization**: [`Papers.arxiv_2409_19102.poincareTildeConst_le_poincareConst_paper`](Papers/arxiv_2409_19102/Constants.lean) establishes $\widetilde{K}_{p,\Phi}(\mu, \nu, w) \leq K_{p,\Phi}(\mu, \nu, w)$ for every $p \geq 1$ under the additional hypothesis `IsSubmultiplicativeYoung Φ` (which already appears as a standing hypothesis of Theorem 1 and implies $\Phi(u)^p \leq \Phi(u^{\lceil p \rceil}) \leq \Phi(u^p)$ for $u \geq 1$, while $\Phi(u)^p \leq \Phi(u) \leq \Phi(u^p)$ holds for $0 \leq u \leq 1$).

### 3. Optimal-Constant Equality vs. Upper Bound at $p_i = 1$ in Theorem 1

- **Source location**: `main.tex` (`arXiv:2409.19102`), Theorem 1 (lines 104–106).
- **Printed statement**: Theorem 1 states that the optimal constants $C_1, C_2$ satisfy $C_i \leq C_0(\Phi) K_{p_i,\Phi}(\mu_i, \nu_i, w_i)$ when $p_i > 1$ and equality $C_i = K_{1,\Phi}(\mu_i, \nu_i, w_i)$ when $p_i = 1$.
- **Note**: At $p_i = 1$, the one-dimensional inequality holds with constant $K_{1,\Phi}(\mu_i, \nu_i, w_i)$, so the two-dimensional inequality holds with admissible constants $C_i = K_{1,\Phi}(\mu_i, \nu_i, w_i)$, giving the upper bound $\inf \{C_i\} \leq K_{1,\Phi}(\mu_i, \nu_i, w_i)$. Equality need not hold in general:
  1. Even for unit weights $w_1 = w_2 = 1$ and Lebesgue measures on $[0, 1] \times [0, 1]$ with $\Phi(t) = t^2$ and $p_1 = p_2 = s_1 = 1$, applying the sharp constant-$1$ generalized Minkowski inequality in the second term yields the two-dimensional inequality with $C_1 = K_{1,\Phi}$ and $C_2 = \frac{1}{2} K_{1,\Phi} < K_{1,\Phi}$.
  2. For general measurable weights, perturbing $w_1$ on a Lebesgue null set (for instance, setting $w_1(1/2) = 1/100$ and $w_1(x) = 1$ elsewhere) leaves the weighted measure $(w_1 \, dx)|_{(0,1)}$ unchanged while inflating the pointwise supremum $K_{1,\Phi}$ above $50$.
- **Formal counterexamples**: [`Papers.arxiv_2409_19102.bestConst2_at_one_lt_poincareConstOne`](Papers/arxiv_2409_19102/Errata.lean) proves `sInf {C₂ | ∃ C₁, HoldsTwoDimPoincare ...} < poincareConstOne Φ μ₂ ν₂ w₂ 0 1` on $[0,1] \times [0,1]$ with unit weights, and [`Papers.arxiv_2409_19102.bestConst1_at_one_lt_poincareConstOne`](Papers/arxiv_2409_19102/Errata.lean) proves `sInf {C₁ | ∃ C₂, HoldsTwoDimPoincare ...} ≤ 1 < 50 ≤ poincareConstOne Φ μ₁ ν₁ w₁ 0 1` under a single-point weight perturbation.
- **Amended formalization**: [`Papers.arxiv_2409_19102.two_dim_bestConst1_le`](Papers/arxiv_2409_19102/ProductPoincare.lean) and [`Papers.arxiv_2409_19102.two_dim_bestConst2_le`](Papers/arxiv_2409_19102/ProductPoincare.lean) establish the sharp upper bounds `sInf {Cᵢ | ...} ≤ twoDimSufficiencyConst Φ μᵢ νᵢ wᵢ pᵢ ...` for all $p_i \geq 1$.

### 4. Pointwise vs. Essential Supremum in $K_{1,\Phi} = \widetilde{K}_{1,\Phi}$ for Measurable Weights in Theorem 2

- **Source location**: `main.tex` (`arXiv:2409.19102`), Section 1 (lines 30–42) and Theorem 2 (lines 111–128).
- **Printed statement**: With $K_{1,\Phi}(\mu, \nu, w) = \widetilde{K}_{1,\Phi}(\mu, \nu, w)$ defined via a pointwise supremum over $x \in (a, b)$ (`main.tex:30–33`), Theorem 2 states that if the two-dimensional weighted Orlicz–Poincaré inequality holds with finite constants $C_1, C_2 < \infty$ for measurable weights $w_1, w_2$, then $\widetilde{K}_{p_i,\Phi}(\mu_i, \nu_i, w_i) < \infty$ for $i = 1, 2$.
- **Note**: When $p_i = 1$, the derivative norm $\|\partial_{x_i} f\|_{L_{w_i}^1}$ depends only on the Lebesgue equivalence class of $w_i$, whereas a pointwise supremum over $x \in (a, b)$ is sensitive to single-point modifications. If a measurable weight $w_1$ vanishes at a single interior point (e.g., $w_1(1/2) = 0$ and $w_1(x) = 1$ elsewhere on $[0, 1]$), the two-dimensional inequality still holds with finite constants $C_1, C_2 < \infty$, yet the pointwise supremum $\widetilde{K}_{1,\Phi}(\mu_1, \nu_1, w_1) = \infty$.
- **Formal counterexample**: [`Papers.arxiv_2409_19102.two_dim_necessity_pointwise_constOne_unsound`](Papers/arxiv_2409_19102/Errata.lean) exhibits $w_1(x) = 0$ at $x = 1/2$ and $w_1(x) = 1$ elsewhere on $[0, 1] \times [0, 1]$ with $\Phi(t) = t^2$ and $p_1 = p_2 = s_1 = 1$, proving that `HoldsTwoDimPoincare` holds with finite constants and `poincareConstOneEss < ⊤`, while `poincareTildeConst Φ μ₁ ν₁ w₁ 1 0 1 = ⊤`.
- **Amended formalization**: [`Papers.arxiv_2409_19102.two_dim_necessity_first_var_one_ess`](Papers/arxiv_2409_19102/ProductPoincare.lean), [`Papers.arxiv_2409_19102.two_dim_necessity_second_var_one_ess`](Papers/arxiv_2409_19102/ProductPoincare.lean), and [`Papers.arxiv_2409_19102.two_dim_necessity`](Papers/arxiv_2409_19102/ProductPoincare.lean) prove finiteness of the essential-supremum constant `poincareConstOneEss` at $p_i = 1$ for arbitrary measurable weights (and also avoid the paper's unstated reliance on submultiplicativity at `main.tex:422`), while [`Papers.arxiv_2409_19102.two_dim_necessity_first_var_one`](Papers/arxiv_2409_19102/ProductPoincare.lean) and [`Papers.arxiv_2409_19102.two_dim_necessity_second_var_one`](Papers/arxiv_2409_19102/ProductPoincare.lean) establish finiteness of the pointwise constant `poincareTildeConst` at $p_i = 1$ whenever $\nu_i$ is atomless on the interval and $w_i$ is continuous and nonvanishing on its interior.

## Source & Attribution

- **Title**: *Weighted Orlicz-Poincaré inequalities in product spaces*
- **Author(s)**: Lucas Yong
- **Copyright**: Copyright © 2025 Lucas Yong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19102v2 (`arXiv:2409.19102v2`); DOI: https://doi.org/10.1016/j.jmaa.2025.129680; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers **100%** of the definitions, lemmas, remarks, and theorems in Lucas Yong, *"Weighted Orlicz-Poincaré inequalities in product spaces"* (`arXiv:2409.19102`, `main.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

The supporting one-dimensional weighted Orlicz–Poincaré sufficiency and necessity results cited from Korobenko–Milshstein–Yong (*J. Math. Anal. Appl.* **530(1)** (2024)) are also proved unconditionally under standard Lean axioms in [`PaperLib.Analysis.Sobolev.WeightedOrliczPoincare.Sufficiency`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/WeightedOrliczPoincare/Sufficiency.lean) and [`PaperLib.Analysis.Sobolev.WeightedOrliczPoincare.Necessity`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/WeightedOrliczPoincare/Necessity.lean).

Four statement discrepancies in `arXiv:2409.19102` (the exponent of $\nu_1(I)$ in the second term of Theorem 1 / Equation (1), the submultiplicativity hypothesis needed for the Remark 1 constant comparison $K_{p_1,\Phi} \geq \widetilde{K}_{p_1,\Phi}$, upper bound vs. equality for optimal constants at $p_i = 1$ in Theorem 1, and pointwise vs. essential supremum at $p_i = 1$ for general measurable weights in Theorem 2) are documented with formal counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Reference (`arXiv:2409.19102`) | Key Declarations |
| --- | --- | --- |
| [`Papers.arxiv_2409_19102.Defs`](Papers/arxiv_2409_19102/Defs.lean) | Section 2 (Definitions 1–4, Lemma 1, Remarks 2–3) | `boxSet`, `rectAverage`, `isYoungFunction_of_even_real_convex`, `memOrlicz_box_iff`, `generalized_minkowski_two_mul`, `generalized_minkowski_sharp`, `repeated_norm_lp_eq`, `repeated_norm_swap_lp_eq`, `partialDerivX1`, `partialDerivX2` |
| [`Papers.arxiv_2409_19102.Constants`](Papers/arxiv_2409_19102/Constants.lean) | Section 1 (Constants $K_{p_1,\Phi}$, $\widetilde{K}_{p_1,\Phi}$, $C_0(\Phi)$, Remark 1) | `poincareConst_one_eq_tilde`, `poincareTildeConst_le_poincareConst_paper`, `poincareConst_powerYoung_eq_tilde`, `poincareC0_powerYoung`, `twoDimSufficiencyConst`, `twoDimSecondTermFactor`, `twoDimSecondTermFactorPrinted` |
| [`Papers.arxiv_2409_19102.RepeatedNorms`](Papers/arxiv_2409_19102/RepeatedNorms.lean) | Section 2 (Lemmas 2–3, one-variable reductions) | `box_eLuxemburgNorm_le_repeated`, `box_eLuxemburgNorm_le_repeated_swap`, `box_eLuxemburgNorm_snd_only`, `box_eLuxemburgNorm_fst_only` |
| [`Papers.arxiv_2409_19102.ProductPoincare`](Papers/arxiv_2409_19102/ProductPoincare.lean) | Section 1 & Section 3 (Theorem 1, Equation (1), Theorem 2) | `two_dim_sufficiency`, `HoldsTwoDimPoincare`, `HoldsTwoDimPoincarePrinted`, `two_dim_bestConst1_le`, `two_dim_bestConst2_le`, `two_dim_necessity_first_var_one_ess`, `two_dim_necessity_first_var_one`, `two_dim_necessity_first_var_one_lt`, `two_dim_necessity_second_var_one_ess`, `two_dim_necessity_second_var_one`, `two_dim_necessity_second_var_one_lt`, `two_dim_necessity`, `two_dim_necessity_of_one_lt`, `two_dim_necessity_printed` |
| [`Papers.arxiv_2409_19102.Witnesses`](Papers/arxiv_2409_19102/Witnesses.lean) | Section 1 (Non-degenerate 2D witnesses) | `quarticPlusQuadYoung`, `witness_two_dim_mixed_exponents`, `witness_two_dim_quarticPlusQuad` |
| [`Papers.arxiv_2409_19102.Errata`](Papers/arxiv_2409_19102/Errata.lean) | Section 1 (Counterexamples to statement discrepancies) | `printed_secondTermFactor_unsound`, `remark1_comparison_unsound_without_submultiplicativity`, `bestConst2_at_one_lt_poincareConstOne`, `bestConst1_at_one_lt_poincareConstOne`, `two_dim_necessity_pointwise_constOne_unsound` |
| [`Papers.arxiv_2409_19102`](Papers/arxiv_2409_19102/) | Public umbrella module | Re-exports all modules above |
