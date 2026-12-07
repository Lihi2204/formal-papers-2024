# Fischer decompositions for entire functions of sufficiently low order

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: J.M. Aldaz and H. Render, *"Fischer decompositions for entire functions of sufficiently low order"*, `arXiv:2403.10419v3` (`AlRe6UniquenessJMAA.tex`).

### 1. Universal-Constant Range in Proposition 5 (Section 4, lines 558–564)

- **Source statement**: Proposition 5 states that if $f : \mathbb{C}^d \to \mathbb{C}$ is entire of order $\le \rho$, then for every $m \ge 1$ and every $\varepsilon > 0$,
  $$\|f_m\|_a \le 2\sqrt{\pi}\, C_d\, e^{-m/2} (m + d - 1)^{d/2} m^{m\left(\frac{1}{2} - \frac{1}{\rho + \varepsilon}\right)},$$
  where $C_d > 0$ is the purely dimensional constant from Lemma 4.
- **Note**: The proof applies the Taylor coefficient bound (9),
  $$\max_{\theta \in \mathbb{S}^{2d-1}} |f_m(\theta)| \le m^{-m/(\rho + \varepsilon)},$$
  which holds only asymptotically for $m \ge m_0(f, \varepsilon)$ rather than for all $m \ge 1$. Because a homogeneous polynomial $f(z) = M z_1^m$ has growth order $0 \le \rho$ for every scalar $M > 0$ while $\|f_m\|_a = M \sqrt{m!}$ grows linearly in $M$, no constant depending solely on $d$ can bound $\|f_m\|_a$ for all $m \ge 1$. (In addition, the bound $(m + d - 1)! \le m! (m + d - 1)^{d - 1}$ together with $2\sqrt{\pi m} \le 4\pi (m + d - 1)$ for $d, m \ge 1$ yields the stated $(m + d - 1)^{d/2}$ factor cleanly from Robbins's upper Stirling bound, whereas using $(m + d - 1)^d$ leaves an extra $m^{1/4}$ factor.)
- **Formal counterexample**: `Papers.arxiv_2403_10419.prop_cond2_literal_counterexample` in `Papers/arxiv_2403_10419/Examples.lean` exhibits, for every $d \ge 1$, every $C_d \in \mathbb{R}$, every $\rho \ge 0$, every $\varepsilon > 0$, and every $m \ge 1$, an entire function $f$ of order $\le \rho$ strictly exceeding the stated right-hand side.
- **Amended statements**:
  1. `Complex.fischerNorm_homogTaylorMvPoly_eventually_le_stirling` (`PaperLib/Analysis/SeveralComplexVariables/EntireOrder/BargmannDiffOp.lean`) retains the explicit dimensional factor $2\sqrt{\pi}\, C_d$ (with $C_d = ((d - 1)!)^{-1/2}$) for all $m \ge m_0 \ge 1$.
  2. `Complex.exists_pos_fischerNorm_homogTaylorMvPoly_le_stirling` (`PaperLib/Analysis/SeveralComplexVariables/EntireOrder/BargmannDiffOp.lean`) holds for all $m \ge 1$ by allowing the leading positive constant $A_0$ to depend on $f, d, \rho, \varepsilon$, which matches the requirement of Lemma 2 in the Section 5 proof of Theorem 3.

## Source & Attribution

- **Title**: *Fischer decompositions for entire functions of sufficiently low order*
- **Author(s)**: J.M. Aldaz, H. Render
- **Copyright**: Copyright © 2024 J.M. Aldaz, H. Render (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10419 (`arXiv:2403.10419v3`); DOI: https://doi.org/10.1016/j.jmaa.2024.129201; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems of `AlRe6UniquenessJMAA.tex` (`arXiv:2403.10419v3`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using no additional axioms.

One statement discrepancy in the source text (Proposition 5 in Section 4) is documented in `## Formalization Notes`: the literal all-$m \ge 1$ bound with a purely dimensional constant $2\sqrt{\pi} C_d$ is refuted by `prop_cond2_literal_counterexample`, while the two intended amended forms—holding eventually for $m \ge m_0$ with $2\sqrt{\pi} C_d$, and holding for all $m \ge 1$ with an $f$-dependent constant $A_0 > 0$—are proved and used to derive the main uniqueness theorems without loss of generality.

## Module & Section Mapping

- `Papers/arxiv_2403_10419.lean`: Umbrella export module for `Papers.arxiv_2403_10419`.
- `Papers/arxiv_2403_10419/Sequence.lean`:
  - Section 2 (Lemma 2): `lemma_seq` (strict regimes $0 \le \alpha < \beta_*/\sigma$ and $\alpha < 0, \alpha < \beta^*/\sigma$) and `lemma_seq_boundary` (boundary case $\alpha = \beta_*/\sigma > 0$ with $A < b_0^{\beta_*}$).
  - Section 3 order-threshold bounds (lines 458–489): `order_threshold_nonneg_bounds`, `order_threshold_neg_bounds`, and `order_threshold_neg_le_existence`.
- `Papers/arxiv_2403_10419/Uniqueness.lean`:
  - Section 1 (equations (1) and (2), line 159): `fischerOp`, `IsWeakFischerPair`, `IsFischerPair`, `fischerOp_sub_eq_zero_of_fischerDecomp_eq`, `fischerDecomp_eq_of_sub_eq_zero`, `isFischerPair_of_isWeakFischerPair`, and `fischerOp_homogeneous_eq_zero`.
  - Section 3 (equations (5) and (6)): `eval_zero_diffOp_conj_eq_fischerInner` and `fischerInner_diffOp_conj_eq_mul`.
  - Sections 1, 3, and 5 (Theorem 1 and Theorem 3): `fischerNorm_principal_mul_le_sum`, `fischer_uniqueness_main`, `fischer_uniqueness_special`, `fischerDecomp_unique_main`, and `fischerDecomp_unique_special`.
- `Papers/arxiv_2403_10419/Examples.lean`:
  - Section 4 (Proposition 5 counterexample): `prop_cond2_literal_counterexample`.
  - Intended-domain non-vacuity witnesses on $\mathbb{C}^2$ with $P_2(z_1, z_2) = z_1 z_2$: `khavinsonShapiro_X0_mul_X1`, `main_regime_neg_injective`, `main_regime_neg_nonvacuous`, `main_regime_nonneg_injective`, `main_regime_nonneg_nonvacuous`, and `mainSp_nonvacuous`.
- Supporting library modules:
  - `PaperLib/Analysis/MvPolynomial/FischerInner/Bombieri.lean`: Wick normal-ordering identities, Bombieri's product inequalities, and Beauzamy's product bound (Lemma 6).
  - `PaperLib/Analysis/SeveralComplexVariables/EntireOrder/Basic.lean`: Euclidean spherical maximum modulus, several-variable growth order $\rho_{\mathbb{C}^d}(f)$, homogeneous Taylor polynomials $f_m$, and spherical Taylor order characterization (equation (9)).
  - `PaperLib/Analysis/SeveralComplexVariables/EntireOrder/BargmannDiffOp.lean`: Bargmann–Fischer spherical domination (Lemma 4), eventual and uniform-constant Stirling decay bounds (Proposition 5 repairs), and constant-coefficient polynomial differential operators $Q(D)$.
