# Formalization of *On Sharp Anisotropic Hardy Inequalities* (`arXiv:2411.12322`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theorems, lemmas, and remarks in Xia Huang and Dong Ye,
*On Sharp Anisotropic Hardy Inequalities* (`arXiv:2411.12322`, dated `2025-04-30`, published in
*International Mathematics Research Notices*, 2025), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

This file records mathematical statement discrepancies identified while formalizing the compiled
LaTeX source `main.tex` of Xia Huang and Dong Ye,
*On Sharp Anisotropic Hardy Inequalities* (`arXiv:2411.12322`, dated `2025-04-30`, published in
*International Mathematics Research Notices*, DOI `10.1093/imrn/rnaf110`).

---

### 1. Section 5, Theorem B (Eq. (5.3), `main.tex:736`) — Best Constant Formula for $p = 2$ and General $1 \le k \le n - 1$

### Compiled source statement

In Section 5 (`main.tex`, lines 730–738), Theorem B states that for
$x = (y, x'') \in \mathbb{R}^k \times \mathbb{R}^{n-k}$ with $1 \le k \le n - 1$, $p = 2$,
$k + 2\alpha > 0$, and $2(\alpha + \beta) > -n$, the best constant in the squared-integral $L^2$
anisotropic Hardy inequality
$$\int_{\mathbb{R}^n} |y|^{2\alpha+2} |x|^{2\beta} |\nabla u|^2 \, dx \ge C_{n,k,\alpha,\beta} \int_{\mathbb{R}^n} |y|^{2\alpha} |x|^{2\beta} u^2 \, dx, \qquad u \in C_c^1(\mathbb{R}^n),$$
is given by Eq. (5.3) (line 736):
$$C_{n,k,\alpha,\beta}^{\text{printed}} = \frac{(k + 2\alpha)^2 - \bigl[\sqrt{\max(K, n - k)} - (n - k)^2\bigr]}{4}, \qquad K = (n + 2\alpha)^2 - (n + 2\alpha + 2\beta)^2.$$

### Note

The printed expression in Eq. (5.3) contains two typographical shifts relative to the quadratic
optimization carried out immediately below it in lines 741–747 (and relative to the codimension-one
formula Eq. (1.7) of Theorem 1.1 as well as Musina–Nazarov's general-$k$ result):

1. Inside the maximum, $n - k$ appears in place of $(n - k)^2$.
2. The exponent $2$ on the bracketed difference $\bigl[\sqrt{\max(K, (n - k)^2)} - (n - k)\bigr]^2$
   is placed inside the bracket on $(n - k)$ instead of outside the bracket.

Consequently, the printed formula `mn2PrintedConst` both exceeds the true sharp constant for some
valid parameters and falls below it for others:

- **Failure of the inequality at $(n, k, \alpha, \beta) = (3, 1, 0, 0)$**:
  All standing hypotheses of Eq. (5.1) hold ($n = 3 \ge 2$, $1 \le k = 1 \le 2$, $p = 2$,
  $k + 2\alpha = 1 > 0$, $2(\alpha + \beta) = 0 > -3$), with $K = 0$. The true sharp constant is
  $$C_{3,1,0,0} = \frac{1^2 - (\sqrt{\max(0, 4)} - 2)^2}{4} = \frac{1}{4},$$
  whereas the printed expression evaluates to
  $$C_{3,1,0,0}^{\text{printed}} = \frac{1^2 - (\sqrt{\max(0, 2)} - 4)}{4} = \frac{5 - \sqrt{2}}{4} \approx 0.8964 > \frac{1}{4}.$$
  (Note that $(C_{3,1,0,0}^{\text{printed}})^2 \approx 0.8036 > 1/4$ as well, so the printed value
  also fails if interpreted as an unsquared $L^2$-norm constant.)

- **Mismatch at $k = n - 1$ for $(n, k, \alpha, \beta) = (3, 2, -1/2, -1/2)$**:
  Here $n - k = 1$ and $K = 3 > 1$, so the true sharp constant from Theorem 1.1 (Eq. (1.7))
  and Remark 2.2 (Eq. (2.12)) is $(2\sqrt{3} - 3)/4 \approx 0.1160$, whereas the printed
  expression Eq. (5.3) evaluates to $(2 - \sqrt{3})/4 \approx 0.0670 < (2\sqrt{3} - 3)/4$.

### Verified counterexample in Lean

All results live in `namespace Papers.arxiv_2411_12322`:

- `mn2PrintedConst` (`Papers/arxiv_2411_12322/OptimalParameters.lean`): exact definition of the
  printed right-hand side of Eq. (5.3).
- `sharpConstL2_three_one_zero_zero` and `mn2PrintedConst_three_one_zero_zero_gt`
  (`Papers/arxiv_2411_12322/OptimalParameters.lean`): proves `sharpConstL2 3 1 0 0 = 1 / 4` and
  `sharpConstL2 3 1 0 0 < mn2PrintedConst 3 1 0 0`.
- `mn2PrintedConst_three_two_neg_half_lt` (`Papers/arxiv_2411_12322/OptimalParameters.lean`):
  proves `mn2PrintedConst 3 2 (-1 / 2) (-1 / 2) < sharpConstL2 3 2 (-1 / 2) (-1 / 2)`.
- `mn2PrintedConst_counterexample_three_one_zero_zero`
  (`Papers/arxiv_2411_12322/SharpL2Optimality.lean`): constructs a function
  $u \in C_c^1(\mathbb{R}^3)$ (supported in $\mathbb{R}^3 \setminus \{x_1 = 0\}$) with
  $\int_{\mathbb{R}^3} u^2 \, dx > 0$ satisfying
  $$\int_{\mathbb{R}^3} x_1^2 |\nabla u|^2 \, dx < C_{3,1,0,0}^{\text{printed}} \int_{\mathbb{R}^3} u^2 \, dx.$$

### Amended statement

Replacing Eq. (5.3) by
$$C_{n,k,\alpha,\beta} = \frac{(k + 2\alpha)^2 - \bigl[\sqrt{\max(K, (n - k)^2)} - (n - k)\bigr]^2}{4}$$
(`sharpConstL2` in `Papers/arxiv_2411_12322/OptimalParameters.lean`) restores exact agreement with
Theorem 1.1 at $k = n - 1$ (`sharpConstL2_sub_one_eq`) and yields the sharp constant for every
$1 \le k < n$, $k + 2\alpha > 0$, and $2(\alpha + \beta) > -n$:

- **Inequality**: `anisotropic_hardy_l2_general` (`Papers/arxiv_2411_12322/SharpL2Hardy.lean`).
- **Sharpness**: `anisotropic_hardy_l2_general_sharp`, `anisotropic_hardy_l2_general_le_sharpConstL2`,
  and `anisotropic_hardy_l2_general_sharp_eLpNorm`
  (`Papers/arxiv_2411_12322/SharpL2Optimality.lean`).

## Source & Attribution

- **Title**: *On Sharp Anisotropic Hardy Inequalities*
- **Author(s)**: Xia Huang, Dong Ye
- **Copyright**: Copyright © 2025 Xia Huang, Dong Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12322 (`arXiv:2411.12322v3`); DOI: https://doi.org/10.1093/imrn/rnaf110; International Mathematics Research Notices
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled theorems, lemmas, propositions, and mathematical remarks in
`main.tex` (up to `\end{document}`) are formalized on canonical
Euclidean carriers (`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.volume`, `eLpNorm`, `ContDiff ℝ 1`,
`HasCompactSupport`, `gradient`) under standard Lean axioms:

- **Local integrability characterizations** (Eq. (1.5), Eq. (1.8), Eq. (5.1)):
  exact iff conditions for anisotropic weights $|y|^\alpha |x|^\beta \in L^p_{\mathrm{loc}}(\mathbb{R}^n)$
  and the three CKN weights.
- **Section 1 Picone and divergence identities** (Eq. (1.12), Eq. (1.11), Eq. (1.13),
  Eq. (1.14), Eq. (1.15), Remark 1.4 for $p = 1$ at $C^{1,1}$ regularity, and Eq. (1.16)):
  formalized on open subsets $\Omega \subseteq E$ of finite-dimensional real inner product spaces
  in `PaperLib/Analysis/Sobolev/PiconeIdentity.lean` (with the locally Lipschitz / $C^{1,1}$
  extension for Remark 1.4 in `PaperLib/Analysis/Sobolev/LipschitzPicone.lean` and
  `hardy_l1_of_locallyLipschitz_gradient` in `Papers/arxiv_2411_12322/SharpLpHardy.lean`), and on
  boundaryless smooth Riemannian manifolds $(\mathcal{M}, g)$ against `riemannianVolume` in
  `PaperLib/Geometry/Riemannian/PiconeIdentity.lean` (including a curved-manifold witness on
  $S^2 \subset \mathbb{R}^3$).
- **Sharp $L^2$ anisotropic Hardy inequalities** (Theorem 1.1, amended Theorem B for $p = 2$,
  Remark 2.2 including Eqs. (2.12), (1.2), and (1.1), and Remark 2.3 on
  the two-dimensional anisotropic Leray inequality on $\mathbb{B}^2$): both the inequalities and
  optimality of the sharp constants in every regime (`K > (n - k)^2` and `K ≤ (n - k)^2`),
  following the paper's quadratic optimization, Lemma 2.1, and dyadic excision
  extension from $C_c^1(\mathbb{R}^n \setminus \{y = 0\})$ to $C_c^1(\mathbb{R}^n)$.
- **Sharp $L^p$ anisotropic Hardy inequalities ($p \ge 1$)** (Theorem A (Eq. (1.3)), Theorem B
  part 1 (Eq. (5.2)), Theorem 1.2, Theorem 5.1): unconditional existence for all
  $p \ge 1$ and $1 \le k < n$, sharp constant $((k + p\alpha)/p)^p$ for $\beta \ge 0$ (both
  inequality and sharpness), and explicit lower bound $((k + p\alpha + p\beta)/p)^p$ for
  $\beta < 0$ with $k + p(\alpha + \beta) > 0$. Both the $p$-th power integral statements and the
  equivalent `eLpNorm` statements (with constant $C^{1/p}$) are provided.
- **Anisotropic $L^p$ Caffarelli–Kohn–Nirenberg inequalities ($p > 1$)** (Theorem 1.3
  (Eq. (1.10)) plus general $1 \le k < n$, and Remark 4.1 on
  $C_c^1(\mathbb{R}^n \setminus \{0\})$): both the inequalities (via smooth regularization of the
  weight and divergence-Picone identity) and optimality in every claimed regime (both
  $\gamma_3 - \gamma_2 + 1 > 0$, $(\gamma_2 + \alpha)p \ge p - n$ and
  $\gamma_3 - \gamma_2 + 1 < 0$, $(\gamma_2 + \alpha)p \le p - n$ for Remark 4.1).
- **Note**: Eq. (5.3) in Section 5 (Theorem B, $p = 2$) contains a
  typographical shift; see `## Formalization Notes` for details, the Lean $C_c^1(\mathbb{R}^3)$
  counterexample, and the repaired general-$k$ theorem.

## Section-to-Module Mapping

All paper declarations reside in `namespace Papers.arxiv_2411_12322` and are re-exported by
`Papers/arxiv_2411_12322.lean`.

| Paper section / result | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1 & 5: local integrability (Eqs. (1.5), (1.8), (5.1)) | `Papers/arxiv_2411_12322/Defs.lean` | `projSub`, `projOrth`, `projPrime`, `locallyIntegrable_anisotropic_weight_rpow_iff`, `locallyIntegrable_anisotropic_prime_rpow_iff`, `locallyIntegrable_ckn_weights_iff`, `eLpNorm_le_iff_integral_rpow_le` |
| Sec. 1: Euclidean Picone & divergence identities (Eqs. (1.12), (1.11), (1.13), (1.14), (1.15), (1.16)) | `PaperLib/Analysis/Sobolev/PiconeIdentity.lean` | `MeasureTheory.euclideanDiv`, `piconeResidual`, `setIntegral_mul_norm_gradient_sq_eq_vectorField`, `setIntegral_mul_norm_gradient_sq_eq_quotient`, `setIntegral_mul_norm_gradient_rpow_add_eq_picone`, `setIntegral_mul_norm_gradient_rpow_eq_picone`, `setIntegral_mul_norm_gradient_rpow_ge_hardy`, `setIntegral_mul_norm_gradient_ge_hardy_one`, `setIntegral_ckn_eq_with_residual`, `setIntegral_ckn_le` |
| Sec. 1: Remark 1.4 ($p = 1$, $f \in C^{1,1}(\Omega)$ with $\|\nabla f\| > 0$) | `PaperLib/Analysis/Sobolev/LipschitzPicone.lean`, `Papers/arxiv_2411_12322/SharpLpHardy.lean` | `MeasureTheory.setIntegral_mul_norm_gradient_ge_hardy_one_of_locallyLipschitzOn`, `hardy_l1_of_locallyLipschitz_gradient` |
| Sec. 1: Riemannian manifold $L^p$ Picone & CKN identities (Eqs. (1.13), (1.16)) | `PaperLib/Geometry/Riemannian/PiconeIdentity.lean` | `MeasureTheory.integral_riemannianVolume_mul_norm_mgradient_rpow_add_eq_picone`, `MeasureTheory.setIntegral_riemannianVolume_mul_norm_mgradient_rpow_eq_picone`, `MeasureTheory.integral_riemannianVolume_ckn_eq_with_residual`, `MeasureTheory.integral_riemannianVolume_ckn_le`, `MeasureTheory.integral_riemannianVolume_picone_witness` |
| Sec. 2–5: sharp constants, quadratic optimization, Lemma 2.1, CKN reduction (Eq. (4.1)) | `Papers/arxiv_2411_12322/OptimalParameters.lean` | `hardyParamK`, `sharpConstL2`, `sharpConstL2Prime`, `sharpConstLp`, `mn2PrintedConst`, `exists_theta_lambda_eq_sharpConstL2`, `quadG1_le_sharpConstL2_of_quadH2_nonneg`, `lemma_log_cutoff_asymp`, `ckn_exponent_reduction`, `mn2PrintedConst_three_one_zero_zero_gt`, `mn2PrintedConst_three_two_neg_half_lt` |
| Sec. 2–4: anisotropic calculus, excision cutoffs, density extension, smooth weight regularization | `Papers/arxiv_2411_12322/AnisotropicCalculus.lean` | `anisotropicOpen`, `euclideanDiv_weight_projSub_smul`, `euclideanDiv_weight_id_smul`, `excisionCutoff`, `anisotropic_hardy_extend_to_all`, `regNormProjSub`, `regNorm`, `exists_integrable_dominator_regWeight` |
| Sec. 2 & 5: Theorem 1.1, Theorem B ($p = 2$, repaired), Remark 2.2 (Eqs. (2.12), (1.2), (1.1)), Remark 2.3 (Leray on $\mathbb{B}^2$) | `Papers/arxiv_2411_12322/SharpL2Hardy.lean` | `l2_hardy_weight_identity`, `anisotropic_hardy_l2_general`, `anisotropic_hardy_l2_general_eLpNorm`, `anisotropic_hardy_l2`, `anisotropic_hardy_l2_eLpNorm`, `anisotropic_hardy_l2_neg_half`, `anisotropic_hardy_l2_three_neg_half`, `anisotropic_hardy_l2_three_li_yan`, `leray_div_identity`, `anisotropic_leray_disc_two` |
| Sec. 2 & 5: Sharpness for Theorem 1.1, amended Theorem B ($p = 2$), Remark 2.2, and counterexample to printed Eq. (5.3) | `Papers/arxiv_2411_12322/SharpL2Optimality.lean` | `anisotropic_hardy_l2_general_sharp`, `anisotropic_hardy_l2_general_le_sharpConstL2`, `anisotropic_hardy_l2_sharp`, `anisotropic_hardy_l2_le_sharpConstL2Prime`, `anisotropic_hardy_l2_neg_half_sharp`, `anisotropic_hardy_l2_three_neg_half_sharp`, `mn2PrintedConst_counterexample_three_one_zero_zero` |
| Sec. 1, 3 & 5: Remark 1.4 ($C^{1,1}$), Theorem A (Eq. (1.3)), Theorem B part 1 (Eq. (5.2)), Theorem 1.2, Theorem 5.1 (inequalities) | `Papers/arxiv_2411_12322/SharpLpHardy.lean` | `hardy_l1_of_locallyLipschitz_gradient`, `anisotropic_hardy_lp_general_beta_nonneg`, `anisotropic_hardy_lp_general_beta_neg`, `anisotropic_hardy_lp_prime_beta_nonneg`, `anisotropic_hardy_lp_prime_beta_neg`, `theorem_B_existence`, `theorem_B_existence_eLpNorm`, `theorem_A_li_yan`, `theorem_A_li_yan_eLpNorm` |
| Sec. 3 & 5: Sharpness for Theorem 1.2 and Theorem 5.1 ($\beta \ge 0$) | `Papers/arxiv_2411_12322/SharpLpOptimality.lean` | `anisotropic_hardy_lp_general_sharp`, `anisotropic_hardy_lp_general_le_sharpConstLp`, `anisotropic_hardy_lp_general_sharp_eLpNorm`, `anisotropic_hardy_lp_prime_sharp`, `anisotropic_hardy_lp_prime_le_sharpConstLp`, `anisotropic_hardy_lp_prime_sharp_eLpNorm` |
| Sec. 4: Theorem 1.3 (Eq. (1.10), general $k$) and Remark 4.1 (inequalities) | `Papers/arxiv_2411_12322/AnisotropicCKN.lean` | `anisotropic_ckn_inequality_general`, `anisotropic_ckn_inequality`, `anisotropic_ckn_eLpNorm`, `remark_4_1_dfll_inequality`, `remark_4_1_dfll_eLpNorm` |
| Sec. 4: Sharpness for Theorem 1.3 (Eq. (1.10)) | `Papers/arxiv_2411_12322/AnisotropicCKNOptimality.lean` | `anisotropic_ckn_sharp_general`, `anisotropic_ckn_sharp`, `anisotropic_ckn_le_sharpConst`, `anisotropic_ckn_sharp_eLpNorm` |
| Sec. 4: Sharpness for Remark 4.1 in both parameter regimes | `Papers/arxiv_2411_12322/AnisotropicDFLLOptimality.lean` | `remark_4_1_dfll_sharp_pos_general`, `remark_4_1_dfll_sharp_neg_general`, `remark_4_1_dfll_sharp_pos`, `remark_4_1_dfll_sharp_neg`, `remark_4_1_dfll_sharp`, `remark_4_1_dfll_le_sharpConst`, `remark_4_1_dfll_sharp_eLpNorm` |

## Supporting Reusable Library Modules

Five general, paper-independent library modules were added under `PaperLib/` and imported
directly as leaves:

- `PaperLib/Analysis/Asymptotics/LogCutoff.lean`: smooth dyadic cutoffs (`Real.dyadicCutoff`)
  and logarithmic excision integral asymptotics.
- `PaperLib/Analysis/Sobolev/PiconeIdentity.lean`: Euclidean divergence, divergence theorem for
  compactly supported $C^1$ fields, $L^2$/$L^p$/$L^1$ Picone identities, and weighted CKN Picone
  estimates.
- `PaperLib/Analysis/Sobolev/LipschitzPicone.lean`: locally Lipschitz Euclidean divergence
  integration by parts via Rademacher's theorem and $C^{1,1}$ weighted $L^1$ Hardy inequalities.
- `PaperLib/Geometry/Riemannian/PiconeIdentity.lean`: weighted $L^p$ ($p > 1$) vector-field
  and quotient Picone identities, Hardy inequalities, and CKN identities on boundaryless smooth
  Riemannian manifolds against `riemannianVolume`, with a non-vacuity witness on $S^2 \subset \mathbb{R}^3$.
- `PaperLib/MeasureTheory/Integral/CylindricalSpherical.lean`: real Beta and trigonometric power
  integrals, spherical-volume transfer, and cylindrical-spherical integration on product Euclidean
  spaces.

## Building

```bash
lake build
```
