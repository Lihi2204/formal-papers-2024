# Characterization of Probability Distributions on Some Locally Compact Abelian Groups Containing an Element of Order 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gennadiy Feldman, *Characterization of probability distributions on some locally compact Abelian groups containing an element of order 2* (`arXiv:2405.20087`, accepted for publication in *Journal of Mathematical Analysis and Applications*, DOI `10.1016/j.jmaa.2024.128579`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2405.20087`, accepted at *Journal of Mathematical Analysis and Applications*, DOI `10.1016/j.jmaa.2024.128579`).

### 1. Boundary Case $\varkappa = 0$ in Lemma 2.4

- **Source location**: `main.tex`, lines 245–283 (Lemma 2.4, equations (2), (3), and (4)).
- **Note**: Lemma 2.4 assumes $\sigma \ge 0$, $\sigma' \ge 0$, and $\mathfrak{m}, \mathfrak{m}', \varkappa \in \mathbb{R}$, defines $\phi(s, 0) = \exp(-\sigma s^2 + i \mathfrak{m} s)$ and $\phi(s, 1) = \varkappa \exp(-\sigma' s^2 + i \mathfrak{m}' s)$, and states that the signed measure $\mu$ on $\mathbb{R} \times \mathbb{Z}(2)$ with $\hat{\mu} = \phi$ is a probability distribution if and only if either
  $$0 < \sigma' < \sigma, \quad 0 < |\varkappa| \le \sqrt{\frac{\sigma'}{\sigma}} \exp\left(-\frac{(\mathfrak{m} - \mathfrak{m}')^2}{4(\sigma - \sigma')}\right)$$
  or
  $$\sigma = \sigma', \quad \mathfrak{m} = \mathfrak{m}', \quad |\varkappa| \le 1.$$
  When $\varkappa = 0$, the values of $\sigma'$ and $\mathfrak{m}'$ drop out of $\phi(s, 1) = 0$, and $\mu$ is the product of the Gaussian distribution $\gamma_{\sigma, \mathfrak{m}}$ on $\mathbb{R}$ with the uniform probability distribution $\frac{1}{2}(E_0 + E_1)$ on $\mathbb{Z}(2)$. Thus $\mu$ is always a probability distribution at $\varkappa = 0$ even when $(\sigma, \mathfrak{m}) \ne (\sigma', \mathfrak{m}')$, whereas neither the strict-variance condition (which requires $0 < |\varkappa|$) nor the equal-parameter condition (which requires $\sigma = \sigma'$ and $\mathfrak{m} = \mathfrak{m}'$) holds.
- **Lean counterexample**: `Papers.arxiv_2405_20087.lemma_le19_01_1_kappa_zero_counterexample` in `Papers/arxiv-2405.20087/ClassTheta.lean` exhibits $(\sigma, \sigma', \mathfrak{m}, \mathfrak{m}', \varkappa) = (1, 0, 0, 0, 0)$, where `realZModTwoGaussianMix 1 0 0 0 0` is a probability distribution on $\mathbb{R} \times \mathbb{Z}(2)$ with characteristic function `phiGaussianZModTwo 1 0 0 0 0`, while the disjunction of (3) and (4) is false.
- **Amended statements**:
  - `Papers.arxiv_2405_20087.isProb_realZModTwoGaussianMix_iff` (`ClassTheta.lean`) proves the sharp unconditional equivalence by adjoining the disjunct $\varkappa = 0$.
  - `Papers.arxiv_2405_20087.isProb_realZModTwoGaussianMix_iff_of_ne_zero` (`ClassTheta.lean`) proves that under the additional hypothesis $\varkappa \ne 0$, the equivalence holds verbatim with the disjunction of (3) and (4).
- **Impact on the paper**: None of the remaining definitions or theorems are affected. In Definition 2.5, the parameters $(\sigma, \sigma', \mathfrak{m}, \mathfrak{m}', \varkappa)$ are existentially quantified, so any $\varkappa = 0$ distribution is represented by taking $\sigma' = \sigma$ and $\mathfrak{m}' = \mathfrak{m}$ (verified in `inClassTheta_of_charFun_eq_phiGaussianZModTwo`). Furthermore, Lemma 2.6, Theorem 3.1, Remark 4.1, Lemma 4.3, and Proposition 4.4 all assume nonvanishing characteristic functions (forcing $\varkappa \ne 0$).

### 2. Minor Notation Notes in Theorem 3.1

- **Source location**: `main.tex`, Theorem 3.1 (Part II, lines 521–524, and Proof Step 6, line 898).
- **Note**: In Part II of Theorem 3.1, the statement writes $E_{x_j}$ while quantifying $g_j \in G$; in the formalization (`MainTheorem.lean`), this is rendered cleanly as `Measure.dirac (0, 0, g_j)`. In Step 6 of the proof (line 898), the text writes "put $\vartheta_1 = \vartheta$ if $\vartheta^{-1}$ is a distribution," whereas $\vartheta_1 = \vartheta^{-1}$ is required so that $\omega_2 = \omega_1 * \vartheta_1$; the theorem statement itself holds and is proved directly.

## Source & Attribution

- **Title**: *Characterization of probability distributions on some locally compact Abelian groups containing an element of order 2*
- **Author(s)**: Gennadiy Feldman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.20087v1 (`arXiv:2405.20087v1`); DOI: https://doi.org/10.1016/j.jmaa.2024.128579; Journal of Mathematical Analysis and Applications
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This formalization covers all compiled mathematical definitions, lemmas, propositions, remarks, and theorems in `main.tex` (`arXiv:2405.20087`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or unproved assumptions. All paper declarations reside in `namespace Papers.arxiv_2405_20087` and are exported through [`Papers/arxiv-2405.20087.lean`](Papers/arxiv_2405_20087/).

The paper generalizes Heyde's characterization of Gaussian distributions—by the symmetry of the conditional distribution of one linear form $L_2 = \xi_1 + \alpha \xi_2$ of independent random variables given another $L_1 = \xi_1 + \xi_2$—to locally compact Abelian groups of the form $X = \mathbb{R} \times F$, where $F$ is a finite Abelian group whose $2$-primary component is isomorphic to $\mathbb{Z}(2)$ (so $F \cong \mathbb{Z}(2) \times G$ with $G$ finite Abelian containing no elements of order $2$). Because of the element of order $2$, the characterized family enlarges from convolutions of Gaussian distributions to convolutions involving Feldman's class $\Theta$ on $\mathbb{R} \times \mathbb{Z}(2)$ together with distributions on $\mathbb{Z}(2) \times \ker(I + \alpha_G)$ differing by a probability factor on $\mathbb{Z}(2)$.

The formalization builds on `Mathlib`, `TauCeti` (Pontryagin duals, holomorphic logarithms, and Borel–Carathéodory bounds), and the general LCA Fourier–Stieltjes uniqueness and signed-measure convolution module `PaperLib.Analysis.Bochner.PontryaginSeparation`. Note that in `main.tex`, `\newtheorem{definition}[theorem]{Definition}` shares the section theorem counter with lemmas, so the definition of class $\Theta$ is numbered Definition 2.5 and the subsequent lemmas in Section 2 are Lemmas 2.6–2.9.

One statement discrepancy in Lemma 2.4 at $\varkappa = 0$ is documented with a compiling Lean counterexample and sharp repaired equivalences in `## Formalization Notes`.

## Section-to-Module Mapping

| Source item (`main.tex`) | Module | Key Lean declarations (`Papers.arxiv_2405_20087`) |
|:--- |:--- |:--- |
| §1 Preliminaries (`main.tex:128–181`) | [`CharFunAndCondSymmetry.lean`](Papers/arxiv_2405_20087/CharFunAndCondSymmetry.lean), [`ProductCharacters.lean`](Papers/arxiv_2405_20087/ProductCharacters.lean), [`ClassTheta.lean`](Papers/arxiv_2405_20087/ClassTheta.lean) | `negAut`, `adjointAut`, `annihilator`, `realZModTwoChar`, `realGroupChar`, `realZModTwoGroupChar`, `feldmanGaussian`, `IsGaussianReal` |
| Lemma 2.1 | [`CharFunAndCondSymmetry.lean`](Papers/arxiv_2405_20087/CharFunAndCondSymmetry.lean) | `IsCondSymm`, `heydeEq`, `isCondSymm_iff_charFun_eq`, `isCondSymm_iff_heydeEq` |
| Lemma 2.2 | [`FiniteAbelianHeyde.lean`](Papers/arxiv_2405_20087/FiniteAbelianHeyde.lean) | `kerOneAdd`, `finiteAbelian_odd_heyde_charFun_factor_balanced`, `finiteAbelian_odd_heyde_converse`, `finiteAbelian_odd_heyde_factor` |
| Lemma 2.3 | [`CharFunAndCondSymmetry.lean`](Papers/arxiv_2405_20087/CharFunAndCondSymmetry.lean) | `support_subset_annihilator_of_charFun_eq_one`, `ae_mem_annihilator_of_charFun_eq_one` |
| Lemma 2.4 | [`ClassTheta.lean`](Papers/arxiv_2405_20087/ClassTheta.lean) | `phiGaussianZModTwo`, `realZModTwoGaussianMix`, `isProb_realZModTwoGaussianMix_iff`, `isProb_realZModTwoGaussianMix_iff_of_ne_zero`, `realZModTwoGaussianMix_eq_conv_of_eq`, `lemma_le19_01_1_kappa_zero_counterexample` |
| Definition 2.5 | [`ClassTheta.lean`](Papers/arxiv_2405_20087/ClassTheta.lean) | `InClassTheta`, `inClassTheta_iff`, `exists_inClassTheta_of_strict`, `exists_inClassTheta_of_eq` |
| Lemma 2.6 | [`RealZModTwoHeyde.lean`](Papers/arxiv_2405_20087/RealZModTwoHeyde.lean) | `realZModTwoAut`, `exists_realZModTwoAut_of_aut`, `real_heyde_charFun_eq_gaussian`, `realZModTwo_heyde_charFun_inClassTheta`, `realZModTwo_heyde_inClassTheta` |
| Lemma 2.7 | [`FiniteAbelianHeyde.lean`](Papers/arxiv_2405_20087/FiniteAbelianHeyde.lean) | `lambdaSigned`, `tauDiscreteMeasure`, `isProb_conv_lambda_tau_iff` |
| Lemma 2.8 | [`EntireRidges.lean`](Papers/arxiv_2405_20087/EntireRidges.lean) | `charFunSliceComplex`, `integrable_exp_mul_abs_of_entire_charFun`, `entire_charFun_slice_and_norm_le`, `entire_zeroFree_order_two_eq_exp_quadratic`, `entire_heyde_ne_zero` |
| Lemma 2.9 | [`CharFunAndCondSymmetry.lean`](Papers/arxiv_2405_20087/CharFunAndCondSymmetry.lean) | `heydeEq_negAut_iff_exists_orderTwo_factor`, `isCondSymm_sub_add_iff_exists_orderTwo_factor` |
| §3 Reductions & Theorem 3.1 | [`MainTheorem.lean`](Papers/arxiv_2405_20087/MainTheorem.lean) | `isCondSymm_general_linearForms_iff`, `finiteAbelian_equiv_zmodTwo_prod_odd`, `realZModTwoGroupAut`, `exists_realZModTwoGroupAut_of_aut`, `main_heyde_charFun_ne_neg_one`, `main_heyde_charFun_eq_neg_one`, `main_heyde_theorem` |
| Remark 4.1 & witnesses | [`SharpnessAndComparison.lean`](Papers/arxiv_2405_20087/SharpnessAndComparison.lean) | `remark_sharpness_ne_neg_one`, `remark_sharpness_eq_neg_one`, `exists_inClassTheta_not_gaussian_conv_zmodTwo`, `main_heyde_theorem_nontrivial_witness` |
| Theorem 4.2 (`[Rima, Theorem 3.1]`) | [`SharpnessAndComparison.lean`](Papers/arxiv_2405_20087/SharpnessAndComparison.lean) | `realGroupAut`, `exists_realGroupAut_of_aut`, `heyde_real_prod_odd_finiteAbelian` |
| Lemma 4.3 | [`FactorUniqueness.lean`](Papers/arxiv_2405_20087/FactorUniqueness.lean) | `zmodTwoSignedOnProd`, `factorization_unique_up_to_zmodTwo_signedMeasure_params`, `factorization_unique_up_to_zmodTwo_signedMeasure` |
| Proposition 4.4 | [`FactorUniqueness.lean`](Papers/arxiv_2405_20087/FactorUniqueness.lean) | `factorization_unique_up_to_zmodTwo_shift_iff` |

## Building

```bash
lake build
```
