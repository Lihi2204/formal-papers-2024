# Formalization of `arXiv:2408.07034v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang**, *On a determinant involving linear combinations of Legendre symbols* (`arXiv:2408.07034v5`, original language: English).

All compiled definitions, lemmas, propositions, theorems, and proofs in `LiuSunWang.tex` (`arXiv:2408.07034v5`) are formalized inside `namespace Papers.arxiv_2408_07034` with zero `sorry`s and under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.

## Source & Attribution

- **Title**: *On a determinant involving linear combinations of Legendre symbols*
- **Author(s)**: Keqin Liu, Zhi-Wei Sun, Li-Yuan Wang
- **Copyright**: Copyright © 2026 Keqin Liu, Zhi-Wei Sun, Li-Yuan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07034 (`arXiv:2408.07034v5`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: built on canonical Mathlib, TauCeti, and `PaperLib` carriers, including `Matrix (Fin m) (Fin m) R`, `Matrix.adjugate`, `legendreSym p`, `QuadraticAlgebra ℚ (p : ℚ) 0` and `QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0`, `NumberField.classNumber`, `NumberField.Units.torsion`, `DirichletCharacter.LFunction`, `gaussSum`, and `Complex.exp`.
- **Commutative-ring generality**: main determinant evaluations are proved over arbitrary commutative rings `R` (via integer-coefficient determinant transfer) as well as over arbitrary fields `F` with the rational invariants `a_p', b_p' ∈ ℚ`.

## Formalization Notes

- All statements in `LiuSunWang.tex` (`arXiv:2408.07034v5`) are formalized without modification to their mathematical content; the main determinant evaluations are additionally generalized from fields to arbitrary commutative rings `R`.

## Module Map

Root export module: [`Papers/arxiv_2408_07034.lean`](Papers/arxiv_2408_07034/).

1. [`MatrixPrelims.lean`](Papers/arxiv_2408_07034/MatrixPrelims.lean): adjugate row/column-zero and principal-cofactor formulas, constant-shift determinant linearity (Lemma 2.1), characteristic-free border/quadratic reductions, and Vsemirnov's Cauchy-sum ratio determinant (Lemma 4.2) with its symmetric and bordered specializations.
2. [`QuadraticFieldParams.lean`](Papers/arxiv_2408_07034/QuadraticFieldParams.lean): real and imaginary quadratic field carriers `ℚ(√p)` and `ℚ(√(-p))`, fundamental unit `ε_p > 1`, analytic class number formula `2 h_p log ε_p = √p L(1, (·/p))`, definitions and integrality of `a_p, b_p, a_p', b_p'`, Pell identity `p b_p'^2 - a_p'^2 = 1`, oddness of `h(-p)`, and Mordell's half-interval Legendre product sign formula.
3. [`HalfIntervalProducts.lean`](Papers/arxiv_2408_07034/HalfIntervalProducts.lean): cyclotomic logarithm identity `h_p log ε_p = -∑_{j=1}^{(p-1)/2} (j/p) log ‖1 - ζ^{-j}‖`, quotient product `∏ (1 + (j/p)ζ^{-j}) / (1 - (j/p)ζ^{-j}) = a_p' + b_p' √p`, and Lemma 4.3 ((4.5), (4.6)).
4. [`SectionTwoReduction.lean`](Papers/arxiv_2408_07034/SectionTwoReduction.lean): definitions `legendreComboMatrix` and `legendreSimpleMatrix`, linearity ((2.2)) and integer transfer, reduction of Theorem 1.1 to (1.7), (2.3), (2.4), (3.1), vanishing of `[c_{ij}]`, and the `p = 3` base case.
5. [`VsemirnovDecomp.lean`](Papers/arxiv_2408_07034/VsemirnovDecomp.lean): Vsemirnov's `vsemirnovZeta`, `vsemirnovV`, `vsemirnovDiag`, `vsemirnovD`, `vsemirnovU`, `vsemirnovX`, and `vsemirnovLambda`, together with cyclotomic product evaluations.
6. [`VsemirnovMatrixEq.lean`](Papers/arxiv_2408_07034/VsemirnovMatrixEq.lean): `vsemirnovAlpha`, evaluation of `d_{00}^2`, Lagrange-interpolation adjugate boundary identities, and Vsemirnov's matrix decomposition `[((j - i)/p)] = λ V D U D V`.
7. [`VsemirnovProducts.lean`](Papers/arxiv_2408_07034/VsemirnovProducts.lean): `[V1, Cor 2 (4.6)]`, determinant cancellation `(det V)^2 (det D)^2`, Vsemirnov's `f_1, f_2`, Jacobsthal pairing product `∏ (t_a + t_b)`, and normalization identities `vsemirnov_eq_4_10` and `vsemirnov_mod_four_eq_three_prod_eq`.
8. [`CaseThreeModFour.lean`](Papers/arxiv_2408_07034/CaseThreeModFour.lean): `det_vsemirnovU_mod_four_eq_three`, Chapman's evil determinant ((1.3)) for `p ≡ 3 (mod 4)`, `sunMpMatrix` (`M_p`) and Wang–Wu's (1.4) for `p > 3, p ≡ 3 (mod 4)`, and Section 3 (`M_p^*`, `A`, `B`, `B_*`) proving (1.7) and Theorem 1.1(ii) ((1.6)).
9. [`CaseOneModFour.lean`](Papers/arxiv_2408_07034/CaseOneModFour.lean): modified Vsemirnov decomposition (Lemma 4.4), Section 5 (`R(x)`, congruence by `G`, `I`, `J`, (5.13), (1.7) for `p ≡ 1 (mod 4)`), Theorem 1.1(i) ((1.5)), and Chapman's evil determinant ((1.3)) for `p ≡ 1 (mod 4)`.
10. [`MainTheorem.lean`](Papers/arxiv_2408_07034/MainTheorem.lean): Wang–Wu's (1.4) for `p ≡ 1 (mod 4)` and unified `det_sunMpMatrix`, unified (1.3), (1.7), (2.3), (2.4), unified `theorem1_commRing` / `theorem1_field`, `matrix_determinant_lemma`, and non-vacuity checks at `p = 3, 5, 7`.

## Source Correspondence

| Paper Item (`LiuSunWang.tex`) | Lean Declaration(s) | Module |
| --- | --- | --- |
| Theorem 1.1 ((1.5), (1.6)) | `theorem1_commRing`, `theorem1_field`, `theorem1_part1_commRing`, `theorem1_part1_field`, `theorem1_part2_commRing` | [`MainTheorem.lean`](Papers/arxiv_2408_07034/MainTheorem.lean), [`CaseOneModFour.lean`](Papers/arxiv_2408_07034/CaseOneModFour.lean), [`CaseThreeModFour.lean`](Papers/arxiv_2408_07034/CaseThreeModFour.lean) |
| (1.1), (1.2) | `realQuadAP`, `realQuadBP`, `realQuadAPrime`, `realQuadBPrime`, `realQuadAPrimeInt`, `realQuadBPrimeInt` | [`QuadraticFieldParams.lean`](Papers/arxiv_2408_07034/QuadraticFieldParams.lean) |
| Chapman–Vsemirnov (1.3) | `det_legendreDiff_full_commRing`, `det_legendreDiff_full_field` | [`MainTheorem.lean`](Papers/arxiv_2408_07034/MainTheorem.lean) |
| Wang–Wu (1.4) | `sunMpMatrix`, `det_sunMpMatrix_mod_four_eq_one`, `det_sunMpMatrix_mod_four_eq_three`, `det_sunMpMatrix` | [`CaseThreeModFour.lean`](Papers/arxiv_2408_07034/CaseThreeModFour.lean), [`MainTheorem.lean`](Papers/arxiv_2408_07034/MainTheorem.lean) |
| (1.7), (2.3), (2.4) | `det_legendreSimpleMatrix_commRing`, `det_legendreSimpleMatrix_field`, `det_legendreComboMatrix_zero_w_commRing`, `det_legendreComboMatrix_zero_xw_commRing` | [`MainTheorem.lean`](Papers/arxiv_2408_07034/MainTheorem.lean), [`SectionTwoReduction.lean`](Papers/arxiv_2408_07034/SectionTwoReduction.lean) |
| Lemma 2.1 ((2.1)), (2.2) | `det_const_add_eq_det_add_mul`, `det_legendreSimpleMatrix_linear` | [`MatrixPrelims.lean`](Papers/arxiv_2408_07034/MatrixPrelims.lean), [`SectionTwoReduction.lean`](Papers/arxiv_2408_07034/SectionTwoReduction.lean) |
| Section 3 (`M_p^*`, `A`, `B`, `B_*`, (3.1), (3.2)) | `det_legendreDiff_half_eq_zero_of_mod_four_eq_three`, `det_legendreSimpleMatrix_of_mod_four_eq_three` | [`SectionTwoReduction.lean`](Papers/arxiv_2408_07034/SectionTwoReduction.lean), [`CaseThreeModFour.lean`](Papers/arxiv_2408_07034/CaseThreeModFour.lean) |
| Lemma 4.1 (Matrix-Determinant Lemma) | `matrix_determinant_lemma` | [`MainTheorem.lean`](Papers/arxiv_2408_07034/MainTheorem.lean) |
| Lemma 4.2 | `det_cauchySumRatio_cleared`, `det_cauchySumRatio` | [`MatrixPrelims.lean`](Papers/arxiv_2408_07034/MatrixPrelims.lean) |
| Lemma 4.3, (4.5), (4.6) | `lemma_4_3_pos_neg`, `lemma_4_3_neg_neg`, `lemma_4_3_sum_half`, `lemma_4_3_sub_half` | [`HalfIntervalProducts.lean`](Papers/arxiv_2408_07034/HalfIntervalProducts.lean) |
| Lemma 4.4, (4.7) | `vsemirnovCMatrix`, `vsemirnovUTilde`, `vsemirnovCMatrix_eq` | [`CaseOneModFour.lean`](Papers/arxiv_2408_07034/CaseOneModFour.lean) |
| Section 5 (`R(x)`, (5.3), (5.4), `G`, `I`, `J`, (5.13)) | `vsemirnovRMatrix`, `det_vsemirnovRMatrix_eq_alpha_adj`, `det_vsemirnovG_conj_sub_eq`, `det_vsemirnovI_eq`, `det_vsemirnovJ_eq` | [`CaseOneModFour.lean`](Papers/arxiv_2408_07034/CaseOneModFour.lean) |
| Concrete non-vacuity checks (`p = 3, 5, 7`) | `realQuadBPrimeInt_five`, `realQuadAPrimeInt_five`, `theorem1_sanity_p3`, `theorem1_sanity_p5`, `theorem1_sanity_p7`, `sunMpMatrix_sanity_p5`, `sunMpMatrix_sanity_p7` | [`MainTheorem.lean`](Papers/arxiv_2408_07034/MainTheorem.lean) |
