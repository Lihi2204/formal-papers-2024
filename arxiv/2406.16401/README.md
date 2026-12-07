# Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sen-Peng Eu, Tung-Shan Fu, and Yuan-Hsun Lo**, *Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances*, EPTCS 403, 2024, pp. 87–91 (`arXiv:2406.16401v1`).

## Source & Attribution

- **Title**: *Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances*
- **Author(s)**: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo
- **Copyright**: Copyright © 2024 Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16401 (`arXiv:2406.16401v1`); DOI: https://doi.org/10.4204/EPTCS.403.19; EPTCS 403, 2024, pp. 87-91
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, intermediate lemma, proposition, theorem, corollary, display formula, and table entry in `arXiv:2406.16401v1` is formalized inside `namespace Papers.arxiv_2406_16401` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

In addition, the reusable paper-independent formal Jacobi continued fraction theory and Flajolet's Motzkin continued fraction theorem are developed in `PaperLib.Combinatorics.LatticePath.JFraction` under standard Lean axioms.

## Module Map

| Module | Contents |
| :--- | :--- |
| `PaperLib/Combinatorics/LatticePath/JFraction.lean` | Formal Jacobi continued fractions (`PowerSeries.jacobiFraction`), 1- and 2-level rational truncations (`PowerSeries.jacobiFraction_eq_of_lam_eq_zero`, `PowerSeries.jacobiFraction_eq_of_lam_two_eq_zero`), first-return decomposition of Motzkin paths, and Flajolet's $J$-fraction theorem (`Combinatorics.motzkinSeries_eq_jacobiFraction`, `Combinatorics.coeff_jacobiFraction_eq_motzkinWeightSum`). |
| `Papers/arxiv_2406_16401/PermutationDepth.lean` | Inversion count and sign parity (`inversionCount`, `sign_eq_neg_one_pow_inversionCount`), transposition-factorization depth (`factorizationDepth`), upper-displacement depth (`depth`), Petersen–Tenner characterization (Equations (1.1)–(1.2) and total displacement: `factorizationDepth_eq_depth`, `two_mul_depth_eq_totalDisplacement`), crossing-segment decomposition (`sum_crossingCount_eq_depth`), and Biane's local inversion decomposition (`inversionCount_eq_sum_bianeInversion`). |
| `Papers/arxiv_2406_16401/WeightedMotzkin.lean` | 3-colored weighted Motzkin paths (`ColoredMotzkinStep`, `WeightedMotzkinPath`, Equation (1.5)), area–depth exponent bridge (`WeightedMotzkinPath.tWeight_eq_area`), merged-horizontal paths at $p = 1$ (`CombinedMotzkinStep`, `CombinedWeightedMotzkinPath`, `weightedMotzkinPathEquivCombined`), generating-sum reduction to `Combinatorics.motzkinWeightSum` (`sum_weightedMotzkinPath_weight_eq_motzkinWeightSum`), and path reflection (`WeightedMotzkinPath.reflect`). |
| `Papers/arxiv_2406_16401/EulerParity.lean` | Euler numbers (`Nat.eulerZigzag`, `eulerZigzag_five`), down-up alternating permutations (`card_downUpPerms_eq_eulerZigzag`), exponential generating series $(1 + \sin X) / \cos X$ (`one_add_sin_mul_inv_cos_eq_mk_card_downUpPerms`), Hirzebruch–Worpitzky Eulerian polynomial identity (`hirzebruchEulerianPoly_eq_binomial_sum`), and Euler's signed excedance parity identity (Theorem 1.2(ii): `sum_perm_neg_one_pow_excedanceCount_of_odd`, `sum_perm_neg_one_pow_excedanceCount_of_even`, `sum_perm_neg_one_pow_excedanceCount`). |
| `Papers/arxiv_2406_16401/BianeForward.lean` | Forward Biane map `toWeightedMotzkinPath : Perm (Fin n) → WeightedMotzkinPath n`, four-statistic preservation (`qWeight_toWeightedMotzkinPath`, `pWeight_toWeightedMotzkinPath`, `sWeight_toWeightedMotzkinPath`, `tWeight_toWeightedMotzkinPath`, `weight_toWeightedMotzkinPath`), and reverse-conjugation reflection (`revConj`, `toWeightedMotzkinPath_revConj`). |
| `Papers/arxiv_2406_16401/BianeInverse.lean` | Open-arc reconstruction state machine (`BianeState`, `bianeStepRun`, `bianeRun`), inverse Biane map `ofWeightedMotzkinPath : WeightedMotzkinPath n → Perm (Fin n)`, and right-inverse proof (`toWeightedMotzkinPath_ofWeightedMotzkinPath`). |
| `Papers/arxiv_2406_16401/BianeBijection.lean` | Left-inverse proof (`ofWeightedMotzkinPath_toWeightedMotzkinPath`), bundled equivalences (`bianeBijection`, `bianeCombinedBijection`), Guay-Paquet–Petersen surjective map (`guayPaquetPetersenMap`, `surjective_guayPaquetPetersenMap`, `sum_height_guayPaquetPetersenMap_eq_depth`), Theorem 1.1 / Equation (1.6) (`sum_perm_weight_eq_coeff_jacobiFraction`, `permWeightSeries_eq_jacobiFraction`), and Equation (1.4) (`sum_perm_pow_depth_eq_coeff_jacobiFraction`, `permDepthSeries_eq_jacobiFraction`). |
| `Papers/arxiv_2406_16401/DepthInvolution.lean` | Bit-pair encoding of `CombinedMotzkinStep`, adjacent two-step sign-reversing involution (`combinedMotzkinInvolution`, `depthBalanceInvolution`), simultaneous $\pm 1$ statistic shifts (`depthBalanceInvolution_stat_diff`, `depthBalanceInvolution_ne_self_iff`), fixed-point counts (`card_fixedPoints_depthBalanceInvolution`), and Theorem 1.2 (`sum_perm_neg_one_pow_depth`, `card_even_depth_eq_card_odd_depth_of_even`, `card_even_depth_eq_card_odd_depth_add_eulerZigzag_of_odd`). |
| `Papers/arxiv_2406_16401/SignImbalance.lean` | Theorem 1.3 / Equation (1.7) (`sum_perm_sign_imbalance_eq_one_sub_pow`, `sum_perm_sign_mul_pow_eq_one_sub_pow`), derangement sign-imbalance polynomials $F_n(s, t)$ on `derangements (Fin n)` (Equation (1.8): `derangementSignImbalance`), rational generating equation and 2-step recurrence (`derangementSignImbalance_functional_eq`, `derangementSignImbalance_add_three`), closed-form sum (`derangementSignImbalance_eq_sum`, `derangementDepthCoeff_eq`), explicit $F_1 \dots F_9$ and Table 1 entries (`derangementSignImbalance_one`..`derangementSignImbalance_nine`, `derangementDepthCoeff_two`..`derangementDepthCoeff_nine`), and Theorem 1.4 (`derangementBivariateLHS_eq_derangementBivariateRHS`, `tsum_derangementSignImbalance_bivariate_eq`). |
| `Papers/arxiv_2406_16401.lean` | Umbrella module re-exporting all eight modules of `Papers.arxiv_2406_16401`. |

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2406.16401v1`) | Lean Declarations (`namespace Papers.arxiv_2406_16401`) |
| :--- | :--- |
| Equations (1.1)–(1.2) & total displacement (Petersen–Tenner depth) | `factorizationDepth`, `depth`, `totalDisplacement`, `factorizationDepth_eq_depth`, `two_mul_depth_eq_totalDisplacement` |
| Equation (1.3) (Flajolet's $J$-fraction) | `PowerSeries.jacobiFraction`, `Combinatorics.motzkinSeries_eq_jacobiFraction`, `Combinatorics.coeff_jacobiFraction_eq_motzkinWeightSum` (in `PaperLib.Combinatorics.LatticePath.JFraction`) |
| Equation (1.4) & Guay-Paquet–Petersen map $\Phi$ | `guayPaquetPetersenMap`, `surjective_guayPaquetPetersenMap`, `sum_height_guayPaquetPetersenMap_eq_depth`, `sum_perm_pow_depth_eq_coeff_jacobiFraction`, `permDepthSeries_eq_jacobiFraction` |
| Equation (1.5) (3-colored weighted Motzkin paths $\mathcal{W}_n$) | `ColoredMotzkinStep`, `WeightedMotzkinPath`, `WeightedMotzkinPath.stepWeight`, `WeightedMotzkinPath.weight` |
| Theorem 1.1 & Equation (1.6) (Biane's bijection & 4-variable $J$-fraction) | `bianeBijection`, `weight_toWeightedMotzkinPath`, `sum_perm_weight_eq_motzkinWeightSum`, `sum_perm_weight_eq_coeff_jacobiFraction`, `permWeightSeries_eq_jacobiFraction` |
| Remarks after Theorem 1.1 (merged horizontal steps & reflection) | `bianeCombinedBijection`, `weight_bianeCombinedBijection`, `revConj`, `toWeightedMotzkinPath_revConj`, `WeightedMotzkinPath.reflect` |
| Section 1.2 Euler number EGF & Theorem 1.2(ii) (classical excedance parity) | `card_downUpPerms_eq_eulerZigzag`, `one_add_sin_mul_inv_cos_eq_mk_card_downUpPerms`, `sum_perm_neg_one_pow_excedanceCount_of_odd`, `sum_perm_neg_one_pow_excedanceCount_of_even`, `sum_perm_neg_one_pow_excedanceCount` |
| Theorem 1.2 (bijective depth & excedance parity balance) | `depthBalanceInvolution`, `depthBalanceInvolution_involutive`, `depthBalanceInvolution_stat_diff`, `depthBalanceInvolution_ne_self_iff`, `card_fixedPoints_depthBalanceInvolution`, `sum_perm_neg_one_pow_depth_of_odd`, `sum_perm_neg_one_pow_depth_of_even`, `sum_perm_neg_one_pow_depth`, `card_even_depth_eq_card_odd_depth_of_even`, `card_even_depth_eq_card_odd_depth_add_eulerZigzag_of_odd` |
| Theorem 1.3 & Equation (1.7) ($\mathfrak{S}_n$ sign-imbalance) | `permSignImbalance_functional_eq`, `sum_perm_sign_imbalance_eq_one_sub_pow`, `sum_perm_sign_mul_pow_eq_one_sub_pow` |
| Equation (1.8), $F_1 \dots F_5$, & Table 1 ($2 \le n \le 9$) | `derangementSignImbalance`, `derangementSignImbalance_eq_sum`, `derangementDepthCoeff_eq`, `derangementSignImbalance_one`..`derangementSignImbalance_nine`, `derangementDepthCoeff_two`..`derangementDepthCoeff_nine` |
| Theorem 1.4 (derangement bivariate generating function) | `derangementBivariateLHS_eq_derangementBivariateRHS`, `hasSum_derangementSignImbalance_bivariate`, `hasSum_derangementDepth_bivariate`, `tsum_derangementSignImbalance_bivariate_eq` |

## Formalization Notes

- **Authors**: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo
- **Source**: `arXiv:2406.16401v1` (EPTCS 403, 2024, pp. 87–91; DOI `10.4204/EPTCS.403.19`)
