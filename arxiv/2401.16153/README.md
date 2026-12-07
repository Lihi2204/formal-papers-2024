# On the Best Constants in Khintchine Type Inequalities for Martingales (`arXiv:2401.16153`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Grigori A. Karagulyan, *On the best constants in Khintchine type inequalities for martingales* (`arXiv:2401.16153`, *Proceedings of the American Mathematical Society*, DOI: `10.1090/proc/17420`).

## Scope

All compiled theorems, lemmas, corollaries, sharpness results, and the Section 5 counterexample at $p = 5/2$ are formally proved in `namespace Papers.arxiv_2401_16153` with zero `sorry`s, solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero megatheorems.

## Module Map

- [`Papers/arxiv_2401_16153.lean`](Papers/arxiv_2401_16153/): Umbrella re-export module.
- [`Defs.lean`](Papers/arxiv_2401_16153/Defs.lean): Canonical probability space `[0, 1)` (`UnitIco`, `unitIcoMeasure`), discrete partition filtrations (`DiscretePartitionFiltration`, `IsKDyadic`, `IsDyadic`), discrete martingale-difference systems (`DiscreteMDSystem`), bridge to Mathlib's `MeasureTheory.Martingale` (`martingale_partialSum`), Chang–Wilson–Wolff and classical square functions (`eCwwSquareFn`, `cwwSquareFn`, `classicalSquareFn`), Khintchine ratio (`ratio`), best constants (`A_const_prop`, `A_const`), and monotonicity `A_{p,n} ≤ A_{p,n+1}` (`A_const_le_succ`).
- [`CalculusLemmas.lean`](Papers/arxiv_2401_16153/CalculusLemmas.lean): Lemmas 3.1–3.4 of Section 3:
  - Lemma 3.1 (`L3`, Komorowski): `lemma_L3_strictMonoOn`, `lemma_L3_monoOn`.
  - Lemma 3.2 (`L4`, Whittle): `lemma_L4_le`, `lemma_L4_eq_iff`, `lemma_L4_le_of_three_le`.
  - Lemma 3.3 (`L6`, discrete-cube form): `lemma_L6_cube_le`, `lemma_L6_cube_eq_iff`, `lemma_L6_cube_le_of_three_le`.
  - Lemma 3.4 (`L8`): `lemma_L8_integral_monoOn`, `lemma_L8_integral_strictMonoOn`, `lemma_L8_lintegral_monoOn`, `lemma_L8_Ioo_monoOn`.
- [`HaarRademacher.lean`](Papers/arxiv_2401_16153/HaarRademacher.lean): Dyadic filtration (`dyadicPartitionFiltration`), Haar functions (`haarFun`, Eq. (1.5)), Rademacher functions (`rademacherFun`), Haar and Rademacher MD-systems (`haarMDSystem`, `rademacherMDSystem`), constants `A_haar`, `A_rademacher`, `rademacherUnitNorm`, `khintchineGaussianConst`, measure-preserving cube bridge (`measurePreserving_dyadicBits`, `rademacherUnitNorm_eq_cube`), inequality chain (1.11), and dyadic-to-Haar isomorphism (`exists_haarMDSystem_of_isDyadic`).
- [`Theorem1.lean`](Papers/arxiv_2401_16153/Theorem1.lean): Section 2 intermediate property `SatisfiesIP`, Relation R1 (`exists_IP_of_isKDyadic`, `A_const_kDyadic_eq_IP`), Relation R2 (`exists_succ_kDyadic_of_IP`, `A_const_IP_eq_succ_kDyadic`), inductive step (2.4) (`A_const_kDyadic_eq_succ`), and reduction to dyadic filtrations (`A_const_eq_A_dyadic`).
- [`Theorem2.lean`](Papers/arxiv_2401_16153/Theorem2.lean): Lemma 3.3 on `[0, 1)` (`lemma_L6_rademacher_le`, `lemma_L6_rademacher_eq_iff`), `m`-Rademacher MD-systems (`DiscreteMDSystem.IsMRademacher`), Procedure 1 (`procedure1_haar`), Procedure 2 (`procedure2_haar`), inductive step (3.16) (`A_const_mRademacher_eq_pred`), and sharp Haar/Rademacher/dyadic constants for $p \ge 3$ (`A_haar_eq_rademacherUnitNorm`, `A_rademacher_eq_rademacherUnitNorm`, `A_const_dyadic_eq_rademacherUnitNorm`).
- [`CLTAndExamples.lean`](Papers/arxiv_2401_16153/CLTAndExamples.lean): Standard Gaussian $L^p$ moment formula (`integral_abs_rpow_gaussianReal`), CLT limit (Eq. (1.17)) (`tendsto_rademacherUnitNorm`, `tendsto_rademacherUnitNorm_pow_two_mul`), even-moment upper bound (`rademacherUnitNorm_pow_two_mul_le`), binomial series `(1 - 2\lambda)^{-1/2}` (`hasSum_centralBinom_div_two_pow`), and Section 5 counterexample at $p = 5/2$ (`rademacherUnitNorm_two_rpow`, `rademacherUnitNorm_three_rpow`, `section5_counterexample`).
- [`Corollaries.lean`](Papers/arxiv_2401_16153/Corollaries.lean): Main headline results:
  - Theorem 1.1 (`T1`): `theorem1_A_const_eq_A_haar`, `theorem1`.
  - Theorem 1.2 (`T2`, Eq. (1.15)): `theorem2_best_constants`.
  - Corollary 1.1 (`C1`, Eq. (1.16)): `corollary1_khintchine_bound`, `corollary1_sharp`.
  - Asymptotic Khintchine bound (Eq. (1.18)) & unrestricted constants $A_p$ (Section 1.3, Eq. (1.12)): `rademacherUnitNorm_mono`, `rademacherUnitNorm_le_khintchineGaussianConst`, `asymptotic_khintchine_bound`, `dyadic_asymptotic_khintchine_bound`, `A_global`, `A_global_haar`, `A_global_rademacher`, `A_global_eq_khintchineGaussianConst`, `tendsto_A_const_A_global`, `A_global_eq_iSup`.
  - Corollary 1.2 (`C2`, Eq. (1.19)): `corollary2_haar_inequality`.
  - Corollary 1.3 (`C3`, Eq. (1.20)): `corollary3_subgaussian_bound`, `corollary3_sharp`.
  - Corollary 1.4 (`C4`, Eq. (1.22)): `corollary4_orlicz_bound`, `corollary4_sharp` (stated on canonical `ProbabilityTheory.orliczPsiNorm 2`, Eq. (1.21)).

## Source & Attribution

- **Title**: *On the best constants in Khintchine type inequalities for martingales*
- **Author(s)**: Grigori A. Karagulyan
- **Copyright**: Copyright © 2025 Grigori A. Karagulyan
- **Source**: https://arxiv.org/abs/2401.16153 (`arXiv:2401.16153v1`); DOI: https://doi.org/10.1090/proc/17420; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
