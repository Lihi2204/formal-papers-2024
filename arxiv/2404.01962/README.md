# Existence of Solutions to the Generalized Dual Minkowski Problem (`arXiv:2404.01962`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Existence of solutions to the generalized dual Minkowski problem* by
Mingyang Li, Yannan Liu, and Jian Lu (`arXiv:2404.01962`,
`main.tex`).

## Scope & Verification

All 4 main theorems and all 15 lemmas in `main.tex` are formalized
inside `namespace Papers.arxiv_2404_01962` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without external axiomatic pillars. Canonical convex geometry
and measure-theoretic carriers (`ConvexBody`, `Convex.IsStarBody`, `Convex.dualCurvatureMeasure`,
`Convex.dualMixedVolume`, `Convex.dualMixedEntropy`, `Convex.wulffShapeBody`,
`ConvexBody.IsEvenSphereMeasure`, and spherical surface measure `Measure.toSphere`) are imported
from `Mathlib`, `TauCeti`, and `PaperLib`.

See `## Formalization Notes` for formalization notes (none identified).

## Module Map

- `Papers/arxiv_2404_01962.lean`: Root export module for `Papers.arxiv_2404_01962`.
- `Papers/arxiv_2404_01962/Basic.lean`: Origin-symmetric sets (`IsOriginSymmetricSet`),
  great-subsphere and closed-hemisphere non-concentration (`NotConcentratedGreatSubsphere`,
  `NotConcentratedClosedHemisphere`), the $q$-th subspace mass inequality
  (`SatisfiesSubspaceMass`), and radial/support/dual-curvature identities (Sections 1–2).
- `Papers/arxiv_2404_01962/Variational.lean`: Variational functionals `dualMixedFunJ` and
  `dualEntropyFunJ`, and the variational formula `lemVari` (`lemVari_dualMixedVolume`,
  `lemVari_dualMixedEntropy`, Section 2).
- `Papers/arxiv_2404_01962/SphereRescaling.lean`: Diagonal scaling linear equivalences,
  coordinate-permutation invariance, and linear change of variables on the unit sphere
  (Section 3 auxiliary results).
- `Papers/arxiv_2404_01962/SphereIntegrals.lean`: Dimension-reducing formula `lemL`
  (`lemL_spherical_diag_reduce`), power-reducing formula `lemPRF` (`lemPRF_power_reducing`,
  `lemPRF_diag_power_reducing`), and diagonal spherical integral estimate `lemInt`
  (`lemInt_diag_sphere_estimate`, Section 3).
- `Papers/arxiv_2404_01962/SubspaceEntropy.lean`: Origin-centered ellipsoids (`ellipsoidSet`,
  `ellipsoidBody`), John ellipsoid representation, and the entropy-type integral lower bound
  `lemEnt` (`lemEnt_ellipsoid_entropy_lower_bound`, Section 4.1).
- `Papers/arxiv_2404_01962/PositiveQ.lean`: Ellipsoid dual mixed volume estimate `lem314`
  (`lem314_dualMixedVolume_ellipsoid_asymp`), minimizer existence `lem300`
  (`lem300_exists_minimizer_posQ`), Euler–Lagrange existence `lem317`
  (`lem317_minimizer_solves_gdMP`), general $0 < q < n$ existence `lemq0n`
  (`lemq0n_existence_posQ`), Theorem 1.1 (`thm1_existence_one_lt_q_lt_n`, $1 < q < n$), and
  Theorem 1.2 (`thm2_iff_zero_lt_q_le_one`, $0 < q \le 1$) (Section 4 & Section 1).
- `Papers/arxiv_2404_01962/NegativeQ.lean`: Non-symmetric entropy lower bound `lemEnt1`
  (`lemEnt1_nonsymm_entropy_lower_bound`), asymptotic estimate `lem318`
  (`lem318_dualMixedVolume_negQ_asymp`), minimizer existence `lem319`
  (`lem319_exists_minimizer_negQ`), and Theorem 1.4 (`thm4_iff_negQ`, $q < 0$)
  (Section 5 & Section 1).
- `Papers/arxiv_2404_01962/ZeroQ.lean`: Dual mixed entropy upper bound `lem320`
  (`lem320_dualMixedEntropy_upper_bound`), minimizer existence `lem321`
  (`lem321_exists_minimizer_zeroQ`), existence `lem324` (`lem324_existence_zeroQ`), and
  Theorem 1.3 (`thm3_iff_zeroQ`, $q = 0$) (Section 6 & Section 1).
- `Papers/arxiv_2404_01962/Nonvacuity.lean`: Unconditional non-degenerate intended-domain witness
  theorems on $\mathbb{R}^2$ (`nonvacuity_thm1_existence_one_lt_q_lt_n`,
  `nonvacuity_thm2_iff_zero_lt_q_le_one`, `nonvacuity_thm3_iff_zeroQ`, `nonvacuity_thm4_iff_negQ`)
  for Theorems 1.1–1.4.

## Result Correspondence

| Paper label (`main.tex`) | Lean declaration (`Papers.arxiv_2404_01962`) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (`thm1`, L258) | `thm1_existence_one_lt_q_lt_n` | `PositiveQ.lean` |
| Theorem 1.2 (`thm2`, L274) | `thm2_iff_zero_lt_q_le_one` | `PositiveQ.lean` |
| Theorem 1.3 (`thm3`, L283) | `thm3_iff_zeroQ` | `ZeroQ.lean` |
| Theorem 1.4 (`thm4`, L295) | `thm4_iff_negQ` | `NegativeQ.lean` |
| Lemma 2.1 (`lemVari`, L521) | `lemVari_dualMixedVolume`, `lemVari_dualMixedEntropy` | `Variational.lean` |
| Lemma 3.1 (`lemInt`, L581) | `lemInt_diag_sphere_estimate` | `SphereIntegrals.lean` |
| Lemma 3.2 (`lemL`, L611) | `lemL_spherical_diag_reduce` | `SphereIntegrals.lean` |
| Lemma 3.3 (`lemPRF`, L699) | `lemPRF_power_reducing`, `lemPRF_diag_power_reducing` | `SphereIntegrals.lean` |
| Lemma 4.1 (`lemq0n`, L779) | `lemq0n_existence_posQ` | `PositiveQ.lean` |
| Lemma 4.2 (`lemEnt`, L836) | `lemEnt_ellipsoid_entropy_lower_bound` | `SubspaceEntropy.lean` |
| Lemma 4.3 (`lem314`, L1116) | `lem314_dualMixedVolume_ellipsoid_asymp` | `PositiveQ.lean` |
| Lemma 4.4 (`lem300`, L1178) | `lem300_exists_minimizer_posQ` | `PositiveQ.lean` |
| Lemma 4.5 (`lem317`, L1384) | `lem317_minimizer_solves_gdMP` | `PositiveQ.lean` |
| Lemma 5.1 (`lemEnt1`, L1470) | `lemEnt1_nonsymm_entropy_lower_bound` | `NegativeQ.lean` |
| Lemma 5.2 (`lem318`, L1597) | `lem318_dualMixedVolume_negQ_asymp` | `NegativeQ.lean` |
| Lemma 5.3 (`lem319`, L1663) | `lem319_exists_minimizer_negQ` | `NegativeQ.lean` |
| Lemma 6.1 (`lem320`, L1783) | `lem320_dualMixedEntropy_upper_bound` | `ZeroQ.lean` |
| Lemma 6.2 (`lem321`, L1863) | `lem321_exists_minimizer_zeroQ` | `ZeroQ.lean` |
| Lemma 6.3 (`lem324`, L1968) | `lem324_existence_zeroQ` | `ZeroQ.lean` |

## Source & Attribution

- **Title**: *Existence of solutions to the generalized dual Minkowski problem*
- **Author(s)**: Mingyang Li, Yannan Liu, Jian Lu
- **Copyright**: Copyright © 2024 Mingyang Li, Yannan Liu, Jian Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01962 (`arXiv:2404.01962v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
