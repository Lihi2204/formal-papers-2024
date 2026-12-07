# Formalization of `arXiv:2404.12472`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization (under standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`) of:
> André Galligo, Joseph Najnudel, and Truong Vu,
> *Anti-concentration applied to roots of randomized derivatives of polynomials*,
> Electron. J. Probab. (2024), `arXiv:2404.12472`.

## Formalization Notes

- `circularRandDerivPoly Z γ` is defined directly from the polynomial display on line 152 of the
  source (`∑ k, γ k (Z k + z) ∏_{j ≠ k} (z - Z j)`), matching `-V_n(z)` from line 147 up to a
  global sign (proven in `circularRandDerivPoly_eval_eq_neg_mul_sum`), leaving zeros and empirical
  measures identical.
- Both real-valued Bochner expectation statements (with explicit `Integrable` hypotheses) and
  unconditional `ENNReal` Lebesgue-integral (`lintegral`) statements are provided for the
  anti-concentration inequalities and moment-growth convergence criteria.

## Source & Attribution

- **Title**: *Anti-concentration applied to roots of randomized derivatives of polynomials*
- **Author(s)**: André Galligo, Joseph Najnudel, Truong Vu
- **Copyright**: Copyright © 2024 André Galligo, Joseph Najnudel, Truong Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12472 (`arXiv:2404.12472v3`); DOI: https://doi.org/10.1214/24-ejp1180; Electronic Journal of Probability (Rank #72)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Supporting `PaperLib` Modules
* `PaperLib.Analysis.Complex.PolynomialPotential`:
  Borel-measurable lexicographic root selection (`Polynomial.monicCoeffToRoots`, `Polynomial.polyRoots`,
  `Polynomial.polyEmpiricalMeasure`), planar logarithmic potential distributional identity
  (`Polynomial.integral_log_norm_eval_mul_laplacian`, `Polynomial.integral_polyEmpiricalMeasure_sub_eq_laplacian`),
  weighted Gauss--Lucas and circular root localization (`Polynomial.norm_le_sup'_of_isRoot_weightedLogDeriv`,
  `Polynomial.norm_le_sup'_of_isRoot_circularWeightedLogDeriv`,
  `Polynomial.norm_eq_one_of_isRoot_circularWeightedLogDeriv`), and countable `C_c^∞(ℂ, ℝ)` test family
  (`MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure`).
* `PaperLib.Probability.Distributions.GammaAntiConcentration`:
  polynomial upper-tail decay (`MeasureTheory.HasPolyTail`), Hölder interval anti-concentration
  (`ProbabilityTheory.HasIntervalHolder`), and sharp exponential/polynomial/Hölder bounds for
  `gammaMeasure a r` (`ProbabilityTheory.hasPolyTail_gammaMeasure`, `ProbabilityTheory.hasIntervalHolder_gammaMeasure`).
* `PaperLib.Probability.RandomMatrix.HaarMinor`:
  top-left principal minor characteristic polynomial and cofactor formulas (`Matrix.charpoly_submatrix_conjTranspose_mul_diagonal_mul`),
  compact transitive Haar pushforward uniqueness (`ProbabilityTheory.map_haarProb_eq_of_transitive`),
  and Dirichlet column laws for Haar `O(n)` (`β = 1`) and `U(n)` (`β = 2`)
  (`ProbabilityTheory.map_sq_col_haarProb_orthogonalGroup`, `ProbabilityTheory.map_sq_col_haarProb_unitaryGroup`).

### Paper Modules (`Papers/arxiv_2404_12472/`, `namespace Papers.arxiv_2404_12472`)
* `Models.lean`: `usualBasePoly`, `usualRandDerivPoly`, `usualBaseMeasure`, `usualDerivMeasure`,
  `usualIterRoots`, `usualIterMeasure`, `circularRandDerivPoly`, `circularDerivMeasure`,
  `circularIterRoots`, `circularIterMeasure`, prefix factorizations, and Borel measurability.
* `Remarks.lean`: random matrix minor interpretation (`rmk:e-value_minors`), limiting cases
  `β = ∞` and `β = 0`, and unit-circle cotangent identity & strict interlacing (`rmk:con`).
* `UsualAntiConcentration.lean`: Proposition 1 (`prop1`) and general Hölder/poly-tail remark
  (`usual_antiConcentration_deterministic`, `*_lintegral`, `*_gammaMeasure`).
* `CircularAntiConcentration.lean`: Proposition 2 / 6 (`prop6`) for circular randomized derivatives
  (`circular_antiConcentration_deterministic`, `*_lintegral`, `*_gammaMeasure`).
* `ConvergenceHelpers.lean`: disjoint-block independence, minimum-modulus boundedness under weak
  convergence, triangular-array empirical weak convergence, and Borel--Cantelli helpers.
* `UsualConvergence.lean`: Theorems 1, 2, 3 and Lemma 1 (`thm:a.e.converg1stderivative`,
  `thm:a.e.converg_n_logn_derivative_prop3`, `lem:prop4`, `thm:a.e.converg_n_logn_derivative_prop5`).
* `CircularConvergence.lean`: Theorems 4, 5, 6 and Lemma 2 (`thm:prop7`, `thm:prop8`,
  `lem:prop9`, `thm:a.e.converg_n_logn_derivative_prop9`).
* `Witnesses.lean`: concrete intended-domain joint non-vacuity witnesses on an infinite-product
  probability space with a non-compactly-supported two-dimensional complex root law.

## Source Correspondence

| Source Label | Lean Declaration(s) (`Papers.arxiv_2404_12472`) | File |
|:--- |:--- |:--- |
| Section 1 (`P_n, Q_n, μ_n, ν_n, μ_{n,j}`) | `usualBasePoly`, `usualRandDerivPoly`, `usualBaseMeasure`, `usualDerivMeasure`, `usualIterMeasure` | `Models.lean` |
| Section 1 (`V_n, tilde ν_n, tilde μ_{n,j}`) | `circularRandDerivPoly`, `circularDerivMeasure`, `circularIterRoots`, `circularIterMeasure` | `Models.lean` |
| `thm:a.e.converg1stderivative` | `usual_firstDeriv_tendsto_ae` | `UsualConvergence.lean` |
| `thm:a.e.converg_n_logn_derivative_prop3` | `usual_iterated_tendsto_ae`, `usual_iterated_tendsto_ae_of_lintegral` | `UsualConvergence.lean` |
| `lem:prop4` | `usual_iterated_min_expectation_bound_of_max`, `usual_iterated_min_lintegral_bound_of_max` | `UsualConvergence.lean` |
| `thm:a.e.converg_n_logn_derivative_prop5` | `usual_iterated_iid_tendsto_ae` | `UsualConvergence.lean` |
| `rmk:e-value_minors` | `rmk_evalue_minors_charpoly_unitary`, `rmk_evalue_minors_law_unitary`, `rmk_evalue_minors_law_orthogonal`, `rmk_evalue_minors_law_orthogonal_complex` | `Remarks.lean` |
| Remark (`β = ∞, β = 0`, line 143) | `usualRandDerivPoly_const_inv`, `circularRandDerivPoly_const_inv`, `rmk_beta_zero_point_removal_tendsto` | `Remarks.lean` |
| `thm:prop7` | `circular_firstDeriv_tendsto_ae` | `CircularConvergence.lean` |
| `thm:prop8` | `circular_iterated_tendsto_ae`, `circular_iterated_tendsto_ae_of_lintegral` | `CircularConvergence.lean` |
| `thm:a.e.converg_n_logn_derivative_prop9` | `circular_iterated_iid_tendsto_ae` | `CircularConvergence.lean` |
| `rmk:con` | `rmk_con_re_eq_zero`, `rmk_con_cot_identity`, `rmk_con_interlacing_roots` | `Remarks.lean` |
| `prop1` & Remark (line 443) | `usual_antiConcentration_gammaMeasure`, `usual_antiConcentration_of_hasIntervalHolder_hasPolyTail` | `UsualAntiConcentration.lean` |
| `prop6` | `circular_antiConcentration_gammaMeasure`, `circular_antiConcentration_of_hasIntervalHolder_hasPolyTail` | `CircularAntiConcentration.lean` |
| `lem:prop9` | `circular_iterated_min_expectation_bound_of_max`, `circular_iterated_min_lintegral_bound_of_max` | `CircularConvergence.lean` |

## Verification

All modules build with zero `sorry`s and zero warnings, opt into the Lean module system, pass
Lean/Mathlib linters, and rely exclusively on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
