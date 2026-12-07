# Lean 4 Formalization of `arXiv:2411.19864v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Zbigniew Fiedorowicz and Muthu Veerappan Ramalingam, *An Elementary Proof of a Remarkable Relation Between the Squircle and Lemniscate* (`arXiv:2411.19864v4`, compiled LaTeX source `lemni_squircle_v7.tex`, DOI `10.1080/0025570X.2026.2649689`).

## Formalization Notes

The notes below record a typographical discrepancy identified in the compiled LaTeX source (`lemni_squircle_v7.tex`, version `arXiv:2411.19864v4`) of Zbigniew Fiedorowicz and Muthu Veerappan Ramalingam, *An Elementary Proof of a Remarkable Relation Between the Squircle and Lemniscate*, together with its repaired formalization.

### 1. Missing Exponents in the Lemniscate Pythagorean Identity (Equation (23))

- **Source location**: `lemni_squircle_v7.tex` (`arXiv:2411.19864v4`), Section 3, line 450, Equation (23).
- **Printed statement**:
  $$\operatorname{cl}^2(u) + \operatorname{sl}^2(u) + \operatorname{cl}(u)\operatorname{sl}(u) = 1.$$
- **Discrepancy and counterexample**: The product term $\operatorname{cl}(u)\operatorname{sl}(u)$ omits the square exponents on both factors. Evaluating at $u = \varpi / 4$ (where $\operatorname{sl}(\varpi / 4) = \operatorname{cl}(\varpi / 2 - \varpi / 4) = \operatorname{cl}(\varpi / 4) = \sqrt{\sqrt{2} - 1} > 0$), we have $\operatorname{cl}^2(\varpi / 4) = \operatorname{sl}^2(\varpi / 4) = \sqrt{2} - 1$, so the un-squared expression evaluates to
  $$\operatorname{cl}^2(\varpi / 4) + \operatorname{sl}^2(\varpi / 4) + \operatorname{cl}(\varpi / 4)\operatorname{sl}(\varpi / 4) = 3(\sqrt{2} - 1) = 3\sqrt{2} - 3 \approx 1.24264 \neq 1.$$
  This counterexample is formally proved in `Papers.arxiv_2411_19864.lemni_pythagorean_literal_counterexample` (`Papers/arxiv_2411_19864/LemniscateTrig.lean`).
- **Formalized statement**: The classical lemniscate Pythagorean identity is
  $$\operatorname{cl}^2(u) + \operatorname{sl}^2(u) + \operatorname{cl}^2(u)\operatorname{sl}^2(u) = 1 \qquad (u \in \mathbb{R}),$$
  which is formally proved for all $u \in \mathbb{R}$ in `Papers.arxiv_2411_19864.cl_sq_add_sl_sq_add_mul_sq` (`Papers/arxiv_2411_19864/LemniscateTrig.lean`) and used in Proposition 11 (`lemni_squircle_v7.tex`, line 535, where $\operatorname{sl}^2(l_2) = (1 - \operatorname{cl}^2(l_2)) / (1 + \operatorname{cl}^2(l_2))$ implicitly applies the squared identity).

## Source & Attribution

- **Title**: *An Elementary Proof of a Remarkable Relation Between the Squircle and Lemniscate*
- **Authors**: Zbigniew Fiedorowicz, Muthu Veerappan Ramalingam
- **Source version**: `arXiv:2411.19864v4` (`lemni_squircle_v7.tex`), <https://arxiv.org/abs/2411.19864>, DOI: <https://doi.org/10.1080/0025570X.2026.2649689>
- **Copyright**: Copyright (c) 2026 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer & Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) from the original work with mathematical statements and proofs translated and formalized in Lean 4. Provided without warranties (see the CC BY 4.0 legal code). No endorsement by the original authors is implied.

## Architecture & Source Correspondence

All declarations live in `namespace Papers.arxiv_2411_19864` on canonical `Mathlib` (`EuclideanSpace ℝ (Fin 2)`, `MeasureTheory.integral`, `Real.Gamma`, `ProbabilityTheory.beta`) and `TauCeti` (`TauCeti.Real.lemniscateConstant`) carriers:

| Module | Paper Section / Result | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_19864/Defs.lean` | Sections 1–3 (lemniscate, squircle, polar & radial parametrizations, integrals) | `lemniscateSet`, `firstQuadLemniscate`, `squircleSet`, `squircleDisk`, `firstQuadSquircle`, `radialSquircleProj`, `lemniscateRadialParam`, `lemniscatePolarParam`, `squirclePolarRadiusSq`, `squirclePolarParam`, `lemniscateArcLengthFromP`, `lemniscateArcLengthFromO`, `squircleSectorArea`, `correspondingLemniscateAngle` |
| `Papers/arxiv_2411_19864/PolarAndMain.lean` | Section 1 Eq. (5); Section 2 Eqs. (6), (10), (11), (13), Theorem 1, Corollary 2, Remark 6 Eq. (14), Remark 7 Eq. (15); Section 3 Remark 8 Eqs. (16)–(17) | `squirclePolarRadiusSq_eq_tan`, `radialSquircleProj_lemniscatePolarParam`, `lemniscate_polar_speed`, `lemniscate_radial_speed`, `lemniscateArcLengthFromP_eq_radial`, `hasDerivAt_correspondingLemniscateAngle`, `main_result_polar`, `main_result`, `squircle_area_eq`, `keplerian_p_norm_integral`, `lemnisquircle_eqn`, `squircle_cartesian_area_eq`, `historic_eqn`, `lemniscateConstant_approx`, `squircleArea_approx` |
| `Papers/arxiv_2411_19864/SiegelAlternate.lean` | Section 3 Eqs. (19)–(20); Section 4 Eqs. (24)–(26), Theorem 10, Proposition 11, Remark 12 Eq. (27) | `siegelSub`, `siegel_integral_relation`, `squircleSectorArea_eq_tangent_integral`, `alternate_result`, `arc_equality_integral`, `arc_equality`, `main_result_from_alternate`, `direct_substitution_integral` |
| `Papers/arxiv_2411_19864/LemniscateTrig.lean` | Section 3: lemniscate trigonometric functions ($\operatorname{acl}$, $\operatorname{cl}$, $\operatorname{sl}$), periodicity & reflection symmetries, Eq. (23) | `acl`, `clBase`, `cl`, `sl`, `cl_periodic`, `cl_even`, `cl_half_period`, `sl_odd`, `sl_periodic`, `cl_sq_add_sl_sq_add_mul_sq`, `lemni_pythagorean_literal_counterexample` |
| `Papers/arxiv_2411_19864/Squigonometry.lean` | Section 1 Eq. (4); Section 2 Remark 5; Section 3 Theorem 9 Eq. (18), Eqs. (21)–(22) | `squircleAngle`, `cos4`, `sin4`, `tan4`, `arcslh`, `slh`, `keplerian_areal_velocity`, `squig_relation`, `arcslh_slh`, `slh_arcslh`, `tan4_eq_slh`, `slh_eq_cl_sl`, `tan4_eq_cl_sl` |

See [Formalization Notes](#formalization-notes) for a documented typographical exponent omission in Equation (23) of `arXiv:2411.19864v4`.
