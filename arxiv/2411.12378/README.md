# An Improvement of the Estimates of the Modulus of the Hankel Determinants of Second and Third Order for the Class $\mathcal{S}$ of Univalent Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* **Authors**: Milutin Obradović, Nikola Tuneski
* **Title**: *An improvement of the estimates of the modulus of the Hankel determinants of second and third order for the class $\mathcal{S}$ of univalent functions*
* **Source**: `arXiv:2411.12378v1` (`math.CV`, 2024), https://arxiv.org/abs/2411.12378

## Scope & Verification

Every compiled definition, equation, intermediate identity, and theorem (Theorems 1 and 2) in `main.tex` (`arXiv:2411.12378v1`) is formalized in `Papers/arxiv_2411_12378/` inside `namespace Papers.arxiv_2411_12378` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `PaperLib` carriers:

* `Complex.IsSchlicht`, `Complex.koebeFun`, `Complex.rotatedKoebeFun`, and `Complex.HasExteriorSchlichtExpansion` (`PaperLib/Analysis/Complex/UnivalentDistortion/AreaTheorem.lean`, `Koebe.lean`, `Distortion.lean`),
* `Complex.taylorCoeffZero` (`PaperLib/Analysis/Prestarlike/Basic.lean`),
* `Complex.rootTransformDisc` (`PaperLib/Analysis/SchlichtSubclasses/RootTransform.lean`),
* `Complex.IsNormalizedAnalytic` (`PaperLib/Analysis/UnivalentFunctions/FeketeSzego.lean`),
* `Complex.coeffHankelMatrix`, `Complex.coeffHankelDet`, and `Complex.taylorHankelDet` (`PaperLib/Analysis/UnivalentFunctions/LogarithmicHankel.lean`),
* `LaurentSeries.simplePoleLaurent`, `Polynomial.faberPoly`, and `Polynomial.grunskyCoeff` (`PaperLib/NumberTheory/ModularForms/FaberPolynomial.lean`).

In Section 2, both the interior critical point and all boundary arcs of $F_1$ are formalized (`SecondHankelBound.lean`), while for $F_2$ all three boundary arcs of $D_1$ are analyzed explicitly and the global bound $F_2(x, y) \le 1.678711$ on $D_1$ (`hankelBoundF2_le_on_D1`) is proved directly via explicit polynomial inequalities (bypassing the numerical root-finding remark for the two interior stationary points $(x_2, y_2)$ and $(x_3, y_3)$ at `main.tex:435–436`).

Three minor repairable intermediate slips in `main.tex` (lines 282, 452, and 454) are formally disproved and amended (see `## Formalization Notes`); none affects Theorem 1, Theorem 2, or any downstream bound.

## Section-to-Module Mapping

| Paper Section / Equations (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Equations (1)–(2) (`\label{eq 1}`, lines 165–184) | `Papers/arxiv_2411_12378/Defs.lean` | `taylorHankelDet_two_two`, `taylorHankelDet_three_one` |
| Section 1, Equations (3), (5)–(6), (8)–(9) (lines 232–299) and Equations (13), (19) (lines 329–333, 426–431) | `Papers/arxiv_2411_12378/Defs.lean` | `exteriorLaurentCoeff`, `schlichtGrunskyCoeff`, `oddGrunskyCoeff`, `isSchlicht_oddLift`, `oddLift_sq_eq`, `tsum_oddGrunskyCoeff_one_sq_le_one`, `sum_four_oddGrunskyCoeff_sq_le_one`, `norm_oddGrunskyCoeff_one_one_le_one`, `norm_oddGrunskyCoeff_one_three_le`, `norm_oddGrunskyCoeff_one_five_le`, `norm_oddGrunskyCoeff_one_seven_le`, `hankelDomainD1`, `hankelBoundF1`, `hankelBoundF2` |
| Section 1, Equation (7) (relations 1–2, line 301 remark) and Section 2, Equation (15) (lines 253–262, 301, 368–375) | `Papers/arxiv_2411_12378/OddLiftCoefficients.lean` | `exteriorLaurentCoeff_oddLift_zero`, `exteriorLaurentCoeff_oddLift_two`, `exteriorLaurentCoeff_oddLift_four`, `exteriorLaurentCoeff_oddLift_six`, `taylorCoeffZero_oddLift_three`, `taylorCoeffZero_oddLift_five`, `taylorCoeffZero_oddLift_seven`, `taylorCoeffZero_oddLift_nine`, `taylorCoeffZero_two_eq_oddGrunskyCoeff`, `norm_oddGrunskyCoeff_one_one_le_one_of_bieberbach`, `taylorCoeffZero_three_eq_oddGrunskyCoeff`, `taylorCoeffZero_four_eq_oddGrunskyCoeff_one_five`, `taylorCoeffZero_five_eq_oddGrunskyCoeff_one_seven` |
| Section 1, Equation (7) (relations 3–6) and Section 2, Equations (11)–(12), (14), (16), (18)–(19) (lines 253–262, 314–327, 364–423) | `Papers/arxiv_2411_12378/GrunskyIdentities.lean` | `oddGrunskyCoeff_three_three`, `lebedev_grunsky_rel_five`, `oddGrunskyCoeff_three_five`, `lebedev_grunsky_rel_six`, `taylorCoeffZero_four_eq_oddGrunskyCoeff`, `taylorCoeffZero_five_eq_oddGrunskyCoeff`, `taylorHankelDet_two_two_eq_oddGrunskyCoeff_three_three`, `taylorHankelDet_two_two_eq_oddGrunskyCoeff`, `norm_taylorHankelDet_two_two_le_sum`, `norm_taylorHankelDet_two_two_le_hankelBoundF1`, `taylorHankelDet_three_one_eq_oddGrunskyCoeff`, `norm_taylorHankelDet_three_one_le_sum`, `two_mul_oddGrunskyCoeff_one_three_sub_sq_eq`, `norm_two_mul_oddGrunskyCoeff_one_three_sub_sq_le_one`, `two_mul_norm_oddGrunskyCoeff_one_seven_mul_le`, `norm_taylorHankelDet_three_one_le_hankelBoundF2` |
| Section 1, Theorem 1$(i)$, Theorem 2$(i)$, and Section 2, Part $(i)$ (lines 200–219, 329–359) | `Papers/arxiv_2411_12378/SecondHankelBound.lean` | `hankelF1CritX`, `hankelF1CritY`, `mem_hankelDomainD1_crit`, `hankelBoundF1_crit_eq`, `hasDerivAt_hankelBoundF1_crit`, `eq_hankelF1Crit_of_partials_eq_zero`, `hankelBoundF1_zero_right`, `hankelF1BoundaryPoly`, `exists_root_hankelF1BoundaryPoly`, `hankelF1OptX`, `hankelF1Max`, `hasDerivAt_hankelBoundF1_zero_right_optX`, `hankelF1Max_eq_rat`, `hankelF1Max_gt`, `hankelF1Max_lt`, `hankelBoundF1_zero_right_le_hankelF1Max`, `hankelBoundF1_zero_left_le`, `hankelBoundF1_upper_boundary`, `hankelBoundF1_upper_boundary_le`, `hankelBoundF1_le_hankelF1Max_on_D1`, `norm_taylorHankelDet_two_two_le_hankelF1Max`, `norm_taylorHankelDet_two_two_lt_13614357`, `norm_taylorHankelDet_two_two_le_eleven_thirds`, `taylorHankelDet_two_two_koebeFun`, `sSup_norm_taylorHankelDet_two_two_bounds` |
| Section 1, Theorem 1$(ii)$, Theorem 2$(ii)$, Section 2, Part $(ii)$, and intermediate-slip disproofs (lines 200–219, 282, 425–468) | `Papers/arxiv_2411_12378/ThirdHankelBound.lean` | `hankelBoundF2_zero_right`, `hankelBoundF2_zero_zero`, `hankelBoundF2_one_zero`, `hankelBoundF2_zero_zero_bounds`, `hasDerivAt_hankelBoundF2_zero_right`, `deriv_hankelBoundF2_zero_right_lt_zero`, `hankelBoundF2_zero_right_le_zero_zero`, `hankelBoundF2_zero_left`, `hankelBoundF2_zero_inv_sqrt_three`, `hankelBoundF2_zero_inv_sqrt_three_ne_one_fourth`, `hasDerivAt_hankelBoundF2_zero_left`, `deriv_hankelBoundF2_zero_left_le_zero`, `deriv_hankelBoundF2_zero_left_zero_ne_printed`, `hankelBoundF2_zero_left_le_zero_zero`, `hankelBoundF2_upper_boundary`, `hankelBoundF2_upper_boundary_half`, `hankelBoundF2_upper_boundary_le`, `hankelBoundF2_le_on_D1`, `hankelF2Max`, `hankelBoundF2_le_hankelF2Max_on_D1`, `hankelF2Max_le`, `hankelF2Max_gt`, `norm_taylorHankelDet_three_one_le_hankelF2Max`, `norm_taylorHankelDet_three_one_le_1678711`, `taylorHankelDet_three_one_rootTransformDisc_three_koebeFun`, `sSup_norm_taylorHankelDet_three_one_bounds`, `not_forall_sum_four_oddGrunskyCoeff_typo` |

## Formalization Notes

The following three minor intermediate discrepancies appear in compiled `main.tex` (`arXiv:2411.12378v1`). Each is locally repairable and does not affect Theorem 1, Theorem 2, or any downstream estimates.

1. **Section 1, first-row Grunsky display (`main.tex:282`, `arXiv:2411.12378v1`)**:
   - **Printed statement**: Setting $x_1 = 1$, $x_3 = 0$ in Equation (8), the displayed inequality reads
     $|\omega_{11}|^2 + 3|\omega_{13}|^2 + 5|\omega_{15}|^2 + 7|\omega_{15}|^2 \le 1$,
     repeating $|\omega_{15}|^2$ instead of $|\omega_{17}|^2$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2411_12378.not_forall_sum_four_oddGrunskyCoeff_typo` (proved under standard Lean axioms in `Papers/arxiv_2411_12378/ThirdHankelBound.lean`), witnessed by the 3-fold symmetric Koebe transform $f_3(z) = z / (1 - z^3)^{2/3} \in \mathcal{S}$, for which $\omega_{11} = \omega_{13} = 0$ and $\omega_{15} = 1/3$, giving $12 \cdot (1/3)^2 = 4/3 > 1$.
   - **Formalization**: Replacing the final term with $7|\omega_{17}|^2$ matches Equation (8) and Equation (9), proved as `Papers.arxiv_2411_12378.sum_four_oddGrunskyCoeff_sq_le_one` in `Papers/arxiv_2411_12378/Defs.lean`.

2. **Section 2, Part $(ii)$, boundary value $F_2(0, 1/\sqrt{3})$ (`main.tex:452`, `arXiv:2411.12378v1`)**:
   - **Printed statement**: On the boundary $x = 0$, the text states $F_2(0, 1/\sqrt{3}) = 1/4$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2411_12378.hankelBoundF2_zero_inv_sqrt_three_ne_one_fourth` (proved under standard Lean axioms in `Papers/arxiv_2411_12378/ThirdHankelBound.lean`).
   - **Formalization**: From Equation (19), $F_2(0, 1/\sqrt{3}) = 2 / (3\sqrt{3}) \approx 0.384900$, proved as `Papers.arxiv_2411_12378.hankelBoundF2_zero_inv_sqrt_three`. The boundary upper bound $F_2(0, y) \le F_2(0, 0)$ on $0 \le y \le 1/\sqrt{3}$ (`hankelBoundF2_zero_left_le_zero_zero`) is unaffected.

3. **Section 2, Part $(ii)$, boundary derivative $\partial F_2 / \partial y (0, y)$ (`main.tex:454`, `arXiv:2411.12378v1`)**:
   - **Printed statement**: On the boundary $x = 0$, the text writes
     $\frac{\partial F_2}{\partial y}(0, y) = -\frac{6}{\sqrt{7}} \frac{1}{\sqrt{1 - 3y^2}} - 6y(\frac{4}{5} - y) \le 0$
     for $0 \le y \le 1/\sqrt{3}$, omitting the factor $y$ in the numerator of the first term (and including the non-differentiable endpoint $y = 1/\sqrt{3}$).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2411_12378.deriv_hankelBoundF2_zero_left_zero_ne_printed` (proved under standard Lean axioms in `Papers/arxiv_2411_12378/ThirdHankelBound.lean`), showing that at $y = 0$ the actual derivative is $0$, whereas the printed formula evaluates to $-6/\sqrt{7} \neq 0$.
   - **Formalization**: For $1 - 3y^2 > 0$, $\frac{\partial F_2}{\partial y}(0, y) = -\frac{6y}{\sqrt{7}\sqrt{1 - 3y^2}} - 6y(\frac{4}{5} - y)$ (`Papers.arxiv_2411_12378.hasDerivAt_hankelBoundF2_zero_left`), which satisfies $\frac{\partial F_2}{\partial y}(0, y) \le 0$ for all $0 \le y < 1/\sqrt{3}$ (`Papers.arxiv_2411_12378.deriv_hankelBoundF2_zero_left_le_zero`). The resulting bound $F_2(0, y) \le F_2(0, 0)$ on $0 \le y \le 1/\sqrt{3}$ (`hankelBoundF2_zero_left_le_zero_zero`) is unaffected.

## Source & Attribution

This formalization is an adapted work (AI-generated Lean 4 translation and formalization of mathematical statements and proofs) based on:

* **Title**: *An improvement of the estimates of the modulus of the Hankel determinants of second and third order for the class $\mathcal{S}$ of univalent functions*
* **Authors**: Milutin Obradović, Nikola Tuneski
* **Source**: `arXiv:2411.12378v1` (`math.CV`, 2024), https://arxiv.org/abs/2411.12378
* **Copyright**: Original paper copyright (c) 2024 the author(s).
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
* **Disclaimer & Non-endorsement**: The original work is provided without warranties of any kind as described in Section 5 of the CC BY 4.0 legal code. All mathematical definitions, lemmas, and theorems have been translated and formalized into Lean 4; no endorsement by the original authors is implied.
