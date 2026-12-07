# Formalization of *Joseph Wolstenholme and the Trigonometry of Tetrahedra* (`arXiv:2401.13188v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory formalizes in Lean 4 the mathematical results from Daniil Rudenko's paper *Joseph Wolstenholme and the Trigonometry of Tetrahedra* (`arXiv:2401.13188v1`), including the cross-ratio identities, Wolstenholme's theorem (with a typographical index discrepancy in the third denominator repaired and documented in [Formalization Notes](#formalization-notes)), and *Educational Times* Problems 7425, 7509, 13521, and 13605.

The cleared-denominator polynomial/trigonometric identities (`cos_edgeDihedralAngle_add_sub_eq_linear`, `theoremWolstenholme_proportional`, `problem13521_cleared`, `problem13605_identity`, `problem13605_cleared`) hold unconditionally for every nondegenerate Euclidean tetrahedron `T : Affine.Simplex ℝ P 3`; the fraction forms include the sharp non-vanishing denominator hypotheses (nonzero sum/difference cosines in `theoremWolstenholme`, distinct opposite dihedral angles in `problem13521`, and distinct opposite edge lengths in `problem13605`), and the field cross-ratio lemma `paperCrossRatioInf_half_add_inv_eq` includes `(2 : K) ≠ 0`.

## Source & Attribution

- **Title**: *Joseph Wolstenholme and the Trigonometry of Tetrahedra*
- **Author(s)**: Daniil Rudenko
- **Copyright**: Copyright © 2024 Daniil Rudenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13188 (`arXiv:2401.13188v1`); arXiv physics.hist-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`Papers.arxiv_2401_13188`** ([`../arxiv-2401.13188.lean`](Papers/arxiv_2401_13188/)): Root barrel module re-exporting all paper-specific formalizations.
- **`Papers.arxiv_2401_13188.CrossRatios`** ([`CrossRatios.lean`](Papers/arxiv_2401_13188/CrossRatios.lean)): Paper cross-ratio definitions (`paperCrossRatio`, `paperCrossRatioInf`), Möbius and affine invariance, algebraic cross-ratio identities (`Version1.tex:177, 185`), intermediate tetrahedral translations (`Version1.tex:181, 189`), `formulaCrossRatios` (`Version1.tex:89`), `formulaCrossRatiosW` and its equivalence `formulaCrossRatiosW_iff_formulaCrossRatios` (`Version1.tex:171–191`), general Möbius cross-ratio identity `rudenko_mobius_crossRatio` and pointed identity `formulaCrossRatiosOne` (`Version1.tex:193–197`), and homothety invariance `formulaCrossRatios_smul` (`Version1.tex:197`).
- **`Papers.arxiv_2401_13188.OrthogonalWitnesses`** ([`OrthogonalWitnesses.lean`](Papers/arxiv_2401_13188/OrthogonalWitnesses.lean)): Concrete orthogonal corner tetrahedra (`orthogonal123Tetrahedron` and `EuclideanGeometry.orthogonalCornerTetrahedron`) and exact metric, volume, face-area, dihedral-angle, and Wolstenholme scale/shift lemmas supporting the refutation and joint non-vacuity proofs.
- **`Papers.arxiv_2401_13188.WolstenholmeTheorems`** ([`WolstenholmeTheorems.lean`](Papers/arxiv_2401_13188/WolstenholmeTheorems.lean)): Disproof of the literal `Version1.tex:153` index misprint (`not_theoremWolstenholme_literal`), repaired Wolstenholme theorems (`cos_edgeDihedralAngle_add_sub_eq_linear`, `theoremWolstenholme_proportional`, `theoremWolstenholme`, `exists_theoremWolstenholme_non_vacuous`), and balanced face-area specialization (`theoremWolstenholme_balanced_faces`, `theoremWolstenholme_balanced_faces_fraction`, `exists_theoremWolstenholme_balanced_faces_non_vacuous`).
- **`Papers.arxiv_2401_13188.EducationalTimesProblems`** ([`EducationalTimesProblems.lean`](Papers/arxiv_2401_13188/EducationalTimesProblems.lean)): *Educational Times* Problems 7425, 7509, 13521, and 13605, exact face-area formula `wolstenholmeK_eq_faceVolumes` for $k = -u'/u$, and joint non-vacuity witnesses (`exists_problem7425_non_vacuous`, `exists_problem7509_non_vacuous`, `exists_problem13521_non_vacuous`, `exists_problem13605_non_vacuous`).
- **Reusable Euclidean foundations**:
  - `PaperLib.Geometry.Euclidean.TetrahedronTrigonometry.Basic`: dihedral angles by edge, face perimeters, vertex edge/dihedral sums, Girard solid angles, spherical law of cosines & triangle inequalities, Cayley–Menger cofactor identity, and Wolstenholme scale/shift `u`, `u'` identities.
  - `PaperLib.Geometry.Euclidean.TetrahedronTrigonometry.SolidAngle`: Euler–Oosterhout Möbius parameterization of $\exp(i\Omega_m)$ and $\cot(\Omega_m/2)$, strict monotonicity between vertex edge sums, face perimeters, solid angles, and vertex dihedral sums, and `Field.crossRatio` forms of Rudenko's identities.

## Result Correspondence (`Version1.tex`)

Vertices are 0-indexed (`0, 1, 2, 3 : Fin 4`) corresponding to `(1, 2, 3, 4)` in the paper.

| Source Item (`Version1.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Eq. (1) (`\label{FormulaCrossRatios}`, line 89) | `formulaCrossRatios` | Backed by `crossRatio_exp_I_mul_solidAngle_eq_crossRatio_facePerimeter` |
| Cross-ratio `[a, b, c, d]` (line 91) | `paperCrossRatio`, `paperCrossRatio_eq_neg_field_crossRatio`, `paperCrossRatio_moebius` | `= -Field.crossRatio c a b d` |
| Problem 7425 (`\label{Fig7425}`, line 114; `7425_new.png`) | `problem7425`, `problem7425_mp`, `exists_problem7425_non_vacuous` | If-and-only-if between `l_ab + l_ac = l_db + l_dc` and dihedral angle sums |
| Problem 7509 (`\label{Fig7509}`, line 116; `7509_new.png`) | `problem7509_iff`, `problem7509`, `exists_problem7509_non_vacuous` | Order reversal `s₀ > s₁ > s₂ > s₃ → S₃ > S₂ > S₁ > S₀` |
| Problem 13521 (`\label{Fig13521}`, line 143; `13521.png`) | `problem13521_cleared`, `problem13521_add`, `problem13521`, `exists_problem13521_non_vacuous` | Guarded at `α_{ij} ≠ α_{kl}` for `-` pairs (`0 / 0` when equal) |
| Theorem 1 (`\label{TheoremWolstenholme}`, lines 149–158) | `not_theoremWolstenholme_literal`, `theoremWolstenholme_proportional`, `theoremWolstenholme`, `exists_theoremWolstenholme_non_vacuous` | Case-1 index typo `(l₁₃ + l₃₄)²` → `(l₁₃ + l₂₄)²`; see [Formalization Notes](#formalization-notes) |
| Eq. (2) (`\label{FormulaCrossRatiosW}`, lines 171–191) | `paperCrossRatioInf`, `formulaCrossRatiosW_iff_formulaCrossRatios`, `formulaCrossRatiosW`, `formulaCrossRatiosW_of_wolstenholme` | Proved both via `(1)` and directly from `cos_edgeDihedralAngle_sub_eq` |
| Line 177 (`[ (a+a⁻¹)/2, ..., ∞ ]`) | `paperCrossRatioInf_half_add_inv_eq` | Requires `(2 : K) ≠ 0` |
| Lines 181, 185, 189 | `paperCrossRatioInf_cos_sub_eq_exp_solidAngle`, `paperCrossRatioInf_sq_eq`, `paperCrossRatioInf_sub_dist_sq_eq_facePerimeter` | Algebraic & tetrahedral cross-ratio translations |
| Lines 193–197 (`[Rud22, Thm 1.1]`, `[e^{iΩ₁}, e^{iΩ₂}, e^{iΩ₃}, 1]`) | `rudenko_mobius_crossRatio`, `formulaCrossRatiosOne`, `formulaCrossRatiosOne_of_rudenko_mobius`, `formulaCrossRatios_smul` | General Möbius cross-ratio identity, `(1, 0)` specialization, and homothety invariance |
| Line 200 (1888 LMS note, `u' = 0`) | `theoremWolstenholme_balanced_faces`, `theoremWolstenholme_balanced_faces_fraction`, `exists_theoremWolstenholme_balanced_faces_non_vacuous` | Specializes `λ = -u/2` when `Δ₀ + Δ₃ = Δ₁ + Δ₂` |
| Problem 13605 (`\label{Fig13605}`, line 206; `13605.png`) | `wolstenholmeK`, `wolstenholmeK_eq_faceVolumes`, `wolstenholmeK_eq_zero_iff`, `problem13605_identity`, `problem13605_cleared`, `problem13605_add`, `problem13605`, `exists_problem13605_non_vacuous` | All 8 sign choices; supplies exact face-area formula for `k = -u'/u` |

Uncompiled LaTeX comments (`Version1.tex:160–169` on hyperbolic/spherical tetrahedra and Regge symmetry) and biographical/numerical illustrations (`Wolstenholme_st_ives.jpg`, `WandWV.pdf`, `FigExamplesOfPractice`) are excluded from formalization.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2401_13188'
```

## Formalization Notes

### Summary

The formalization identifies one typographical index discrepancy in the statement of Wolstenholme's theorem in `Version1.tex` (`arXiv:2401.13188v1`). All mathematical results remain true under the corrected opposite-edge index and are proved in full in [`WolstenholmeTheorems.lean`](Papers/arxiv_2401_13188/WolstenholmeTheorems.lean) (using the concrete witness in [`OrthogonalWitnesses.lean`](Papers/arxiv_2401_13188/OrthogonalWitnesses.lean)) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Discrepancy Log

### 1. Third denominator in `TheoremWolstenholme` (`Version1.tex:153`)

- **Source location**: `Version1.tex:149–158`, `\label{TheoremWolstenholme}` (`arXiv:2401.13188v1`), line 153:
  $$\frac{\cos(\alpha_{13}+\alpha_{24})}{(l_{13}+l_{34})^2+\lambda}.$$
- **Statement discrepancy**: The denominator prints $(l_{13} + l_{34})^2 + \lambda$ instead of $(l_{13} + l_{24})^2 + \lambda$, pairing edge $l_{13}$ with adjacent edge $l_{34}$ rather than with its opposite edge $l_{24}$ (0-indexed `(dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam`).
- **Counterexample (`Papers.arxiv_2401_13188.not_theoremWolstenholme_literal`)**:
  On the concrete orthogonal corner tetrahedron `Papers.arxiv_2401_13188.orthogonal123Tetrahedron` with vertices $(0,0,0), (1,0,0), (0,2,0), (0,0,3)$ (so $l_{01} = 1$, $l_{02} = 2$, $l_{03} = 3$, $l_{23} = \sqrt{13}$, $l_{13} = \sqrt{10}$, $\alpha_{01} = \alpha_{02} = \alpha_{03} = \pi/2$, $u = 28$, and $u' = 0$), all six sum/difference cosines $\cos(\alpha_{ij} \pm \alpha_{kl})$ are nonzero, yet equating the first two fractions uniquely forces $\lambda = -14$ and a common ratio of $-1/14$, after which the third fraction with the literal denominator $(l_{02} + l_{23})^2 + \lambda = (2 + \sqrt{13})^2 - 14$ would force $(2 + \sqrt{10})^2 = (2 + \sqrt{13})^2$, contradiction.
- **Sharp repair**:
  - `Papers.arxiv_2401_13188.cos_edgeDihedralAngle_add_sub_eq_linear` and `Papers.arxiv_2401_13188.theoremWolstenholme_proportional` prove the unconditional cleared-denominator proportionality with the repaired term `(dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 3)) ^ 2 + lam`, $\lambda = u' - u/2$, and $c = -2/u \neq 0$.
  - `Papers.arxiv_2401_13188.theoremWolstenholme` proves the repaired fraction chain under nonzero sum/difference cosines, and `Papers.arxiv_2401_13188.exists_theoremWolstenholme_non_vacuous` proves joint satisfiability on both `EuclideanGeometry.orthogonalCornerTetrahedron` ($u' \neq 0$) and `orthogonal123Tetrahedron` ($u' = 0$).
