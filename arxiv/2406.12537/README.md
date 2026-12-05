# Lipschitzness of the Width and Diameter Functions of Convex Bodies in $\mathbb{R}^n$

Lean 4 formalization of the paper by Oleg Mushkarov, Nikolai Nikolov, and Pascal J. Thomas,
*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*
(`arXiv:2406.12537`).

## Formalization Notes

### 1. Denominator of $q_K(u)$ for a Planar Ellipse (Example 19)

- **Source location**: `main.tex`, line 794, Example `\label{ellipse}` (`arXiv:2406.12537`).
- **Note**: For the planar ellipse $K = \{(x, y) \in \mathbb{R}^2 \mid x^2/a^2 + y^2/b^2 \le 1\}$ ($a, b > 0$) and direction $u = (\cos\alpha, \sin\alpha) \in S^1$, the displayed formula for $q_K(u) = d_K(u)\sqrt{d_K(u)^2/r_K(u)^2 - 1}$ in line 794 prints
  $$q_K(u) = \frac{ab |(a^2 - b^2) \sin 2\alpha|}{\sqrt{(a^2 \cos^2 \alpha + b^2 \sin^2 \alpha)^3}},$$
  carrying over the denominator expression $a^2 \cos^2 \alpha + b^2 \sin^2 \alpha$ from $p_K(u)$ on the same line. Substituting the exact expressions for $d_K(u)$ and $r_K(u)$ from lines 790–791,
  $$d_K(u) = \frac{2ab}{\sqrt{a^2 \sin^2 \alpha + b^2 \cos^2 \alpha}}, \qquad r_K(u) = 2ab \sqrt{\frac{a^2 \sin^2 \alpha + b^2 \cos^2 \alpha}{a^4 \sin^2 \alpha + b^4 \cos^2 \alpha}},$$
  yields instead
  $$q_K(u) = \frac{ab |(a^2 - b^2) \sin 2\alpha|}{\sqrt{(a^2 \sin^2 \alpha + b^2 \cos^2 \alpha)^3}} = \lim_{u', u'' \to u} \Delta d_K(u', u'').$$
  Whenever $a \ne b$, $\sin(2\alpha) \ne 0$, and $\cos^2\alpha \ne \sin^2\alpha$, the printed formula differs from the true value of $q_K(u)$ and from $\lim_{u', u'' \to u} \Delta d_K(u', u'')$.
- **Lean counterexample**: `Papers.arxiv_2406_12537.ellipse_printed_qK_counterexample` in `Papers/arxiv_2406_12537/Examples.lean` evaluates the canonical planar ellipse `ellipseBody 2 1` ($a = 2, b = 1$) at $\alpha = \pi/6$ and proves that the printed formula $\frac{24\sqrt{39}}{169}$ differs from `localDiamLip (ellipseBody 2 1) (ellipseDir (π / 6))` $= \frac{24\sqrt{21}}{49}$.
- **Amended formalization**: `Papers.arxiv_2406_12537.ellipse_example` in `Papers/arxiv_2406_12537/Examples.lean` establishes the exact formula $q_K(u) = \frac{ab |(a^2 - b^2) \sin(2\alpha)|}{\sqrt{(a^2 \sin^2\alpha + b^2 \cos^2\alpha)^3}}$ and its equality with $\lim_{u', u'' \to u} \Delta d_K(u', u'')$.

## Source & Attribution

- **Title**: *Lipschitzness of the width and diameter functions of convex bodies in $\mathbb R^n$*
- **Author(s)**: Oleg Mushkarov, Nikolai Nikolov, Pascal J. Thomas
- **Copyright**: Copyright © 2024 Oleg Mushkarov, Nikolai Nikolov, Pascal J. Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12537 (`arXiv:2406.12537`); J. Convex Anal. 33 (2028), 171-181
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 1–4 of `arXiv:2406.12537` are formalized in Lean 4 inside `namespace Papers.arxiv_2406_12537` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One minor denominator transposition in Example 19 (`q_K(u)` for a planar ellipse) is documented, shown not to hold as stated via counterexample, and repaired in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section & result | Lean module(s) | Main declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1 & basic facts ($w_K, d_K, \delta_K, \omega_K$, diametral chords, double normals, $M_K, N_K$) | `Papers/arxiv_2406_12537/Basic.lean` | `dirWidth`, `dirDiam`, `maxDiam`, `thickness`, `dirDiam_le_dirWidth`, `continuousOn_sphere_dirDiam`, `maxDiam_eq_sSup_dirWidth`, `maxDiam_eq_sSup_dirDiam`, `thickness_pos`, `thickness_eq_sInf_dirDiam`, `IsDiametralChord`, `IsDoubleNormal`, `isDiametralChord_iff_hasParallelSupportingHyperplanesAt`, `isDoubleNormal_of_isDiametralChord_of_eq_thickness`, `widthLipConst`, `diamLipConst`, `deltaWidth`, `deltaDiam`, `widthUpperDeriv`, `diamUpperDeriv` |
| Section 2, outer polytope approximation $K_j \downarrow K$ & spherical Lipschitz bridge | `Papers/arxiv_2406_12537/PolytopeApprox.lean` | `exists_antitone_polytope_iInter_eq`, `tendsto_dirWidth_of_antitone_iInter`, `tendsto_dirDiam_of_antitone_iInter`, `tendsto_maxDiam_of_antitone_iInter`, `tendsto_thickness_of_antitone_iInter`, `abs_sub_le_mul_projSphereDist_of_even_of_sdiff_iUnion_local` |
| Section 2, Lemma 3 (`limw`) & Theorem 2 Part (1) (`main`) | `Papers/arxiv_2406_12537/LipschitzBounds.lean` | `polytopeWidthRegSet`, `widthUpperDeriv_eq_of_mem_polytopeWidthRegSet`, `widthUpperDeriv_le_widthLipConst_of_mem_polytopeWidthRegSet`, `abs_dirWidth_sub_le_mul_projSphereDist`, `deltaWidth_le_widthLipConst` |
| Section 2, Lemma 4 (`limd`), Theorem 2 Part (2) (`main`), & Theorem 5 (sharpness) | `Papers/arxiv_2406_12537/DiameterAndSharpness.lean` | `polytopeDiamRegSet`, `exists_diamUpperDeriv_eq_of_mem_polytopeDiamRegSet`, `abs_dirDiam_sub_le_mul_projSphereDist`, `deltaDiam_le_diamLipConst`, `truncatedBallBody`, `maxDiam_truncatedBallBody`, `thickness_truncatedBallBody`, `sSup_deltaWidth_eq_sharp`, `sSup_deltaDiam_eq_sharp` |
| Section 3, $e_K(O)$, $\delta_K$ identities, & Proposition 6 | `Papers/arxiv_2406_12537/PoleContinuity.lean` | `poleDiam`, `poleThickness`, `poleAsymptoticInf`, `sSup_poleDiam_eq_maxDiam`, `limsup_cobounded_poleDiam_eq_maxDiam`, `upperSemicontinuous_poleDiam`, `continuousOn_interior_poleDiam`, `continuousOn_compl_poleDiam` |
| Section 3, Proposition 7 (boundary continuity of $e_K$) | `Papers/arxiv_2406_12537/PoleBoundary.lean` | `extremePoint_of_frontier_poleDiam_eq`, `continuousAt_frontier_poleDiam_iff`, `continuousAt_extremePoint_poleDiam` |
| Section 3, Proposition 10 ($\omega_K = \varepsilon_K = \tilde{\varepsilon}_K$) | `Papers/arxiv_2406_12537/PoleDuality.lean`, `PolePrismParity.lean`, `PoleSphereDegree.lean`, `PoleInteriorDuality.lean` | `poleThickness_le_poleAsymptoticInf`, `poleAsymptoticInf_le_thickness`, `thickness_le_poleDiam_of_not_mem`, `thickness_le_poleDiam_of_mem_interior`, `thickness_eq_poleThickness_and_liminf` |
| Section 3, Example 8, Parallelogram observation, & Example 9 | `Papers/arxiv_2406_12537/PoleTriangleContinuity.lean`, `PoleParallelogram.lean`, `PoleDiameter.lean` | `triangle_frontier_continuousAt_poleDiam_iff_equilateral`, `parallelogram_thickness_eq_poleThickness_lt_poleDiam`, `triangle_poleThickness_eq_thickness_and_poleDiam_altitude` |
| Subsection 4.1, Lemma 11 (`pusc`), Proposition 12 (`nongen`), Corollary 13 (`global`), & Proposition 14 (`bodies`) | `Papers/arxiv_2406_12537/RefinedWidthCore.lean`, `RefinedWidthBounds.lean` | `supportSlabDiam`, `localWidthLip`, `refinedWidthLipConst`, `regWidthLipConst`, `limsup_supportSlabDiam_le_of_antitone_iInter`, `upperSemicontinuousOn_localWidthLip`, `regWidthLipConst_eq_refinedWidthLipConst`, `widthUpperDeriv_eq_localWidthLip`, `sSup_deltaWidth_eq_regWidthLipConst`, `deltaWidth_le_refinedWidthLipConst`, `widthUpperDeriv_le_localWidthLip` |
| Subsection 4.2, Lemma 15 (`qlsc`) & Proposition 16 (`dbodies`) | `Papers/arxiv_2406_12537/RefinedDiamCore.lean`, `RefinedConstants.lean` | `diamSlabDist`, `localDiamLip`, `refinedDiamLipConst`, `liminf_diamSlabDist_ge_of_antitone_iInter`, `lowerSemicontinuousOn_diamSlabDist`, `upperSemicontinuousOn_localDiamLip`, `deltaDiam_le_refinedDiamLipConst`, `diamUpperDeriv_le_localDiamLip` |
| Subsection 4.3, Example 17 (`triangle`) | `Papers/arxiv_2406_12537/TriangleExample.lean`, `TriangleExampleDiam.lean` | `triangleBody`, `triangleHeight`, `triangle_example` |
| Subsection 4.3, Example 18 (`box`) & Example 19 (`ellipse`) | `Papers/arxiv_2406_12537/Examples.lean` | `boxBody`, `box_example`, `ellipseBody`, `ellipse_example`, `ellipse_printed_qK_counterexample` |
