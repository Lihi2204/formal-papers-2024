# Solving the Gibbs Problem with Algebraic Projective Geometry (`arXiv:2403.08893`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex`
(`arXiv:2403.08893`, publication date `2024-03-13` in `SOURCE_LICENSE.txt`) by Michela Mancini and
John A. Christian. Each discrepancy has a compiling Lean 4 counterexample on non-degenerate orbit
data alongside the amended definition and theorem in `Papers.arxiv_2403_08893`.

---

### 1. Classical Gibbs Velocity Formula in the Introduction

- **Source location**: Section 1 (*Introduction*), Eq. (2) (`main.tex`, lines 68–70).
- **Printed statement**:
  $$\mathbf{v}_i = \sqrt{\frac{\mu}{N D}} \left( \frac{\mathbf{N} \times \mathbf{r}_i}{r_i} + \mathbf{S} \right).$$
- **Note**: In the classical Gibbs velocity formula, the cross-product term uses $\mathbf{D} \times \mathbf{r}_i$ rather than $\mathbf{N} \times \mathbf{r}_i$. Since $\mathbf{r}_i \times (\mathbf{D} \times \mathbf{r}_i) = r_i^2 \mathbf{D} - (\mathbf{r}_i \cdot \mathbf{D}) \mathbf{r}_i$ and $\mathbf{r}_i \cdot \mathbf{D} = \mathbf{r}_i \cdot (\mathbf{r}_1 \times \mathbf{r}_2 + \mathbf{r}_2 \times \mathbf{r}_3 + \mathbf{r}_3 \times \mathbf{r}_1) = 0$ for coplanar position vectors, replacing $\mathbf{D}$ with $\mathbf{N} = (N / D)\,\mathbf{D} = p\,\mathbf{D}$ rescales the radial-cross component by $p$ and violates specific angular-momentum conservation $\mathbf{r}_i \times \mathbf{v}_i = \sqrt{\mu p}\,\hat{\mathbf{w}}$ whenever $p \neq 1$.
- **Repaired formalization and counterexample** (`Papers/arxiv_2403_08893/OrbitPlane.lean`):
  - Amended definition and conservation theorems: `gibbsVelocity`, `cross3_r1_gibbsVelocity`, `cross3_r2_gibbsVelocity`, `cross3_r3_gibbsVelocity`, `cross3_r_gibbsVelocity`.
  - Compiling counterexample: `exists_cross3_gibbsVelocityPrinted_ne` (with $\mu = 1$, $\mathbf{r}_1 = (1, 0, 0)$, $\mathbf{r}_2 = (0, 1, 0)$, $\mathbf{r}_3 = (-2, 0, 0)$, giving $\|\mathbf{N}\| = 4$, $\|\mathbf{D}\| = 3$, $p = 4/3$, where `gibbsVelocityPrinted` fails $\mathbf{r}_1 \times \mathbf{v}_1 = \sqrt{\mu p}\,\hat{\mathbf{w}}$).

---

### 2. Periapsis Unit Vector Normalization in the Algorithm Summary

- **Source location**: Section 3.3 (*Algorithm Summary*), Eq. (41) (`\label{eq:p_hatXYZ}`, `main.tex`, lines 357–363).
- **Printed statement**:
  $$\hat{\mathbf{p}} = \frac{1}{X^2 + Y^2} \mathbf{T}_I^N \begin{bmatrix} X \\ Y \\ 0 \end{bmatrix}.$$
- **Note**: The leading scalar factor omits the square root present earlier in Section 2, Eq. (13) (`main.tex`, lines 157–164), where $\hat{\mathbf{p}} = \frac{1}{\sqrt{X^2 + Y^2}} [X; Y; 0]$ in orbit-plane coordinates. Because $\mathbf{T}_I^N \in \mathrm{SO}(3)$ preserves Euclidean norms and $\|[X, Y, 0]^\top\| = \sqrt{X^2 + Y^2}$, dividing by $X^2 + Y^2$ produces a vector of norm $(X^2 + Y^2)^{-1/2} \neq 1$ whenever $X^2 + Y^2 \neq 1$ (including the paper's own Section 4 example, where $X^2 + Y^2 \approx 1.975 \times 10^{-9}$ and the reported numerical vector $\hat{\mathbf{p}} = [0.8723; -0.3685; -0.3214]$ has unit norm using $(X^2 + Y^2)^{-1/2}$).
- **Repaired formalization and counterexample** (`Papers/arxiv_2403_08893/AlgebraicGibbs.lean`):
  - Amended definition and equivalence theorem: `algPeriapsisDir` and `algPeriapsisDir_eq_gibbs` (proving `algPeriapsisDir r₁ r₂ r₃ h12 = gibbsPhat r₁ r₂ r₃`).
  - Compiling counterexample: `exists_algPeriapsisDirPrinted_ne` (extracted from `algebraicGibbs_tilted_ellipse_witness` on the non-degenerate tilted ellipse $p = 2, e = 1/2, a = 8/3$, where $X = 1/4, Y = 0$ and `algPeriapsisDirPrinted ≠ gibbsPhat`).

---

### 3. Opposite-Branch Polar Equation of a Hyperbola in Appendix A

- **Source location**: Appendix A (*Identifying the correct conic matrix*), Eq. (45) (`\label{eq:other_branch}`, `main.tex`, lines 525–527).
- **Printed statement**:
  $$r = \frac{p}{1 - e \cos(\theta)}.$$
- **Note**: For a conic with focus at the origin, $p > 0$, and $e > 1$, the focus-at-origin conic equation $(1 - e^2) x^2 + y^2 + 2 e p x = p^2$ (equivalently `focalConicMatrix X Y Z₂` with $X^2 + Y^2 + Z_2 = p^{-2}$ and $(X^2 + Y^2)/(X^2 + Y^2 + Z_2) = e^2$) factors in polar coordinates $(x, y) = (r \cos \theta, r \sin \theta)$ as
  $$(r \sqrt{X^2 + Y^2 + Z_2} + X x + Y y - 1)(-(r \sqrt{X^2 + Y^2 + Z_2}) + X x + Y y - 1) = 0,$$
  i.e., $(r(1 + e \cos \theta) - p)(r(e \cos \theta - 1) - p) = 0$ (verified in `branch_dichotomy_of_isOnConic`). For positive radial distance $r > 0$, the primary branch is $r = p / (1 + e \cos \theta)$ (on $1 + e \cos \theta > 0$) and the opposite branch is $r = p / (e \cos \theta - 1)$ (on $e \cos \theta > 1$), whereas $p / (1 - e \cos \theta)$ is negative on the opposite-branch sector $e \cos \theta > 1$ and does not satisfy the focus-at-origin conic equation even where positive.
- **Repaired formalization and counterexample** (`Papers/arxiv_2403_08893/BranchSelectionAndExamples.lean`):
  - Amended definition and characterization: `hyperbolaOtherBranchRadius`, `hyperbolaOtherBranchRadius_eq_iff`, and `branch_dichotomy_of_isOnConic`.
  - Compiling counterexample: `erratum_other_branch_formula_false` (on the hyperbola $p = 1, e = 5/4 > 1$, showing that at $\theta = 0$ the point $(4, 0)$ lies on the conic with `hyperbolaOtherBranchRadius 1 (5 / 4) 0 = 4` while `hyperbolaOtherBranchRadiusPrinted 1 (5 / 4) 0 = -4 < 0` fails conic incidence, and at $\theta = \pi / 3$ where $1 - e \cos(\pi/3) = 3/8 > 0$, the printed polar point still fails conic incidence).

---

### 4. Point-Index Denominator in Appendix A's Parameter Identity

- **Source location**: Appendix A (*Identifying the correct conic matrix*), Eq. (49) (`main.tex`, lines 551–553).
- **Printed statement**:
  $$X^2 + Y^2 + Z^2 = \left( \frac{U_1 V_2 - U_2 V_1 - x_i (U_2 V_3 - U_3 V_2) + y_i (U_1 V_3 - U_3 V_1)}{r_1 (U_1 V_2 - U_2 V_1)} \right)^2.$$
- **Note**: Because the numerator depends on the observation index $i \in \{1, 2, 3\}$ and equals $s_3 - x_i s_1 - y_i s_2 = r_i s_3 \sqrt{X^2 + Y^2 + Z^2}$ (from Eq. (48), $r_i \sqrt{X^2 + Y^2 + Z^2} + X x_i + Y y_i = 1$), the denominator must contain $r_i$ rather than $r_1$ for $i \in \{2, 3\}$. Using $r_1$ gives $(r_i / r_1)^2 (X^2 + Y^2 + Z^2)$, which disagrees with $X^2 + Y^2 + Z^2$ whenever $r_i \neq r_1$.
- **Repaired formalization and counterexample** (`Papers/arxiv_2403_08893/BranchSelectionAndExamples.lean`):
  - Amended theorem: `sum_sq_algParams_eq_div_ri` (proving for every $i \in \{1, 2, 3\}$ that
    $X^2 + Y^2 + Z_2 = \left(\frac{s_3 - x_i s_1 - y_i s_2}{r_i s_3}\right)^2$).
  - Compiling counterexample: `erratum_appendix_denom_r1_false` (on the non-degenerate elliptic orbit $p = 21, e = 1/2$ with radii $r_1 = 14, r_2 = 21, r_3 = 30$, showing the formula with $r_1$ fails for both $i = 2$ and $i = 3$).

## Source & Attribution

- **Title**: *Solving the Gibbs Problem with Algebraic Projective Geometry*
- **Author(s)**: Michela Mancini, John A. Christian
- **Copyright**: Copyright © 2024 Michela Mancini, John A. Christian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08893 (`arXiv:2403.08893v1`, staged source
  `main.tex`, publication date `2024-03-13` in `SOURCE_LICENSE.txt`);
  arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory formalizes Michela Mancini and John A. Christian's paper *Solving the Gibbs Problem
with Algebraic Projective Geometry* (`arXiv:2403.08893`, `main.tex`,
publication date `2024-03-13` in `SOURCE_LICENSE.txt`) in Lean 4 inside namespace
`Papers.arxiv_2403_08893`.

All proofs are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and no additional axioms. The mathematical constructions are formalized on
canonical geometric, linear-algebraic, and projective types (`EuclideanSpace ℝ (Fin 3)`,
`EuclideanSpace ℝ (Fin 2)`, `Matrix (Fin 3) (Fin 3) ℝ`,
`Matrix.SpecialOrthogonalGroup (Fin 3) ℝ`, `EuclideanGeometry.IsOnConic`,
`EuclideanGeometry.IsTangentToConic`, and `EuclideanGeometry.affineToProj`). Note that the two
illustrative PNG figure files referenced in the LaTeX source (`orbit.png` and `example.png`) are not
included in the staged arXiv source archive; the mathematical content of both corresponding
examples—the 3-1-3 Euler-angle numerical example in Section 4 and the four-cross-product
branch-splitting example in Appendix A—is formalized directly from the equations and numerical data
in `main.tex`.

## Module Structure & Source Correspondence

| Module | Source Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [FocalConics.lean](Papers/arxiv_2403_08893/FocalConics.lean) | Section 2 (*An Algebraic View of Conics*) | Symmetric projective conic matrices (`conicMatrix`), point--line tangency duality (`isTangentToConic_mulVec_of_isOnConic`, `isOnConic_inv_iff_isTangentToConic`), circular focus-at-origin conic envelopes (`focalEnvelopeMatrix`), symmetric locus matrices `focalConicMatrix` parameterized by $Z_2 \in \mathbb{R}$, closed-form orbital element conversions $(\hat{\mathbf{p}}, a, b, e, p)$, and elliptic/hyperbolic witnesses. |
| [OrbitPlane.lean](Papers/arxiv_2403_08893/OrbitPlane.lean) | Section 1 (*Introduction*), Section 3.1 (*Finding the Orbit Plane*) | 3D Euclidean cross and triple products (`cross3`, `tripleProduct3`), classical Gibbs vectors (`gibbsN`, `gibbsD`, `gibbsS`), perifocal orthonormal basis `gibbsPerifocal_orthonormal`, angular-momentum conservation `cross3_r_gibbsVelocity` for `gibbsVelocity`, orbit-plane frame (`orbitNormal`, `orbitFrameE2`, `orbitFrameE1`), `SpecialOrthogonalGroup` transformations (`attitudeMatrixItoN`, `attitudeMatrixNtoI`), planar coordinates `orbitPlaneCoords`, and homogeneous projective lift. |
| [AlgebraicGibbs.lean](Papers/arxiv_2403_08893/AlgebraicGibbs.lean) | Section 3.2 (*Algebraic Conic Fitting*), Section 3.3 (*Algorithm Summary*), Appendix A | Linear $Z^2$ extraction (`fitZSq`), line-pair factorizations (`focalConicMatrix_point2_factorization`, `focalConicMatrix_point3_factorization`), four line-intersection cross products, algebraic Gibbs pipeline (`algConicMatrix`, `algPeriapsisDir`, `algSemiLatusRectum`, `algEccentricity`, `algSemiMajorAxis`, `algSemiMinorAxis`), three-point conic incidence `isOnConic_algConicMatrix_all`, exact equivalence with classical Gibbs (`algSemiLatusRectum_eq_gibbs`, `algEccentricity_eq_gibbs`, `algSemiMajorAxis_eq_gibbs`, `algPeriapsisDir_eq_gibbs`), and rational witness `algebraicGibbs_tilted_ellipse_witness`. |
| [BranchSelectionAndExamples.lean](Papers/arxiv_2403_08893/BranchSelectionAndExamples.lean) | Section 4 (*Numerical example*), Appendix A (*Identifying the correct conic matrix*) | Polar branch equations (`polarRadius`, `hyperbolaOtherBranchRadius`), determinant identities `detK3`–`detK5` and branch-splitting impossibility theorems (`fitCross456_123_impossible_same_branch`, `fitCross123_456_impossible_same_branch`, `fitCross456_456_impossible_same_branch`), 3D Keplerian orbit structure `KeplerOrbit3D`, general recovery theorem `keplerOrbit3D_algebraicGibbs_recovery`, worked Section 4 instantiations (`section4ScaleOrbit_recovery`, `section4EulerOrbit_recovery`, `section4NumericalOrbit_recovery`), `fourCrossProductsBranchWitness`, and formalization notes counterexamples. |
| [../arxiv-2403.08893.lean](Papers/arxiv_2403_08893/) | Full paper umbrella | Publicly re-exports all four paper modules. |
