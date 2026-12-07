# Formalization of *A Geometric Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an Extended Darboux Frame Field in $E^{4}$* (`arXiv:2406.05139v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Ahmet Kazan and Mustafa Altın, *"A Geometric
Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an Extended
Darboux Frame Field in $E^{4}$"* (`arXiv:2406.05139v1`), inside
`namespace Papers.arxiv_2406_05139` and exported via `Papers/arxiv_2406_05139.lean`.

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing
Ahmet Kazan and Mustafa Altın, *"A Geometric Application of Soliton Surfaces associated with the
Betchov-Da Rios Equation using an Extended Darboux Frame Field in $E^{4}$"*, `arXiv:2406.05139v1`
(`Geometric_Appl._of_Soliton_Surf_with_Betchov-Da_Rios_Eq...tex`).
Each item below concerns compiled equations or theorems in `arXiv:2406.05139v1`, is accompanied by
a compiling counterexample on a smooth `BetchovDaRiosED2Surface` satisfying all standing geometric
and regularity assumptions of the paper, and pairs the general amended theorem with the paper's
formula under its natural sign hypothesis.

---

### 1. Sign of $\tau_g^1$ in the Area Element $\mathcal{W}$, Invariant $h(u,v)$, and Gaussian Torsion $K_N$

- **Compiled source location (`arXiv:2406.05139v1`)**:
  - Section 3, Eq. `(3.2)` (line 626):
    $\mathcal{W} = \sqrt{g_{11} g_{22} - (g_{12})^2} = (\kappa_n)^2 \tau_g^1$.
  - Section 3, Theorem 2, Eq. `(3.10)` (lines 1029–1039): formula for the second
    Ganchev–Milousheva invariant $h(u, v) = -\tfrac{1}{2}\mathrm{tr}(\gamma(u, v))$ with
    denominator $(\kappa_n)^3 \tau_g^1$ (following Ganchev and Milousheva [12], *Kodai Math. J.*
    31(2) (2008), 183–198).
  - Subsection 3.3, Theorem 7, Eq. `(3.18)` (lines 1268–1281) and proof of Theorem 8,
    Eq. `(3.19)` (lines 1299–1301): formula for the Gaussian torsion $K_N$ with
    denominator $(\kappa_n)^3 \tau_g^1$ (or $(\kappa_n)^2 \tau_g^1$ in terms of $a_{34}$).
- **Mathematical observation**:
  From Eq. `(3.1)` (lines 613–623), $g_{11} = 1$, $g_{12} = 0$, and
  $g_{22} = (\kappa_n)^4 (\tau_g^1)^2$, so $g_{11} g_{22} - g_{12}^2 = ((\kappa_n)^2 \tau_g^1)^2$.
  The positive surface area element is therefore
  $$\mathcal{W} = \sqrt{g_{11} g_{22} - g_{12}^2} = (\kappa_n)^2 \lvert \tau_g^1 \rvert,$$
  which equals $(\kappa_n)^2 \tau_g^1$ if and only if $\tau_g^1 > 0$. Under the Gram–Schmidt
  extended Darboux frame construction of Section 1, $\kappa_n \tau_g^1 < 0$ holds everywhere on the
  soliton surface (`BetchovDaRiosED2Surface.kn_mul_tg1_neg`); reversing the choice of unit normal
  $N \mapsto -N$ on the ambient hypersurface sends $(\kappa_n, \kappa_g^2, \tau_g^1) \mapsto
  (-\kappa_n, -\kappa_g^2, -\tau_g^1)$, so smooth soliton surfaces with $\kappa_n > 0$ and
  $\tau_g^1 < 0$ satisfy every standing hypothesis of Sections 1–3. Because $l_{ij}$ divides by
  $\mathcal{W}$ (`Eq. (3.7)`) and $K_N$ divides by $\mathcal{W}^3$ (`Eq. (3.17)`), both $h(u, v)$
  and $K_N$ carry $(\kappa_n)^3 \lvert \tau_g^1 \rvert$ in their denominator and change sign when
  $\tau_g^1 < 0$. By contrast, $k(u, v)$ (`Eq. (3.9)`), $K$ (`Theorem 3`), $\vec{H}$ (`Theorem 5`),
  semi-umbilicity $K_N = 0$ (`Theorem 8`), $\Delta(p)$, and $\lvert K_N \rvert$ involve only even
  powers or absolute values of $\mathcal{W}$ and remain unchanged regardless of the sign of
  $\tau_g^1$.
- **Compiling counterexample**:
  `Papers.arxiv_2406_05139.erratum_areaElement_and_gaussianTorsion_neg_tg1` in
  `Papers/arxiv_2406_05139/Application.lean`, evaluated at $p = (0, 0)$ on the inward-oriented
  3-ellipsoid soliton surface `ellipsoidInwardBDRSurface 1 4`, where $\tau_g^1(0) < 0$,
  $\mathcal{W}(0) = -(\kappa_n(0))^2 \tau_g^1(0) \ne (\kappa_n(0))^2 \tau_g^1(0)$, and
  $h(0) = K_N(0) < 0$ equals the negation of (and strictly differs from) the un-absoluted ratio in
  Eqs. `(3.10)` and `(3.18)`.
- **Formalized statements**:
  - General formulas valid for all $\tau_g^1 \ne 0$:
    `BetchovDaRiosED2Surface.areaElement_eq`, `BetchovDaRiosED2Surface.ganchevH_eq`
    (`Papers/arxiv_2406_05139/FundamentalForms.lean`), and
    `BetchovDaRiosED2Surface.gaussianTorsion_eq`, `BetchovDaRiosED2Surface.gaussianTorsion_eq_a34`
    (`Papers/arxiv_2406_05139/Characterizations.lean`).
  - Specializations under $\tau_g^1 > 0$ matching Eqs. `(3.2)`, `(3.10)`, `(3.18)`, and `(3.19)`:
    `BetchovDaRiosED2Surface.areaElement_eq_of_tg1_pos`,
    `BetchovDaRiosED2Surface.ganchevH_eq_of_tg1_pos`,
    `BetchovDaRiosED2Surface.gaussianTorsion_eq_of_tg1_pos`, and
    `BetchovDaRiosED2Surface.gaussianTorsion_eq_a34_of_tg1_pos`.

---

### 2. Rank Collapse in Theorem 9(c) When $\kappa_g^2 = 0$ and $a_{34}, \kappa_n \tau_g^1$ Have Opposite Signs

- **Compiled source location (`arXiv:2406.05139v1`)**:
  - Section 4, classification (c)(ii) (lines 1399–1401, citing Mochida, Romero-Fuster, and Ruas
    [21], *Geom. Dedicata* 54(3) (1995), 323–332): when $\Delta(p) = 0$ and $K(p) < 0$, the
    curvature ellipse is non-degenerate if $\mathrm{rank}(A(p)) = 2$, whereas $p$ is an inflection
    point of real type if $\mathrm{rank}(A(p)) = 1$.
  - Section 4, Theorem 9(c) (lines 1425–1433) and its proof (lines 1505–1507): under
    $4 a_{34} \kappa_n \tau_g^1 (\kappa_g^2)^2 + (a_{23})^2 = 0$ and $\kappa_g^2 = 0$, line 1432
    states that if $a_{34}$ and $\kappa_n \tau_g^1$ have opposite signs, then $p$ is
    non-degenerate.
- **Mathematical observation**:
  When $4 a_{34} \kappa_n \tau_g^1 (\kappa_g^2)^2 + (a_{23})^2 = 0$ and $\kappa_g^2 = 0$, one has
  $a_{23} = 0$. Substituting $\kappa_g^2 = 0$ and $a_{23} = 0$ into the shape-operator entries of
  Eq. `(3.11)` (lines 1056–1068) gives $h_{11}^1 = 0$, $h_{12}^1 = -\kappa_g^2 = 0$,
  and $h_{22}^1 = -a_{23} / ((\kappa_n)^2 \tau_g^1) = 0$. Thus the entire first row of the
  $2 \times 3$ matrix
  $$A(p) = \begin{bmatrix} h_{11}^1 & h_{12}^1 & h_{22}^1 \\ h_{11}^2 & h_{12}^2 & h_{22}^2 \end{bmatrix}(p)$$
  vanishes identically while $h_{11}^2(p) = \kappa_n(p) \ne 0$, forcing $\mathrm{rank}(A(p)) = 1$
  (the curvature ellipse degenerates to a line segment along $N(p)$). When $a_{34}(p)$ and
  $\kappa_n(p)\tau_g^1(p)$ have opposite signs, $K(p) = a_{34}(p)/(\kappa_n(p)\tau_g^1(p)) < 0$,
  $\Delta(p) = 0$, and $\mathrm{rank}(A(p)) = 1$, so by classification (c)(ii) on lines 1399–1401
  the point $p$ is an **inflection point of real type** and not a non-degenerate parabolic point.
- **Compiling counterexample**:
  `Papers.arxiv_2406_05139.erratum_curvatureEllipse_kg2_zero_opposite_sign` in
  `Papers/arxiv_2406_05139/Application.lean`, evaluated at `rotatingOrigin = (0, 0)` on the smooth
  rotating-curve soliton surface `rotatingBDRSurface` (`Papers/arxiv_2406_05139/RotatingCurve.lean`
  and `SolitonInstances.lean`), where $\kappa_g^2 \equiv 0$, $a_{23}(0, 0) = 0$,
  $a_{34}(0, 0) = 1 > 0$, $\kappa_n(0, 0) \tau_g^1(0, 0) = -1 < 0$, $\mathrm{rank}(A(0, 0)) = 1$,
  `IsRealInflectionPoint` holds, and `¬ IsNonDegenerateParabolicPoint` holds.
- **Formalized statements**:
  `BetchovDaRiosED2Surface.curvatureEllipse_parabolic_kg2_eq_zero_opposite_sign` and
  `BetchovDaRiosED2Surface.curvatureEllipse_classification` in
  `Papers/arxiv_2406_05139/CurvatureEllipse.lean`.

---

### 3. Negative Gaussian-Torsion Branch in the Wintgen Ideal Characterization (Theorem 10)

- **Compiled source location (`arXiv:2406.05139v1`)**:
  - Section 5, Eq. `(5.1)` (line 1525, following Wintgen [23], *C. R. Acad. Sci.
    Paris* 288 (1979), 993–995): $K + \lvert K_N \rvert = \lVert \vec{H} \rVert^2$.
  - Section 5, Theorem 10 and proof (lines 1537–1555): characterizes Wintgen ideal
    (superconformal) Betchov–Da Rios soliton surfaces by $a_{23} = 0$ and
    $a_{34} = (\kappa_n)^2 \tau_g^1 (\kappa_n - 2 \kappa_g^2)$.
- **Mathematical observation**:
  In the proof of Theorem 10 (line 1550), substituting Eqs. `(3.14)`, `(3.16)`, and `(3.18)` into
  $\lVert \vec{H} \rVert^2 - (K + \lvert K_N \rvert) = 0$ replaces $\lvert K_N \rvert$ by the
  un-absoluted signed expression for $K_N$. Retaining the absolute value $\lvert K_N \rvert$ gives
  two sum-of-squares identities (`wintgen_defect_of_same_sign` and
  `wintgen_defect_of_opposite_sign`), showing that $K + \lvert K_N \rvert = \lVert \vec{H} \rVert^2$
  holds at $p$ if and only if $a_{23}(p) = 0$ and either
  $$a_{34}(p) = (\kappa_n(p))^2 \tau_g^1(p) (\kappa_n(p) - 2 \kappa_g^2(p)) \quad \text{or} \quad
    a_{34}(p) = (\kappa_n(p))^2 \tau_g^1(p) (\kappa_n(p) + 2 \kappa_g^2(p)).$$
  When $\tau_g^1(p) > 0$, these two branches correspond respectively to $K_N(p) = 2(\kappa_g^2(p))^2
  \ge 0$ and $K_N(p) = -2(\kappa_g^2(p))^2 \le 0$, and both produce a circular curvature ellipse in
  $T_p^\perp S$ of radius $\lvert \kappa_g^2(p) \rvert$.
- **Compiling counterexample**:
  `Papers.arxiv_2406_05139.erratum_wintgenIdeal_neg_gaussianTorsion` in
  `Papers/arxiv_2406_05139/Application.lean`, evaluated at `wintgenNegTorsionPoint` on the outward
  3-ellipsoid soliton surface `ellipsoidBDRSurface 1 4` (where $\tau_g^1 > 0$ everywhere), proving
  that $K + \lvert K_N \rvert = \lVert \vec{H} \rVert^2$ holds and the curvature ellipse is a circle
  of strictly positive radius, while $K_N < 0$, $a_{23} = 0$, and
  $a_{34} = (\kappa_n)^2 \tau_g^1 (\kappa_n + 2 \kappa_g^2) \ne
  (\kappa_n)^2 \tau_g^1 (\kappa_n - 2 \kappa_g^2)$.
- **Formalized statements**:
  - Full two-branch equivalence: `BetchovDaRiosED2Surface.isWintgenIdealAt_iff` and
    `BetchovDaRiosED2Surface.isWintgenIdeal_iff` (`Papers/arxiv_2406_05139/CurvatureEllipse.lean`).
  - Specialization under $\tau_g^1 > 0$ and $K_N \ge 0$ matching Theorem 10:
    `BetchovDaRiosED2Surface.isWintgenIdealAt_and_nonneg_gaussianTorsion_iff_of_tg1_pos` and
    `BetchovDaRiosED2Surface.isWintgenIdeal_and_nonneg_gaussianTorsion_iff_of_tg1_pos` (realized
    with $K_N > 0$ at `wintgenPosTorsionPoint` in `ellipsoidBDRSurface_nondegenerate_witness`).

## Source & Attribution

- **Title**: *A Geometric Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an Extended Darboux Frame Field in $E^{4}$*
- **Author(s)**: Ahmet Kazan, Mustafa Altın
- **Copyright**: Copyright © 2024 Ahmet Kazan, Mustafa Altın (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05139 (`arXiv:2406.05139v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 1–6 of `arXiv:2406.05139v1`, including the ternary cross
  product and Gram–Schmidt extended Darboux frame field of the second kind (`ED²`-frame) in
  $\mathbb{R}^4$, the `BetchovDaRiosED2Surface` PDE and frame equations (Theorem 1 and Corollary 1),
  first and second fundamental forms and Ganchev–Milousheva invariants (Theorem 2), shape operators,
  Gaussian curvature, mean curvature vector, Gaussian torsion, and flatness/minimality/semi-umbilic
  characterizations (Theorems 3–8), the curvature ellipse and Mochida–Romero-Fuster–Ruas point
  classification (Theorem 9), Wintgen's inequality, normal-circle equivalence, and Wintgen ideal
  characterization (Theorem 10), and the cylindrical-helix soliton surface application of Section 6.
- **Figures boundary**: The two graphics files referenced in Section 6 (`fig1.eps` at line 1584 and
  `fig2.eps` at line 1658) are omitted from the arXiv source bundle and depict 3D coordinate
  projections of the cylindrical-helix soliton surface `(6.1)`; their underlying smooth coordinate
  projection maps (`exampleProjXYZ`, `exampleProjXYW`, `exampleProjXZW`, `exampleProjYZW`) and
  ambient elliptic-cylinder properties are formalized in `CylinderHelix.lean`.
- **Statement refinements (`## Formalization Notes`)**: Three sign and boundary refinements in Sections 3–5 —
  (1) $\mathcal{W} = (\kappa_n)^2 \lvert \tau_g^1 \rvert$ in Eq. `(3.2)` and the resulting
  $\lvert \tau_g^1 \rvert$ denominator in $h(u, v)$ (Theorem 2) and $K_N$ (Theorem 7),
  (2) rank collapse $\mathrm{rank}(A(p)) = 1$ (real inflection point rather than non-degenerate
  ellipse) in Theorem 9(c) when $\kappa_g^2 = 0$ and $a_{34}, \kappa_n \tau_g^1$ have opposite
  signs, and (3) both torsion-sign branches $a_{34} = (\kappa_n)^2 \tau_g^1 (\kappa_n \mp
  2\kappa_g^2)$ in Theorem 10 — are proved alongside smooth `BetchovDaRiosED2Surface`
  counterexamples and positive-sign specializations; see `## Formalization Notes`.

## Shared Foundations Reused

- **Euclidean spaces and calculus (`Mathlib`, `TauCeti`)**: `EuclideanSpace ℝ (Fin 2)` and
  `EuclideanSpace ℝ (Fin 4)` (`PiLp`), `fderiv`, `ContDiffOn`, `Orthonormal`, `Matrix.rank`,
  `TauCeti.Analysis.Calculus.SecondDerivative`, and
  `TauCeti.Analysis.Calculus.IntervalIntegral.Inverse`.
- **Submanifold geometry in Euclidean space (`TauCeti`, `PaperLib`)**:
  - `PaperLib.Geometry.Euclidean.TripleCross`: ternary cross product `Matrix.tripleCross` and
    3-vector Gram determinant criteria.
  - `TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm` &
    `TauCeti.Analysis.InnerProductSpace.ShapeOperator`: `TauCeti.secondFundamentalForm` and
    `TauCeti.shapeOperator` for smooth immersions.
  - `PaperLib.Geometry.DifferentialGeometry.MeanCurvature`: `TauCeti.meanCurvatureVector` and
    `TauCeti.IsMinimalAt` (with the paper's halved convention $\vec{H} = \tfrac{1}{2}
    \mathrm{meanCurvatureVector}$ bridged via `isMinimalAt_iff_tauCeti`).
  - `PaperLib.Geometry.DifferentialGeometry.SurfaceFourSpace.QuadraticPair`:
    `SurfaceFourSpace.QuadraticPair` Sylvester discriminant and elliptic/hyperbolic/parabolic/inflection
    predicates for surfaces in 4-space.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_05139.lean` | Top-level umbrella exporting all 10 leaf modules in `Papers.arxiv_2406_05139`. |
| `Papers/arxiv_2406_05139/DarbouxFrame.lean` | Section 1 coordinate partial calculus on $\mathbb{R}^2$, `tripleCross4` on $\mathbb{R}^4$, Betchov–Da Rios PDE, oriented hypersurface normal, and Gram–Schmidt `ED2Frame`. |
| `Papers/arxiv_2406_05139/Defs.lean` | Section 2 `BetchovDaRiosED2Surface` carrier, Gram–Schmidt and hypersurface constructors, $u$- and $v$-derivative systems, Theorem 1 (`ed2_matrix_u`, `ed2_matrix_v`), and Corollary 1 (`compat_kn_v`, `compat_tg1_v`, `compat_kg2_v`). |
| `Papers/arxiv_2406_05139/FundamentalForms.lean` | Section 3 immersion geometry, first fundamental form $g_{ij}$, positive area element $\mathcal{W} = \kappa_n^2 \lvert\tau_g^1\rvert$, `TauCeti.secondFundamentalForm` bridges, and Ganchev–Milousheva invariants $k, h$ (Theorem 2). |
| `Papers/arxiv_2406_05139/Characterizations.lean` | Section 3 orthonormal tangent bases, `TauCeti.shapeOperator` and `TauCeti.meanCurvatureVector` bridges, Gaussian curvature and flatness (Theorems 3–4), mean curvature vector and minimality (Theorems 5–6), and Gaussian torsion and semi-umbilicity (Theorems 7–8). |
| `Papers/arxiv_2406_05139/CurvatureEllipse.lean` | Sections 4–5 curvature ellipse, `SurfaceFourSpace.QuadraticPair` bridges, Sylvester determinant $\Delta(p)$ and matrix $A(p)$, Theorem 9 point classification, Wintgen's inequality, circle equivalence, and Theorem 10 Wintgen ideal characterization. |
| `Papers/arxiv_2406_05139/CylinderHelix.lean` | Section 6 cylindrical-helix soliton surface `exampleSoliton`, regular elliptic-cylinder hypersurface, `ED²`-frame, Betchov–Da Rios equation, and 3D coordinate projections. |
| `Papers/arxiv_2406_05139/EllipsoidCurve.lean` | Global two-frequency 3-ellipsoid Betchov–Da Rios soliton family (`0 < w₁ < w₂`) with non-vanishing curvatures and positive/negative-torsion Wintgen ideal points. |
| `Papers/arxiv_2406_05139/RotatingCurve.lean` | Smooth rotating-curve Betchov–Da Rios soliton surface on an immersed ruled hypersurface in $\mathbb{R}^4$ with $\kappa_g^2 \equiv 0$ and opposite-sign parabolic point at the origin. |
| `Papers/arxiv_2406_05139/SolitonInstances.lean` | Bundled `BetchovDaRiosED2Surface` instances (`exampleBDRSurface`, `ellipsoidBDRSurface`, `ellipsoidInwardBDRSurface`, `rotatingBDRSurface`) and exact Section 2 evaluations. |
| `Papers/arxiv_2406_05139/Application.lean` | Section 6 invariant evaluations on `exampleBDRSurface`, joint non-vacuity witness on `ellipsoidBDRSurface 1 4`, and smooth counterexample theorems for `## Formalization Notes`. |

## Theorem Correspondence

| Source item (`arXiv:2406.05139v1`) | Lean declaration(s) in `Papers.arxiv_2406_05139` |
|:--- |:--- |
| Section 1: Eq. `(1.1)`–`(1.4)`, Gram–Schmidt `ED²`-frame | `IsBetchovDaRiosSolutionOn`, `tripleCross4`, `gramSchmidtED2E`, `ED2Frame`, `ED2Frame.ed2_darboux_equations_of_gramSchmidt`, `ED2Frame.ofGramSchmidt` |
| Section 2: Eqs. `(2.1)`–`(2.16)`, Theorem 1 | `BetchovDaRiosED2Surface`, `BetchovDaRiosED2Surface.ed2_deriv_u`, `BetchovDaRiosED2Surface.ed2_deriv_v`, `BetchovDaRiosED2Surface.ed2_matrix_u`, `BetchovDaRiosED2Surface.ed2_matrix_v` |
| Section 2: Corollary 1 & Eq. `(2.20)` | `BetchovDaRiosED2Surface.compat_kn_v`, `BetchovDaRiosED2Surface.a34_eq_of_kg2_ne_zero`, `BetchovDaRiosED2Surface.compat_tg1_v`, `BetchovDaRiosED2Surface.compat_kg2_v` |
| Section 3: Eqs. `(3.1)`–`(3.8)`, Theorem 2 | `BetchovDaRiosED2Surface.g11_eq`..`g22_eq`, `BetchovDaRiosED2Surface.areaElement_eq`, `BetchovDaRiosED2Surface.ganchevK_eq`, `BetchovDaRiosED2Surface.ganchevH_eq`, `BetchovDaRiosED2Surface.ganchevH_eq_of_tg1_pos` |
| Subsection 3.1: Theorems 3 & 4 | `BetchovDaRiosED2Surface.gaussianCurvature_eq`, `BetchovDaRiosED2Surface.gaussianCurvature_eq_a34`, `BetchovDaRiosED2Surface.isFlatAt_iff_a34`, `BetchovDaRiosED2Surface.isFlat_iff_a34` |
| Subsection 3.2: Theorems 5 & 6 | `BetchovDaRiosED2Surface.meanCurvatureVec_eq`, `BetchovDaRiosED2Surface.meanCurvatureVec_eq_a23_a34`, `BetchovDaRiosED2Surface.isMinimalAt_iff_a23_a34`, `BetchovDaRiosED2Surface.isMinimal_iff_a23_a34` |
| Subsection 3.3: Theorems 7 & 8 | `BetchovDaRiosED2Surface.gaussianTorsion_eq`, `BetchovDaRiosED2Surface.gaussianTorsion_eq_of_tg1_pos`, `BetchovDaRiosED2Surface.isSemiUmbilicAt_iff_a34`, `BetchovDaRiosED2Surface.isSemiUmbilic_iff_a34` |
| Section 4: Eqs. `(4.1)`–`(4.4)`, Theorem 9 | `BetchovDaRiosED2Surface.curvatureEllipse_eq_Icc`, `BetchovDaRiosED2Surface.ellipseDelta_eq_expanded`, `BetchovDaRiosED2Surface.ellipseDelta_eq_a23_a34`, `BetchovDaRiosED2Surface.curvatureEllipse_classification` |
| Section 5: Wintgen inequality, Eq. `(5.1)`, Theorem 10 | `BetchovDaRiosED2Surface.wintgen_inequality`, `BetchovDaRiosED2Surface.isWintgenIdealAt_iff_curvatureEllipse_circle`, `BetchovDaRiosED2Surface.isWintgenIdealAt_iff`, `BetchovDaRiosED2Surface.isWintgenIdeal_iff`, `BetchovDaRiosED2Surface.isWintgenIdeal_and_nonneg_gaussianTorsion_iff_of_tg1_pos` |
| Section 6: Eqs. `(6.1)`–`(6.8)` & 3D projections | `exampleSoliton`, `exampleBDRSurface`, `exampleBDRSurface_metric`, `exampleBDRSurface_ganchevK`, `exampleBDRSurface_ganchevH`, `exampleBDRSurface_gaussianCurvature`, `exampleBDRSurface_gaussianTorsion`, `exampleBDRSurface_meanCurvatureVec`, `exampleBDRSurface_isFlatInflectionPoint`, `exampleProjXYZ`..`exampleProjYZW` |
