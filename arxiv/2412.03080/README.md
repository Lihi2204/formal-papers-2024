# Lean 4 Formalization of `arXiv:2412.03080v1`

Lean 4 formalization of **Uniqueness of non-Euclidean Mass Center System and Generalized Pappus' Centroid Theorems in Three Geometries** by Yunhi Cho and Hyounggyu Choi (`arXiv:2412.03080v1`, `Mass_Center_and_Pappus.tex`), exported via `Papers/arxiv_2412_03080.lean` inside `namespace Papers.arxiv_2412_03080`.

Every definition, construction, lemma, proposition, theorem, and corollary in Sections 2–5 is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using canonical shared carriers and foundations from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Geometry.SpaceForm.ModelMetric` and `PaperLib.Geometry.SpaceForm.RadialArea.Conformal`). Two compiled claims in Subsection 3.5.2 (1D uncountability on $\mathbb{E}^1$ under full zero-mass continuity, and isometry invariance of $\mathcal{F}_k^s$), the $\pi < r < 2\pi$ odd-$n$ spherical ball remark in Subsection 4.2.1, and the obtuse-radius spherical sphere assertions in Subsection 4.2.2 are shown not to hold as stated via counterexample under standard Lean axioms and accompanied by sharp amended theorems (see `## Refuted Key Results` and `## Formalization Notes`); zero downstream results depend on those refuted assertions.

---

## Formalization Notes

This document records verified discrepancies found during Lean 4 formalization of:
Yunhi Cho and Hyounggyu Choi, *"Uniqueness of non-Euclidean Mass Center System and Generalized Pappus' Centroid Theorems in Three Geometries"*, `arXiv:2412.03080v1` (`Mass_Center_and_Pappus.tex`). Every counterexample, disproof, and amended theorem referenced below is verified in `Papers.arxiv_2412_03080` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Subsection 3.5.2 — 1D Deformed Systems $\mathcal{F}_k$ and $\mathcal{F}_k^s$ (`Mass_Center_and_Pappus.tex:1085–1121`)

### Source statements

1. **Theorem 3 (`Mass_Center_and_Pappus.tex:1085–1086`, proof lines `1087–1120`)**: Claims *"There are uncountably many mass center systems on $\mathbb{E}^1$ and $\mathbb{H}^1$ satisfying the six mass center axioms"*, defining $\mathcal{F}_k$ for $k \in [0, \infty)$ via $\mathfrak{M}_k$ and $\mathfrak{X}_k$, with $2 \sum_{i \neq j} m_i m_j \cosh k(x_i - x_j)$ written at `line 1090`.
2. **Remark (`Mass_Center_and_Pappus.tex:1121`)**: Introduces the trigonometric analogue $\mathcal{F}_k^s$ ($k > 0$) and asserts *"the system $\mathcal{F}_k^s$ would satisfy the axiom of isometry invariance, too. However, the axiom of single point is not satisfied..."*

### Verified findings and repairs

1. **Pairwise sum notation (`Mass_Center_and_Pappus.tex:1090`)**:
   In the displayed definition of $\mathfrak{M}_k$, the factor $2 \sum_{i \neq j}$ means twice the sum over unordered distinct pairs $i < j$ (not ordered pairs $i \neq j$, which would multiply off-diagonal terms by $4$), matching line `1101`'s identity $\mathfrak{M}_k^2 = (\sum m_i \cosh(k x_i))^2 - (\sum m_i \sinh(k x_i))^2$. Formalized as `Papers.arxiv_2412_03080.oneDimDeformedMass_sq_eq_sum_cosh_sq_sub_sum_sinh_sq` (`OneDimDeformed.lean`).

2. **Continuity at zero mass (`Mass_Center_and_Pappus.tex:1085` under the Continuity Axiom at `line 438`)**:
   The Continuity Axiom (`Mass_Center_and_Pappus.tex:438`) requires continuity of $\mathbf{a}(t) \oplus \mathbf{b}(t)$ in the ambient $\mathbb{R}^{n+1}$ subspace topology on the full cone $\mathbb{R}^+ \mathbb{X}^n$ (including $\mathbf{0}$).
   - **On $\mathbb{H}^1$**: `oneDimDeformedEvalHyperbolic k` is continuous on positive-mass curves for every $k \in [0, \infty)$ (`Papers.arxiv_2412_03080.continuous_oneDimDeformedEvalHyperbolic_of_ne_zero`), and extends continuously to $\mathbf{0}$ **precisely** for $k \in [0, 1]$ (`Papers.arxiv_2412_03080.oneDimDeformedSystemHyperbolic`), yielding uncountably many systems (`Papers.arxiv_2412_03080.not_countable_massCenterSystem_hyperbolic_one`). For every $k > 1$, continuity at $\mathbf{0}$ fails along $t \mapsto e^{-(1+k)/(2t)} (\sinh(1/t), \cosh(1/t))$ (`Papers.arxiv_2412_03080.not_continuous_oneDimDeformedEvalHyperbolic_of_one_lt` in `OneDimHyperbolicLine.lean`).
   - **On $\mathbb{E}^1$**: `oneDimDeformedEvalEuclidean k` is continuous on every positive-mass curve (`Papers.arxiv_2412_03080.continuous_oneDimDeformedEvalEuclidean_of_ne_zero`) and satisfies all algebraic, single-point, overlapping, permutation, and isometry axioms plus injectivity in $k \ge 0$ (`Papers.arxiv_2412_03080.oneDimDeformedEvalEuclidean_axioms_and_injOn`). However, for every $k \neq 0$, it fails continuity at $\mathbf{0} \in \mathbb{R}^+ \mathbb{E}^1$ along $t \mapsto (\max(t, 0), \max(t, 0)^3)$ (`Papers.arxiv_2412_03080.not_continuous_oneDimDeformedEvalEuclidean_of_ne_zero`). Moreover, under the full ambient-cone continuity axiom on $\mathbb{R}^+ \mathbb{E}^1$, `MassCenterSystem .euclidean 1` is **unique**: `Papers.arxiv_2412_03080.instUniqueMassCenterSystemEuclideanOne` and `Papers.arxiv_2412_03080.not_exists_distinct_massCenterSystem_euclidean_one` (with non-vacuity `Papers.arxiv_2412_03080.nonempty_massCenterSystem_euclidean_one` in `OneDimUniqueness.lean`). Thus the uncountability statement on $\mathbb{E}^1$ holds only when continuity is restricted to positive-mass configurations, not under full ambient continuity at $\mathbf{0}$.

3. **Failure of translation and isometry invariance for $\mathcal{F}_k^s$ (`Mass_Center_and_Pappus.tex:1121`)**:
   While `oneDimTrigEvalEuclidean k` ($k > 0$) is invariant under reflection $x \mapsto -x$, it fails both the single-point axiom at $x = \pi / k$ (`Papers.arxiv_2412_03080.oneDimTrigEvalEuclidean_reflection_and_single_point_counterexample`) and translation invariance by $p = \pi / k$, which maps $m(0, 1)$ to $m(\pi/k, 1)$ while $\mathcal{F}_k^s$ folds $m(\pi/k, 1)$ back to $m(0, 1)$ (`Papers.arxiv_2412_03080.not_translation_invariant_oneDimTrigEvalEuclidean`, `Papers.arxiv_2412_03080.not_isometry_invariant_oneDimTrigEvalEuclidean` in `OneDimUniqueness.lean`).

---

### 2. Subsection 4.2.1 — Spherical Ball Mass Center for $\pi < r < 2\pi$ and Odd $n$ (`Mass_Center_and_Pappus.tex:1413`)

### Source statement

`Mass_Center_and_Pappus.tex:1413`: *"Note that if $r=\pi$, then the ball $B^n$ has no mass center and if $\pi<r<2\pi$ and $n$ is positive odd integer, then the ball $B^n$ has minus mass center."*

### Verified findings and repairs

While the `r = π` zero-vector degeneracy holds (`Papers.arxiv_2412_03080.manifoldMassVec_closedBall_spherical_pi`, `Papers.arxiv_2412_03080.manifoldCenteredMass_closedBall_spherical_pi`), the second clause ($\pi < r < 2\pi$ and positive odd $n \implies$ minus mass center $-\mathbf{c}$) results from extrapolating the chart integral $\frac{\pi^{n/2}}{\Gamma(n/2+1)}\sin^n r$ beyond the geodesic diameter $[0, \pi]$.

- **Every intrinsic ball of radius $r \ge \pi$ covers $\mathbb{S}^n$**: since $\operatorname{dist}(q, c) \in [0, \pi]$ for all $q, c \in \mathbb{S}^n$ (`Papers.arxiv_2412_03080.ModelSpace.dist_spherical_mem_Icc`), every $r \ge \pi$ gives `Metric.closedBall c r = Set.univ = Metric.closedBall c Real.pi` (`Papers.arxiv_2412_03080.closedBall_spherical_eq_univ_of_pi_le`, `Papers.arxiv_2412_03080.closedBall_spherical_eq_closedBall_pi_of_pi_le`).
- **Zero material vector and no mass center for all $r \ge \pi$**: for every $n \ge 1$ and $r \ge \pi$, `manifoldMassVec .spherical n (Metric.closedBall c r) 1 _ = 0` and `manifoldCenteredMass = 0` (`Papers.arxiv_2412_03080.manifoldMassVec_closedBall_spherical_of_pi_le`, `Papers.arxiv_2412_03080.manifoldCenteredMass_closedBall_spherical_of_pi_le`), so no point mass center exists for any $\pi < r < 2\pi$.
- **Explicit odd-$n$ counterexample**: witnessed at $n = 3$, $r = 3\pi/2$ by `Papers.arxiv_2412_03080.spherical_closedBall_obtuse_pi_counterexample` (`BallMass.lean`).

---

### 3. Subsection 4.2.2 — Spherical Sphere Centered Mass, Mass Center, and Shell Derivative (`Mass_Center_and_Pappus.tex:1441–1470`)

### Source statements

1. `Mass_Center_and_Pappus.tex:1442`: *"Trivially, the mass center of $S^{n-1}$ is the same as the original center of $S^{n-1}$."*
2. `Mass_Center_and_Pappus.tex:1444–1468`: States $m_{\mathrm{cen}}(B^n(r)) = \int_0^r m_{\mathrm{cen}}(S^{n-1}(r))\,\mathrm{d}r$, $\frac{\mathrm{d}}{\mathrm{d}r} m_{\mathrm{cen}}(B^n(r)) = m_{\mathrm{cen}}(S^{n-1}(r))$, and tabulates the spherical centered mass of $S^k(r)$ ($k = n - 1$) as $\frac{n\pi^{n/2}}{\Gamma(n/2+1)} \sin^{n-1} r \cos r$.

### Verified findings and repairs

On $\mathbb{S}^n$ ($n \ge 1$, $0 < r < \pi$), the integral material vector of the geodesic sphere `Metric.sphere c r` is $n \omega_n \sin^{n-1} r \cos r\,\mathbf{c}$ (`Papers.arxiv_2412_03080.manifoldIntegralVec_sphere_spherical`). Because centered mass is the nonnegative material-vector mass $m_{\mathbf{a}} = \|\mathbf{a}\| \ge 0$:

- **True formula across $0 < r < \pi$**: $m_{\mathrm{cen}}(S^{n-1}(r)) = \frac{n\pi^{n/2}}{\Gamma(n/2+1)} \sin^{n-1} r |\cos r|$ (`Papers.arxiv_2412_03080.manifoldCenteredMass_sphere_spherical` in `SphereMass.lean`).
- **Acute radii ($0 < r < \pi/2$)**: all three source claims hold (`Papers.arxiv_2412_03080.manifoldCenteredMass_sphere_spherical_of_lt_pi_div_two`, `Papers.arxiv_2412_03080.manifoldMassCenter_sphere_spherical_of_lt_pi_div_two`, `Papers.arxiv_2412_03080.integral_sphere_centeredMass_eq_closedBall_spherical` for $0 \le r \le \pi/2$, and `Papers.arxiv_2412_03080.hasDerivAt_closedBall_centeredMass_spherical` for $0 < r < \pi/2$).
- **Equatorial radius ($r = \pi/2$)**: the material vector vanishes (`Papers.arxiv_2412_03080.manifoldMassVec_sphere_spherical_pi_div_two`), so no point mass center exists.
- **Obtuse radii ($\pi/2 < r < \pi$)**: the mass center is the antipodal point $-\mathbf{c}$ (`Papers.arxiv_2412_03080.manifoldMassCenter_sphere_spherical_of_pi_div_two_lt`), and the un-signed $\cos r$ formula, mass-center coincidence with $\mathbf{c}$, and radial derivative identity all fail, witnessed explicitly at $n = 2$, $r = 2\pi / 3$ by `Papers.arxiv_2412_03080.spherical_sphere_centeredMass_obtuse_counterexample`, `Papers.arxiv_2412_03080.spherical_sphere_massCenter_obtuse_counterexample` (`SphereMass.lean`), and `Papers.arxiv_2412_03080.spherical_sphere_centeredMass_deriv_obtuse_counterexample` (`SphereShellLaws.lean`).

The corresponding Euclidean and hyperbolic formulas in Subsection 4.2.2 hold without radius restriction for all $r > 0$.

## Source & Attribution

* **Title**: Uniqueness of non-Euclidean Mass Center System and Generalized Pappus' Centroid Theorems in Three Geometries
* **Authors / Creators**: Yunhi Cho, Hyounggyu Choi
* **Copyright**: Copyright © 2024 Yunhi Cho and Hyounggyu Choi
* **Source**: `arXiv:2412.03080v1` (`arXiv math.GT`, published `2024-12-04`; no DOI assigned), https://arxiv.org/abs/2412.03080
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Warranty Disclaimer**: Provided without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
* **Adaptation Notice**: AI-generated Lean 4 formalization and documentation adapted from the `arXiv:2412.03080v1` LaTeX source (`Mass_Center_and_Pappus.tex` and accompanying figure sources), translating definitions, statements, and proofs into Lean 4 and documenting verified source discrepancies and boundary repairs in `## Formalization Notes`.
* **Non-endorsement**: No endorsement by the original authors is implied.

---

## Refuted Key Results

* **Theorem 3 (Subsection 3.5.2) (Mass_Center_and_Pappus.tex:1085, arXiv:2412.03080v1)**: Under the full ambient $\mathbb{R}^2$ Continuity Axiom (`Mass_Center_and_Pappus.tex:438`, including $\mathbf{0}$), 1D uncountability on $\mathbb{E}^1$ is refuted by `Papers.arxiv_2412_03080.not_exists_distinct_massCenterSystem_euclidean_one`, `Papers.arxiv_2412_03080.MassCenterSystem.eq_canonicalMassCenterSystem_euclidean_one` (non-vacuity: `Papers.arxiv_2412_03080.nonempty_massCenterSystem_euclidean_one`), and `Papers.arxiv_2412_03080.not_continuous_oneDimDeformedEvalEuclidean_of_ne_zero` ($k \neq 0$); on $\mathbb{H}^1$, full continuity holds precisely for $k \in [0, 1]$ (`Papers.arxiv_2412_03080.oneDimDeformedSystemHyperbolic`, `Papers.arxiv_2412_03080.not_countable_massCenterSystem_hyperbolic_one`) and fails at $\mathbf{0}$ for $k > 1$ (`Papers.arxiv_2412_03080.not_continuous_oneDimDeformedEvalHyperbolic_of_one_lt`). Under positive-mass continuity, all $k \ge 0$ systems hold (`Papers.arxiv_2412_03080.oneDimDeformedEvalEuclidean_axioms_and_injOn`, `Papers.arxiv_2412_03080.continuous_oneDimDeformedEvalEuclidean_of_ne_zero`, `Papers.arxiv_2412_03080.continuous_oneDimDeformedEvalHyperbolic_of_ne_zero`). See `## Formalization Notes`.

* **Remark on $\mathcal{F}_k^s$ Isometry Invariance (Mass_Center_and_Pappus.tex:1121, arXiv:2412.03080v1)**: Refuted for translation and isometry invariance ($k > 0$) by `Papers.arxiv_2412_03080.not_translation_invariant_oneDimTrigEvalEuclidean` and `Papers.arxiv_2412_03080.not_isometry_invariant_oneDimTrigEvalEuclidean`, alongside reflection invariance and single-point failure at $x = \pi / k$ (`Papers.arxiv_2412_03080.oneDimTrigEvalEuclidean_reflection_and_single_point_counterexample`). See `## Formalization Notes`.

* **Subsection 4.2.1 Obtuse Spherical Ball Remark (Mass_Center_and_Pappus.tex:1413, arXiv:2412.03080v1)**: The remark asserting that for $\pi < r < 2\pi$ and positive odd $n$ the spherical ball $B^n(r)$ has minus mass center (`-c`) is refuted because intrinsic distance on $\mathbb{S}^n$ satisfies $\operatorname{dist}(q, c) \le \pi$, so every geodesic closed ball of radius $r \ge \pi$ covers all of $\mathbb{S}^n$ (`Papers.arxiv_2412_03080.closedBall_spherical_eq_univ_of_pi_le`), has vanishing material vector and centered mass (`Papers.arxiv_2412_03080.manifoldMassVec_closedBall_spherical_of_pi_le`, `Papers.arxiv_2412_03080.manifoldCenteredMass_closedBall_spherical_of_pi_le`), and has no mass center, witnessed explicitly at $n = 3$, $r = 3\pi / 2$ by `Papers.arxiv_2412_03080.spherical_closedBall_obtuse_pi_counterexample`. See `## Formalization Notes`.

* **Subsection 4.2.2 Obtuse Spherical Sphere Claims (Mass_Center_and_Pappus.tex:1442, arXiv:2412.03080v1)**: For $\pi / 2 < r < \pi$, the spherical sphere centered-mass formula without absolute value, mass-center coincidence with $\mathbf{c}$, and radial derivative identity are refuted at $n = 2$, $r = 2\pi / 3$ by `Papers.arxiv_2412_03080.spherical_sphere_centeredMass_obtuse_counterexample`, `Papers.arxiv_2412_03080.spherical_sphere_massCenter_obtuse_counterexample`, and `Papers.arxiv_2412_03080.spherical_sphere_centeredMass_deriv_obtuse_counterexample`, and amended across $0 < r < \pi$ by `Papers.arxiv_2412_03080.manifoldCenteredMass_sphere_spherical` ($|\cos r|$), `Papers.arxiv_2412_03080.manifoldMassVec_sphere_spherical_pi_div_two` ($r = \pi / 2$), `Papers.arxiv_2412_03080.manifoldMassCenter_sphere_spherical_of_pi_div_two_lt` ($-\mathbf{c}$), and acute-radius matches `Papers.arxiv_2412_03080.manifoldMassCenter_sphere_spherical_of_lt_pi_div_two`, `Papers.arxiv_2412_03080.integral_sphere_centeredMass_eq_closedBall_spherical`, and `Papers.arxiv_2412_03080.hasDerivAt_closedBall_centeredMass_spherical`. See `## Formalization Notes`.

All downstream theorems and applications in Sections 4 and 5 are formalized in full without omission (no downstream result depends on the four refuted assertions above).

*(Non-formalizable prose sections in the source: Section 1 introduction, the concluding summary paragraph at `Mass_Center_and_Pappus.tex:2443`, and the informal classification conjecture at `Mass_Center_and_Pappus.tex:1121` remarking that no 1D systems exist beyond $\mathcal{F}_k$.)*

---

## Module Architecture (`Papers/arxiv_2412_03080/`)

All 35 leaf modules are re-exported by `Papers/arxiv_2412_03080.lean`:

| Module | Source Correspondence (`Mass_Center_and_Pappus.tex`) | Key Formalized Contents |
|---|---|---|
| `ModelSpaces.lean` | §2 (`L97–225`, Figs. `spaces_basic1.tex`, `spaces_basic2.tex`) | `GeometryKind`, `gramMatrix` ($J_{n+1}$), `ambientBilin`, `IsJOrthonormal`, `ModelSpace`, geodesic metric, `ProperSpace` |
| `MaterialCone.lean` | §2 (`L155–220`), §3.1 (`L369–387, 587–591`) | `materialCone`, `MaterialVec`, cone monoid/topology, `mass`, `toModelSpace`, cosine & midpoint laws |
| `ModelConvexity.lean` | §4.1 (`L1246–1286, 1350`, Fn. 3) | `geodesicSegment`, `IsModelConvex`, `geodesicConvexHull`, $\delta \le \sqrt{2}$ ball convexity & sharpness, Bochner hull membership |
| `Hyperplanes.lean` | §2.2–2.3 (`L208–361`, Eq. (10)) | `stdParam`, `stdParamModel`, `tangentSpaceAt`, `hyperplaneAt`, `slantAngle` ($\cos\theta = \|\langle \mathbf{t}, \mathbf{p} \rangle\|$), `exists_hyperplaneFrame`, `hyperplaneParamModel` |
| `FiniteMassCenterDefs.lean` | §3.1–3.3 (`L388–525, 667–680`) | `exists_linearMap_of_isometryEquiv`, `MassCenterSystem`, binary $\oplus$, `op_zero_right`, `op_scaleNonneg` |
| `FiniteMassCenterBasic.lean` | §3.2–3.3 (`L526–680`, Props. 3–5) | `antipodalIsometry`, `pointInvolution`, `planeReflection`, zero-sum criterion, geodesic-span & midpoint laws, `canonicalMassCenterSystem` |
| `FiniteUniqueness.lean` | §3.4 (`L682–846`, Fig. `triangle3.tex`), §3.6 (`L1126–1212`, Fig. `line1.tex`) | Ceva concurrency, rational-mass density, `uniqueMassCenterSystem` ($n \ge 2$), `lever_law`, `centeredMass_pair_sq_sub_totalMass_pair_sq` |
| `OneDimCircleEqs.lean` | §3.5.1 (`L904–980`, Fig. `circle1.tex`) | `circlePoint`, scaling function $f$, continuity on $[0, \pi)$, functional equations (Lemma 2) |
| `OneDimCircle.lean` | §3.5.1 (`L981–1079`) | Dyadic sets $D_k$, $f \equiv 1$ (Lemma 3), split-and-merge compactness, `instUniqueMassCenterSystemSphericalOne` (Theorem 2) |
| `OneDimDeformed.lean` | §3.5.2 (`L1081–1120`) | `euclideanOneCoordEquiv`, `hyperbolicOneCoordEquiv`, `oneDimDeformedMass`, `oneDimDeformedCoord`, `eucToHyp` |
| `OneDimHyperbolicLine.lean` | §3.5.2 (`L1081–1120`) | `oneDimDeformedSystemHyperbolic` ($k \in [0, 1]$), `not_countable_massCenterSystem_hyperbolic_one`, $k > 1$ counterexample |
| `OneDimUniqueness.lean` | §3.5.2 (`L1081–1124`) | `instUniqueMassCenterSystemEuclideanOne`, positive-mass $\mathcal{F}_k$, $\mathbf{0}$-discontinuity ($k \neq 0$), $\mathcal{F}_k^s$ counterexamples |
| `SpaceFormAreaFormula.lean` | §2.2 (`L208–256`) | `jacobianMatrix`, `paramGramMatrix`, `paramVolumeElem`, Hausdorff area & Bochner pullback formulas |
| `SubmanifoldVolume.lean` | §2.2 (`L239–244`), §4.1 (`L1220–1240`) | `contDiff_stdParam`, `paramVolumeElem_stdParam_*`, `manifoldTotalMass`, `manifoldIntegralVec`, `manifoldCenteredMass` |
| `ManifoldMassCenter.lean` | §4.1 (`L1217–1375`, Theorem 4) | `ManifoldMassCenterSystem`, `ofFiniteMassCenterSystem`, small-ball ratio, `uniqueManifoldMassCenterSystem` |
| `SpaceFormTrig.lean` | §4.2, §5.4 (`L1380–1535, 2317–2386`) | `unitBallVolConst`, angular Jacobian integrals, `spherical_right_triangle_laws`, `hyperbolic_right_triangle_laws`, exact definite integrals |
| `BallSphereSymmetry.lean` | §4.2.1–4.2.2 (`L1376–1470`) | Transitive isometries, point-involution symmetry reduction, `angularOpenBox` surjectivity/injectivity & box pullbacks |
| `BallMass.lean` | §4.2.1 (`L1379–1438`) | Geodesic ball Hausdorff measures, total/centered masses, mass centers, $r \ge \pi$ vanishing & counterexample, $B^1, B^2, B^3$ table |
| `SphereMass.lean` | §4.2.2 (`L1441–1470`) | Geodesic sphere formulas, repaired $|\cos r|$ centered mass, antipodal obtuse center, $n=2, r=2\pi/3$ counterexamples |
| `SphereShellLaws.lean` | §4.2.2 (`L1441–1470`) | Radial shell integral/derivative laws, obtuse derivative counterexample, $S^0, S^1, S^2$ table |
| `RegularPolygonGeom.lean` | §4.2.3 (`L1471–1536`, Fig. `polygonTriangle.pdf_tex`) | `sphApothem`, `hypApothem`, `sphCircumradius`, `hypCircumradius`, `regularPolygonPolarRadius`, `polyRotate`, `polyReflect`, vertices |
| `RegularPolygonDisk.lean` | §4.2.3 (`L1471–1536`) | Consecutive edge distance `a`, half-space `regularPolygonDisk`, `IsModelConvex`, dihedral invariance, boundedness |
| `RegularPolygonSector.lean` | §4.2.3 (`L1471–1536`) | $2m$-sector decomposition `sectorImage`, boundary nullity, single-sector polar integrals |
| `RegularPolygon.lean` | §4.2.3 (`L1471–1536`) | Regular $n$-gon area, centered area $\frac{ma}{2} \tan_X(a/2)/\tan(\pi/m)$, mass center, `ManifoldMassCenterSystem` & isometric corollaries |
| `PappusNonEuclidean.lean` | §5.1–5.2 (`L1543–1965`, Theorem 5, Lemmas 4–6) | Moving $J_{n+1}$-frames, frame ODE, Jacobian factorization, `NonEuclideanPappusSolid`, non-Euclidean Pappus theorem |
| `PappusEuclideanFrame.lean` | §5.3 (`L1966–2262`, Lemma 7) | Euclidean moving basis (Eq. (57)), frame ODE (Lemma 7), Jacobian determinant factorization |
| `PappusEuclideanSolid.lean` | §5.1, §5.3 (`L1543–1572, 2022–2058`, Props. 9–10) | `EuclideanPappusSolid`, Propositions 9 and 10, normal-speed leaf integral |
| `PappusEuclidean.lean` | §5.1, §5.3 (`L1543–1585, 2255–2277`) | Lipschitz bounds on `(c, F)`, Euclidean Pappus theorem, unified three-geometry `PappusSolid` (Theorem 5) |
| `PappusSolidTorusDefs.lean` | §5.4.1 (`L2295–2311`) | `torusCenterCircle`, `solidTorus`, coordinate characterizations across $\mathbb{E}^3, \mathbb{S}^3, \mathbb{H}^3$, Euclidean volume $2\pi^2 R r^2$ |
| `PappusSolidTorus.lean` | §5.4.1 (`L2295–2311`) | `torusNonEuclideanPappusSolid`, spherical volume $2\pi^2 \sin R \sin^2 r$, hyperbolic volume $2\pi^2 \sinh R \sinh^2 r$ |
| `PappusConeFrame.lean` | §5.4.2–5.4.4 (`L2317–2428`) | Straight-axis `coneAxisCurve`, `coneAxisFrame`, slice-radius right-triangle laws, null graphs |
| `PappusConeLeaf.lean` | §5.4.2–5.4.4 (`L2317–2428`) | `coneLeafEmbed` isometric leaf embedding, Hausdorff/Bochner/centered-mass transport, closed-ball finiteness |
| `PappusBallCone.lean` | §5.4.2–5.4.3 (`L2317–2387`, Fig. `triangle4.pdf_tex`) | `rightBallCone`, triangle laws, general $n$-dim right cone & 3D circular cone volumes |
| `PappusPolygonConeGeom.lean` | §5.4.4 (`L2391–2428`, Fig. `pyramid.pdf_tex`) | `rightPolygonCone`, slice apothem/side bounds, boundedness/integrability, 4 geodesic right-triangle laws |
| `PappusPolygonCone.lean` | §5.4.4 (`L2391–2428`) | `polygonConePappusSolid`, spherical & hyperbolic regular $n$-gonal right-cone volumes |
