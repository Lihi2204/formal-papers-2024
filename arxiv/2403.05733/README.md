# Numerical cubature and hyperinterpolation over Spherical Polygons (`arXiv:2403.05733`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alvise Sommariva, *"Numerical cubature and hyperinterpolation over
Spherical Polygons"* (`arXiv:2403.05733`, dated 2024-03-08; compiled LaTeX source
`sphpoly.tex`, lines `1–647` up to `\end{document}`).

## Formalization Notes

The following discrepancies were identified while formalizing the compiled source
`sphpoly.tex` (lines `1–647` up to `\end{document}`) of Alvise
Sommariva, *"Numerical cubature and hyperinterpolation over Spherical Polygons"* (`arXiv:2403.05733`,
dated 2024-03-08).

---

### 1. Section 2: Centroid Rotation and Northern-Hemisphere Containment (`sphpoly.tex`, line 160)

- **Compiled source statement**: In Section 2 (`sphpoly.tex`, line 160), for a spherical triangle
  $\mathcal{T} = ABC$ contained in a spherical cap of polar angle strictly less than $\pi$, the
  text states:
  > "With no loss of generality, up to a suitable rotation, we can suppose that the spherical
  > triangle $\mathcal{T} = ABC$ has the centroid $C_{\mathcal{T}} = (A+B+C)/\|A+B+C\|_2$
  > coinciding with the North Pole $(0,0,1)$ and furthermore is strictly contained in the
  > northern-hemisphere, i.e. it does not contain any point of the equator."
- **Formalization note**: Under the standing assumption that $\mathcal{T}$ lies in a spherical cap
  of polar angle strictly less than $\pi$ (indeed even strictly inside a northern cap of polar
  radius $\arccos(4/13) < \pi/2$), rotating the normalized Euclidean centroid
  $C_{\mathcal{T}} = (A+B+C)/\|A+B+C\|_2$ to the North Pole $(0,0,1)$ does not guarantee that the
  rotated triangle remains in the northern hemisphere. Because $C_{\mathcal{T}}$ sums the three
  vertices with equal weights without centering the bounding cap, a triangle with two vertices
  near one side of the cap and one vertex on the opposite side can have
  $\langle A, C_{\mathcal{T}} \rangle < 0$, so every isometry mapping $C_{\mathcal{T}}$ to $(0,0,1)$
  sends $A$ into the open southern hemisphere $\{z < 0\}$.
- **Lean counterexample** (`Papers/arxiv_2403_05733/CentroidRotationErratum.lean`):
  - Vertices `erratumA` $= (12/13, 0, 5/13)$, `erratumB` $= (-12/13, 3/13, 4/13)$, and
    `erratumC` $= (-12/13, -3/13, 4/13)$ on $S^2$ are linearly independent
    (`linearIndependent_erratumABC`), lie inside `closedSphericalCap northPole (4 / 13)`
    (`closedSphericalTriangle_erratumABC_subset_closedSphericalCap`, polar radius
    $\arccos(4/13) < \pi/2$, full diameter $< \pi$), and contain `northPole` strictly in their
    spherical triangle interior (`northPole_mem_sphericalTriangle_erratumABC`).
  - `inner_erratumA_sphericalCentroid_lt_zero` proves $\langle \text{erratumA}, C_{\mathcal{T}}
    \rangle < 0$.
  - `forall_isometry_centroid_to_northPole_erratumA_lt_zero` proves that every linear isometry
    $U$ mapping $C_{\mathcal{T}}$ to $(0,0,1)$ satisfies $(U\,\text{erratumA})_2 < 0$, and
    `exists_rotation_centroid_to_northPole_southern_hemisphere` constructs an explicit proper rotation
    $U \in SO(3)$ ($\det U = 1$) doing so.
- **Sharp amended statements** (`Papers/arxiv_2403_05733/CentroidRotationErratum.lean`):
  - `closedSphericalTriangle_rotate_centroid_subset_openHemisphere`: rotating $C_{\mathcal{T}}$ to
    $(0,0,1)$ places the entire triangle strictly in the open northern hemisphere under the sharp
    condition $0 < \langle V, C_{\mathcal{T}} \rangle$ for all three vertices $V \in \{A, B, C\}$
    (satisfied automatically when pairwise vertex inner products are nonnegative,
    `inner_centroid_pos_of_pairwise_inner_nonneg`).
  - `closedSphericalTriangle_rotate_cap_center_subset_openHemisphere`: for any triangle contained
    in a closed spherical cap $\langle x, p \rangle \ge r > 0$ (polar angle $< \pi$), rotating the
    cap center $p$ to $(0,0,1)$ preserves containment in `closedSphericalCap northPole r` and
    places the entire triangle strictly in the open northern hemisphere $\{z > 0\}$.

---

### 2. Section 3: Outer Summation Index in Eq. `(H1)` (`sphpoly.tex`, line 349)

- **Compiled source statement**: In Section 3 (`sphpoly.tex`, Eq. `(H1)`, line 349), with a
  cubature rule of $M \ge N_n = \dim \mathbb{P}_n(\Omega)$ nodes $\{x_i\}_{i=1}^M$ and weights
  $\{w_i\}_{i=1}^M$, the discrete hyperinterpolant is written as
  $$(\mathcal{L}_n f)(x) = \sum_{j=1}^{N_n} \langle f, p_j \rangle_M p_j(x) = \sum_{i=1}^{N_n} w_i f(x_i) \sum_{j=1}^{N_n} p_j(x_i) p_j(x).$$
- **Formalization note**: Because the discrete inner product
  $\langle f, p_j \rangle_M = \sum_{i=1}^M w_i f(x_i) p_j(x_i)$ runs over all $M$ cubature nodes,
  interchanging the sums yields an outer summation upper limit of $M$ rather than $N_n$. When
  $M > N_n$, truncating the outer sum at $N_n$ drops the contributions from nodes
  $x_{N_n+1}, \ldots, x_M$.
- **Lean counterexample** (`Papers/arxiv_2403_05733/ScalingAndBenchmarks.lean`,
  `eq_H1_counterexample`):
  - On $\Omega = S^2$ with degree $n = 1$ ($N_1 = (1+1)^2 = 4$), the 6-node Lebedev axial rule
    `Quadrature.lebedevAxialRule6` ($M = 6 \ge N_1$) has strictly positive weights, nodes in $S^2$,
    and degree-$2 = 2n$ exactness, while `Quadrature.sphereLinearOrthonormalBasis` is a
    $Q$-orthonormal basis of $\mathbb{P}_1(S^2)$.
  - For the continuous function $f(x, y, z) = z^2$, the first four axial nodes
    $(\pm 1, 0, 0), (0, \pm 1, 0)$ satisfy $f(x_i) = 0$, so the truncated outer sum over `Fin 4`
    vanishes identically, whereas `Quadrature.hyperinterp Q.weights Q.nodes B f northPole = 1 / 3 ≠ 0`.
- **Amended statement** (`Papers/arxiv_2403_05733/PolynomialDimAndQR.lean`):
  - `hyperinterp_eq_sum_kernel` and `hyperinterp_eq_sum_reproducingKernel` establish the
    reproducing-kernel expansion with the outer sum over `Fin M` and inner sum over `Fin N`.

## Source & Attribution

- **Title**: *Numerical cubature and hyperinterpolation over Spherical Polygons*
- **Author(s)**: Alvise Sommariva
- **Copyright**: Copyright © 2024 Alvise Sommariva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05733 (`arXiv:2403.05733v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **What is formalized**: All core mathematical definitions, geometric constructions, cubature error
  estimates, Carathéodory–Tchakaloff discrete measure compression, $\mathbb{P}_n(S^2)$ dimension
  and triangular spherical harmonics, QR orthonormalization, classical $L^2(\Omega)$ and
  $L^\infty(\Omega)$ hyperinterpolation bounds, filtered/Lasso/hybrid hyperinterpolation variants
  (including variational characterizations and sparsity bounds), radius-$r$ surface scaling, and
  polynomial/regularity theorems for the benchmark integrands $f_1$–$f_6$ and the noisy-data
  integrand.
- **Boundary of formalization**:
  - **Spherical polygons**: Triangulation is formalized for gnomonically simple spherical polygons
    (`liftedPolygonRegion u e poly` with `poly.IsSimple`, strictly contained in a cap of polar
    angle $< \pi$), while composite cubature additivity (`compositeSphericalQuadratureRule`)
    applies to any finite collection of spherical triangles with measure-zero pairwise overlaps.
    Geographic datasets (North/South America, coarse Australia coastline) and multiply-connected
    boundary components (lakes/rivers) are not ingested as empirical coordinate arrays.
  - **Numerical experiments and software execution**: Empirical MATLAB experiments, Chebfun
    $m_\varepsilon$ lookup tables, Lawson–Hanson NNLS execution timings, CPU tables, and random
    Gaussian/impulse noise trials are outside formal execution scope; the underlying structural
    theorems (existence of $p_\varepsilon$ for arbitrary $\varepsilon \in (0,1)$, existence of
    compressed positive rules of cardinality $\le (n+1)^2$, exactness on $f_1$ for degree $\ge 6$,
    smoothness classes of $f_2$–$f_6$ and the noisy integrand, and deterministic sparsity bounds
    under coefficient thresholding) are proved in Lean.
  - **Post-`\end{document}` source text**: Trailing lines `651–668` of `sphpoly.tex` appear after
    `\end{document}` and are excluded from the compiled preprint.

## Source-to-Module Map

| Paper section (`sphpoly.tex`) | Mathematical content | Lean module (`Papers/arxiv_2403_05733/`) |
|:--- |:--- |:--- |
| Section 1 (`L112–125`), Section 3 (`L341–369`, `L412–415`) | $\dim \mathbb{P}_n(S^2) = (n+1)^2$, triangular spherical harmonics, Vandermonde QR factorization $\sqrt{W}V_n = QR$, triangular degree preservation, coefficient identities, kernel expansion | [`PolynomialDimAndQR.lean`](Papers/arxiv_2403_05733/PolynomialDimAndQR.lean) |
| Section 2 (`L130–147`) | Great circles, gnomonic projection onto tangent plane $\pi_u$, inverse charts, planar-to-spherical triangle lift | [`GnomonicGeometry.lean`](Papers/arxiv_2403_05733/GnomonicGeometry.lean) |
| Section 2 (`L132–149`) | Simple spherical polygons, gnomonic triangulation with measure-zero overlaps, composite cubature additivity, intended-domain witness `witnessPlanarTriangle` | [`SphericalPolygon.lean`](Papers/arxiv_2403_05733/SphericalPolygon.lean) |
| Section 2 (`L164–166`) | Upper-hemisphere graph pullback and $1/\sqrt{1-x^2-y^2}$ surface-measure Jacobian | [`HemisphereCubature.lean`](Papers/arxiv_2403_05733/HemisphereCubature.lean) |
| Section 2 (`L175–177`, `L226`) | Elliptical sector splitting of $\mathcal{T}^\perp$ and determinant-scaled affine transport from circular sectors | [`EllipticalSector.lean`](Papers/arxiv_2403_05733/EllipticalSector.lean) |
| Section 2 (`L160`) | `SO(3)` counterexample to centroid rotation to North Pole and sharp repaired rotation theorems | [`CentroidRotationErratum.lean`](Papers/arxiv_2403_05733/CentroidRotationErratum.lean) |
| Section 2 (`L188–222`, `L243–253`) | Monomial parity splitting, Stone–Weierstrass $1/g$ approximation $p_\varepsilon$, Eq. `(1)` error bounds, Carathéodory–Tchakaloff compression | [`SectorAndTchakaloff.lean`](Papers/arxiv_2403_05733/SectorAndTchakaloff.lean) |
| Section 3 (`L352–383`, `L503–507`) | Open-set vanishing on $S^2$, $\mathbb{P}_n(\Omega)$-determination, domain QR bases, best uniform approximation, Lebesgue operator norm, $L^2(\Omega)$ & $L^\infty(\Omega)$ error bounds | [`HyperinterpolationBounds.lean`](Papers/arxiv_2403_05733/HyperinterpolationBounds.lean) |
| Section 3 (`L387–458`) | Filtered hyperinterpolation (`arsFilter`), Lasso $\ell_1$-LS optimality and `S²` counterexamples, hybrid $\ell^2_2$-$\ell_1$ optimality and sparsity bounds | [`HyperinterpolationVariants.lean`](Papers/arxiv_2403_05733/HyperinterpolationVariants.lean) |
| Section 2.1 (`L271`, `L280–289`), Section 3 (`L349`, `L526`) | Radius-$r$ sphere scaling, integrands $f_1$–$f_6$ & noisy integrand, Eq. `(H1)` counterexample, compact-domain cubature existence, joint domain realization | [`ScalingAndBenchmarks.lean`](Papers/arxiv_2403_05733/ScalingAndBenchmarks.lean) |

## Highlighted Theorems

* **Polynomial dimension and QR orthonormalization**: `finrank_spherePolySubmodule`,
  `sphericalHarmonicTriangularBasis_degree`, `sphericalQRBasis_domain_orthonormal_and_degree`,
  `hyperinterpCoeff_matrix_identities`, `hyperinterp_eq_sum_kernel`.
* **Spherical polygon triangulation & composite cubature**:
  `exists_sphericalTriangulation_liftedPolygonRegion`,
  `compositeSphericalQuadratureRule_isExactOfDegreeOn`,
  `exists_compositeSphericalQuadratureRule_of_isSimple`.
* **Hemisphere pullback, sector transport & near-algebraic cubature**:
  `setIntegral_toSphere_eq_setIntegral_projXY`,
  `setIntegral_sphericalTriangle_eq_sum_ellipticalSectors`,
  `ellipticalSector_cubature_of_circularSector`,
  `exists_inv_hemiHeight_poly_approx`,
  `near_algebraic_eq_one_error_le`,
  `near_algebraic_triangle_cubature_of_circularSectors`,
  `exists_caratheodoryTchakaloff_compression_of_isExactOfDegreeOn`.
* **Hyperinterpolation error bounds & variants**:
  `hyperinterp_l2_error_le`, `lebesgueConstant_eq_sSup_opNorm`, `hyperinterp_sup_error_le`,
  `filteredHyperinterp_qrBasis_eq_self`, `lassoHyperinterp_variational_optimality`,
  `not_idempotent_lassoHyperinterp`, `lassoHyperinterp_not_basis_invariant`,
  `hybridHyperinterp_variational_optimality`, `hybridSupport_card_le_lassoSupport`,
  `hybridSupport_card_le_sq`.
* **Scaling, benchmarks & joint intended-domain witness**:
  `setIntegral_sphere_finThree_eq`, `isExactOfDegree_scaledSphereSet_of_isExactOfDegreeOn`,
  `testF1_cubature_exact`, `contDiff_testF5Ambient`, `contDiff_testF6Ambient`,
  `exists_pos_exactQuadrature_on_compact_nonempty_interior`,
  `joint_intended_domain_realization`.
