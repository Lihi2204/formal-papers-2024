# The Gauss Image Problem for Pseudo-Cones (`arXiv:2412.06005v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rolf Schneider, *The Gauss image problem for pseudo-cones*, `arXiv:2412.06005v4` (published in *Advances in Mathematics*, 2025, DOI `10.1016/j.aim.2025.110461`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, constructions, intermediate lemmas, and main results of `main.tex` are formalized. Three minor statement discrepancies in the preprint are documented in `## Formalization Notes`, accompanied by explicit $\mathbb{R}^2$ counterexamples and sharp amended theorems; all downstream results hold in full.

## Formalization Notes

During formalization of Rolf Schneider, *The Gauss image problem for pseudo-cones* (`main.tex`, `arXiv:2412.06005v4`), three minor statement discrepancies were identified. Each is accompanied by an explicit `EuclideanSpace ℝ (Fin 2)` counterexample satisfying all standing assumptions (with `C = nonnegQuadrantFinTwo` and `lam = nonnegQuadrantDualMeasure`), a sharp amended theorem proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream results formalized in full.

### 1. Unguarded Necessity Direction in Theorem 1.1 (`T1.1`, `main.tex:157–161`, `main.tex:567`)

- **Preprint statement (`main.tex:157–161`)**: States that for an admissible finite measure $\lambda$ and Borel measure $\mu$ on $\Omega_C$, there exists a $C$-pseudo-cone $K$ with $\mu = \lambda(K, \cdot)$ if and only if $\lambda(\Omega_{C^\circ}) = \mu(\Omega_C)$; `main.tex:567` asserts that necessity is immediate.
- **Note**: On $\Omega_C$ alone, a non-internal $C$-pseudo-cone $K \in ps(C) \setminus psi(C)$ can attain directions in $\Omega_{C^\circ}$ on the boundary $\partial C$ outside $r_K(\Omega_C)$, making $\lambda({\boldsymbol\alpha}_K(\Omega_C)) < \lambda(\Omega_{C^\circ})$.
  - **Zero-mass counterexample** (`Papers.arxiv_2412_06005.theorem_T1_1_unguarded_necessity_counterexample_zero` in [Counterexamples.lean](Papers/arxiv_2412_06005/Counterexamples.lean)): For `K = truncatedQuadrantFinTwo`, every outer normal on $r_K(\Omega_C)$ equals `negDiagUnitFinTwo`, so $\lambda(K, \cdot) = 0$ while $\lambda(\Omega_{C^\circ}) > 0$.
  - **Positive fractional-mass counterexample** (`Papers.arxiv_2412_06005.theorem_T1_1_unguarded_necessity_counterexample_pos` in [Counterexamples.lean](Papers/arxiv_2412_06005/Counterexamples.lean)): Even requiring $\mu \neq 0$, `K = bentQuadrantFinTwo` satisfies $0 < \lambda(K, \Omega_C) < \lambda(\Omega_{C^\circ})$, so $\mu := \lambda(K, \cdot)$ violates $\lambda(\Omega_{C^\circ}) = \mu(\Omega_C)$.
- **Repair & non-vacuity**: Sufficiency (`exists_isCPseudoCone_gaussImageMeasure_eq` in [Existence.lean](Papers/arxiv_2412_06005/Existence.lean)) holds unconditionally as stated. Necessity holds whenever $K$ is an **internal** $C$-pseudo-cone (`IsInternalCPseudoCone C K`), proved under standard Lean axioms in `Papers.arxiv_2412_06005.gaussImageMeasure_omegaCone_eq_of_isInternal` ([GaussImage.lean](Papers/arxiv_2412_06005/GaussImage.lean)) and `Papers.arxiv_2412_06005.omegaDualCone_measure_eq_of_isInternal_gaussImageMeasure_eq` ([Existence.lean](Papers/arxiv_2412_06005/Existence.lean)), with joint non-vacuity witness `Papers.arxiv_2412_06005.theorem_T1_1_repaired_nonvacuity_witness`.

### 2. Omitted Convex Hull in the Convexification Identity (`main.tex:323–325`)

- **Preprint statement (`main.tex:324`)**: Remarks that for a nonempty compact set $\eta \subset \Omega_C$ and $K \in \mathcal{K}^*(C, \eta)$,
  $$\langle \rho_K|_\eta \rangle = r_K(\eta) + C.$$
- **Note**: For disconnected $\eta$, $r_K(\eta) + C$ need not be convex.
  - **Counterexample** (`Papers.arxiv_2412_06005.convexification_ne_radialImage_add_cone_counterexample` in [Counterexamples.lean](Papers/arxiv_2412_06005/Counterexamples.lean)): With `η = twoPointDirSetFinTwo` ($\{v_1, v_2\} \subset \Omega_C$) and `K = twoPointConvexificationFinTwo`, $K \in \mathcal{K}^*(C, \eta)$, yet the midpoint $\frac{1}{2}(v_1 + v_2)$ lies in $\langle \rho_K|_\eta \rangle \setminus (r_K(\eta) + C)$.
- **Formalization**: The identity holds after taking the convex hull $\mathrm{conv}(r_K(\eta)) + C$, and more generally $\langle f \rangle = \mathrm{conv}(\{f(v)v \mid v \in \eta\}) + C$, proved under standard Lean axioms in `Papers.arxiv_2412_06005.convexification_eq_convexHull_add_cone` ([Convexification.lean](Papers/arxiv_2412_06005/Convexification.lean)).

### 3. Omitted Singular Dual Directions in the Proof of Lemma 4.0a (`4.0a`, `main.tex:362–368`)

- **Preprint proof (`main.tex:367`)**: Claims that if $\eta \subset \Omega_C$ is compact and $K \in \mathcal{K}^*(C, \eta)$, then for $\eta' := \Omega_C \setminus \eta$, every outer unit normal vector of $K$ at $r_K(v)$ with $v \in \eta'$ lies in $\partial \Omega_{C^\circ}$, i.e., ${\boldsymbol\alpha}_K(\eta') \subset \partial \Omega_{C^\circ}$.
- **Note**: An outer unit normal vector in $\Omega_{C^\circ}$ can be attained simultaneously at points of $r_K(\eta)$ and along flat faces at points of $r_K(\eta')$, placing it in $\omega_K \cap \Omega_{C^\circ}$ rather than $\partial \Omega_{C^\circ}$.
  - **Counterexample & sharpness** (`Papers.arxiv_2412_06005.radialGaussImage_compl_not_subset_frontier_polarCone_counterexample` and `negDiagUnitFinTwo_mem_singularDualDirections_twoPointConvexification` in [Counterexamples.lean](Papers/arxiv_2412_06005/Counterexamples.lean)): For `twoPointDirSetFinTwo` and `twoPointConvexificationFinTwo`, `negDiagUnitFinTwo` lies in ${\boldsymbol\alpha}_K(\Omega_C \setminus \eta) \cap \Omega_{C^\circ}$ (not on $\partial \Omega_{C^\circ}$) and belongs to $\omega_K$ (`singularDualDirections C K`).
- **Formalization**: The sharp inclusion is ${\boldsymbol\alpha}_K(\Omega_C \setminus \eta) \subseteq \{u \mid u \in \partial C^\circ\} \cup \omega_K$, proved as `Papers.arxiv_2412_06005.radialGaussImage_compl_subset_of_isCDefinedBy` ([Convexification.lean](Papers/arxiv_2412_06005/Convexification.lean)). Since $\lambda$ vanishes on both $\partial\Omega_{C^\circ}$ and $\omega_K$, Lemma 4.0a (`4.0a`) itself ($\lambda(K, \Omega_C \setminus \eta) = 0$) holds without modification (`Papers.arxiv_2412_06005.gaussImageMeasure_compl_eq_zero_of_isCDefinedBy`).

## Source & Attribution

- **Title**: *The Gauss image problem for pseudo-cones*
- **Author(s)**: Rolf Schneider
- **Copyright**: Copyright © 2025 Rolf Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.06005 (`arXiv:2412.06005`); DOI: https://doi.org/10.1016/j.aim.2025.110461; Advances in Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Dimension**: Finite-dimensional real inner product spaces `E` with `2 ≤ Module.finrank ℝ E` and salient recession cones `C : ProperCone ℝ E` having nonempty interior.
- **Discrepancies & repairs**: See `## Formalization Notes` for three verified statement discrepancies (Theorem 1.1 (`T1.1`) unguarded necessity, missing convex hull in `L324`, and missing singular dual set $\omega_K$ in the proof of Lemma 4.0a (`4.0a`)), explicit `EuclideanSpace ℝ (Fin 2)` counterexamples, and amended statements.

## Module Structure

### Shared Geometry Prerequisites (`PaperLib/Geometry/Convex/PseudoCone/`)

Reusable paper-independent theory extending existing `PseudoCone` modules (`Basic`, `BoundaryMeasure`, `Convergence`, `Radial`, `SphericalMap`, `Wulff`):

- `PaperLib/Geometry/Convex/PseudoCone/CopolarDuality.lean`: halfspace representation over $\Omega_{C^\circ}$ (`Convex.eq_inter_omegaDualCone_pseudoSupportHalfspace`, `Convex.isCDetermined_omegaDualCone`), radial–copolar support identities (`Convex.pseudoRadialFun_copolar_eq_inv_absPseudoSupportFun`, `Convex.absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun`), crucial pairs (`Convex.IsCrucialPair`, `Convex.isCrucialPair_copolar_iff`, `Convex.isPseudoOuterNormal_pseudoRadialMap_iff_copolar`), closed-ball Hausdorff convergence equivalence (`Convex.tendstoPseudoCone_iff_tendsto_closedBall`), uniform convergence on compact spherical sets, copolar convergence equivalence (`Convex.tendstoPseudoCone_copolar_iff`), and convergence of `Convex.revSphericalImageMap` (`Convex.tendsto_revSphericalImageMap_of_tendstoPseudoCone`).
- `PaperLib/Geometry/Convex/PseudoCone/SingularMeasure.lean`: Anderson–Klee Hausdorff dimension bound (`Convex.dimH_not_differentiableAt_le_of_convexOn`), Borel measurability and dimension $\le n - 2$ for singular dual directions and polar cone boundaries (`Convex.measurableSet_singularDualDirections`, `Convex.dimH_singularDualDirections_le`, `Convex.dimH_frontier_polarCone_sphere_le`), nullity propagation (`Convex.measure_eq_zero_of_dimH_le_of_subset_closure_omegaDualCone`, `Convex.measure_singularDualDirections_eq_zero`, `Convex.measure_frontier_polarCone_sphere_eq_zero`, `Convex.measure_omegaDualCone_eq_univ`), and `toSphere` vanishing on $(n - 2)$-dimensional sets (`Convex.toSphere_eq_zero_of_dimH_eq_sub_two`).

### Paper Modules (`Papers/arxiv-2412.06005/`)

Root export module: [Papers/arxiv-2412.06005.lean](Papers/arxiv_2412_06005/), inside `namespace Papers.arxiv_2412_06005`.

- [Defs.lean](Papers/arxiv_2412_06005/Defs.lean):
  - `IsInternalCPseudoCone` ($\psi(C)$) and `IsRestrictedCPseudoCone`.
  - `radialGaussImage` ($\boldsymbol{\alpha}_K$), `fullSingularDualDirections` ($\omega_K \subseteq \mathrm{cl}\,\Omega_{C^\circ}$), `dualActiveDomain`, and `revRadialGaussMapPC` ($\alpha_K^*$).
  - Equations `(2.3)` (`radialGaussImage_inter_nonsingular_eq_preimage`) and `(2.4)` (`revRadialGaussMapPC_eq_radialGaussMapPC_copolar`).
  - Admissible dual measures `IsGaussDualMeasure` and Gauss image measure `gaussImageMeasure` ($\lambda(K, \cdot)$) with Borel evaluation `gaussImageMeasure_apply`.
- [GaussImage.lean](Papers/arxiv_2412_06005/GaussImage.lean):
  - Spherical Haar admissibility witness `isGaussDualMeasure_toSphere_restrict` and positive scaling invariance `gaussImageMeasure_smul_pos`.
  - Push-forward `(3.a)` (`gaussImageMeasure_eq_map_of_isInternal`), Lemma 2.1 (`L2.1`: `ae_toSphere_tendsto_revRadialGaussMapPC`, `ae_tendsto_revRadialGaussMapPC_of_isGaussDualMeasure`), Lemma 3.1 (`L3.1`) / `(3.1)` (`integral_gaussImageMeasure_of_isInternal`), and weak continuity Lemma 3.2 (`L3.2`: `tendsto_integral_gaussImageMeasure_of_vanish_compl`, `tendsto_finiteMeasure_gaussImageMeasure_of_isInternal`).
- [Convexification.lean](Papers/arxiv_2412_06005/Convexification.lean):
  - `convexification` ($\langle f \rangle$), corrected geometric representation `convexification_eq_convexHull_add_cone` ($\mathrm{conv}(f \cdot \eta) + C$), `(4.1)` (`pseudoRadialFun_convexification_le`), `(4.2)` (`absPseudoSupportFun_convexification_eq`), and copolar–Wulff duality `(4.3)` (`coneWulffShape_eq_copolar_convexification_inv`, `copolar_convexification_eq_coneWulffShape_inv`).
  - Continuity Lemma 4.a (`L4.a`: `tendstoPseudoCone_convexification_of_tendstoUniformlyOn`), $C$-defined pseudo-cones `IsCDefinedBy` ($\mathcal{K}^*(C, \eta)$), duality `(4.3b)` (`isCDetermined_copolar_iff_isCDefinedBy`), and repaired concentration Lemma 4.0a (`4.0a`: `radialGaussImage_compl_subset_of_isCDefinedBy`, `gaussImageMeasure_compl_eq_zero_of_isCDefinedBy`).
- [Variation.lean](Papers/arxiv_2412_06005/Variation.lean):
  - Radial differentiation of cone Wulff shapes (Lemma 4.1 (`L4.1`), Lemma 4.2 (`L4.2`)), nonsingular copolar-radial correspondence (`singularRadialDirs_copolar_subset`), Lemma 4.3 (`L4.3`) `(a)` and `(b)` (`tendsto_log_absPseudoSupportFun_convexification`, `abs_log_absPseudoSupportFun_convexification_sub_le`), integral variational identities `(4.5)` and `(4.6)` (Lemma 4.4 (`L4.4`)), Definition 4.1 (`D4.1`: `wulffLogFunctional`), and first-variation formula Lemma 4.6 (`L4.6`: `hasDerivAt_wulffLogFunctional`).
- [Existence.lean](Papers/arxiv_2412_06005/Existence.lean):
  - Lemma 5.1 (`L5.1`: `exists_isCPseudoCone_isMin_wulffLogFunctional`), Lemma 5.2 (`L5.2`: `exists_isCDefinedBy_gaussImageMeasure_eq`), and Theorem 1.1 (`T1.1`) sufficiency and push-forward representation (`exists_isCPseudoCone_gaussImageMeasure_eq`) together with repaired necessity for internal $C$-pseudo-cones (`omegaDualCone_measure_eq_of_isInternal_gaussImageMeasure_eq`).
- [Uniqueness.lean](Papers/arxiv_2412_06005/Uniqueness.lean):
  - Theorem 6.1 (`T6.1`: `isCPseudoCone_smul_eq_of_gaussImageMeasure_eq`): uniqueness up to positive dilation for restricted $C$-pseudo-cones via Aleksandrov's argument (`(6.1)`, `(6.5)`).
- [Counterexamples.lean](Papers/arxiv_2412_06005/Counterexamples.lean):
  - Explicit `EuclideanSpace ℝ (Fin 2)` counterexamples (`theorem_T1_1_unguarded_necessity_counterexample_zero`, `theorem_T1_1_unguarded_necessity_counterexample_pos`, `convexification_ne_radialImage_add_cone_counterexample`, `radialGaussImage_compl_not_subset_frontier_polarCone_counterexample`), sharpness witness `negDiagUnitFinTwo_mem_singularDualDirections_twoPointConvexification`, and joint non-vacuity witnesses (`theorem_T1_1_repaired_nonvacuity_witness`, `theorem_T6_1_nonvacuity_witness`).
