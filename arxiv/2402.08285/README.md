# Lean 4 Formalization of `arXiv:2402.08285v1`

Lean 4 formalization of Stanislav Nagy and Petra Laketa, *Theoretical properties of angular
halfspace depth* (`arXiv:2402.08285v1`; published in *Bernoulli*, 2025, DOI
`https://doi.org/10.3150/24-bej1756`).

## Source & Attribution

- **Title**: *Theoretical properties of angular halfspace depth*
- **Author(s)**: Stanislav Nagy, Petra Laketa
- **Copyright**: Copyright © 2024 Stanislav Nagy, Petra Laketa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08285 (`arXiv:2402.08285v1`; arXiv math.ST; published in *Bernoulli*, 2025-05-01, DOI: `https://doi.org/10.3150/24-bej1756`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

* **Axiom status**: Every theorem in `Papers/arxiv_2402_08285/` and its supporting `PaperLib/`
  modules is `sorry`-free and depends solely on standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
* **Compiled source coverage**: All definitions, desiderata `(D₁)–(D₇)`, Theorems 1–13,
  Lemma 14 (Donoho's covering lemma), Examples 1–4, the non-attainment remark (`S¹`), the
  non-smooth counterexample to Theorem 10, and Appendix A.1–A.14 proofs in
  `arxiv.tex` (up to `\end{document}` at line 1075, together with
  the mathematical examples illustrated in all six figures) are formalized under
  `namespace Papers.arxiv_2402_08285`.
* **Repairs & scope clarifications**: Literal discrepancies and dimensional-scope omissions in
  `arXiv:2402.08285v1` (Example 3 median formula, `(D₆)` at universal central regions
  `ahD_α(P) = S^{d-1}`, `(D₇)` in `d = 1, 2`, Theorem 9(ii) `α* ≤ 1/2` in `d = 1`, Theorem 1
  signed-depth empty-halfspace obstruction in `d = 1`, Appendix A.5 southern gnomonic signs, and
  Example 4 fixed-vs.-vanishing perturbation `ε / (n + 1)`) are verified under standard Lean
  axioms and documented under `## Formalization Notes` below.

## Formalization Notes

### 1. Example 3: Literal Median Formula for the Perturbed Mixture (`arxiv.tex:508-510`, `arXiv:2402.08285v1`)

* **Source claim (`arxiv.tex:509`, `arXiv:2402.08285v1`)**:
  For the probability measure $Q_n \in \mathcal{P}(\mathbb{R})$ assigning uniform mass
  $\frac{1}{2} + \frac{\varepsilon}{n}$ to $[-2, -1]$ and $\frac{1}{2} - \frac{\varepsilon}{n}$ to
  $[1, 2]$ (with small $\varepsilon > 0$), the paper writes that *"the median set of $Q_n$ is
  $\{y_n\} = \{(n - 4\varepsilon)/(n + 2\varepsilon)\}$, which is contained inside the interval
  $[-2, -1]$."*
* **Observation**:
  For every integer $n \ge 1$ and $\varepsilon \in (0, 1/4)$, the literal expression
  $y_{\text{paper}} = \frac{n - 4\varepsilon}{n + 2\varepsilon}$ is strictly positive, hence lies
  outside $[-2, -1]$, has Euclidean halfspace depth
  $\mathrm{hD}(y_{\text{paper}}; Q_n) = \frac{1}{2} - \frac{\varepsilon}{n} < \frac{1}{2}$, and
  its gnomonic image is not in the angular halfspace median of the lifted sphere measure on
  $\mathbb{S}^1$.
* **Sharp repair**:
  Solving $\left(\frac{1}{2} + \frac{\varepsilon}{n}\right)(y + 2) = \frac{1}{2}$ yields the unique
  median $y_n = -\frac{n + 4\varepsilon}{n + 2\varepsilon} \in (-2, -1)$, which attains depth
  $\frac{1}{2}$ and preserves the non-convergence conclusion of Example 3.
* **Formalization (`Papers/arxiv_2402_08285/MeasureContinuity.lean`)**:
  * Disproof: `Papers.arxiv_2402_08285.exampleThree_literal_formula_disproof`
  * Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2402_08285.exampleThree_literal_formula_nonvacuous`
  * Sharp singleton median and Hausdorff discontinuity:
    `Papers.arxiv_2402_08285.angularHalfspaceMedian_twoIntervalSphereMeasure_perturbed`,
    `Papers.arxiv_2402_08285.not_tendsto_hausdorffDist_angularHalfspaceMedian_twoInterval`

### 2. Desideratum `(D₆)` (Quasi-Concavity) at Universal Level Sets (`arxiv.tex:259-263, 367-373, 459`, `arXiv:2402.08285v1`)

* **Source claim (`arxiv.tex:259-263, 367-373, 459`, `arXiv:2402.08285v1`)**:
  Desideratum `(D₆)` states that all central regions
  $\mathrm{ahD}_\alpha(P) = \{x \in \mathbb{S}^{d-1} \colon \mathrm{ahD}(x; P) \ge \alpha\}$ with
  $\alpha \ge 0$ are spherically convex sets, and Theorem 4 / Section 3.6 state that
  $\mathrm{ahD}$ verifies `(D₆)`.
* **Observation**:
  Under the paper's definition of spherical convexity
  (`arxiv.tex:149`: convexity of the open radial cone
  $\mathrm{rad}(A) = \{\lambda a \colon a \in A,\, \lambda > 0\}$ in $\mathbb{R}^d$), the whole
  sphere $\mathbb{S}^{d-1}$ is not spherically convex because
  $0 = \frac{1}{2} u + \frac{1}{2}(-u) \in \mathrm{rad}(\mathbb{S}^{d-1})$ would otherwise have
  to lie in $\mathrm{rad}(\mathbb{S}^{d-1})$, which contains only nonzero vectors. Consequently, at
  $\alpha = 0$ (more generally whenever $\alpha \le \inf_{x \in \mathbb{S}^{d-1}} \mathrm{ahD}(x; P)$),
  $\mathrm{ahD}_\alpha(P) = \mathbb{S}^{d-1}$ is not spherically convex.
* **Sharp repair**:
  Every central region $\mathrm{ahD}_\alpha(P)$ with $\alpha \ge 0$ that is not equal to all of
  $\mathbb{S}^{d-1}$ (in particular whenever $\inf_x \mathrm{ahD}(x; P) < \alpha$) is spherically
  convex, which suffices to imply great-circle monotonicity `(D₃)`.
* **Formalization (`Papers/arxiv_2402_08285/{Desiderata,DimensionalScope}.lean`)**:
  * Disproof of raw `(D₆)`:
    `Papers.arxiv_2402_08285.not_satisfiesSphericalQuasiConcavity_angularHalfspaceDepth_euclideanFinTwo`
  * Repaired `(D₆)` and `(D₃)` implication:
    `Papers.arxiv_2402_08285.angularHalfspaceDepth_satisfiesSphericalQuasiConcavityNonUniv`,
    `Papers.arxiv_2402_08285.isSphericalConvex_angularHalfspaceRegion_of_iInf_lt`,
    `Papers.arxiv_2402_08285.angularHalfspaceDepth_satisfiesSphericalMonotonicity`

### 3. Desideratum `(D₇)` (Non-Rigidity) Dimensional Scope (`arxiv.tex:264, 459`, `arXiv:2402.08285v1`)

* **Source claim (`arxiv.tex:264, 459`, `arXiv:2402.08285v1`)**:
  Desideratum `(D₇)` asserts the existence of $P \in \mathcal{P}(\mathbb{S}^{d-1})$ and
  $\alpha > 0$ such that $\mathrm{ahD}_\alpha(P)$ is not a spherical cap, and Section 3.6 states
  without dimensional restriction that $\mathrm{ahD}$ satisfies `(D₇)`.
* **Observation**:
  In dimensions $d = 1$ ($\mathbb{S}^0$) and $d = 2$ ($\mathbb{S}^1$), every closed spherically
  convex subset—and also $\mathbb{S}^{d-1}$ itself—is a closed spherical cap, so every positive
  central region $\mathrm{ahD}_\alpha(P)$ is a closed spherical cap and `(D₇)` fails for $d \in \{1, 2\}$.
* **Sharp repair**:
  In dimension $d = 3$, `(D₇)` holds in both closed-cap and strong (neither closed nor open cap)
  forms via the 5-atom construction of Appendix A.5 (`EuclideanSpace ℝ (Fin 3)`; higher dimensions
  $d \ge 4$ are not separately formalized in this package).
* **Formalization (`Papers/arxiv_2402_08285/{DimensionalScope,Examples}.lean`)**:
  * Counterexamples in $d = 1, 2$:
    `Papers.arxiv_2402_08285.not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinOne`,
    `Papers.arxiv_2402_08285.not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinTwo`
  * Positive realization in $d = 3$:
    `Papers.arxiv_2402_08285.angularHalfspaceDepth_satisfiesStrongNonRigidity_euclideanFinThree`,
    `Papers.arxiv_2402_08285.angularHalfspaceDepth_satisfiesNonRigidity_euclideanFinThree`

### 4. Theorem 9(ii): Upper Bound $\alpha^*(P) \le 1/2$ Requires $d \ge 2$ (`arxiv.tex:491`, `arXiv:2402.08285v1`)

* **Source claim (`arxiv.tex:491`, `arXiv:2402.08285v1`)**:
  Theorem 9(ii) asserts that at any smooth $P \in \mathcal{P}(\mathbb{S}^{d-1})$ (meaning
  $P(u^\perp \cap \mathbb{S}^{d-1}) = 0$ for all $u \in \mathbb{S}^{d-1}$), one has
  $\alpha^*(P) \le 1/2$, without explicitly requiring $d \ge 2$.
* **Observation**:
  In dimension $d = 1$, $\mathbb{S}^0 = \{-e_1, e_1\} \subset \mathbb{R}^1$ has empty equators
  $u^\perp \cap \mathbb{S}^0 = \emptyset$ for every $u \in \mathbb{S}^0$, so $P = \delta_{e_1}$ is
  smooth yet satisfies $\alpha^*(P) = 1 > 1/2$.
* **Sharp repair**:
  For any finite-dimensional real inner product space $E$ with $\dim E \ge 2$ and every smooth
  probability measure $P$ on $\mathbb{S}(E)$, $\alpha^*(P) \le 1/2$.
* **Formalization (`Papers/arxiv_2402_08285/MedianContinuity.lean`)**:
  * Dimension-$1$ counterexample:
    `Papers.arxiv_2402_08285.exists_isSmoothSphereMeasure_angularHalfspaceMaxDepth_gt_half_dimOne`
  * Sharp $d \ge 2$ theorem:
    `Papers.arxiv_2402_08285.angularHalfspaceMaxDepth_le_half_of_isSmooth`

### 5. Theorem 1: Signed-Halfspace Formula Requires $d \ge 2$ (`arxiv.tex:214-225`, `arXiv:2402.08285v1`)

* **Source claim (`arxiv.tex:214-225`, `arXiv:2402.08285v1`)**:
  The second formula of Theorem 1 states
  $\mathrm{ahD}(x; P) = P(\mathbb{S}^{d-1}_-) + \mathrm{hD}(\xi(x); P_\pm)$ under boundary
  smoothness on $\mathbb{S}^{d-1}_-$, without stating $d \ge 2$.
* **Observation**:
  When $d = 1$, the gnomonic target $\mathbb{R}^{d-1} = \mathbb{R}^0$ has empty unit sphere
  $\mathbb{S}^{-1} = \emptyset$, so there are no proper closed halfspaces with a unit normal in
  $\mathbb{R}^0$. Consequently, the infimum defining ordinary signed halfspace depth
  $\mathrm{hD}(\xi(x); P_\pm)$ is taken over an empty index set (undefined / $+\infty$
  mathematically).
* **Sharp repair**:
  Formula `(6)` over generalized halfspaces $\mathcal{H}^*$ (including $\emptyset$ and
  $\mathbb{R}^{d-1}$) holds for all $d \ge 1$, while the ordinary signed halfspace depth formula
  holds for all $d \ge 2$.
* **Formalization (`Papers/arxiv_2402_08285/Gnomonic.lean`)**:
  * Dimension-$1$ empty-halfspace obstruction:
    `Papers.arxiv_2402_08285.isEmpty_sphere_euclideanFinZero`,
    `Papers.arxiv_2402_08285.isEmpty_closedHalfspace_subtype_dimOne`
  * Full generalized-halfspace theorem ($d \ge 1$) and signed-halfspace theorem ($d \ge 2$):
    `Papers.arxiv_2402_08285.angularHalfspaceDepth_eq_gnomonic_generalizedHalfspace`,
    `Papers.arxiv_2402_08285.angularHalfspaceDepth_eq_gnomonic_signedHalfspaceDepth`

### 6. Appendix A.5 Southern Inverse Gnomonic Signs (`arxiv.tex:719`, `arXiv:2402.08285v1`)

* **Source note (`arxiv.tex:719`, `arXiv:2402.08285v1`)**:
  The text lists $x_4 = (0, -1/\sqrt{2}, -1/\sqrt{2})^\top$ and
  $x_5 = (0, 1/\sqrt{2}, -1/\sqrt{2})^\top$ as the southern inverse gnomonic images of
  $z_1 = (0, -1)^\top$ and $z_2 = (0, 1)^\top$. Under $\xi(x) = x / \langle x, e_3 \rangle$ on
  $\mathbb{S}^2_-$, the inverse gnomonic projection is $\xi_-^{-1}(z) = -(z, 1) / \sqrt{\|z\|^2 + 1}$,
  which maps $z_1$ to $(0, 1/\sqrt{2}, -1/\sqrt{2})^\top$ and $z_2$ to
  $(0, -1/\sqrt{2}, -1/\sqrt{2})^\top$. The unordered five-point support $\{x_1,\dots,x_5\}$ and
  its empirical measure $P$ are unaffected; `fiveAtomPt4` and `fiveAtomPt5` in
  `Papers/arxiv_2402_08285/Examples.lean` use exact `gnomonicMinusInv 3`.

### 7. Example 4: Fixed vs. Vanishing Perturbation for Weak Convergence (`arxiv.tex:580`, `arXiv:2402.08285v1`)

* **Source claim (`arxiv.tex:580`, `arXiv:2402.08285v1`)**:
  Example 4 constructs $P_n \in \mathcal{P}(\mathbb{S}^1)$ for a *fixed* small $\varepsilon > 0$ by
  assigning mass $1/2 + (-1)^n \varepsilon$ to $(\pi/2, \pi]$ and $1/4 + (-1)^{n+1} \varepsilon$ to
  $(0, \pi/4]$, and then asserts that $P_n \xrightarrow{w} P$ as $n \to \infty$.
* **Observation**:
  With $\varepsilon > 0$ held fixed across $n$, the alternating sequence $P_n$ oscillates between
  two distinct distributions and does not converge weakly to $P$.
* **Sharp repair**:
  Replacing fixed $\varepsilon$ with a vanishing perturbation $\varepsilon / (n + 1)$ (for
  $\varepsilon \in (0, 1/16)$) ensures $P_n \xrightarrow{w} P$ and
  $\sup_{x \in \mathbb{S}^1} |\mathrm{ahD}(x; P_n) - \mathrm{ahD}(x; P)| \to 0$ while preserving
  the Hausdorff non-convergence of $\mathrm{ahD}_{3/8}(P_n)$ to $\mathrm{ahD}_{3/8}(P)$.
* **Formalization (`Papers/arxiv_2402_08285/CentralRegions.lean`)**:
  * Disproof of fixed-$\varepsilon$ weak convergence and non-vacuity witness:
    `Papers.arxiv_2402_08285.not_tendsto_fourIntervalCircleMeasure_fixed_eps`,
    `Papers.arxiv_2402_08285.exampleFour_fixed_eps_nonvacuous`
  * Repaired vanishing-perturbation weak convergence and Hausdorff non-convergence:
    `Papers.arxiv_2402_08285.tendsto_fourIntervalCircleMeasure`,
    `Papers.arxiv_2402_08285.not_tendsto_hausdorffDist_angularHalfspaceRegion_fourIntervalCircleMeasure`

## Module Overview

Root export module: [`Papers/arxiv_2402_08285.lean`](Papers/arxiv_2402_08285/).

### Paper Modules (`Papers/arxiv_2402_08285/`)

| Module | Paper Sections & Results | Key Declarations |
| :--- | :--- | :--- |
| [`Gnomonic.lean`](Papers/arxiv_2402_08285/Gnomonic.lean) | §2, App. A.1; Eq. `(5)–(7)`, Thm 1, `d = 1` obstruction | `gnomonic`, `gnomonicPosMeasure`, `gnomonicNegMeasure`, `gnomonicSignedMeasure`, `gnomonicHalfspace`, `angularHalfspaceDepth_eq_gnomonic_generalizedHalfspace`, `angularHalfspaceDepth_eq_gnomonic_signedHalfspaceDepth`, `isEmpty_sphere_euclideanFinZero`, `isEmpty_closedHalfspace_subtype_dimOne` |
| [`Desiderata.lean`](Papers/arxiv_2402_08285/Desiderata.lean) | §3 `(D₁)–(D₇)`, Eq. `(10)`, Thms 2–8, `S¹` non-attainment remark, App. A.2–A.8 | `geodesicLerp`, `IsClosedSphericalCap`, `IsSphericalCap`, `SatisfiesRotationalInvariance` (`D₁`), `SatisfiesSphericalMaximality` (`D₂`), `SatisfiesSphericalMonotonicity` (`D₃`), `SatisfiesAntiMedianMinimality` (`D₄`), `SatisfiesSphericalUSC` (`D₅`), `SatisfiesSphericalQuasiConcavity` / `SatisfiesSphericalQuasiConcavityNonUniv` (`D₆`), `SatisfiesNonRigidity` / `SatisfiesStrongNonRigidity` (`D₇`), `angularHalfspaceDepth_small_linear_invariance`, `upperSemicontinuous_angularHalfspaceDepth_prod`, `continuousAt_angularHalfspaceDepth_prod_of_isSmooth`, `angularHalfspaceDepth_nonAttainment_witness`, `exists_flagHalfspace_angularHalfspaceDepth_eq` |
| [`Examples.lean`](Papers/arxiv_2402_08285/Examples.lean) | §3.5 Ex. 1, App. A.5 | `flagExampleMeasure`, `angularHalfspaceDepth_flagExampleMeasure_atom`, `angularHalfspaceMedian_flagExampleMeasure`, `exists_flagHalfspace_flagExampleMeasure_zero`, `fiveAtomMeasure`, `fiveAtomArc`, `angularHalfspaceRegion_fiveAtomMeasure_two_fifths`, `not_isSphericalCap_fiveAtomArc`, `angularHalfspaceDepth_satisfiesStrongNonRigidity_euclideanFinThree`, `not_angularHalfspaceRegion_subset_iInter_closedHemisphere_fiveAtomMeasure` |
| [`DimensionalScope.lean`](Papers/arxiv_2402_08285/DimensionalScope.lean) | §3 `(D₆)`, `(D₇)` dimensional scope counterexamples | `not_satisfiesSphericalQuasiConcavity_angularHalfspaceDepth_euclideanFinTwo`, `isClosedSphericalCap_of_isSphericalConvex_euclideanFinOne`, `not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinOne`, `isClosedSphericalCap_of_isClosed_isSphericalConvex_euclideanFinTwo`, `not_satisfiesNonRigidity_angularHalfspaceDepth_euclideanFinTwo` |
| [`MedianContinuity.lean`](Papers/arxiv_2402_08285/MedianContinuity.lean) | §4.1 Thm 9, Ex. 2, Lemma 14, App. A.9–A.10 | `donoho_tfae`, `one_div_add_one_le_angularHalfspaceMaxDepth`, `nonempty_angularHalfspaceMedian`, `isCompact_angularHalfspaceMedian`, `upperSemicontinuous_angularHalfspaceMaxDepth`, `continuousAt_angularHalfspaceMaxDepth_of_isSmooth`, `angularHalfspaceMaxDepth_le_half_of_isSmooth`, `exists_isSmoothSphereMeasure_angularHalfspaceMaxDepth_gt_half_dimOne`, `tendsto_hausdorffDist_angularHalfspaceMedian_of_singleton`, `regularSimplexSphereMeasure`, `angularHalfspaceDepth_regularSimplexSphereMeasure` |
| [`MeasureContinuity.lean`](Papers/arxiv_2402_08285/MeasureContinuity.lean) | §4.1 Ex. 3 (median discontinuity & repair), §4.2 Thm 10, non-smooth counterexample, App. A.11 | `twoIntervalSphereMeasure`, `angularHalfspaceMedian_twoIntervalSphereMeasure_half`, `angularHalfspaceMedian_twoIntervalSphereMeasure_perturbed`, `not_tendsto_hausdorffDist_angularHalfspaceMedian_twoInterval`, `exampleThree_literal_formula_disproof`, `exampleThree_literal_formula_nonvacuous`, `tendsto_iSup_abs_angularHalfspaceDepth_sub_of_isSmooth`, `sphericalCapArcMeasure`, `not_tendsto_iSup_abs_angularHalfspaceDepth_sub_dirac` |
| [`CentralRegions.lean`](Papers/arxiv_2402_08285/CentralRegions.lean) | §4.3 Thm 11, Ex. 4 (`\label{example: sets}`, Eq. `(24)`), App. A.12 | `tendsto_iSup_hausdorffDist_angularHalfspaceRegion`, `fourIntervalCircleMeasure`, `angularHalfspaceDepth_fourIntervalCircleMeasure_zero`, `not_isStrictlyMonotoneLevels_angularHalfspaceDepth_fourIntervalCircleMeasure_zero`, `tendsto_fourIntervalCircleMeasure`, `not_tendsto_fourIntervalCircleMeasure_fixed_eps`, `exampleFour_fixed_eps_nonvacuous`, `not_tendsto_hausdorffDist_angularHalfspaceRegion_fourIntervalCircleMeasure` |
| [`DominantMonotonicity.lean`](Papers/arxiv_2402_08285/DominantMonotonicity.lean) | §4.3 Thm 12, App. A.13 | `isStrictlyMonotoneLevels_angularHalfspaceDepth_of_hasDominantHemisphere` |
| [`LargeSample.lean`](Papers/arxiv_2402_08285/LargeSample.lean) | §4.4 Thm 13, App. A.14 | `rationalClosedCaps`, `hasVCDimLe_rationalClosedCaps`, `ae_tendsto_iSup_abs_empiricalMeasure_closedHemisphere`, `ae_tendsto_iSup_abs_angularHalfspaceDepth_empirical_sub`, `ae_tendsto_iSup_hausdorffDist_angularHalfspaceRegion_empirical`, `ae_tendsto_hausdorffDist_angularHalfspaceMedian_empirical` |

### Shared Reusable Foundations (`PaperLib/`)

| Module | Mathematical Content |
| :--- | :--- |
| [`PaperLib/Geometry/Convex/FlagHalfspace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/FlagHalfspace.lean) | Closed/open/generalized halfspaces, radial cones, spherical convexity, Donoho's covering–convex-hull TFAE equivalence, `Convex.FlagHalfspace` type + approximation lemma, and flag-halfspace attainment (`iInf_flagHalfspace_measureReal_eq_iInf_originHalfspace`, `exists_flagHalfspace_measureReal_eq_iInf`). |
| [`PaperLib/Probability/EmpiricalProcess/Varadarajan.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/EmpiricalProcess/Varadarajan.lean) | Varadarajan's almost-sure weak convergence theorem for empirical measures (`ae_tendsto_empiricalMeasure`, `ae_tendsto_empiricalFiniteMeasure_restrict`, `ae_tendsto_empiricalMeasure_real_set`) and sphere subspace layer decomposition (`exists_subspace_layer_decomposition_sphere`). |
| [`PaperLib/Topology/Semicontinuity/LevelSetHausdorff.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Semicontinuity/LevelSetHausdorff.lean) | Half-Berge correspondence semicontinuity/continuity, singleton cluster-point Hausdorff convergence, `Topology.IsStrictlyMonotoneLevels`, and Dyckerhoff's uniform superlevel Hausdorff continuity theorem (`Metric.tendsto_uniform_hausdorffDist_superlevel`). |
| [`PaperLib/Statistics/Multivariate/HalfspaceDepth/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Multivariate/HalfspaceDepth/Basic.lean) | Euclidean/signed halfspace depth (building on `PaperLib.Statistics.HalfspaceDepth.Defs`), angular halfspace depth/regions/medians, smoothness/rotational-symmetry/dominant-hemisphere predicates, radial linear invariance, `(D₂)`, `(D₄)`, and flag attainment on unit spheres. |

## Verification

```bash
lake build \
  PaperLib.Geometry.Convex.FlagHalfspace \
  PaperLib.Probability.EmpiricalProcess.Varadarajan \
  PaperLib.Statistics.Multivariate.HalfspaceDepth.Basic \
  PaperLib.Topology.Semicontinuity.LevelSetHausdorff
lake exe runLinter --no-build \
  'Papers.arxiv_2402_08285' \
  PaperLib.Geometry.Convex.FlagHalfspace \
  PaperLib.Probability.EmpiricalProcess.Varadarajan \
  PaperLib.Statistics.Multivariate.HalfspaceDepth.Basic \
  PaperLib.Topology.Semicontinuity.LevelSetHausdorff
lake env .lake/build/bin/module-system 'Papers.arxiv_2402_08285' \
  PaperLib.Geometry.Convex.FlagHalfspace \
  PaperLib.Probability.EmpiricalProcess.Varadarajan \
  PaperLib.Statistics.Multivariate.HalfspaceDepth.Basic \
  PaperLib.Topology.Semicontinuity.LevelSetHausdorff
```
