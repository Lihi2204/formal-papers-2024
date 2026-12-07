# Application of MUSIC Algorithm in Real-World Microwave Imaging of Unknown Anomalies from Scattering Matrix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author**: Won-Kwang Park
* **Publication**: *Mechanical Systems and Signal Processing* **153** (2021), Article No. 107501
* **arXiv version**: `arXiv:2411.07460v1` (staged source `MSSP20-1538-CLEAN.tex`)

## Formalization Notes

Source: Won-Kwang Park, *Application of MUSIC algorithm in real-world microwave imaging of unknown
anomalies from scattering matrix*, *Mechanical Systems and Signal Processing* **153** (2021),
Article No. 107501 (`arXiv:2411.07460v1`, staged TeX `MSSP20-1538-CLEAN.tex`).

All items below concern compiled statements or derivation formulas in `MSSP20-1538-CLEAN.tex`
(`arXiv:2411.07460v1`) and are accompanied by compiling Lean 4 counterexamples instantiated on the
paper's standing circular dipole-array geometry ($R = 0.09\,\mathrm{m}$, positive wavenumber
$k > 0$, distinct dipole antennas, non-degenerate dielectric anomalies) together with sharp
amended statements proved under standard Lean axioms.

---

### 1. Near-antenna limit under unit test-vector normalization

* **Compiled source location (`arXiv:2411.07460v1`)**: Section 3, Theorem 3.1
  (`\label{StructureImaging}`, `MSSP20-1538-CLEAN.tex` lines 348–349), Section 3, Corollary 3.3
  (`MSSP20-1538-CLEAN.tex` lines 387–389), and Appendix A (`\label{sec:A}`,
  `MSSP20-1538-CLEAN.tex` lines 565–570).
* **Note**: Section 2.2 (line 278) and Section 2.3 (`\label{ImagingFunctionMUSIC}`,
  line 332) define the test vector $\mathbf{f}(\mathbf{r}) = \mathbf{W}(\mathbf{r}) /
  |\mathbf{W}(\mathbf{r})|$ by Euclidean unit normalization and set
  $\mathfrak{F}_{\mathrm{DM}}(\mathbf{r}) = 1 / |\mathbb{P}_{\mathrm{noise}}(\mathbf{f}(\mathbf{r}))|$.
  Theorem 3.1 and Corollary 3.3 state that $\lim_{\mathbf{r} \to \mathbf{a}_n}
  \mathfrak{F}_{\mathrm{DM}}(\mathbf{r}) = 0$ for every antenna $\mathbf{a}_n$, arguing in
  Appendix A (lines 565–570) that the logarithmic divergence $|H_0^{(1)}(k|\mathbf{r} -
  \mathbf{a}_n|)| \to +\infty$ forces $|\mathbb{P}_{\mathrm{noise}}(\mathbf{f}(\mathbf{r}))| \to
  +\infty$. Because $|\mathbf{f}(\mathbf{r})| = 1$ and $\mathbb{P}_{\mathrm{noise}}$ is an
  orthogonal projection, $|\mathbb{P}_{\mathrm{noise}}(\mathbf{f}(\mathbf{r}))| \le 1$ everywhere,
  so $\mathfrak{F}_{\mathrm{DM}}(\mathbf{r}) \ge 1$ whenever the denominator is positive and cannot
  converge to $0$. As $\mathbf{r} \to \mathbf{a}_n$ for pairwise distinct antennas, $\mathbf{f}(\mathbf{r})$
  aligns up to unit phase with the $n$-th standard basis vector $\mathbf{e}_n$, giving
  $|\mathbb{P}_{\mathrm{noise}}(\mathbf{f}(\mathbf{r}))| \to |\mathbb{P}_{\mathrm{noise}}(\mathbf{e}_n)|$.
  The limit $0$ holds instead when $\mathbf{f}(\mathbf{r})$ is replaced by the unnormalized
  illuminating vector $\mathbf{W}(\mathbf{r})$.
* **Lean counterexample**: `Papers.arxiv_2411_07460.not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna`
  (`Papers/arxiv_2411_07460/ImagingStructure.lean`) and its concrete instantiation on the paper's
  Section 4 $N = 16$ circular array (`R = 0.09`, `f = 1.2 GHz`, `ε_rb = 20`),
  `Papers.arxiv_2411_07460.erratum1_cst_near_antenna_limit` (`Papers/arxiv_2411_07460/Benchmarks.lean`),
  showing that at every antenna $\mathbf{a}_n$ ($n \in \{0, \dots, 15\}$),
  $\mathfrak{F}_{\mathrm{DM}}(\mathbf{r}) \to \sqrt{16 / 15} > 1$ rather than $0$.
* **Amended theorems**: `Papers.arxiv_2411_07460.tendsto_traditionalMusicImaging_nhdsNE_antenna` and
  `Papers.arxiv_2411_07460.tendsto_traditionalMusicImaging_single_uniform_modulus` (exact positive limit
  $|\mathbb{P}_{\mathrm{noise}}(\mathbf{e}_n)|^{-1} = \sqrt{N / (N - 1)}$ for unit-normalized test
  vectors) alongside `Papers.arxiv_2411_07460.tendsto_unnormalizedMusicImaging_zero_nhdsNE_antenna` (exact
  limit $0$ for unnormalized illuminating vectors), in `Papers/arxiv_2411_07460/ImagingStructure.lean`.

---

### 2. Hollow projector surrogate and prefactor $(N - 1) / N$ in Theorem 3.1 and Appendix A

* **Compiled source location (`arXiv:2411.07460v1`)**: Section 3, Theorem 3.1
  (`\label{StructureImagingFunction}`, `MSSP20-1538-CLEAN.tex` lines 340–342) and Appendix A
  (`\label{Hankel}`, `MSSP20-1538-CLEAN.tex` lines 573–590 and
  655–693).
* **Statement and derivation discrepancy**: Appendix A (lines 581–589) replaces the rank-one
  orthogonal projection $\mathbf{U}_1 \mathbf{U}_1^*$ of the zero-diagonal scattering matrix
  $\mathbb{D}$ by a hollow (zero-diagonal) matrix $H_\star$ with off-diagonal entries
  $\frac{1}{N - 1} e^{-i k (\boldsymbol{\theta}_p - \boldsymbol{\theta}_q) \cdot \mathbf{r}_\star}$.
  Any unit singular vector $\mathbf{U}_1 \in \mathbb{C}^N$ satisfies $\mathrm{tr}(\mathbf{U}_1
  \mathbf{U}_1^*) = \|\mathbf{U}_1\|^2 = 1 \ne 0 = \mathrm{tr}(H_\star)$. For the asymptotic
  zero-diagonal single-anomaly matrix $\mathbb{D}_{\mathrm{asymp}}$ ($N \ge 3$), its singular values
  are $|\alpha|(N - 1) > |\alpha| = \dots = |\alpha|$, and its unique dominant left-singular
  orthogonal projection is $\mathbf{u}_\star \mathbf{u}_\star^*$ with diagonal entries $1/N$ and
  off-diagonal entries $\frac{1}{N} e^{-i k (\boldsymbol{\theta}_p - \boldsymbol{\theta}_q) \cdot
  \mathbf{r}_\star}$, whereas $\mathbb{I}_N - H_\star = \frac{N}{N - 1}(\mathbb{I}_N -
  \mathbf{u}_\star \mathbf{u}_\star^*)$. Consequently, in the genuine far-field limit $R \to \infty$
  of the SVD-based functional $\mathfrak{F}_{\mathrm{DM}}$, the prefactor is $1$ rather than
  $\frac{N - 1}{N}$ (a constant scale ratio of $\frac{N}{N - 1}$, e.g. $\frac{16}{15}$ for $N = 16$).
  (In addition, line 574 writes $\frac{1 - i}{16 \sqrt{k \pi}}$ in the Hankel asymptotic where
  $-\frac{i}{4}\sqrt{\frac{2}{\pi}} e^{-i\pi/4} = -\frac{1 + i}{4\sqrt{\pi}}$, which cancels upon
  unit normalization on a circle of constant radius $R$; and intermediate display lines 657, 666,
  and 685 omit the exponent $2$ on $J_0$ and a factor of $2$ on the quadratic residual term in
  `\label{term1}`, although both cancel in the final radicand $1 - J_0^2 - \frac{1}{N}\mathrm{Re}(\mathcal{E})$.)
* **Lean counterexample**: `Papers.arxiv_2411_07460.trace_hollowSurrogateMatrix` vs.
  `Papers.arxiv_2411_07460.trace_rankOneProjMatrix` (`Papers/arxiv_2411_07460/SubspaceMusic.lean`),
  `Papers.arxiv_2411_07460.not_tendsto_diagMissingMusic_hollowSurrogateImaging`
  (`Papers/arxiv_2411_07460/ImagingStructure.lean`), and the concrete Section 4 $N = 16$ disproof
  `Papers.arxiv_2411_07460.erratum2_cst_farField_limit_ne_hollowSurrogate`
  (`Papers/arxiv_2411_07460/Benchmarks.lean`).
* **Amended theorems**: `Papers.arxiv_2411_07460.exists_farField_diagMissingMusic_structure` and
  `Papers.arxiv_2411_07460.tendsto_diagMissingMusic_atTop_of_radicand_pos` (proving $O(R^{-1})$
  convergence of the genuine Hankel-SVD zero-diagonal MUSIC functional to
  $|1 - J_0(k\lVert\mathbf{r}_\star - \mathbf{r}\rVert)^2 -
  \frac{1}{N}\mathrm{Re}(\mathcal{E}(\mathbf{r}, \mathbf{r}_\star))|^{-1/2}$), alongside
  `Papers.arxiv_2411_07460.hollowSurrogateImaging_eq_inv_norm` (exact $(N - 1)/N$ formula for the hollow
  surrogate $\mathbb{I}_N - H_\star$), `Papers.arxiv_2411_07460.sum_appendixPhi1_add_star_div_eq`, and
  `Papers.arxiv_2411_07460.sum_appendixPhi2_mul_star_div_sq_eq`.

---

### 3. Summation of the constant term $1$ in the multi-anomaly formula (Corollary 3.3)

* **Compiled source location (`arXiv:2411.07460v1`)**: Section 3, Corollary 3.3
  (`\label{StructureImagingFunctionMultiple}`, `MSSP20-1538-CLEAN.tex` lines 382–387).
* **Note**: Equation (14) writes the multi-anomaly radicand for $S$ anomalies at
  $\mathbf{r}_1, \dots, \mathbf{r}_S$ as
  $\sum_{s=1}^S \bigl(1 - J_0(k|\mathbf{r}_s - \mathbf{r}|)^2 -
  \frac{1}{N}\mathrm{Re}(\mathcal{E}(\mathbf{r}, \mathbf{r}_s))\bigr)$. For an $S$-dimensional
  orthonormal signal basis $\{\mathbf{u}_1, \dots, \mathbf{u}_S\}$ (or well-separated steering
  vectors), the squared noise-projection norm of the unit test vector $\mathbf{f}_{\mathrm{asymp}}(\mathbf{r})$
  is $1 - \sum_{s=1}^S |\langle \mathbf{u}_s, \mathbf{f}_{\mathrm{asymp}}(\mathbf{r}) \rangle|^2 =
  1 - \sum_{s=1}^S \bigl(J_0(k|\mathbf{r}_s - \mathbf{r}|)^2 +
  \frac{1}{N}\mathrm{Re}(\mathcal{E}(\mathbf{r}, \mathbf{r}_s))\bigr)$. Placing $1$ inside
  $\sum_{s=1}^S$ adds $S - 1$, which for $S \ge 2$ remains strictly positive at the anomaly
  locations $\mathbf{r} = \mathbf{r}_s$ instead of vanishing to produce a MUSIC peak.
* **Lean counterexample**: `Papers.arxiv_2411_07460.paperMultiAnomalySum_pos_at_anomaly_of_two` and
  `Papers.arxiv_2411_07460.paperMultiAnomalySum_eq_one_at_anomaly_of_orthonormal`
  (`Papers/arxiv_2411_07460/UniquenessAndArrays.lean`), together with the concrete Section 4
  $N = 16$, $S = 2$ instantiation `Papers.arxiv_2411_07460.erratum3_cst_two_anomaly_sum_pos`
  (`Papers/arxiv_2411_07460/Benchmarks.lean`).
* **Amended theorems**: `Papers.arxiv_2411_07460.norm_sq_noiseProj_multiAnomaly_asympSteeringVec_eq`,
  `Papers.arxiv_2411_07460.abs_norm_sq_noiseProj_sub_multiAnomalyRadicand_le`, and
  `Papers.arxiv_2411_07460.abs_norm_sq_noiseProj_gramSchmidtPair_sub_multiAnomalyRadicand_le`
  (`Papers/arxiv_2411_07460/UniquenessAndArrays.lean`).

---

### 4. Antipodal two-antenna even Bessel modes (Remark 3.4) and crystallographic spatial aliasing (Corollary 3.2)

* **Compiled source location (`arXiv:2411.07460v1`)**: Section 3, Corollary 3.2
  (`\label{UniqueDetermination}`, `MSSP20-1538-CLEAN.tex` lines 360–362) and Section 3, Remark 3.4
  (`MSSP20-1538-CLEAN.tex` lines 372–378).
* **Note**:
  1. In Remark 3.4 (lines 375–377), for two antipodal antennas $\mathbf{a}_1 = R[\cos\theta_1,
     \sin\theta_1]^{\mathtt{T}}$ and $\mathbf{a}_2 = -\mathbf{a}_1$ ($\theta_2 = \theta_1 + \pi$),
     the paper writes $\sum_{n=1}^2 \sum_{\nu \in \mathbb{Z}^*} i^\nu J_\nu(k|\mathbf{r}_\star -
     \mathbf{r}|) e^{i\nu(\theta_n - \phi_\star)} = 0$. Since $1 + e^{i\nu\pi} = 1 + (-1)^\nu$, odd
     orders $\nu$ cancel identically while nonzero even orders $\nu = 2m \ne 0$ double, giving
     $2\cos\bigl(k|\mathbf{r}_\star - \mathbf{r}|\cos(\theta_1 - \phi_\star)\bigr) -
     2 J_0(k|\mathbf{r}_\star - \mathbf{r}|)$, which is nonzero in general. For a uniform $N$-antenna
     circular array, all modes with $N \nmid \nu$ cancel, leaving only multiples $\nu = m N$
     ($m \in \mathbb{Z} \setminus \{0\}$), which decay factorially as $N$ grows.
  2. Corollary 3.2 states without array or search-domain hypotheses that for a given angular
     frequency $\omega$, the anomaly location is uniquely identified through $\mathfrak{F}_{\mathrm{DM}}(\mathbf{r})$.
     For crystallographic uniform circular arrays such as $N = 4$ ($\theta_n = n \pi / 2$),
     unrestricted search over $\mathbb{R}^2$ (or over a region of diameter exceeding $\lambda$)
     admits grating-lobe alias points $\mathbf{r} = \mathbf{r}_\star + \frac{2\pi}{k}\mathbf{e}_1
     \ne \mathbf{r}_\star$ where all phase differences are integer multiples of $2\pi$ and the
     asymptotic radicand vanishes. Uniqueness holds on any sub-half-wavelength neighborhood
     ($k\lVert\mathbf{r} - \mathbf{r}_\star\rVert < \pi$) for any three non-collinear antenna
     directions, in the $N \to \infty$ continuum $J_0$ limit on all of $\mathbb{R}^2$, and
     **globally on all of $\mathbb{R}^2$** (with no diameter bound) for every uniform circular array
     whose antenna count $N$ is a multiple of $8$ (including the paper's $N = 16$ array).
* **Lean counterexamples**: `Papers.arxiv_2411_07460.jacobiAngerResidual_add_antipodal_ne_zero_of_orthog`
  and `Papers.arxiv_2411_07460.exists_alias_zero_asympImagingRadicand_four`
  (`Papers/arxiv_2411_07460/UniquenessAndArrays.lean`), instantiated on the paper's concrete array
  parameters in `Papers.arxiv_2411_07460.erratum4a_cst_antipodal_pair_ne_zero` and
  `Papers.arxiv_2411_07460.erratum4b_four_antenna_circle_alias`
  (`Papers/arxiv_2411_07460/Benchmarks.lean`).
* **Amended theorems**: `Papers.arxiv_2411_07460.jacobiAngerMode_add_antipodal_of_odd`,
  `Papers.arxiv_2411_07460.jacobiAngerResidual_add_antipodal`,
  `Papers.arxiv_2411_07460.inv_mul_sum_jacobiAngerResidual_uniformCircleAngle`,
  `Papers.arxiv_2411_07460.continuumRadicand_eq_zero_iff`,
  `Papers.arxiv_2411_07460.asympImagingRadicand_eq_zero_iff_of_lt_pi`,
  `Papers.arxiv_2411_07460.asympImagingRadicand_uniformCircleAngle_eq_zero_iff_of_eight_dvd`, and
  `Papers.arxiv_2411_07460.asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd`
  (`Papers/arxiv_2411_07460/UniquenessAndArrays.lean`).

---

### 5. Minor notation and sign-convention notes in Section 2

* **Time-harmonic convention in lossy media (`MSSP20-1538-CLEAN.tex` lines 210–215)**: Line 210
  defines $k^2 = \omega^2 \mu_{\mathrm{b}} (\varepsilon_{\mathrm{b}} + i \sigma_{\mathrm{b}} / \omega)$
  ($e^{-i\omega t}$ convention), whereas line 212 writes $\nabla \times \mathbf{E}_{\mathrm{inc}} =
  -i \omega \mu_{\mathrm{b}} \mathbf{H}_{\mathrm{inc}}$ and $\nabla \times \mathbf{H}_{\mathrm{inc}} =
  (\sigma_{\mathrm{b}} + i \omega \varepsilon_{\mathrm{b}}) \mathbf{E}_{\mathrm{inc}}$ ($e^{+i\omega t}$
  convention, whose curl-curl reduction gives $\Delta u + \overline{k^2}\,u = 0$). Under the lossless
  dielectric specialization $\sigma_{\mathrm{b}} = 0$ used throughout Section 3 and Appendix A,
  $\overline{k^2} = k^2 \in \mathbb{R}_{>0}$ and both conventions coincide; both the general
  conjugated equivalence (`Papers.arxiv_2411_07460.satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz`),
  the lossless specialization (`Papers.arxiv_2411_07460.satisfiesHomogeneousMaxwell3D_cylindricalLift_zero_iff_helmholtz`),
  and a lossy plane-wave witness (`Papers.arxiv_2411_07460.exists_cylindricalLift_maxwell3D_not_helmholtz_unconjugated`)
  are provided in `Papers/arxiv_2411_07460/ForwardScattering.lean`.
* **Denominator typo in Remark 2.4 (`\label{Factorization}`, `MSSP20-1538-CLEAN.tex` line 294)**:
  The first line of Equation (9) prints $\omega \sigma_{\mathrm{b}}$ in the conductivity-contrast
  denominator before immediately writing the intended $\omega \varepsilon_{\mathrm{b}}$ (matching
  Equation (1)) on line 295; `ForwardScattering.lean` uses $\omega \varepsilon_{\mathrm{b}}$
  throughout and records the distinction in `Papers.arxiv_2411_07460.dielectricContrast_ne_sigmaB_denom_witness`.

## Source & Attribution

- **Title**: *Application of MUSIC algorithm in real-world microwave imaging of unknown anomalies from scattering matrix*
- **Author(s)**: Won-Kwang Park
- **Copyright**: Copyright © 2024 Won-Kwang Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07460 (`arXiv:2411.07460v1`); DOI: https://doi.org/10.1016/j.ymssp.2020.107501; Mech. Syst. Signal Proc., 153, Article No. 107501, 2021 (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, operator factorizations, asymptotic
Bessel-function imaging structure, array mode-cancellation identities, uniqueness theorems, and
analytical parameter/perturbation properties of `arXiv:2411.07460v1` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`
axioms, and zero conditional conjecture assumptions.

* **Formalized in full**: all mathematical formulations and proofs in Section 2 (3D time-harmonic
  Maxwell equations, cylindrical $\mathrm{TM}_z$ 2D Helmholtz reduction, outgoing Hankel dipole
  incident field, $S$-parameter volume/cross-section integral representations, Born small-anomaly
  midpoint quadrature error bound, extended-anomaly factorization, traditional MUSIC range
  characterization, and exact SVD and singular-subspace perturbation theory of the zero-diagonal
  scattering matrix $\mathbb{D}$), Section 3 and Appendix A (Theorem 3.1, Corollaries 3.2 and 3.3,
  Remarks 3.1–3.4, Jacobi–Anger series, far-field $R \to \infty$ Hankel-to-Bessel convergence, and
  near-antenna limit behavior), plus the concrete physical array geometries, dielectric constants,
  small-anomaly and far-field inequalities, and two-anomaly singular-value masking bounds of
  Sections 4–5.
* **Outside formal theorem scope**: the commercial solver field-simulation plots (CST Studio Suite,
  Figures 1–5 in Section 4) and physical laboratory water-tank measurement plots (ETRI 925 MHz
  prototype, Figures 6–11 in Section 5) are empirical numerical/experimental illustrations.
* **Reusable special-function infrastructure**: two-dimensional outgoing Hankel Green's function
  far-field asymptotics, large-argument Weber–Bessel/Hankel expansions, and the strict interior
  inequality $|J_0(x)| < 1$ ($x \ne 0$) live in
  `PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FarField`.

## Section-to-Module Mapping

| Paper section / item (`MSSP20-1538-CLEAN.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2.1: Piecewise media, 3D Maxwell curl system, and $S$-parameter | `Papers/arxiv_2411_07460/ForwardScattering.lean` | `Papers.arxiv_2411_07460.piecewisePermittivity`, `Papers.arxiv_2411_07460.piecewiseConductivity`, `Papers.arxiv_2411_07460.dielectricContrast`, `Papers.arxiv_2411_07460.backgroundWavenumberSq`, `Papers.arxiv_2411_07460.losslessWavenumber`, `Papers.arxiv_2411_07460.SatisfiesHomogeneousMaxwell3D`, `Papers.arxiv_2411_07460.scatteredSParam3D`, `Papers.arxiv_2411_07460.scatteredSParam3D_eq_setIntegral_anomaly` |
| Section 2.2 Remarks 2.1, 2.2, 2.4: Cylindrical $\mathrm{TM}_z$ 2D reduction, Hankel dipole Green's function, Born small-anomaly quadrature, and extended factorization | `Papers/arxiv_2411_07460/ForwardScattering.lean` | `Papers.arxiv_2411_07460.satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz`, `Papers.arxiv_2411_07460.incidentField2D`, `Papers.arxiv_2411_07460.laplacian_incidentField2D_add_sq_eq_zero`, `Papers.arxiv_2411_07460.IsSmallAnomaly`, `Papers.arxiv_2411_07460.bornSParam2D`, `Papers.arxiv_2411_07460.smallAnomalySParam2D`, `Papers.arxiv_2411_07460.exists_norm_bornSParam2D_sub_smallAnomalySParam2D_le`, `Papers.arxiv_2411_07460.extendedScatteringMatrix2D_eq_setIntegral_domain` |
| Sections 2.2–2.3: Subspace MUSIC, SVD signal range, Born rank, and zero-diagonal scattering matrix $\mathbb{D}$ | `Papers/arxiv_2411_07460/SubspaceMusic.lean` | `Papers.arxiv_2411_07460.normalizeVec`, `Papers.arxiv_2411_07460.noiseProj`, `Papers.arxiv_2411_07460.noiseProjMatrix`, `Papers.arxiv_2411_07460.musicFunctional`, `Papers.arxiv_2411_07460.exists_svd_signalSubspace`, `Papers.arxiv_2411_07460.range_toEuclideanLin_bornScatteringMatrix`, `Papers.arxiv_2411_07460.finrank_range_bornScatteringMatrix`, `Papers.arxiv_2411_07460.zeroDiagMat`, `Papers.arxiv_2411_07460.singularValues_unitPhaseZeroDiagMat_zero`, `Papers.arxiv_2411_07460.noiseProj_eq_of_unitPhaseZeroDiagMat_top_eigenvector`, `Papers.arxiv_2411_07460.exists_unitPhaseZeroDiagMat_singularProjector_perturbation_bound`, `Papers.arxiv_2411_07460.one_sub_hollowSurrogateMatrix_eq_smul_noiseProjMatrix` |
| Section 3 & Appendix A: Illuminating vector, Jacobi–Anger expansion, residual $\mathcal{E}(\mathbf{r}, \mathbf{r}_\star)$, and inner-product identities | `Papers/arxiv_2411_07460/JacobiAngerExpansion.lean` | `Papers.arxiv_2411_07460.illuminatingVec`, `Papers.arxiv_2411_07460.normalizedTestVec`, `Papers.arxiv_2411_07460.traditionalMusicImaging`, `Papers.arxiv_2411_07460.diagMissingScatteringMatrix`, `Papers.arxiv_2411_07460.asympSteeringVec`, `Papers.arxiv_2411_07460.jacobiAngerResidual`, `Papers.arxiv_2411_07460.hasSum_jacobiAnger_cos`, `Papers.arxiv_2411_07460.imagingResidualE`, `Papers.arxiv_2411_07460.asympImagingRadicand`, `Papers.arxiv_2411_07460.norm_sq_noiseProj_asympSteeringVec_eq`, `Papers.arxiv_2411_07460.sum_appendixPhi1_add_star_div_eq`, `Papers.arxiv_2411_07460.sum_appendixPhi2_mul_star_div_sq_eq` |
| Section 3 Theorem 3.1 & Appendix A: Far-field Hankel-SVD imaging structure and near-antenna limits | `Papers/arxiv_2411_07460/ImagingStructure.lean` | `Papers.arxiv_2411_07460.hollowSurrogateImaging_eq_inv_norm`, `Papers.arxiv_2411_07460.asympMusicImaging_eq_mul_hollowSurrogateImaging`, `Papers.arxiv_2411_07460.exists_farField_diagMissingMusic_structure`, `Papers.arxiv_2411_07460.tendsto_singularValue_ratio_diagMissingScatteringMatrix`, `Papers.arxiv_2411_07460.tendsto_diagMissingMusic_atTop_of_radicand_pos`, `Papers.arxiv_2411_07460.tendsto_traditionalMusicImaging_nhdsNE_antenna`, `Papers.arxiv_2411_07460.not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna`, `Papers.arxiv_2411_07460.tendsto_unnormalizedMusicImaging_zero_nhdsNE_antenna` |
| Section 3 Corollaries 3.2 & 3.3 and Remarks 3.3 & 3.4: Antipodal/uniform circular arrays, unique determination, and multiple anomalies | `Papers/arxiv_2411_07460/UniquenessAndArrays.lean` | `Papers.arxiv_2411_07460.jacobiAngerMode_add_antipodal_of_odd`, `Papers.arxiv_2411_07460.jacobiAngerResidual_add_antipodal`, `Papers.arxiv_2411_07460.inv_mul_sum_jacobiAngerResidual_uniformCircleAngle`, `Papers.arxiv_2411_07460.tendsto_asympImagingRadicand_uniformCircleAngle`, `Papers.arxiv_2411_07460.continuumRadicand_eq_zero_iff`, `Papers.arxiv_2411_07460.asympImagingRadicand_eq_zero_iff_of_lt_pi`, `Papers.arxiv_2411_07460.asympImagingRadicand_clockwiseCircleAngle_eq_zero_iff_of_eight_dvd`, `Papers.arxiv_2411_07460.norm_sq_noiseProj_multiAnomaly_asympSteeringVec_eq` |
| Sections 4–5: CST `1.2 GHz` ($N = 16$) and ETRI `925 MHz` configurations, Example 5.5 singular-value masking, and discrepancy witnesses | `Papers/arxiv_2411_07460/Benchmarks.lean` | `Papers.arxiv_2411_07460.cstAntennaArray`, `Papers.arxiv_2411_07460.injective_cstAntennaArray`, `Papers.arxiv_2411_07460.isSmallAnomaly_cstSmallAnomaly_bgWavelength`, `Papers.arxiv_2411_07460.farField_condition_on_cstSmallAnomaly`, `Papers.arxiv_2411_07460.cst_unique_determination_global`, `Papers.arxiv_2411_07460.etri_roi_satisfies_farField_condition`, `Papers.arxiv_2411_07460.example5_5_singularValue_perturbation`, `Papers.arxiv_2411_07460.erratum1_cst_near_antenna_limit`, `Papers.arxiv_2411_07460.erratum2_cst_farField_limit_ne_hollowSurrogate`, `Papers.arxiv_2411_07460.erratum3_cst_two_anomaly_sum_pos`, `Papers.arxiv_2411_07460.erratum4a_cst_antipodal_pair_ne_zero`, `Papers.arxiv_2411_07460.erratum4b_four_antenna_circle_alias` |

See `## Formalization Notes` for detailed notes on statement and derivation discrepancies
in `arXiv:2411.07460v1`.
