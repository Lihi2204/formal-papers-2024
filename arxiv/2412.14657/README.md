# Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, definitions, and theorems from:

- **Authors**: Shaohua Yue, Liang Liu, Boya Di
- **Title**: *Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO*
- **Preprint**: `arXiv:2412.14657v2` (https://arxiv.org/abs/2412.14657)

## Formalization Notes

### 1. Continuum Area Approximation $\eta_u$ vs. Exact Discrete Lattice Cardinality (Eq. 11)

- **Source location**: `main_final_v0.tex` (`arXiv:2412.14657v2`),
  lines 192–197 (Eq. 11), line 290 (Section III-B), and line 341
  (Section IV).
- **Source statement**: After defining the discrete wavenumber index sets
  $\bm{\varepsilon}_T = \{(m_x, m_y) \in \mathbb{Z}^2: (2\pi m_x / L_{T,x})^2 +
  (2\pi m_y / L_{T,y})^2 \le k^2\}$ (Eq. 4) and $\bm{\varepsilon}_R$
  (Eq. 5), the paper writes (lines 192–197):
  > By considering the cardinality of $\bm{\varepsilon}_T$ and $\bm{\varepsilon}_R$ defined in
  > (4) and (5), $\eta_u$ is given by
  > $\eta_u = \min\{\lfloor \pi L_{T,x} L_{T,y} / \lambda^2 \rfloor,
  > \lfloor \pi L_{R,x} L_{R,y} / \lambda^2 \rfloor\}$, which is the upper bound of EDoF.

  and reiterates in Section III-B (line 290):
  > The upper bound for the EDoF, i.e., $\eta_u$ given in (11), is the total number
  > of wavenumber-domain coupling coefficients.

- **Mathematical note**: By the Gauss circle / lattice-point counting problem, the ellipse area
  $\lfloor \pi L_x L_y / \lambda^2 \rfloor$ is only an asymptotic approximation to the exact
  integer lattice cardinality $|\bm{\varepsilon}|$, not an exact identity or universal upper bound.
  In particular, for the paper's own benchmark aperture
  $L_{T,x} = L_{T,y} = L_{R,x} = L_{R,y} = 10\lambda$ (line 341), the continuum formula evaluates
  to $\eta_u = \lfloor 100\pi \rfloor = 314$, whereas the exact number of discrete wavenumber modes
  is $|\bm{\varepsilon}_T| = |\bm{\varepsilon}_R| = |\{(m_x, m_y) \in \mathbb{Z}^2:
  m_x^2 + m_y^2 \le 100\}| = 317 > 314$. Thus $\eta_u$ is strictly smaller than the total number
  of wavenumber-domain coupling coefficients and strictly smaller than the maximum possible EDoF
  $\min(|\bm{\varepsilon}_T|, |\bm{\varepsilon}_R|) = 317$ (attained as $\gamma \to 1^-$).
- **Formalized counterexample**: Under standard Lean axioms,
  `Papers.arxiv_2412_14657.edofUpperBound_ten_wavelength_lt_card_wavenumberIndexFinset`
  (`Papers/arxiv_2412_14657/EMCCAndBenchmark.lean`) proves for every $\lambda > 0$ that
  $$\mathrm{edofUpperBound}(10\lambda, 10\lambda, 10\lambda, 10\lambda, \lambda) = 314 < 317 =
  \min(|\bm{\varepsilon}_T|, |\bm{\varepsilon}_R|),$$
  combining `Papers.arxiv_2412_14657.edofUpperBound_ten_wavelength` (`= 314`) and
  `Papers.arxiv_2412_14657.card_wavenumberIndexFinset_ten_wavelength` (`= 317`).
- **Adjusted formulation formalized**: Replacing the continuum area proxy $\eta_u$ by the exact discrete
  lattice cardinality $\min(n_T, n_R) = \min(|\bm{\varepsilon}_T|, |\bm{\varepsilon}_R|)$ restores
  exact validity across all downstream claims:
  - `Papers.arxiv_2412_14657.spatialDoF_spatialChannelFromWavenumber_le_min`
    (`Papers/arxiv_2412_14657/WavenumberChannel.lean`) proves
    $\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H) \le \min(n_T, n_R)$.
  - `Papers.arxiv_2412_14657.effectiveDoF_le_min`
    (`Papers/arxiv_2412_14657/EDoFAndEstimation.lean`) proves $\eta_e \le \min(n_R, n_T)$.
  - `Papers.arxiv_2412_14657.instantaneousChannelCapacity_eq_wavenumber` and
    `Papers.arxiv_2412_14657.ergodicChannelCapacity_eq_wavenumber`
    (`Papers/arxiv_2412_14657/WavenumberChannel.lean`) prove exact Eq. 2 = Eq. 10 capacity
    equivalence summing over all discrete modes in $\bm{\varepsilon}_R$.

## Source & Attribution

- **Title**: *Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO*
- **Author(s)**: Shaohua Yue, Liang Liu, Boya Di
- **Copyright**: Copyright © 2024 Shaohua Yue, Liang Liu, Boya Di (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14657 (`arXiv:2412.14657v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, equations, and theorems in `arXiv:2412.14657v2` are formalized and
verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
external `megatheorem` axioms and no open-conjecture hypotheses:

1. **System Model & Spatial-Domain Capacity (Section II-A, `SystemModel.lean`)**:
   - Free-space wavenumber $k = 2\pi/\lambda$, 2D propagating wavenumber disk
     $k_x^2 + k_y^2 \le k^2$, longitudinal wavenumber $k_z = \sqrt{k^2 - k_x^2 - k_y^2}$, and
     dispersion relation $k_x^2 + k_y^2 + k_z^2 = k^2$.
   - Narrowband linear MIMO signal model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$, spatial
     correlation matrix $\mathbf{H}\mathbf{Q}\mathbf{H}^H$, spatial degrees of freedom
     $\eta = \mathrm{Rank}(\mathbf{H}\mathbf{Q}\mathbf{H}^H)$ (characterized as the number of
     strictly positive eigenvalues of $\mathbf{H}\mathbf{Q}\mathbf{H}^H$ for positive semidefinite
     $\mathbf{Q}$), spatial instantaneous and ergodic channel capacities (Eqs. 1–2), and exact
     log-determinant equivalence with `InformationTheory.mimoInstCapacity`.

2. **Wavenumber-Domain Channel Representation & Capacity Equivalence (Section II-B, `WavenumberChannel.lean`)**:
   - Uniformly sampled Fourier wavenumbers, discrete elliptic wavenumber lattice index sets
     $\bm{\varepsilon}_T, \bm{\varepsilon}_R \subset \mathbb{Z}^2$ (Eqs. 3–5), plane-wave Fourier
     transform basis matrices $\mathbf{\Phi}_T, \mathbf{\Phi}_R$ with unit-norm columns,
     spatial-to-wavenumber channel representation
     $\mathbf{H} = \sqrt{N_T N_R}\,\mathbf{\Phi}_R \mathbf{H}_a \mathbf{\Phi}_T^H$, separable
     coupling variance $\sigma^2(m_x, m_y; l_x, l_y) = \sigma_T^2(m_x, m_y)\,\sigma_R^2(l_x, l_y)$,
     separable channel factorization
     $\mathbf{H}_a = \mathrm{diag}(\bm{\sigma}_R)\,\mathbf{H}_w\,\mathrm{diag}(\bm{\sigma}_T)$,
     and uniform wavenumber transmit covariance
     $\mathbf{Q} = \frac{1}{n_T}\mathbf{\Phi}_T\mathbf{I}_{n_T}\mathbf{\Phi}_T^H$ (Eqs. 6–9).
   - Exact equivalence between spatial-domain Eq. 2 and wavenumber-domain Eq. 10 instantaneous and
     ergodic channel capacities (`instantaneousChannelCapacity_eq_wavenumber`,
     `ergodicChannelCapacity_eq_wavenumber`) under semi-unitary $\mathbf{\Phi}_T, \mathbf{\Phi}_R$,
     canonical bridge to `InformationTheory.mimoInstCapacity`, sharp discrete rank bound
     $\eta \le \min(n_T, n_R)$ (`spatialDoF_spatialChannelFromWavenumber_le_min`), and the continuum
     EDoF upper-bound formula
     $\eta_u = \min\{\lfloor \pi L_{T,x} L_{T,y} / \lambda^2 \rfloor,
     \lfloor \pi L_{R,x} L_{R,y} / \lambda^2 \rfloor\}$ (Eq. 11; see `## Formalization Notes`).

3. **Directivity-Aware Wavenumber-Domain Coupling Coefficients (Section III-A, `CouplingCoefficients.lean`)**:
   - Angular-to-normalized-wavenumber coordinate transformation
     $(\theta_T, \phi_T) \mapsto (\bar{k}_x, \bar{k}_y) = (\sin\theta_T\cos\phi_T,
     \sin\theta_T\sin\phi_T)$, normalized wavenumber cell $K_T(m_x, m_y)$, angular cell
     $\Omega_T(m_x, m_y)$, and general directivity-aware coupling coefficient integral
     $\sigma_T^2(m_x, m_y) = \iint_{\Omega_T(m_x, m_y)} p(\theta_T, \phi_T)
     G(\theta_T, \phi_T)\,d\theta_T\,d\phi_T$ (Eqs. 12–13).
   - Cosine-power antenna element radiation pattern $G(\theta_T, \phi_T) = \cos^m(\theta_T)$
     (Eq. 14), isotropic upper-hemisphere multipath angle density
     $p(\theta_T, \phi_T) = \sin(\theta_T) / (2\pi)$ integrating to $1$ on
     $[0, \pi/2] \times [0, 2\pi]$ (Eq. 16), explicit $2 \times 2$ Fréchet derivative and inverse
     Jacobian determinant
     $(\bar{k}_x^2 + \bar{k}_y^2)^{-1/2}(1 - \bar{k}_x^2 - \bar{k}_y^2)^{-1/2}$ (Eq. 17),
     wavenumber-domain factors (Eq. 18), explicit Bochner integrability guarantees on both the
     angular and wavenumber domains for all $m \ge 0$, Theorem 1 (Eq. 15):
     $$\sigma_T^2(m_x, m_y) = \frac{1}{2\pi} \iint_{K_T(m_x, m_y)}
     (1 - \bar{k}_x^2 - \bar{k}_y^2)^{\frac{m-1}{2}}\,d\bar{k}_x\,d\bar{k}_y,$$
     and the full-disk closed form
     $\frac{1}{2\pi}\iint_{\bar{k}_x^2 + \bar{k}_y^2 \le 1}
     (1 - \bar{k}_x^2 - \bar{k}_y^2)^{\frac{m-1}{2}}\,d\bar{k}_x\,d\bar{k}_y = \frac{1}{m + 1}$ for
     all $m \ge 0$.

4. **Directivity Regimes & Aperture Scaling (Section III-A Remark 1, Section IV Fig. 3, `DirectivityRegimes.lean`)**:
   - Both integrand-level and integrated coupling-coefficient analysis of the three directivity
     regimes (Remark 1, Fig. 2): reflection symmetry across the half-shifted Eq. 13 cell grid,
     strict radial increase (bowl-shaped distribution with minimum at the four central cells) for
     $0 \le m < 1$ (in particular $m = 0$) on interior cells, uniqueness of $m = 1$ for uniform
     integrand with exact closed form $\sigma_T^2(m_x, m_y) = \frac{\lambda^2}{2\pi L_{T,x} L_{T,y}}$
     on interior cells, and strict radial decrease (center-peaked distribution attaining its global
     maximum strictly at the four central cells across all $\mathbb{Z}^2$, including partial
     boundary cells) for $m > 1$.
   - Antitonicity of the fundamental coupling coefficient $\sigma_T^2(0, 0)$ with respect to
     aperture size $(L_x, L_y)$ (Fig. 3).

5. **EDoF Analysis & Truncated Capacity (Sections III-B & V, `EDoFAndEstimation.lean`)**:
   - Cumulative coupling power threshold definition of single-side EDoF $\eta_{e,R}, \eta_{e,T}$ and
     system EDoF $\eta_e = \min\{\eta_{e,R}, \eta_{e,T}\}$ (Eqs. 19–20), threshold attainment,
     minimality, upper bound $\eta_e \le \min\{n_R, n_T\}$, threshold monotonicity, positive scaling
     invariance, closed-form uniform-coupling ceiling formula
     $\eta_{e,\mathrm{unif}} = \lceil \gamma n \rceil_+$, Chebyshev partial-sum majorization
     inequality, and optimality of the uniform coupling distribution in maximizing EDoF among
     non-increasing coupling distributions.
   - Truncated wavenumber-domain channel capacity restricting Eq. 10 to the first $m$ dominant modes,
     exact agreement at $m = n_R$ with `instantaneousWavenumberCapacity`, monotonicity in the mode
     cutoff, exact tail capacity difference formula, zero capacity loss when excluded modes have
     zero channel gain, and a concrete non-degenerate XL-MIMO system
     (`exists_nondegenerate_xlmimo_system`) jointly witnessing all main theorem hypotheses.

6. **EMCC Numerical Estimation & $10\lambda \times 10\lambda$ Lattice Benchmark (Sections III-C & IV, `EMCCAndBenchmark.lean`)**:
   - Electromagnetic-simulation-based coupling coefficient (EMCC) method: spatial multipath channel
     sum (Eq. 21), finite wavenumber Fourier series representation and basis matrix $\mathbf{E}$
     (Eq. 22) explicitly bridged to the planar-array Fourier transform matrix $\mathbf{\Phi}_T$,
     least-squares wavenumber channel estimator
     $\tilde{\mathbf{h}} = (\mathbf{E}^H \mathbf{E})^{-1} \mathbf{E}^H \mathbf{h}$ (Eq. 23)
     bridged to the canonical `Matrix.IsLeastSquaresSol` characterization (uniqueness, normal
     equations, residual orthogonality, and Pythagorean $\ell_2$-residual optimality), and empirical
     variance estimation across $I$ realizations.
   - Exact evaluation of the continuum EDoF formula $\eta_u = \lfloor 100\pi \rfloor = 314$ and the
     discrete lattice mode count
     $|\bm{\varepsilon}_T| = |\{(m_x, m_y) \in \mathbb{Z}^2 : m_x^2 + m_y^2 \le 100\}| = 317$ on
     $10\lambda \times 10\lambda$ apertures (Fig. 5), together with the formal comparison
     $314 < 317$ documented in `## Formalization Notes`. Full-wave CST Studio electromagnetic solver runs for
     specific physical antenna geometries (26 GHz RIS, 2.4 GHz dipole, 3 GHz patch) are external
     numerical simulations rather than mathematical theorems; their governing mathematical
     estimators and structural properties are formalized in `CouplingCoefficients.lean`,
     `DirectivityRegimes.lean`, `EDoFAndEstimation.lean`, and `EMCCAndBenchmark.lean`.

## Module Mapping

| Paper Section | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Section II-A (Eqs. 1–2) | `Papers/arxiv_2412_14657/SystemModel.lean` | `wavenumber`, `wavenumberDisk`, `longitudinalWavenumber`, `dispersion_identity`, `mimoSignalModel`, `spatialCorrelationMatrix`, `spatialDoF`, `instantaneousChannelCapacity`, `ergodicChannelCapacity`, `det_one_add_smul_eq_prod_eigenvalues`, `instantaneousChannelCapacity_eq_mimoInstCapacity` |
| Section II-B (Eqs. 3–11) | `Papers/arxiv_2412_14657/WavenumberChannel.lean` | `sampledWavenumber`, `wavenumberIndexSet`, `wavenumberIndexFinset`, `fourierTransformMatrix`, `spatialChannelFromWavenumber`, `separableCouplingVariance`, `separableWavenumberChannel`, `uniformWavenumberCovariance`, `wavenumberCapacityMatrix`, `symmetrizedWavenumberMatrix`, `instantaneousWavenumberCapacity`, `ergodicWavenumberCapacity`, `instantaneousChannelCapacity_eq_wavenumber`, `ergodicChannelCapacity_eq_wavenumber`, `spatialDoF_spatialChannelFromWavenumber_le_min`, `edofUpperBound`, `edofUpperBound_ten_wavelength` |
| Section III-A (Eqs. 12–18, Theorem 1) | `Papers/arxiv_2412_14657/CouplingCoefficients.lean` | `angularToWavenumber`, `angularDomain`, `closedUnitDisk`, `wavenumberCell`, `angularCell`, `directivityCouplingCoeff`, `cosineDirectivityPattern`, `isotropicAngleDist`, `fderivAngularToWavenumber`, `inverseJacobianDet`, `wavenumberAngleDist`, `wavenumberDirectivityPattern`, `wavenumberCouplingIntegrand`, `wavenumberCouplingIntegral`, `integrableOn_wavenumberCouplingIntegrand_cell`, `directivityCouplingCoeff_eq_wavenumberCouplingIntegral`, `integral_closedUnitDisk_wavenumberCouplingIntegrand` |
| Section III-A (Remark 1, Fig. 2) & Section IV (Fig. 3) | `Papers/arxiv_2412_14657/DirectivityRegimes.lean` | `wavenumberCouplingIntegrand_const_iff_eq_one`, `wavenumberCouplingIntegral_reflect_fst`, `wavenumberCouplingIntegral_reflect_snd`, `wavenumberCouplingIntegral_one_eq_of_subset`, `wavenumberCouplingIntegral_le_origin_of_one_lt`, `wavenumberCouplingIntegral_lt_origin_of_one_lt`, `wavenumberCouplingIntegral_zero_mono_nonneg`, `wavenumberCouplingIntegral_zero_origin_le`, `wavenumberCouplingIntegral_zero_origin_lt`, `wavenumberCouplingIntegral_origin_antitone` |
| Sections III-B & V (Eqs. 19–20) | `Papers/arxiv_2412_14657/EDoFAndEstimation.lean` | `totalCouplingPower`, `partialCouplingPower`, `meetsEDoFThreshold`, `sideEDoF`, `effectiveDoF`, `uniformCoupling`, `sideEDoF_uniformCoupling_eq_ceil`, `sideEDoF_le_of_cumulative_dominance`, `chebyshev_partialCouplingPower_le`, `sideEDoF_le_uniformCoupling`, `effectiveDoF_le_uniformCoupling`, `truncatedWavenumberCapacity`, `truncatedWavenumberCapacity_full_eq_instantaneousWavenumberCapacity`, `exists_nondegenerate_xlmimo_system` |
| Sections III-C & IV (Eqs. 21–23, Fig. 5) | `Papers/arxiv_2412_14657/EMCCAndBenchmark.lean` | `multipathSpatialChannel`, `wavenumberFourierSeries`, `wavenumberBasisMatrix`, `wavenumberBasisMatrix_eq_sqrt_mul_star_fourierTransformMatrix`, `lsWavenumberEstimator`, `isLeastSquaresSol_lsWavenumberEstimator`, `isLeastSquaresSol_iff_eq_lsWavenumberEstimator`, `sum_norm_sq_sub_lsWavenumberEstimator_le`, `empiricalCouplingVariance`, `tenWavelengthWavenumberLattice`, `wavenumberIndexFinset_ten_wavelength_eq`, `card_wavenumberIndexFinset_ten_wavelength`, `edofUpperBound_ten_wavelength_lt_card_wavenumberIndexFinset` |
| Umbrella Export | `Papers/arxiv_2412_14657.lean` | Re-exports all six modules for `arXiv:2412.14657v2` |
