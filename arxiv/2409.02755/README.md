# Stability of Standing Periodic Waves in the Massive Thirring Model (`arXiv:2409.02755v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Shikun Cui and Dmitry E. Pelinovsky, *"Stability of standing periodic waves in the massive
Thirring model"*, `arXiv:2409.02755v1` (`StabilityPeriodicWavesMTM_versionSAPM.tex`).

All items below concern compiled mathematical statements or formulas in `arXiv:2409.02755v1` and
are accompanied by machine-checked counterexamples on the paper's actual differential-equation and
polynomial carriers, together with amended theorems proved under standard Lean axioms.

1. **Imaginary-axis eigenvalue simplicity criterion (`StabilityPeriodicWavesMTM_versionSAPM.tex`,
   Section 4, Corollary 4.2, lines 974–993, `arXiv:2409.02755v1`)**
   - *Source statement*: For $\lambda \in i\mathbb{R} \setminus \{0\}$ in the Lax spectrum of
     system `(4.1)`, $\lambda$ is simple if and only if *"the eigenvector $\Psi = (p, q)^T$
     satisfies $p = c_2 \bar{q}$ for some constant $c_2 \in \mathbb{C}$ such that $|c_2| = 1$."*
   - *Observation*: The proof in Section 4 establishes that simplicity implies $p = c_2 \bar{q}$
     with $|c_2| = 1$. If *"the eigenvector"* is read existentially (existence of at least one
     nontrivial bounded eigenvector satisfying $p = c_2 \bar{q}$ with $|c_2| = 1$), the converse
     does not hold when the bounded Lax eigenspace is two-dimensional.
   - *Counterexample*: `Papers.arxiv_2409_02755.cor2_existential_counterexample`
     (`Papers/arxiv_2409_02755/LaxSpectrumProperties.lean`) verifies on the constant zero
     standing-wave solution $(U, V) = (0, 0)$ at $\omega = 0$ and $\lambda = 2i$ that
     $(p(x), q(x)) = (e^{-i \frac{15}{16} x}, e^{i \frac{15}{16} x})$ is a nontrivial globally
     bounded Lax eigenvector satisfying $p(x) = 1 \cdot \overline{q(x)}$, whereas the bounded Lax
     eigenspace has $\mathbb{C}$-dimension $2$.
   - *Amended statement*: `Papers.arxiv_2409_02755.laxSpectrum_imag_simple_iff`
     (`Papers/arxiv_2409_02755/LaxSpectrumProperties.lean`) proves the equivalence when the
     relation $p = c_2 \bar{q}$ ($|c_2| = 1$) holds for every nontrivial bounded Lax eigenvector
     $(p, q)$ at $\lambda = i\beta$.

2. **Ordering of the two largest quartic roots in Region $\mathrm{III}$
   (`StabilityPeriodicWavesMTM_versionSAPM.tex`, Section 6.4, unnumbered display at lines
   1788–1795, `arXiv:2409.02755v1`)**
   - *Source statement*: Writing $\lambda_1 = i\beta_1$ and $\lambda_2 = i\beta_2$ with
     $\beta_2 > \beta_1 > 1$, the display defines
     $u_1 = \frac{1}{4}(\beta_1 - \beta_1^{-1} + \beta_2 - \beta_2^{-1})^2$ and
     $u_2 = \frac{1}{4}(\beta_1 + \beta_1^{-1} + \beta_2 + \beta_2^{-1})^2$ and states the
     ordering $0 \le u_4 \le u_3 \le u_2 \le u_1$.
   - *Observation*: For every $\beta_2 > \beta_1 > 1$, both
     $\beta_1 - \beta_1^{-1} + \beta_2 - \beta_2^{-1}$ and $\beta_1^{-1} + \beta_2^{-1}$ are
     strictly positive, so the printed expressions satisfy $u_1 < u_2$ ($u_1$ and $u_2$ are
     transposed relative to $0 \le u_4 \le u_3 \le u_2 \le u_1$).
   - *Counterexample*: `Papers.arxiv_2409_02755.sec64_root_order_counterexample`
     (`Papers/arxiv_2409_02755/PeriodicWaveRoots.lean`), proved for all $1 < \beta_1 < \beta_2$
     and evaluated concretely at sample point J ($\beta_1 = 11/10$, $\beta_2 = 14/10$).
   - *Amended statement*: `Papers.arxiv_2409_02755.sec64_parameterization`
     (`Papers/arxiv_2409_02755/PeriodicWaveRoots.lean`) assigns
     $u_1 = \frac{1}{4}(\beta_1 + \beta_1^{-1} + \beta_2 + \beta_2^{-1})^2$ and
     $u_2 = \frac{1}{4}(\beta_1 - \beta_1^{-1} + \beta_2 - \beta_2^{-1})^2$, proving
     $0 < u_4 < u_3 < \sqrt{b} < u_2 < u_1$ and
     $R(\xi) = (\xi - u_1)(\xi - u_2)(\xi - u_3)(\xi - u_4)$.

3. **Signs in the second Region $\mathrm{III}$ elliptic solution formula
   (`StabilityPeriodicWavesMTM_versionSAPM.tex`, Section 6.4, equation `(6.9)`, lines 1798–1802,
   `arXiv:2409.02755v1`)**
   - *Source statement*: Exchanging $u_1 \leftrightarrow u_3$ and $u_2 \leftrightarrow u_4$ in
     equation `(6.6)` is printed as
     $\xi(x) = u_2 + \frac{(u_2 - u_3)(u_2 - u_4)}{(u_2 - u_4) + (u_3 - u_4)\mathrm{sn}^2(\nu x; k)}$,
     stated to take values in $[u_4, u_3]$ and solve $(\xi')^2 + R(\xi) = 0$.
   - *Observation*: Exchanging $u_1 \leftrightarrow u_3$ and $u_2 \leftrightarrow u_4$ in
     $u_4 + \frac{(u_1 - u_4)(u_2 - u_4)}{(u_2 - u_4) + (u_1 - u_2)\mathrm{sn}^2(\nu x; k)}$
     produces minus signs in both numerator and denominator:
     $\xi(x) = u_2 - \frac{(u_2 - u_3)(u_2 - u_4)}{(u_2 - u_4) - (u_3 - u_4)\mathrm{sn}^2(\nu x; k)}$.
     With plus signs as printed in `(6.9)`, $\xi(x) > u_3$ for all $x \in \mathbb{R}$ (in
     particular $\xi(0) = 2 u_2 - u_3 > u_2 > u_3$), so $\xi(x) \notin [u_4, u_3]$ and
     $(\xi')^2 + R(\xi) \neq 0$.
   - *Counterexample*: `Papers.arxiv_2409_02755.sec64_eq69_counterexample`
     (`Papers/arxiv_2409_02755/PeriodicWaveSolutions.lean`), proved for all
     $u_4 < u_3 < u_2 < u_1$ and instantiated at sample point J ($\beta_1 = 11/10$,
     $\beta_2 = 14/10$).
   - *Amended statement*: `Papers.arxiv_2409_02755.periodicXiSnLower`,
     `periodicXiSnLower_range_and_periodic`, and `periodicXiSnLower_quadrature`
     (`Papers/arxiv_2409_02755/PeriodicWaveSolutions.lean`) establish range $[u_4, u_3]$, period
     $2 K(k) / \nu$, and $(\xi')^2 + R(\xi) = 0$ for the sign-corrected formula.

4. **Direction of phase monotonicity for the lower periodic family in Region $\mathrm{III}$
   (`StabilityPeriodicWavesMTM_versionSAPM.tex`, Section 1 line 281 and Section 6.4 line 1804,
   `arXiv:2409.02755v1`)**
   - *Source statement*: Both periodic standing-wave families in Region $\mathrm{III}$
     ($0 < b < (1 + \omega)^2$, $\omega < -1$) are described in prose as having
     $x \mapsto \theta(x)$ monotonically increasing.
   - *Observation*: Every solution of the cylinder system `(2.7)` on the level set
     $B(\theta, \xi) = b$ with $\xi(x) > 0$ satisfies $\theta'(x) = \xi(x) - b / \xi(x)$. In
     Region $\mathrm{III}$, $0 < u_4 < u_3 < \sqrt{b} < u_2 < u_1$: the upper periodic family
     $\xi(x) \in [u_2, u_1]$ satisfies $\theta'(x) > 0$ (strictly increasing), whereas the lower
     periodic family $\xi(x) \in [u_4, u_3]$ satisfies $0 < \xi(x) < \sqrt{b}$ and hence
     $\theta'(x) < 0$ everywhere (strictly decreasing).
   - *Counterexample*: `Papers.arxiv_2409_02755.regionIII_lower_theta_strictAnti_counterexample`
     (`Papers/arxiv_2409_02755/PeriodicWaveSolutions.lean`).
   - *Amended statement*: `Papers.arxiv_2409_02755.exists_two_periodicStandingWaves_regionIII`
     (`Papers/arxiv_2409_02755/PeriodicWaveSolutions.lean`) establishes `StrictMono` for the upper
     Region $\mathrm{III}$ family's phase and `StrictAnti` for the lower Region $\mathrm{III}$
     family's phase.

## Source & Attribution

- **Title**: *Stability of standing periodic waves in the massive Thirring model*
- **Author(s)**: Shikun Cui, Dmitry E. Pelinovsky
- **Copyright**: Copyright © 2024 Shikun Cui, Dmitry E. Pelinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02755 (`arXiv:2409.02755v1`); arXiv nlin.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_2409_02755` are proved in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Analytic vs. numerical scope**: The source paper (`arXiv:2409.02755v1`, Section 1 line 359, Section 6, and Section 7 line 1838) explicitly observes that determining the exact spectral bands of the nonconstant periodic-wave Lax operators relies on numerical Floquet Fourier collocation (Appendix A), while leaving analytic characterization of those nonconstant periodic-wave Floquet bands for future work. All analytic statements and exact algebraic/ODE theorems of the paper—including zero-curvature compatibility, continuous symmetries, Dirac gap solitons, phase-plane classification, the Kaup–Lakoba squared-eigenfunction relation and instability bridge, Lax-spectrum symmetries and axis/diagonal propositions, exact constant-amplitude Lax and stability spectra (`P_-`, `P_+`, `0`), Kamchatnov root classification, Jacobi elliptic (`sn`, `cn`) standing periodic waves with smooth phase lifting across Regions $\mathrm{I}$–$\mathrm{III}$, root-locus equivalences, unit-circle arc negativity $P(e^{i\phi}) < 0$ in Regions $\mathrm{II}_A$/$\mathrm{II}_B$, and Appendix A $8 \times 8$ linear/Floquet pencil equivalences—are completely formalized and proved. Numerical collocation figures and plots in the preprint are outside the theorem-proving scope, while the exact operator equivalences behind Appendix A (`companionPencil_exists_iff`, `floquetPencil_exists_iff`) are proved analytically.
- **Discrepancies documented in `## Formalization Notes`**: Four minor statement/formula discrepancies found in `arXiv:2409.02755v1` (Corollary 4.2 existential vs. universal eigenvector condition, Region $\mathrm{III}$ $u_1$/$u_2$ index swap in Section 6.4, signs in `(6.9)`, and lower Region $\mathrm{III}$ phase monotonicity direction) are accompanied by machine-checked counterexamples and proved amended theorems.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2409_02755.lean`](Papers/arxiv_2409_02755/) | Top-level entry point | Public re-exports of all submodules |
| [`Defs.lean`](Papers/arxiv_2409_02755/Defs.lean) | Sec. 1–3 definitions | `IsMTMSolution`, `laxMatrixL`, `laxMatrixM`, `laxMatrixMTilde`, `lorentzTransform`, `diracSolitonU`/`V`, `IsStandingWaveODE`, `spatialHamiltonian`, `spatialMomentum`, `IsPolarODE`, `IsXiThetaODE`, `levelFunction`, `RegionI`–`RegionIV`, `characteristicP`, `IsLinearizedMTMSolution`, `IsInStabilitySpectrum`, `IsSpectrallyStable`/`Unstable`, `IsInLaxSpectrum`, root-locus predicates |
| [`SymmetriesAndSolitons.lean`](Papers/arxiv_2409_02755/SymmetriesAndSolitons.lean) | Sec. 1, App. A (`app_1`) | `zeroCurvature_compatibility`, `isMTMSolution_lorentzTransform`, `isMTMSolution_translateRotate`, `isMTMSolution_standingWave_iff`, `spatialHamiltonian_const`, `spatialMomentum_const`, `diracSoliton_isMTMSolution`, `companionPencil_exists_iff`, `floquetPencil_exists_iff` |
| [`PhasePlane.lean`](Papers/arxiv_2409_02755/PhasePlane.lean) | Sec. 2 (`sec_class`, Props. 2.1–2.3) | `spatialHamiltonian_polarProfile`, `isXiThetaODE_of_isPolarODE`, `levelFunction_const`, `xi_nonneg_of_isXiThetaODE`, `xiThetaEquilibrium_nonneg_xi_classification`, `stabilityPoints_classification`, `levelCurveSolutions_classification`, `exists_turningPoints_on_periodic_orbits` |
| [`SquaredEigenfunctions.lean`](Papers/arxiv_2409_02755/SquaredEigenfunctions.lean) | Sec. 1, Sec. 3 (`sec_modu`, Props. 3.1–3.2) | `characteristicP_root_symmetries`, `laxPair_gaugeSeparation_iff`, `characteristic_eq_of_isSeparatedLaxEigenpair`, `deriv_laxMatrixMTilde_eq_commutator`, `isTimeDependentLinearizedMTM_normalMode_iff`, `squaredEigenfunction_isLinearizedMTMSolution`, `squaredEigenfunction_isBoundedPerturbation`, `squaredEigenfunction_nontrivial`, `isSpectrallyUnstable_of_isInLaxSpectrum` |
| [`LaxSpectrumProperties.lean`](Papers/arxiv_2409_02755/LaxSpectrumProperties.lean) | Sec. 4 (`sec_stability`, Prop. 4.1, Cors. 4.1–4.2, Props. 4.2–4.4) | `isInLaxSpectrum_neg`/`conj`/`neg_conj`/`inv`, `laxSpectrum_real_not_simple`, `laxSpectrum_imag_simple_iff`, `cor2_existential_counterexample`, `characteristicP_eq_factor`, `vieta_of_characteristicP_roots`, `prop_real`, `prop_imag_case1`–`3`, `prop_diag` |
| [`ConstantAmplitudeSpectra.lean`](Papers/arxiv_2409_02755/ConstantAmplitudeSpectra.lean) | Sec. 5 (`sec_laxpspec`, Props. 5.1–5.2, Cors. 5.1–5.2, Remarks 5.1–5.2) | `isInLaxSpectrum_const_iff`, `prop_71_nonpos`, `prop_71_pos`, `cor_roots_1_nonpos`/`pos`, `prop_72`, `cor_roots_2`, `constAmpMinus_isSpectrallyUnstable`, `constAmpPlus_isSpectrallyStable`, `zeroBackground_isSpectrallyStable` |
| [`PeriodicWaveRoots.lean`](Papers/arxiv_2409_02755/PeriodicWaveRoots.lean) | Sec. 1, Sec. 6 (`sec_periodic_1`, Props. 6.1–6.2) | `deriv_xi_sq_add_quarticRReal_eq_zero`, `deriv_theta_eq_xi_sub_div`, `kamchatnov_vieta_relations`, `quarticR_eq_prod_kamchatnov`, `prop_roots_regionI`–`III`, `sec61_parameterization`–`sec64_parameterization`, `sec64_root_order_counterexample`, `boundary_*_roots`, `rootsOnImagAxis_iff_of_periodicRegion`, `rootsGlobalDisjunction_iff_of_periodicRegion` |
| [`PeriodicWaveSolutions.lean`](Papers/arxiv_2409_02755/PeriodicWaveSolutions.lean) | Sec. 2, Sec. 6 (`solution_1`–`solution_3`, `theta`) | `periodicXiSn_range_and_periodic`, `periodicXiSn_quadrature`, `periodicXiCn_range_and_periodic`, `periodicXiCn_quadrature`, `sec64_eq69_counterexample`, `periodicXiSnLower_range_and_periodic`, `periodicXiSnLower_quadrature`, `isXiThetaODE_of_quadrature`, `periodic_theta_of_regionII`, `exists_periodicStandingWave_regionI`/`IIA`/`IIB`, `exists_two_periodicStandingWaves_regionIII`, `regionIII_lower_theta_strictAnti_counterexample`, `exists_periodicOrbits_by_omega` |
| [`StabilityCriteria.lean`](Papers/arxiv_2409_02755/StabilityCriteria.lean) | Synthesis across Sec. 1, 3–6 | `characteristicP_unitCircle_neg_regionIIA`/`IIB`, `isSpectrallyUnstable_of_unitCircle_laxSpectrum_regionIIA`/`IIB`, `characteristicP_regionI_diagonal_nonneg`, `characteristicP_regionI_omega_nonzero_off_axis`, `characteristicP_regionIII_spectralBands_nonneg`, `constantAmplitude_stability_summary`, `periodicWave_rootLocus_and_band_summary` |
