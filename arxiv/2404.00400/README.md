# Formalization of arXiv:2404.00400 — *Mean First Passage Times for Transport Equations*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mean First Passage Times for Transport Equations*
- **Author(s)**: Thomas Hillen, Maria R. D’Orsogna, Jacob C. Mantooth, Alan E. Lindsay
- **Copyright**: Copyright © 2025 Thomas Hillen, Maria R. D’Orsogna, Jacob C. Mantooth, Alan E. Lindsay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00400v3 (`arXiv:2404.00400v3`); DOI: https://doi.org/10.1137/24m1647667; SIAM Journal on Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source file**: `main.tex` (`arXiv:2404.00400v3`, updated 2025-01-07)
- **Root module**: `Papers.arxiv_2404_00400.*`
- **Axioms**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry`s and `0` external megatheorem axioms.
- **Shared `PaperLib` modules**:
  - Added: `PaperLib.Analysis.PDE.RankOneTurn`
  - Reused: `PaperLib.Analysis.KineticTransport.SphericalTurnOperator`, `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio`, `PaperLib.Analysis.PDE.PolarHarmonic`, `PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic`
- **Coverage note**: Every mathematical definition, lemma, derivation, analytical boundary-value problem, turning-kernel classification, and finite-difference discretization across Sections 2–7 and Appendix A is formalized inside `namespace Papers.arxiv_2404_00400` (building on `PaperLib.Analysis.PDE.RankOneTurn` for general rank-one turning operators). Section 6.3 (ecological landscape) is an empirical numerical demonstration on an aerial boreal-forest image governed by the linear-feature model of Section 6.2 and the finite-difference scheme of Appendix A, both formalized in `LinearFeaturesAndDiscretization.lean`.

## Mathematical Highlights

1. **Rank-One Turning Operators (`PaperLib/Analysis/PDE/RankOneTurn.lean`)**:
   - Measure-theoretic rank-one velocity turning operators `KineticTransport.rankOneTurnOp` ($\mathcal{L}$) and formal adjoints `KineticTransport.rankOneTurnAdjoint` ($\mathcal{L}^*$) over arbitrary measurable spaces $(V, \nu)$, with formal duality, exact nullspace characterizations (Lemma 5.1), weighted $L^2_{q^{-1}}$ and $L^2_q$ symmetry and exact range theorems (`exists_rankOneTurnOp_eq_iff`, `exists_rankOneTurnAdjoint_eq_iff`), even-kernel odd-observable solvability (`rankOneTurnAdjoint_neg_inv_of_symm`), and concrete `AddCircle (2 * π)` counterexamples for unweighted mean-zero targets.
2. **Turning Distributions, Moments & von Mises Diffusion Tensors (`TurningDistributions.lean`)**:
   - Velocity domain normalization (Section 2.2) on spherical shells and constant-speed spheres via `TauCeti`'s Hausdorff surface and von Mises–Fisher probability measures, exact expectation/covariance identities (Section 2.3), positive definiteness, $k = 0$ uniform and $k \to +\infty$ singular limits for both single and bimodal 2D von Mises laws (Section 2.3 and Section 6), and the Section 2.3.1 uniform covariance counterexample.
3. **Forward/Backward Transport, Survival Moments & Diffusive MFPT (`DomainIBP.lean`, `TransportMFPT.lean`)**:
   - $L^2(\Omega \times V)$ adjointness (Section 2.4) on general bounded open domains $\Omega \subset \mathbb{R}^n$ via directional integration by parts (`DomainIBP.lean`, with rectangular box specialization), Chapman–Kolmogorov generator transfer, survival probability and higher-moment backward PDEs (Section 2.5), and the isotropic diffusive MFPT and $n$-dimensional sphere equations (Section 3).
4. **Anisotropic MFPT & Parabolic Scaling Hierarchies (`AnisotropicMFPT.lean`, `ParabolicScalingMFPT.lean`)**:
   - Derivation of the anisotropic MFPT integro-PDE via both time integration and direct spatial differentiation (Section 4), the non-overlap characterization ($K = |V|^{-1}$), order-by-order ($\varepsilon^0, \varepsilon^1, \varepsilon^2$) parabolic forward and backward expansions (Section 5), and the repaired microscopic rescaling $T(x) = \varepsilon^{-2}\tau(\varepsilon x)$ vs. $\varepsilon^2\tau(\varepsilon x)$.
5. **Polar Radial Reduction, Disk Exit & Annular MFPTs (`PolarRadialMFPT.lean`, `AnnulusMFPT.lean`)**:
   - Exact 2D-to-1D radial PDE equivalence, integrating-factor and uniform-$\alpha$ (plus $\alpha = 0$ logarithmic mode) classifications, global 2D disk-exit validity at $x = 0$ and uniqueness (Section 6.1.1), and complete $\leftrightarrow$ uniqueness, $\alpha \to 1^-$/$\alpha \to 0$/$\alpha \to -1^+$ limits (including jump discontinuity in Section 6.1.4), monotonicity/ordering inequalities, and midpoint crossover $r_c = (\rho + R_0)/2$ across all three annular boundary-value problems.
6. **Linear Features, Section 7 Taxonomy & Appendix A Discretization (`LinearFeaturesAndDiscretization.lean`)**:
   - Linear-feature modulation (Section 6.2), Section 7 Table 1 turning-kernel classes and half-space kinetic boundary conditions (Section 7) with `AddCircle (2 * π)` overlap/separation witnesses, and Appendix A 2D anisotropic centered finite differences with degree $\le 3$ polynomial exactness and $O(\Delta x_1^2 + \Delta x_2^2)$ truncation error bounds.

## Source-to-Lean Correspondence

All paper-specific declarations below reside in `namespace Papers.arxiv_2404_00400` (except `RankOneTurn.lean` declarations in `namespace KineticTransport`).

| Paper Item (`arXiv:2404.00400`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| §2.1–2.2 (Transport & velocity normalization) | `TurningDistributions.lean`, `TransportMFPT.lean` | `velAnnulus`, `velSphere`, `velNormFactor`, `scaledTurnDensity`, `annulusTurnDensity`, `forwardTurnOp`, `forwardTransportGen` |
| §2.3 (Turning distributions & moments) | `TurningDistributions.lean` | `turnExpectation`, `turnCovMatrix`, `turnCovMatrix_uniformVelocityMeasure`, `turnExpectation_singleVonMises`, `turnCovMatrix_singleVonMises`, `turnExpectation_bimodalVonMises`, `turnCovMatrix_bimodalVonMises` |
| §2.4–2.5 (Backward transport & survival moments) | `DomainIBP.lean`, `TransportMFPT.lean` | `adjointTurnKernel`, `backwardTurnOp`, `backwardTransportGen`, `integral_mul_fderiv_eq_neg`, `integral_integral_mul_forwardTransportGen_eq`, `integral_Icc_integral_mul_forwardTransportGen_eq`, `chapmanKolmogorov_forward_eq_backward`, `survivalProb`, `meanFirstPassageTime`, `survivalMoment`, `backwardTransportGen_meanFirstPassageTime_eq`, `backwardTransportGen_survivalMoment_eq` |
| §3 (Isotropic diffusive MFPT) | `TransportMFPT.lean` | `vectorDiv`, `tensorDiv`, `doubleDivTensor`, `doubleContractionHessian`, `deriv_marginalSurvival_sub_vectorDiv_marginalFlux_eq_zero`, `deriv_marginalFlux_sub_tensorDiv_eq`, `generalMFPT_eq_neg_one`, `ndimdiff_eq_of_uniformVelocityMeasure` |
| §4 (Anisotropic MFPT) | `AnisotropicMFPT.lean` | `isAnisotropicTurnKernel_of_rankOne`, `isDiffusiveTurnKernel_iff_of_isAnisotropic`, `qWeightedSurvival`, `qWeightedGradFlux`, `anisotropicMFPT_of_time_eq_neg_one`, `anisotropicMFPT_of_kinetic_eq_neg_one`, `isAnisotropicMFPTSolOn_qSecondMoment` |
| §5 (Lemma 5.1, Lemma 5.2, parabolic scaling) | `RankOneTurn.lean`, `ParabolicScalingMFPT.lean` | `KineticTransport.rankOneTurnOp_eq_zero_iff`, `KineticTransport.rankOneTurnAdjoint_eq_zero_iff`, `KineticTransport.exists_rankOneTurnAdjoint_eq_iff`, `anisotropicDiffTensor`, `parabolicRescale`, `parabolicMFPTRescale`, `forwardOrderTwo_eq_doubleDivTensor`, `backwardOrderTwo_eq_doubleContractionHessian`, `anisotropicMFPT_macroScale_eq_neg_one`, `anisotropicMFPT_microScale_repaired` |
| §6.1–6.1.1 (Polar radial reduction & disk exit) | `TurningDistributions.lean`, `PolarRadialMFPT.lean` | `bimodalVonMisesDiffTensor`, `polarDiffTensor`, `anisotropicMFPTOp`, `radialMFPTOp`, `isAnisotropicMFPTSolOn_polarDiffTensor_iff_isRadialMFPTSolOn`, `isRadialMFPTSolOn_iff_integratingFactor`, `isRadialMFPTSolOn_uniform_iff`, `isRadialMFPTSolOn_isotropic_iff`, `diskExitMFPT`, `isAnisotropicMFPTSolOn_diskExitMFPT`, `eq_diskExitMFPT_of_isAnisotropicMFPTSolOn` |
| §6.1.2–6.1.4 (Annular exit problems) | `AnnulusMFPT.lean` | `annulusInnerExitMFPT`, `isRadialMFPTSolOn_annulusInnerExitMFPT_iff`, `annulusInnerExitRadial_lt_isotropic`, `annulusOuterExitMFPT`, `isRadialMFPTSolOn_annulusOuterExitMFPT_iff`, `annulusOuterExitRadial_lt_isotropic_lt_diskExit`, `annulusMidpoint`, `annulusBothExitMFPT`, `isRadialMFPTSolOn_annulusBothExitIsotropic_iff`, `not_continuousWithinAt_annulusBothExitCircLimit`, `annulusBothExitRadial_lt_inner_and_outer` |
| §6.2 (Linear features), §7 (Table 1 & velocity BCs), App. A (Finite differences) | `LinearFeaturesAndDiscretization.lean` | `linearFeatureConc`, `linearFeatureAlpha`, `IsGeneralTurnKernel`, `IsDiffusiveTurnKernel`, `IsAnisotropicTurnKernel`, `IsAbsorbingVelBC`, `IsReflectingVelBC`, `OnRectGridDirichlet`, `anisoDiffusionDiscreteOp`, `anisoDiffusionDiscreteOp_poly_eq`, `abs_anisoDiffusionDiscreteOp_sub_pde_le`, `anisoDiffusionDiscreteOp_sub_pde_isBigO` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for detailed documentation of five statement discrepancies (Lemma 5.2 unweighted adjoint range, §2.3.1 uniform velocity covariance, the uniform-$\alpha$ power-law formula's degeneracy at $\alpha = 0$, §6.1.1 origin derivative phrasing, and §5.2 inverted $\varepsilon^2$ vs. $\varepsilon^{-2}$ parabolic MFPT rescaling) with compiling Lean counterexamples and sharp repaired theorems, along with minor typographical notes.

Statement discrepancies and typographical notes identified while formalizing
`main.tex` (*Mean First Passage Times for Transport Equations*,
Thomas Hillen, Maria R. D'Orsogna, Jacob C. Mantooth, and Alan E. Lindsay; `arXiv:2404.00400`,
updated 2025-01-07, DOI: https://doi.org/10.1137/24m1647667) under standard Lean axioms are
recorded below. For each substantive statement discrepancy, we list the exact compiled TeX
location, mathematical explanation, compiling Lean 4 counterexample satisfying all standing
assumptions, and sharp repaired theorem(s).

---

### 1. Unweighted Range of $\mathcal{L}^*$ in Lemma 5.2 (Section 5, lines 823–869)

1. **Source location (`arXiv:2404.00400`)**:
   - `main.tex`, Section 5 (Parabolic Scaling for Anisotropic Transport), Lemma 5.2,
     lines 823–869 (specifically lines 829–836 and lines 855–869).
2. **Mathematical explanation**:
   Lemma 5.2 states that on $L^2(V)$, the unweighted mean-zero subspace $\langle 1 \rangle^\perp = \{\varphi \in L^2(V) \mid \int_V \varphi(v)\,dv = 0\}$ lies in the range of $\mathcal{L}^*$ with $\bigl(\mathcal{L}^*|_{\langle 1 \rangle^\perp}\bigr)^{-1} = -\mu^{-1}$ for general rank-one kernels $K(x, v, v') = q(x, v)$ satisfying the standing assumptions on $q$.

   For non-uniform $q$, multiplying $(\mathcal{L}^*\psi)(v) = \mu\bigl(\int_V q(v')\psi(v')\,dv' - \psi(v)\bigr)$ by $q(v)$ and integrating over $V$ (with $\int_V q\,dv = 1$) gives $\int_V q(v)(\mathcal{L}^*\psi)(v)\,dv = 0$. Hence the exact range of $\mathcal{L}^*$ is the $q$-weighted orthogonal complement $\langle q \rangle^\perp = \{\varphi \mid \int_V q(v)\varphi(v)\,dv = 0\}$, and $\mathcal{L}^*$ is symmetric and pseudo-invertible by $-\mu^{-1}$ in the weighted space $L^2_q(V)$ rather than unweighted $L^2(V)$ (coinciding with $\langle 1 \rangle^\perp$ when $q$ is uniform).

   Explicitly, on $V = \mathbb{R}/2\pi\mathbb{Z}$ with normalized Haar probability measure $\sigma$, take $\mu = 1$, $q(\theta) = 1 + \frac{1}{2}\cos(2\theta) \ge \frac{1}{2} > 0$ ($\int_V q\,d\sigma = 1$, $q(-\theta) = q(\theta)$), and $\varphi(\theta) = \cos(2\theta)$. Then $\int_V \varphi\,d\sigma = 0$ ($\varphi \in \langle 1 \rangle^\perp$), whereas $\int_V q(\theta)\varphi(\theta)\,d\sigma = \frac{1}{4} \ne 0$, so no $q$-integrable $\psi$ satisfies $\mathcal{L}^*\psi = \varphi$, and in particular $\mathcal{L}^*(-\varphi) \ne \varphi$.
3. **Compiling Lean counterexamples** (`PaperLib/Analysis/PDE/RankOneTurn.lean`):
   - `KineticTransport.integral_haarAddCircle_cos_two_smul_eq_zero` ($\int \cos(2\theta)\,d\sigma = 0$)
   - `KineticTransport.integral_nonUniform_mul_cos_two_smul_haarAddCircle` ($\int q(\theta)\cos(2\theta)\,d\sigma = 1/4$)
   - `KineticTransport.not_exists_rankOneTurnAdjoint_eq_of_mean_zero_witness` (non-existence of any solution $\psi$ with $q\psi \in L^1(\sigma)$)
   - `KineticTransport.rankOneTurnAdjoint_neg_inv_ne_of_mean_zero_witness` ($\mathcal{L}^*(-\varphi) \ne \varphi$)
4. **Sharp repaired theorems** (`PaperLib/Analysis/PDE/RankOneTurn.lean`, `Papers/arxiv_2404_00400/ParabolicScalingMFPT.lean`):
   - `KineticTransport.integral_mul_rankOneTurnAdjoint_eq_zero` and `KineticTransport.exists_rankOneTurnAdjoint_eq_iff` (exact range characterization $\mathrm{ran}(\mathcal{L}^*) = \langle q \rangle^\perp$)
   - `KineticTransport.integral_mul_mul_rankOneTurnAdjoint_eq` ($q$-weighted $L^2_q$ symmetry) and `KineticTransport.rankOneTurnAdjoint_pseudoInv`
   - `KineticTransport.exists_rankOneTurnAdjoint_eq_iff_of_uniform` (recovery of $\langle 1 \rangle^\perp$ when $q = |V|^{-1}$)
   - `KineticTransport.rankOneTurnAdjoint_neg_inv_of_symm` and `Papers.arxiv_2404_00400.backwardOrderOne_solve` (showing that the $\varepsilon^1$ backward corrector in Section 5.2 holds for non-uniform even $q$ because $q$ is even and $v \mapsto -v \cdot \nabla_\xi S_0$ is odd, giving $\int_V q(x, v) (-v \cdot \nabla_\xi S_0)\,d\nu = 0$)

---

### 2. Extraneous Normalization Factor $\omega$ in Uniform Velocity Covariance (Section 2.3.1, line 322)

1. **Source location (`arXiv:2404.00400`)**:
   - `main.tex`, Section 2.3.1 (*Uniform distribution*), lines 315–324 (specifically line 322).
2. **Mathematical explanation**:
   For constant speed $\sigma > 0$, $V = \sigma \mathbb{S}^{n-1}$ has normalization factor $\omega = \sigma^{n-1}$ (Section 2.2), with $\tilde{q}(\theta) = |\mathbb{S}^{n-1}|^{-1}$ and $q(v) = (\omega |\mathbb{S}^{n-1}|)^{-1}$. Since the Hausdorff surface area of $\sigma \mathbb{S}^{n-1}$ is $\sigma^{n-1}|\mathbb{S}^{n-1}| = \omega |\mathbb{S}^{n-1}|$, $q\,dv$ is already a probability measure on $V$, so its variance–covariance matrix is $\mathbb{V}_q(x) = \frac{\sigma^2}{n}\mathbb{I}_n$, without dividing by $\omega$. Line 322 prints $\mathbb{V}_q(x) = \frac{\sigma^2}{\omega n}\mathbb{I}$. For every $n \ge 2$ and $\sigma > 0$ with $\sigma \ne 1$ (e.g. $n = 2, \sigma = 2$, where $\omega = 2$), $\frac{\sigma^2}{n}\mathbb{I}_n \ne \frac{\sigma^2}{\omega n}\mathbb{I}_n$ ($2\mathbb{I}_2 \ne \mathbb{I}_2$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2404_00400/TurningDistributions.lean`):
   - `Papers.arxiv_2404_00400.turnCovMatrix_uniformVelocityMeasure_ne_erratum` (for all $n \ge 2$, $\sigma > 0$, $\sigma \ne 1$)
   - `Papers.arxiv_2404_00400.uniformSphereCovMatrix_ne_source_erratum` (at $n = 2$, $\sigma = 2$: $2\mathbb{I}_2$ vs. $\mathbb{I}_2$)
4. **Sharp repaired theorem** (`Papers/arxiv_2404_00400/TurningDistributions.lean`):
   - `Papers.arxiv_2404_00400.turnCovMatrix_uniformVelocityMeasure`: $\mathbb{V}_q = (\sigma^2 / n)\mathbb{I}_n$ for all $n \ge 1$ and $\sigma \in \mathbb{R}$, consistent with the diffusivity $D_n = \sigma^2 / (n \mu)$ in Section 3.1.

---

### 3. Degeneracy of Uniform-$\alpha$ Power Family at $\alpha = 0$ (Section 6.1, lines 1222–1225 and 1389)

1. **Source location (`arXiv:2404.00400`)**:
   - `main.tex`, Section 6.1 (lines 1219–1225) and Section 6.1.4 (lines 1365–1391).
2. **Mathematical explanation**:
   In Section 6.1 (lines 1219–1225), the general uniform-$\alpha$ solution of the radial MFPT ODE is written as $T_\alpha(r) = -\frac{r^2}{4D} + H_1 + H_2 r^{\frac{2\alpha}{1+\alpha}}$. At $\alpha = 0$ (isotropic case $k = 0$), $\beta = \frac{2\alpha}{1+\alpha} = 0$ and $r^0 = 1$, collapsing this family to $-\frac{r^2}{4D} + (H_1 + H_2)$ with one effective constant:
   - On $(0, 1)$, the power-law ansatz omits the second linearly independent homogeneous mode $H_2 \log r$ (e.g., $\frac{1-r^2}{4} + \log r$ solves the $\alpha = 0, D = 1$ ODE and vanishes at $r = 1$).
   - On an annulus $0 \le \rho < R_0$ with $D \ne 0$, no constants $H_1, H_2$ exist such that $u(r) = -\frac{r^2}{4D} + H_1 + H_2 r^{\beta(0)}$ vanishes at both boundaries $r = \rho$ and $r = R_0$, whereas the isotropic solution displayed at line 1389 uses $\log r$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2404_00400/AnnulusMFPT.lean`, `Papers/arxiv_2404_00400/PolarRadialMFPT.lean`):
   - `Papers.arxiv_2404_00400.not_exists_annulusBothExit_power_zero` (for any $D \ne 0$ and $0 \le \rho < R_0$, no $H_1, H_2$ exist for the power-law ansatz at $\alpha = 0$ satisfying $u(\rho) = u(R_0) = 0$)
   - `Papers.arxiv_2404_00400.exists_not_eq_diskExitMFPT_of_drop_origin_cond` (first conjunct: $\frac{1 - r^2}{4} + \log r$ solves the $\alpha = 0$ radial MFPT ODE on $(0, 1)$ with $u(1) = 0$)
4. **Sharp repaired theorems** (`Papers/arxiv_2404_00400/PolarRadialMFPT.lean`, `Papers/arxiv_2404_00400/AnnulusMFPT.lean`):
   - `Papers.arxiv_2404_00400.isRadialMFPTSolOn_uniform_iff` ($\alpha \ne 0$, $1 + \alpha \ne 0$) paired with `Papers.arxiv_2404_00400.isRadialMFPTSolOn_isotropic_iff` ($\alpha = 0$: $u(r) = -r^2/(4D) + H_1 + H_2 \log r$)
   - `Papers.arxiv_2404_00400.isRadialMFPTSolOn_annulusInnerExitIsotropic_iff`, `Papers.arxiv_2404_00400.isRadialMFPTSolOn_annulusOuterExitIsotropic_iff`, and `Papers.arxiv_2404_00400.isRadialMFPTSolOn_annulusBothExitIsotropic_iff`, together with the $\alpha \to 0$ limits `tendsto_annulusInnerExitMFPT_nhdsNE_zero`, `tendsto_annulusOuterExitMFPT_nhdsNE_zero`, and `tendsto_annulusBothExitMFPT_nhdsNE_zero`

---

### 4. Origin Derivative Phrasing on the Disk (Section 6.1.1, line 1236)

1. **Source location (`arXiv:2404.00400`)**:
   - `main.tex`, Section 6.1.1 (*Exit from a disk*), line 1236 (preceding the disk exit formula at lines 1243–1245).
2. **Mathematical explanation**:
   Line 1236 states: *"We also impose smoothness at the origin so that all derivatives at $r = 0$ be zero."* However, the unique disk exit solution $T_\alpha(r) = \frac{1}{4D}(R_0^2 - r^2)$ satisfies $T_\alpha'(0) = 0$ while its second derivative is $T_\alpha''(0) = -\frac{1}{2D} \ne 0$ for every $D \ne 0$; indeed, the anisotropic MFPT PDE at $x = 0$ reduces to $D\,\Delta T(0) = -1$, precluding $T''(0) = 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2404_00400/PolarRadialMFPT.lean`):
   - `Papers.arxiv_2404_00400.diskExitMFPT_iteratedDeriv_two_zero_ne_zero` ($T'(0) = 0$ and $T''(0) = -(2D)^{-1} \ne 0$ for all $D \ne 0$)
   - `Papers.arxiv_2404_00400.exists_isAnisotropicMFPTSolOn_polarDiffTensor_witness` (concrete 2D disk witness on `EuclideanSpace ℝ (Fin 2)` with $\sigma = 1, \mu = 1/2, R_0 = 1, k = 1$ verifying $T''(0) \ne 0$ alongside global 2D $C^2$ PDE validity at $x = 0$)
   - `Papers.arxiv_2404_00400.exists_not_eq_diskExitMFPT_of_drop_origin_cond` (sharpness witness showing $T'(0^+) = 0$ is necessary even for functions continuous on $[0, 1]$)
4. **Sharp repaired theorems** (`Papers/arxiv_2404_00400/PolarRadialMFPT.lean`):
   - `Papers.arxiv_2404_00400.isAnisotropicMFPTSolOn_diskExitMFPT`: global 2D $C^2$ validity of `diskExitMFPT` on all of $\mathbb{R}^2$ including $x = 0$
   - `Papers.arxiv_2404_00400.eq_diskExitMFPT_of_hasDerivWithinAt_zero`, `Papers.arxiv_2404_00400.eq_diskExitMFPT_of_tendsto_deriv_zero`, and `Papers.arxiv_2404_00400.eq_diskExitMFPT_of_isAnisotropicMFPTSolOn`: uniqueness on the disk for $\alpha \in (-1, 1)$ under the exact condition $T'(0^+) = 0$ (or 2D $C^2$ regularity at $0$) together with $T(R_0) = 0$.

---

### 5. Inverted $\varepsilon^2$ Factor in Parabolic MFPT Rescaling (Section 5.2, line 1081)

1. **Source location (`arXiv:2404.00400`)**:
   - `main.tex`, Section 5.2 (Parabolic Scaling of the Backward Kolmogorov Equation), line 1081 (between the macroscopic MFPT equation at line 1074 and the microscopic MFPT equation at lines 1084–1087).
2. **Mathematical explanation**:
   Under parabolic scaling $\tau = \varepsilon^2 t$ and $\xi = \varepsilon x$ (Section 5.1), a macroscopic survival time $\tau_0(\xi)$ satisfying $-1 = \mathbb{D}(\xi) : \nabla_\xi \otimes \nabla_\xi \tau_0(\xi)$ relates to the microscopic MFPT $T(x)$ via $\tau_0(\varepsilon x) = \varepsilon^2 T(x)$, i.e., $T(x) = \varepsilon^{-2}\tau_0(\varepsilon x)$. Line 1081 prints $T(x) = \varepsilon^2 \tau(\varepsilon x)$. Applying $\mathbb{D}(x) : \nabla_x \otimes \nabla_x$ to $T_{\mathrm{err}}(x) = \varepsilon^2 \tau(\varepsilon x)$ pulls out two additional factors of $\varepsilon$, giving
   $$
   \mathbb{D}(x) : \nabla_x \otimes \nabla_x T_{\mathrm{err}}(x)
   = \varepsilon^4 \bigl(\mathbb{D}(\varepsilon x) : \nabla_\xi \otimes \nabla_\xi \tau(\varepsilon x)\bigr)
   = -\varepsilon^4 \ne -1
   $$
   for every $\varepsilon > 0$ with $\varepsilon \ne 1$ (for instance $-1/16 \ne -1$ at $\varepsilon = 1/2$ for $\tau(\xi) = (1 - \|\xi\|^2)/2$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2404_00400/ParabolicScalingMFPT.lean`):
   - `Papers.arxiv_2404_00400.doubleContractionHessian_erratumScale_eq` ($\mathbb{D}(x) : \nabla^2(\varepsilon^2 \tau(\varepsilon x)) = -\varepsilon^4$)
   - `Papers.arxiv_2404_00400.anisotropicMFPT_erratum_formula_ne_neg_one` (for all $\varepsilon > 0, \varepsilon \ne 1$)
   - `Papers.arxiv_2404_00400.anisotropicMFPT_erratum_witness` (concrete `EuclideanSpace ℝ (Fin 2)` witness at $\varepsilon = 1/2$ yielding $-1/16 \ne -1$)
4. **Sharp repaired theorems** (`Papers/arxiv_2404_00400/ParabolicScalingMFPT.lean`):
   - `Papers.arxiv_2404_00400.parabolicMFPTRescale` (`ε ^ (-2 : ℤ) * τ (ε • x)`), `Papers.arxiv_2404_00400.doubleContractionHessian_parabolicMFPTRescale_eq_neg_one`, and `Papers.arxiv_2404_00400.anisotropicMFPT_microScale_repaired` ($-1 = \mathbb{D}_{\mathrm{micro}}(x) : \nabla_x \otimes \nabla_x T(x)$ for `T = parabolicMFPTRescale ε τ`).

---

### 6. Minor Typographical & Formalization Notes

The following minor typographical slips and convention differences in `main.tex` (`arXiv:2404.00400`) do not affect the mathematical statements and are handled directly in Lean:

1. **Typographical slips**:
   - Line 154: `"For  however a MFPT theory is missing."` (omitted noun phrase *"kinetic transport equations"*).
   - Line 130 caption: `$\Omega\in\mathbb{R}^2$` (intended $\Omega \subset \mathbb{R}^2$).
   - Line 393 (forward transport equation): prints $v \cdot \nabla_{\bar{x}} p$ for $\bar{v} \cdot \nabla_{\bar{x}} p$ (corrected at line 407), and line 422 writes $(x_1, v_1)$ for $(x', v')$ in the Chapman–Kolmogorov integrand.
   - Line 468 (formal adjoint integration by parts): writes $\int_V K(x, v, v') \phi(x, v)\,dv'$ inside the outer $dv$ integral instead of swapping $v \leftrightarrow v'$ to $\int_V K(x, v', v) \phi(x, v')\,dv'$ (proved via Fubini's theorem in `Papers.arxiv_2404_00400.integral_mul_forwardTurnOp_eq`, `Papers.arxiv_2404_00400.integral_integral_mul_forwardTransportGen_eq`, and `Papers.arxiv_2404_00400.integral_Icc_integral_mul_forwardTransportGen_eq` in `TransportMFPT.lean`).
   - Line 666: prints $\Theta(s, v)$ for $\Theta(x, v)$; line 1057 prints $s_2(\xi, v, t)$ and $s_2(\xi, v'\tau)$ for $s_2(\xi, v, \tau)$; line 1100 has an unmatched `)` in $e^{-k(x)\gamma(x)\cdot\theta)}$; line 1583 cites the integro-PDE equation when referring to the parabolic MFPT equation in Appendix A.
2. **Outgoing vs. full-boundary absorbing conditions (Section 2.4 vs. Section 7)**:
   Section 2.4 imposes the Dirichlet condition on all of $\partial\Omega \times V$ so the formal $L^2(\Omega \times V)$ integration by parts has vanishing boundary trace (`integral_integral_mul_forwardTransportGen_eq` on general bounded open domains and `integral_Icc_integral_mul_forwardTransportGen_eq` on boxes in `TransportMFPT.lean`), while Section 7 states the half-space kinetic boundary conditions (`IsAbsorbingVelBC`, `IsReflectingVelBC` in `LinearFeaturesAndDiscretization.lean`).
3. **Velocity shell vs. constant-speed Hausdorff measure (Section 2.2)**:
   For $\sigma_1 < \sigma_2$, the normalization in Section 2.2 integrates over the $n$-dimensional spherical shell with Lebesgue measure ($\omega = \frac{1}{n}(\sigma_2^n - \sigma_1^n)$), whereas at $\sigma_1 = \sigma_2 = \sigma$ the shell has zero $n$-dimensional volume and $V = \sigma \mathbb{S}^{n-1}$ carries $(n-1)$-dimensional Hausdorff surface measure ($\omega = \sigma^{n-1}$). Both regimes are formalized in `TurningDistributions.lean` (`integral_velAnnulus_annulusTurnDensity` and `integral_sphere_scaledTurnDensity`).
