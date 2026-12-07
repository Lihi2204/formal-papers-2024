# Formalization of `arXiv:2404.03990v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Rainey Lyons, Grigor Nika, and Adrian Muntean,  
> *A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation*,  
> `arXiv:2404.03990v1` (compiled TeX source: `nonlocal_CHv2.tex`).

All declarations live in `namespace Papers.arxiv_2404_03990` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source: `nonlocal_CHv2.tex` (`arXiv:2404.03990v1`, 2024-04-05).

### 1. Missing Discrete Kernel Mass Normalization $[J_h \star 1] \le 1$ in Theorem 3.2

- **Location**: `nonlocal_CHv2.tex`, Section 3.4, Theorem 3.2, and Section 3.2, Eq. (15).
- **Issue**: Theorem 3.2 states that for any $\Delta t, h > 0$,
  $$\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k) - \hat{\mathcal{E}}_h(\rho^k, \rho^{k-1}) \le \|\rho^{k+1} - \rho^k\|_{\ell^2}^2,$$
  without explicitly assuming the discrete kernel mass bound $[J_h \star 1] := h^2 \sum_{n,m=0}^{N-1} J_{n,m} \le 1$. In the proof, Eq. (15) yields
  $$-\langle J \star (\rho^k - \rho^{k-1}), \rho^k - \rho^{k-1} \rangle_h \le [J_h \star 1]\,\|\rho^k - \rho^{k-1}\|_{\ell^2}^2,$$
  which cancels $-\|\rho^k - \rho^{k-1}\|_{\ell^2}^2$ if and only if $[J_h \star 1] \le 1$ (since $J_{n,m}$ is an arbitrary discrete grid kernel whose Riemann sum $h^2 \sum_{n,m} J_{n,m}$ is not automatically bounded by $1$ unless normalized, e.g. by cell-averaging).
- **Resolution in Formalization**:
  1. `IsSchemeStep.pseudoEnergy_sub_le_sharp` (`Papers/arxiv_2404_03990/EnergyStability.lean`) proves the exact unnormalized sharp bound
     $$\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k) - \hat{\mathcal{E}}_h(\rho^k, \rho^{k-1}) \le \|\rho^{k+1} - \rho^k\|_{\ell^2}^2 - \bigl(1 - [J_h \star 1]\bigr)\|\rho^k - \rho^{k-1}\|_{\ell^2}^2$$
     for any nonnegative symmetric discrete kernel $J$.
  2. `IsSchemeStep.pseudoEnergy_sub_le_on` and `IsSchemeStep.pseudoEnergy_sub_le` assume `discreteKernelMass h J ≤ 1` (`[J_h \star 1] ≤ 1`) to recover the exact paper inequality.
  3. `discreteKernelMass_cellAvgPeriodicKernel` (`Papers/arxiv_2404_03990/PeriodicKernel.lean`) and `IsSchemeStep.pseudoEnergy_sub_le_of_cellAvg` (`Papers/arxiv_2404_03990/EnergyStability.lean`) prove that cell-averaging any continuum interaction kernel satisfying `(J1)-(J3)` over control volumes $\Lambda_{i,j}$ automatically gives $[J_h \star 1] = 1$, whereas `exists_pointSample_kernelMass_gt_one` (`Papers/arxiv_2404_03990/SolvabilityAndBenchmarks.lean`) constructs a concrete `(J1)-(J3)` radial unit-mass kernel on $\mathbb{R}^2$ whose $2 \times 2$ ($N = 2, h = 1$) point-sampled discretization has $[J_{\mathrm{pt}} \star 1] > 1$, and `exists_pointSample_theorem32_counterexample` (`Papers/arxiv_2404_03990/SolvabilityAndBenchmarks.lean`) constructs a concrete `(J1)-(J3)` radial unit-mass kernel on $\mathbb{R}^2$ whose $4 \times 4$ ($N = 4, h = 1/2$) point-sampled discretization strictly violates Theorem 3.2's inequality along a bound-preserving two-step Ginzburg--Landau scheme trajectory.

### 2. Sign Requirement $\beta \ge 0$ in Theorems 3.1, 3.2, and 3.3

- **Location**: `nonlocal_CHv2.tex`, Section 3.3, Eq. (17), and Section 3.4, Theorems 3.1--3.3.
- **Issue**: The proof of Theorem 3.1 states *"Recalling the mobility $M(x,y) = \beta [1+x]^+ [1-y]^+$, we see that $M$ returns only nonnegative values"*, which implicitly relies on $\beta \ge 0$ (stated physically as $\beta > 0$ in Section 1 and $\beta = 5$ in Section 4, though omitted from the local quantifier *"For any $\Delta t, h > 0$"* in Theorems 3.1--3.3).
- **Resolution in Formalization**: Theorems 3.1, 3.2, and 3.3 include the explicit physical hypothesis `(hβ : 0 ≤ β)`.

### 3. Ternary-to-Binary Reduction Parameter Scaling ($\beta / 2$ vs. $\beta$ at $\phi = 1$)

- **Location**: `nonlocal_CHv2.tex`, Section 1 (unnumbered ternary free-energy density $g(m, \phi)$ and $\phi \equiv 1$ reduction) vs. Section 2, Eq. (9).
- **Issue**: Substituting $\phi = 1$ directly into the unnumbered ternary free-energy density $g(m, \phi)$ of Section 1 yields
  $$g(\rho, 1) = 1 - \rho^2 + \beta^{-1}\Bigl(\tfrac{1 + \rho}{2}\log(1 + \rho) + \tfrac{1 - \rho}{2}\log(1 - \rho) - \log 2\Bigr),$$
  which matches the binary Flory--Huggins potential $f(\rho)$ of Eq. (9) when the ternary inverse temperature is $\beta_{\mathrm{ternary}} = \beta_{\mathrm{binary}} / 2$ (equivalently $f(\rho) = 2 g(\rho, 1) - 1 + \rho^2$ at the same $\beta$).
- **Resolution in Formalization**: Both exact identities are formalized explicitly in `Papers/arxiv_2404_03990/ContinuousModel.lean` as `marraFreeEnergyDensity_half_one` and `floryHugginsPotential_eq_two_mul_marraFreeEnergyDensity_one`.

## Source & Attribution

- **Title**: *A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation*
- **Author(s)**: Rainey Lyons, Grigor Nika, Adrian Muntean
- **Copyright**: Copyright © 2024 Rainey Lyons, Grigor Nika, Adrian Muntean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03990 (`arXiv:2404.03990v1`, 2024-04-05); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_03990/ContinuousModel.lean` | Sections 1--2 | Blume--Capel Hamiltonian, Kac interaction rescaling, Marra--Mourragui ternary mobility and $\phi = 1$ binary reduction, degenerate mobility $\beta(1 - \rho^2)$, Flory--Huggins & Ginzburg--Landau local potentials and convex splittings (`f = f_c - f_e`). |
| `Papers/arxiv_2404_03990/NonlocalEnergy.lean` | Section 2 | Interaction kernel axioms `IsInteractionKernel` `(J1)-(J3)`, explicit $C^2$ radial unit-mass witness `stdRadialKernel2D`, continuous nonlocal free energy $\mathcal{E}(\rho)$, quadratic expansion identity, and Gâteaux chemical potential $w = f'(\rho) + 2\rho - 2 J * \rho$. |
| `Papers/arxiv_2404_03990/PeriodicGrid.lean` | Sections 3.1--3.2 | Periodic 2D torus grid `Grid2D N := ZMod N × ZMod N`, doubly $N$-periodic integer lattice equivalence, control volumes $\Lambda_{i,j}$, cell-average initial data, discrete inner product $\langle \cdot, \cdot \rangle_h$ and $\ell^2$ norm, circular convolution $\star$, self-adjointness, and bilinear convolution bounds. |
| `Papers/arxiv_2404_03990/PeriodicKernel.lean` | Section 3.2 | Nine-tile periodic summation `torusPeriodize`, cell-averaged and point-sampled discrete interaction kernels, reflection symmetry `IsSymmetricKernel`, and unit discrete mass $[J_h \star 1] = 1$ for cell-averaged kernels. |
| `Papers/arxiv_2404_03990/DiscreteScheme.lean` | Sections 3.3--3.4 | Split mobility $M(x, y) = \beta [1 + x]^+ [1 - y]^+$, upwind numerical fluxes, fully discrete implicit scheme `IsSchemeStep`, discrete free energy $\mathcal{E}_h$, pseudo-energy $\hat{\mathcal{E}}_h$, and **Theorem 3.1** (mass conservation and $|\rho_{i,j}^k| \le 1$ bound preservation). |
| `Papers/arxiv_2404_03990/EnergyStability.lean` | Section 3.4 & Remark 3.1 | Chemical-potential inner-product dissipation $\langle \rho^{k+1} - \rho^k, w^{k+1} \rangle_h \le 0$, **Theorem 3.2** (discrete pseudo-energy stability on convex intervals and globally on $\mathbb{R}$), and **Remark 3.1 / Theorem 3.3** (semi-discrete free-energy dissipation $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_h(t) \le 0$). |
| `Papers/arxiv_2404_03990/SolvabilityAndBenchmarks.lean` | Sections 3.3--4 | Unconditional Brouwer fixed-point existence of bound-preserving implicit scheme steps and global trajectories on $[-1, 1]^{\mathrm{Grid2D}\ N}$, Section 4 simulation parameters ($N = 2^7$, $\beta = 5$, $\Delta t = 10^{-2}$) and well-mixed equilibrium properties, and the point-sampled kernel mass and Theorem 3.2 counterexamples. |

## Theorem & Equation Correspondence

- **Microscopic & Continuum Foundations (Sections 1--2)**:
  - `blumeCapelHamiltonian`, `kacPotential`, `integral_kacPotential` (Eqs. (3)--(4))
  - `marraMobility`, `marraMobility_one`, `degenerateMobility`, `marraFreeEnergyDensity_half_one` (Eq. (2), Section 1 unnumbered ternary density, and Section 2)
  - `floryHugginsPotential`, `floryHugginsPotential_eq_sub`, `strictConvexOn_floryHugginsConvex`, `convexOn_floryHugginsConcavePart` (Eq. (9))
  - `ginzburgLandauPotential`, `ginzburgLandauPotential_eq_sub`, `convexOn_ginzburgLandauConvex`, `convexOn_ginzburgLandauConcavePart` (Eq. (10))
  - `IsInteractionKernel`, `isInteractionKernel_stdRadialKernel2D` (kernel assumptions `(J1)-(J3)`)
  - `nonlocalFreeEnergy`, `nonlocalFreeEnergy_eq_sub_conv`, `hasDerivAt_nonlocalFreeEnergy` (Eqs. (8), (11), (12))
- **Spatial Discretization & Circular Convolution (Sections 3.1--3.2)**:
  - `Grid2D`, `IsPeriodic2D`, `periodic2DEquivGrid`, `meshCell`, `cellAverageInit`, `abs_cellAverageInit_le_one`, `mul_sum_cellAverageInit_eq_setIntegral`
  - `discreteInner`, `discreteL2Norm`, `circConv`, `discreteInner_circConv_comm`, `abs_discreteInner_circConv_le` (Eqs. (13)--(15))
  - `cellAvgPeriodicKernel`, `pointSamplePeriodicKernel`, `isSymmetricKernel_cellAvgPeriodicKernel`, `discreteKernelMass_cellAvgPeriodicKernel`
- **Main Numerical Analysis Results (Sections 3.3--3.4)**:
  - `splitMobility`, `upwindFlux`, `fluxDiv`, `IsSchemeStep`, `IsSchemeTrajectory` (Eqs. (16)--(17))
  - **Theorem 3.1**: `IsSchemeStep.sum_eq`, `IsSchemeStep.abs_le_one`, `IsSchemeStep.mass_and_bound_preservation`, `IsSchemeTrajectory.sum_eq`, `IsSchemeTrajectory.abs_le_one`
  - **Theorem 3.2**: `IsSchemeStep.discreteInner_sub_chemPot_nonpos` (Eq. (20)), `IsSchemeStep.pseudoEnergy_sub_le_sharp`, `IsSchemeStep.pseudoEnergy_sub_le_on`, `IsSchemeStep.pseudoEnergy_sub_le`, `IsSchemeStep.pseudoEnergy_sub_le_of_cellAvg` (Eqs. (18)--(19))
  - **Remark 3.1 / Theorem 3.3**: `semiDiscreteFreeEnergy`, `semiDiscrete_hasDerivAt_freeEnergy`, `semiDiscrete_deriv_freeEnergy_nonpos`
- **Nonlinear Solvability & Benchmarks (Sections 3.3--4)**:
  - `exists_schemeStep_of_continuous`, `exists_schemeTrajectory_of_continuous`, `exists_ginzburgLandau_schemeStep`, `exists_ginzburgLandau_schemeTrajectory`
  - `benchmarkGridN`, `benchmarkBeta`, `benchmarkDt`, `wellMixed_floryHuggins_schemeStep`, `wellMixed_ginzburgLandau_schemeStep`, `discreteFreeEnergy_ginzburgLandau_wellMixed`
  - `exists_pointSample_kernelMass_gt_one`, `exists_pointSample_theorem32_counterexample`
