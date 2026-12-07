# Numerical Investigation of Stabilization in the HDG Method for Linear Anisotropic Elasticity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, variational formulation, finite element
discretization, Rankine–Hugoniot Godunov stabilization derivation, and analytical benchmark
identities from `arXiv:2403.02862v2`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record localized discrepancies in the compiled LaTeX source of Ha Pham, Florian
Faucher, and Hélène Barucq, *Numerical investigation of stabilization in the Hybridizable
Discontinuous Galerkin method for linear anisotropic elastic equation* (`arXiv:2403.02862v2`,
2024-03-05). Each item is accompanied by a compiling counterexample on positive-definite elastic
tensors or a conforming 3D mesh and its amended statement in Lean 4 under standard Lean axioms.

### 1. Isotropic Longitudinal Eigenvalue and Benchmark Lamé Modulus

- **Location**: `sections/02-gennotation.tex` (line 372, following `\label{KC_iso}`) and
  `sections/06-numerics_merged.tex` (line 192).
- **Note**: Following the isotropic Kelvin–Christoffel matrix
  $\boldsymbol{\Gamma}_{\mathrm{iso}}(\boldsymbol{\nu}) = \mu\mathbb{Id} + (\lambda + \mu)\boldsymbol{\nu}\otimes\boldsymbol{\nu}$,
  the simple longitudinal eigenvalue on unit normals is printed as $\lambda + \mu = \rho c_{\mathrm{P}}^2$
  rather than $\lambda + 2\mu = \rho c_{\mathrm{P}}^2$. This propagates to `\label{benchmark02}`,
  where $\rho = 1$, $c_{\mathrm{P}} = 2.5 \times 10^{-3}$, $c_{\mathrm{S}} = 10^{-4}$
  ($\mu = 10^{-8}$) is paired with $\lambda = 6.24 \times 10^{-6}$ instead of
  $\lambda = \rho c_{\mathrm{P}}^2 - 2\mu = 6.23 \times 10^{-6}$.
- **Counterexample and formalization**: `kelvinChristoffel_iso_mulVec_parallel`
  ([`KelvinChristoffel.lean`](Papers/arxiv_2403_02862/KelvinChristoffel.lean)) proves the exact eigenvalue $\lambda + 2\mu$;
  `errata1_iso_eigenvalue_and_benchmark_lame` ([`TiltedBenchmarks.lean`](Papers/arxiv_2403_02862/TiltedBenchmarks.lean))
  verifies on positive-definite isotropic elasticity that $\boldsymbol{\Gamma}_{\mathrm{iso}}(\mathbf{e}_1)\mathbf{e}_1 = 3\mathbf{e}_1 \neq 2\mathbf{e}_1$ for $\lambda = \mu = 1$, that the P-planewave
  residual is nonzero at $\lambda = 6.24 \times 10^{-6}$, and that it vanishes identically at
  $\lambda = 6.23 \times 10^{-6}$.

### 2. Transposed Off-Diagonal Entries of the VTI Kelvin–Christoffel Matrix

- **Location**: `sections/02-gennotation.tex` (lines 399–400).
- **Note**: In the displayed upper triangle of $\boldsymbol{\Gamma}_{\mathrm{VTI}}(\boldsymbol{\nu})$,
  the $(1, 2)$ entry is printed as $(C_{13} + C_{44})\nu_y\nu_z$ and the $(2, 3)$ entry as
  $(C_{11} - C_{66})\nu_x\nu_y$. Direct contraction of `\label{vti_stiffness_voigt}` gives the
  swapped positions: $(C_{11} - C_{66})\nu_x\nu_y$ at $(1, 2)$ and $(C_{13} + C_{44})\nu_y\nu_z$
  at $(2, 3)$.
- **Counterexample and formalization**: `kelvinChristoffel_vti`
  ([`KelvinChristoffel.lean`](Papers/arxiv_2403_02862/KelvinChristoffel.lean)) proves the exact matrix entries, and
  `errata2_vti_kelvinChristoffel_offdiag` ([`TiltedBenchmarks.lean`](Papers/arxiv_2403_02862/TiltedBenchmarks.lean))
  exhibits a strict inequality on the positive-definite VTI tensor `vtiObliqueStiffnessTensor` at
  unit normal $\boldsymbol{\nu} = (3/13, 4/13, 12/13)^t$.

### 3. Dirichlet Edge-Block Matrix and Source Conjugation in HDG Discretization

- **Location**: `sections/04-discretization.tex` (line 292 in `\label{matbbL_u}` and line 308 in
  the Dirichlet edge source block).
- **Note**: For a Dirichlet face $\mathsf{F}^{(e,\ell)} \in \Sigma_{\mathrm{D}}$, the weak
  Dirichlet equation `\label{homDirc_cond}` ($\int_{\mathsf{F}} (\boldsymbol{\lambda}_h - \boldsymbol{\mathsf{g}}^{\mathrm{D}}) \cdot \overline{\boldsymbol{\xi}}\,\mathrm{d}s_{\mathbf{x}} = 0$)
  yields $[\mathbb{L}^{(e,\ell)}_{IJ}]_{ij} = \delta_{IJ}\int_{\mathsf{F}^{(e,\ell)}} \overline{\xi^{(e,\ell)}_i}\xi^{(e,\ell)}_j\,\mathrm{d}s_{\mathbf{x}}$
  and $[\boldsymbol{\mathfrak{s}}^{(e,\ell)}_I]_i = \int_{\mathsf{F}^{(e,\ell)}} \mathsf{g}^{\mathrm{D}}_I \overline{\xi^{(e,\ell)}_i}\,\mathrm{d}s_{\mathbf{x}}$.
  The displayed formulas omit the Kronecker delta $\delta_{IJ}$ in `\label{matbbL_u}` (making all
  nine directional blocks identical and hence $\mathbb{L}^{(e,\ell)}$ singular) and conjugate
  $\mathsf{g}^{\mathrm{D}}_I$ rather than the test basis function $\xi^{(e,\ell)}_i$ in the source
  block (also printing index $j$ in place of $i$).
- **Counterexample and formalization**: `HDGBasisData.hdgEdgeMatLBlock`, `HDGBasisData.hdgEdgeSourceBlock`,
  and `HDGBasisData.hdgEdgeProblem_iff_weakGlobal` ([`HDGCondensation.lean`](Papers/arxiv_2403_02862/HDGCondensation.lean))
  establish exact variational equivalence with the repaired blocks, and
  `errata3_dirichlet_edge_blocks_counterexample` ([`HDGCondensation.lean`](Papers/arxiv_2403_02862/HDGCondensation.lean))
  proves on the conforming 3D mesh `twoBoxMesh` with $P^0$ basis and purely imaginary Dirichlet
  datum $\boldsymbol{\mathsf{g}}^{\mathrm{D}} = (\mathrm{i}, 0, 0)^t$ that the un-delta'd block is
  singular and both printed formulas disagree with the exact trace.

### 4. Stationary Rankine–Hugoniot Sign Convention and Strain-Flux Velocity Deduction

- **Location**: `sections/05-godunov_flux.tex` (lines 330–332, line 361 `\label{ran_hug_jump_ani_strain_s0}`,
  and lines 376–384 `\label{inte_eq_ani}`).
- **Note**: First, defining $\mathfrak{B}(\boldsymbol{\nu})^{\pm}$ with opposite outward
  normals $\boldsymbol{\nu}^+ = -\boldsymbol{\nu}^-$ turns the stationary jump equality
  $\mathfrak{B}(\boldsymbol{\nu})^-\mathbf{q}^{\star-} = \mathfrak{B}(\boldsymbol{\nu})^+\mathbf{q}^{\star+}$
  into $\mathbf{v}^{\star-} = -\mathbf{v}^{\star+}$ rather than $\mathbf{v}^{\star-} = \mathbf{v}^{\star+}$;
  the consistent conservation law is $\mathfrak{B}(\boldsymbol{\nu}^-)\mathbf{q}^{\star-} + \mathfrak{B}(\boldsymbol{\nu}^+)\mathbf{q}^{\star+} = 0$
  (equivalently equality using the single oriented normal $\boldsymbol{\nu} = \boldsymbol{\nu}^-$
  on both sides). Second, the first three strain-flux rows alone ($\nu_I v_I^{\star-} = \nu_I v_I^{\star+}$,
  $I = x, y, z$) do not imply $\mathbf{v}^{\star-} = \mathbf{v}^{\star+}$ when any $\nu_I = 0$;
  all six strain-flux rows $\mathbb{A}^t(\boldsymbol{\nu})\mathbf{v}^{\star-} = \mathbb{A}^t(\boldsymbol{\nu})\mathbf{v}^{\star+}$
  are required.
- **Counterexample and formalization**: `rankineHugoniot_stationary_iff` and
  `rankineHugoniot_outward_sum_iff` ([`GodunovFluxSpectrum.lean`](Papers/arxiv_2403_02862/GodunovFluxSpectrum.lean)) prove
  the repaired equivalences, while `rankineHugoniot_opposite_normals_flips_velocity` and
  `inte_eq_ani_first_three_counterexample` ([`GodunovFluxSpectrum.lean`](Papers/arxiv_2403_02862/GodunovFluxSpectrum.lean))
  verify the sign flip and the axis-aligned counterexample $\boldsymbol{\nu} = (1, 0, 0)^t$,
  $\mathbf{v}^{\star-} = (0, 1, 0)^t$, $\mathbf{v}^{\star+} = (0, 0, 0)^t$.

### 5. Wave-Speed Ordering Sign and Right-Cell Positive-Speed Rankine–Hugoniot Jumps

- **Location**: `sections/05-godunov_flux.tex` (line 195 `\label{3s::asump_rep}` and lines 363–367
  `\label{ran_hug_jump_ani_strain}`).
- **Note**: In `\label{3s::asump_rep}`, the distinct squared-speed assumption is printed
  with ascending inequalities $\rho c_{q\mathrm{P}}^2 < \rho c_{q\mathrm{S}1}^2 < \rho c_{q\mathrm{S}2}^2$,
  reversing the descending convention $\rho c_{q\mathrm{P}}^2 > \rho c_{q\mathrm{S}1}^2 > \rho c_{q\mathrm{S}2}^2$
  used in `\label{HDGGodflux}` (`04-discretization.tex:391`) and `\label{EVfrakB_ani}`
  (`05-godunov_flux.tex:200`). Furthermore, the last three equations of
  `\label{ran_hug_jump_ani_strain}` repeat $c_{q\mathrm{S}1}^+$ twice (omitting $c_{q\mathrm{S}2}^+$)
  and print $c_{q\mathrm{S}}^+$ in place of $c_{q\mathrm{P}}^+$, so the right-cell jump equations
  fail to span the three positive-speed eigenspaces.
- **Counterexample and formalization**: `rh_right_jumps_traction_jump`
  ([`TiltedBenchmarks.lean`](Papers/arxiv_2403_02862/TiltedBenchmarks.lean)) derives the right-cell Godunov traction jump
  from the repaired distinct positive speeds $(c_{q\mathrm{S}2}^+, c_{q\mathrm{S}1}^+, c_{q\mathrm{P}}^+)$,
  and `errata5_rh_positive_jumps_counterexample` ([`TiltedBenchmarks.lean`](Papers/arxiv_2403_02862/TiltedBenchmarks.lean))
  verifies on `vtiObliqueStiffnessTensor` at `vtiObliqueDir` that
  $\rho c_{q\mathrm{S}2}^2 < \rho c_{q\mathrm{S}1}^2 < \rho c_{q\mathrm{P}}^2$ and that the
  repeated-$c_{q\mathrm{S}1}^+$ jump system admits no intermediate states $(\mathbf{q}^{b+}, \mathbf{q}^{a+})$
  for a $+c_{q\mathrm{S}2}$ eigenstate (or superposition with $+c_{q\mathrm{P}}$ for any third
  scalar speed).

### 6. Meridian VTI $\mathrm{qP}$ Polarization Radicands and Normalization Denominator

- **Location**: `sections/06-numerics_merged.tex` (lines 491–498).
- **Note**: For a meridian direction $\mathbf{d} = (d_x, 0, d_z)$ with
  $(C_{13} + C_{55}) d_x d_z > 0$, the largest Kelvin–Christoffel eigenvalue satisfies
  $\rho c_{\mathrm{qP}}^2 > A := C_{11} d_x^2 + C_{55} d_z^2$ and
  $\rho c_{\mathrm{qP}}^2 > D := C_{55} d_x^2 + C_{33} d_z^2$. Consequently, the printed numerator
  radicands $D - \rho c_{\mathrm{qP}}^2$ and $A - \rho c_{\mathrm{qP}}^2$ are strictly negative,
  and the printed denominator radicand $(A + D) - 2\rho c_{\mathrm{qP}}$ both reverses the sign and
  omits the square on $c_{\mathrm{qP}}$. The unit eigenvector solving the VTI elastodynamic system
  uses radicands $\rho c_{\mathrm{qP}}^2 - D$, $\rho c_{\mathrm{qP}}^2 - A$, and
  $2\rho c_{\mathrm{qP}}^2 - (A + D)$.
- **Counterexample and formalization**: `vtiQPPol` and `elastodynamicResidual_vti_qP`
  ([`AnisotropicDispersion.lean`](Papers/arxiv_2403_02862/AnisotropicDispersion.lean)) prove unit length, the exact
  $\boldsymbol{\Gamma}_{\mathrm{VTI}}(\mathbf{d})$ eigenpair, and zero PDE residual;
  `errata4_vti_qP_polarization_repair` ([`TiltedBenchmarks.lean`](Papers/arxiv_2403_02862/TiltedBenchmarks.lean)) proves
  strict negativity of the printed numerator radicands and inequality of the printed denominator
  radicand on `vtiObliqueStiffnessTensor` at `vtiObliqueDir`.

## Source & Attribution

- **Title**: *Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method for linear anisotropic elastic equation*
- **Author(s)**: Ha Pham, Florian Faucher, Hélène Barucq
- **Copyright**: Copyright © 2024 Ha Pham, Florian Faucher, Hélène Barucq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02862 (`arXiv:2403.02862v2`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic identities, spectral decompositions, variational
equivalences, static condensation reductions, analytical plane-wave solutions, dispersion
relations, absorbing boundary operators, and scaling laws in the compiled source of
`arXiv:2403.02862v2` are formalized inside `namespace Papers.arxiv_2403_02862` under standard
Lean axioms (with zero extra axioms or external assumptions). The empirical floating-point
convergence plots and large-scale 2D/3D `hawen` finite element simulations reported in Section 6
are computational experiments outside the scope of deductive proof; their underlying analytical
reference solutions, stabilization formulas, error metrics, and scaling equivalences are proved.

All shared elasticity carriers (`Elasticity.SymmMatrix3`, `Elasticity.FourthOrderTensor`,
`Elasticity.IsHookeTensor`, `Elasticity.voigtIdx`, `Elasticity.isotropicElasticity`,
`Elasticity.rotateFourthOrderTensor`), multivariate polynomial spaces
(`MvPolynomial.restrictTotalDegree`, `TauCeti.finrank_restrictTotalDegree`), Bochner integration,
and the divergence theorem (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`)
are reused directly from `Mathlib`, `TauCeti`, and `PaperLib`.

## Module Map

| Module | Sections (`arXiv:2403.02862v2`) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2403_02862.lean`](Papers/arxiv_2403_02862/) | All | Top-level export of all 10 formalization modules |
| [`VoigtElasticity.lean`](Papers/arxiv_2403_02862/VoigtElasticity.lean) | §§2.1–2.3 | Symmetric $3 \times 3$ matrices, $\mathcal{S}_4$ elasticity tensors, Voigt identification, double-dagger scaling, stiffness–compliance inversion |
| [`KelvinChristoffel.lean`](Papers/arxiv_2403_02862/KelvinChristoffel.lean) | §§2.4–2.5 | Kelvin–Christoffel matrix $\boldsymbol{\Gamma}(\boldsymbol{\nu})$, Voigt factorization, positive definiteness, isotropic and VTI tensors |
| [`HDGFormulation.lean`](Papers/arxiv_2403_02862/HDGFormulation.lean) | §§3.1–3.2 | Continuous first-order systems, conforming 3D `MeshSkeleton`, broken polynomial spaces, numerical traction, weak HDG consistency, concrete `twoBoxMesh` |
| [`HDGDiscretization.lean`](Papers/arxiv_2403_02862/HDGDiscretization.lean) | §3.3 | Voigt assembly identities, `HDGBasisData`, restriction matrix $\mathcal{R}_e$, local matrix–variational equivalence |
| [`HDGCondensation.lean`](Papers/arxiv_2403_02862/HDGCondensation.lean) | §3.3 | Global edge assembly, Dirichlet edge-block repair and counterexample, static condensation (Schur complement), unique solvability on `twoBoxMesh` |
| [`GodunovFluxSpectrum.lean`](Papers/arxiv_2403_02862/GodunovFluxSpectrum.lean) | §§5.1–5.2 | First-order flux operator $\mathfrak{B}(\boldsymbol{\nu})$, complete 9-vector eigenbasis for anisotropic and isotropic media, stationary interface jump |
| [`GodunovStabilization.lean`](Papers/arxiv_2403_02862/GodunovStabilization.lean) | §§3.4, 5.2 | Rankine–Hugoniot elimination (Steps 1a–2b), $M_{\mathrm{Gani}}$, $M_{\mathrm{Giso}}$, positive definiteness, coalescence, time-harmonic dissipativity |
| [`PlaneWaves.lean`](Papers/arxiv_2403_02862/PlaneWaves.lean) | §§1, 6 | Identity, Kelvin–Christoffel, and Godunov stabilization families; analytical isotropic and anisotropic plane waves; impedance matching |
| [`AnisotropicDispersion.lean`](Papers/arxiv_2403_02862/AnisotropicDispersion.lean) | §6 | Relative error metrics (2D/3D), wavelength and PDE scaling, 3D VTI characteristic polynomial, $\mathrm{qP}$/$\mathrm{sH}$ plane waves, Thomsen VTI parametrization |
| [`TiltedBenchmarks.lean`](Papers/arxiv_2403_02862/TiltedBenchmarks.lean) | §§2, 5, 6 | Rotated TTI stiffness covariance, isotropic absorbing boundary condition, right-cell Rankine–Hugoniot jumps, oblique three-speed VTI witness, formalization notes counterexamples |
