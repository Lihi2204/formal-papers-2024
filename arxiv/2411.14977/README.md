# A $p$-Multigrid Accelerated Nodal Spectral Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water Waves

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *A $p$-Multigrid Accelerated Nodal Spectral Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water Waves*
- **Authors**: Anders Melander, Wojciech Laskowski, Spencer J. Sherwin, and Allan P. Engsig-Karup
- **Preprint**: `arXiv:2411.14977v1` (2024-11-22), <https://arxiv.org/abs/2411.14977>

## Scope

All declarations in this formalization live inside `namespace Papers.arxiv_2411_14977` and are
proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The formalization covers the mathematical definitions, coordinate transformations, operator
pullbacks, dynamic-pressure $\sigma$-momentum equivalence, Arbitrary Lagrangian–Eulerian (ALE)
equivalence, low-storage explicit Runge–Kutta (`LSERK`) time integration, mixed-stage
dynamic-pressure Poisson boundary-value problem, single- and mixed-stage weak formulations, global
matrix assembly, outward-normal transformations, 2D nodal spectral element operators, exponential
spectral filtering, geometric $p$-multigrid coarsening/transfer/smoothing operators, preconditioned
defect-correction (`PDC`) and `GMRES` convergence bounds, and analytical wave-tank formulas
(Battjes breaking steepness limit, linear Airy progressive waves, submerged-bar parameters, $O(n)$
V-cycle work complexity, and $C^1$/$C^4$ relaxation-zone weights).

Numerical experiments in Section 6 that depend on external streamfunction wave solvers (Rienecker
& Fenton, 1981) or empirical MATLAB R2021a wall-clock timing and iteration counts (Table 1 and
Figures 2, 4, and 5) are outside formal proof scope.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
| --- | --- | --- |
| Package overview | `Papers/arxiv_2411_14977/Umbrella.lean` | Package overview, module imports, and attribution |
| Section 2 (Subsections 2.1–2.2) | `Papers/arxiv_2411_14977/GoverningEquations.lean` | 2D free-surface incompressible Navier-Stokes equations (`Eqs. 1–5`), kinematic/slip/pressure boundary conditions, hydrostatic-dynamic pressure splitting, and intended-domain witnesses |
| Section 2 (Subsection 2.2) & Section 3.1 | `Papers/arxiv_2411_14977/SigmaTransform.lean` | Vertical $\sigma$-coordinate diffeomorphism (`Eqs. 6–8`), inverse, Jacobians, metric derivatives (`Eq. 15`), pullback laws for gradient/divergence/convective/Laplacian operators, and two-stage $\sigma$-Laplacian (`Eq. 32`) |
| Section 2 (Subsections 2.2–2.3) & Section 3.1 | `Papers/arxiv_2411_14977/AleEquivalence.lean` | Dynamic-pressure $\sigma$-momentum equivalence (`Eqs. 11b–c, 13b`), Arbitrary Lagrangian–Eulerian (ALE) forward/inverse/$\sigma$ formulations and equivalence (`Eqs. 17–25`), and counterexample witnesses for Formalization notes 1–3 (`Eqs. 11c, 13b, 32`) |
| Section 3 & Section 4 (Subsections 4.1–4.2, 4.5) | `Papers/arxiv_2411_14977/TemporalAndWeakForm.lean` | $s$-stage `LSERK` recurrence (`Eq. 27`), Carpenter–Kennedy `RK54` consistency bounds, mixed-stage dynamic-pressure Poisson BVP equivalence (`Eqs. 28–35`), weak kinematic free-surface and single/mixed-stage $\sigma$-Laplacian identities (`Eqs. 36–44`), global finite-element assembly (`Eq. 51`), and outward-normal transformations (`Eqs. 65–69`) |
| Section 4 (Subsection 4.3) | `Papers/arxiv_2411_14977/SpectralElement2D.lean` | Orthonormal Legendre polynomials and Bonnet recurrence (`Eqs. 52–54`), symmetric Gauss–Lobatto–Legendre quadrature, modal/nodal Vandermonde matrices (`Eqs. 55–57`), Lagrange basis derivatives (`Eq. 58`), and reference/element mass, advection, and stiffness matrices (`Eqs. 59–61`) |
| Section 4 (Subsection 4.4) | `Papers/arxiv_2411_14977/SpectralFiltering.lean` | 1D and 2D exponential cutoff spectral filters (`Eqs. 62–64`) and counterexample witnesses for Subsections 4.3–4.4 |
| Section 5 (Subsections 5.1–5.4) | `Papers/arxiv_2411_14977/PMultigrid.lean` | Polynomial coarsening and 2D semi-coarsening hierarchies (`Eq. 70`), modal-nodal prolongation and transpose restriction (`Eqs. 71–76`), two-grid Galerkin V-cycle energy contraction, weighted additive Schwarz smoothing (`Eqs. 77–79`), and `PDC` (`Eq. 80`) / `GMRES` convergence and residual optimality |
| Section 6 & Appendix A | `Papers/arxiv_2411_14977/WaveBenchmarks.lean` | Battjes wave-steepness limit (`Eq. 82`), exact linear Airy progressive-wave solutions, submerged-bar benchmark parameters, $O(n)$ V-cycle work complexity across mesh and polynomial-order refinements, and $C^1$/$C^4$ relaxation-zone weight functions (`Appendix A`) |

See `## Formalization Notes` for compiled-source formula discrepancies identified and
repaired during formalization.

## Formalization Notes

All citations below refer to the compiled LaTeX source `sn-article.tex` of `arXiv:2411.14977v1`
(Anders Melander, Wojciech Laskowski, Spencer J. Sherwin, and Allan P. Engsig-Karup,
*A $p$-Multigrid Accelerated Nodal Spectral Element Method for Free-Surface Incompressible
Navier-Stokes Model of Nonlinear Water Waves*, 2024-11-22).

---

### 1. Double-counted gravitational acceleration in the component vertical $\sigma$-momentum equation

- **Source location**: Section 2.2, Eq. (11c) (`sn-article.tex`, lines 219–220).
- **Note**: Substituting $p = p_S + p_D$ with $p_S = \rho g (\eta - z)$ (where $g = g_z > 0$
  and $\mathbf{g} = (0, -g_z)^T$) yields $-\frac{1}{\rho}\partial_z p_S = +g_z$, which cancels the
  vertical gravitational body force $-g_z$. Retaining $-g_z$ alongside the dynamic pressure term in
  Eq. (11c) double-counts gravity, so a quiescent hydrostatic fluid ($\mathbf{u} = \mathbf{0}$,
  $\eta = 0$, $p_D = 0$, $p_S = -\rho g_z z$) fails to satisfy Eq. (11c) whenever $g_z \neq 0$.
- **Lean witness**: `Papers.arxiv_2411_14977.erratum_eq11c_fails_on_hydrostatic_witness`
  in `Papers/arxiv_2411_14977/AleEquivalence.lean`.
- **Formalized statement**: Omit the cancelled $-g_z$ term in the dynamic-pressure vertical momentum
  equation (`IsSigmaMomentumDynamic` in `Papers/arxiv_2411_14977/AleEquivalence.lean`), which is
  proved equivalent to the physical momentum equation in
  `isMomentumINSE2D_iff_isSigmaMomentumDynamic`.

---

### 2. Unmetriced $\hat{\nabla}_\sigma p_S$ in the vector $\sigma$-momentum equation

- **Source location**: Section 2.2, Eq. (13b) (`sn-article.tex`, line 236); the same notation recurs in Section 3 (`sn-article.tex`, lines 327, 343, 370) and Section 4.2 (`sn-article.tex`, line 419).
- **Note**: Eq. (13b) writes $-\frac{1}{\rho}(\nabla_\sigma p_D + \hat{\nabla}_\sigma p_S) + \mathbf{g}$
  using the unmetriced reference gradient $\hat{\nabla}_\sigma = (\partial_{x^*}, \partial_\sigma)^T$
  rather than the metric-transformed spatial gradient $\nabla_\sigma = (\partial_{x^*} + \sigma_x \partial_\sigma, \sigma_z \partial_\sigma)^T$.
  Because $p_S(x^*, \sigma, t) = \rho g d(x^*, t)(1 - \sigma)$, one has
  $\hat{\nabla}_\sigma p_S = (\rho g (1 - \sigma)\,\partial_{x^*} d, -\rho g d)^T = (\rho g (1 - \sigma)(\partial_{x^*}\eta + h'(x^*)), -\rho g d)^T$,
  whose vertical component fails to cancel $\mathbf{g} = (0, -g)^T$ whenever $d \neq 1$ and whose
  horizontal component differs from the true horizontal hydrostatic gradient $\rho g\,\partial_{x^*}\eta$
  by $\rho g\bigl((1 - \sigma)h'(x^*) - \sigma\,\partial_{x^*}\eta\bigr)$ (introducing a spurious
  bathymetry term when $h'(x^*) \neq 0$ and $\sigma \neq 1$, and mis-scaling
  $\rho g\,\partial_{x^*}\eta$ even on flat beds $h' = 0$ whenever $\sigma \neq 0$ and
  $\partial_{x^*}\eta \neq 0$). (In Eq. (28), `sn-article.tex`, line 327, the convective
  term is also printed as $\mathbf{u}_\sigma \cdot \nabla \mathbf{u}$ rather than
  $\mathbf{u}_\sigma \cdot \hat{\nabla}_\sigma \mathbf{u}$ as in Eqs. (13b), (31), (35), and (42).)
- **Lean witness**: `Papers.arxiv_2411_14977.erratum_eq13b_fails_on_hydrostatic_witness`
  in `Papers/arxiv_2411_14977/AleEquivalence.lean`.
- **Formalized statement**: Replace $\hat{\nabla}_\sigma p_S$ with $\nabla_\sigma p_S$ and interpret
  Eq. (28)'s convective term as $\mathbf{u}_\sigma \cdot \hat{\nabla}_\sigma \mathbf{u}$ (as in
  `IsAleSigmaMomentum` and `IsSigmaMomentumDynamic` in
  `Papers/arxiv_2411_14977/AleEquivalence.lean`, and in `sigmaMomentumRhs`,
  `IsMixedStagePoissonEq`, and `IsMixedStagePoissonNeumannBC` in
  `Papers/arxiv_2411_14977/TemporalAndWeakForm.lean`).

---

### 3. First-order $\sigma$-drift coefficient in the mixed-stage Laplace operator

- **Source location**: Section 3.1, Eq. (32) (`sn-article.tex`, lines 348–353).
- **Note**: Composing the stage-$k$ divergence $\nabla_\sigma^{(k)}$ with the stage-$(k-1)$
  gradient $\nabla_\sigma^{(k-1)}$ gives a first-order $\partial_\sigma$ coefficient equal to
  $\partial_{x^*}\sigma_x^{(k-1)} + \sigma_x^{(k)}\partial_\sigma\sigma_x^{(k-1)}$, which equals
  $\sigma_{xx}^{(k-1)}$ only when $\eta^{(k)} = \eta^{(k-1)}$. Writing $\frac{\partial^2 \sigma^{(k-1)}}{\partial x^2} \frac{\partial}{\partial \sigma}$
  in Eq. (32) omits the stage difference $(\sigma_x^{(k)} - \sigma_x^{(k-1)})\partial_\sigma\sigma_x^{(k-1)}$
  when the free surface changes between Runge–Kutta stages.
- **Lean witness**: `Papers.arxiv_2411_14977.erratum_eq32_mixedStageLaplacian_mismatch` in
  `Papers/arxiv_2411_14977/AleEquivalence.lean`.
- **Formalized statement**: `Papers.arxiv_2411_14977.twoStageSigmaLaplacian`,
  `twoStageSigmaLaplacian_self`, and `twoStageSigmaLaplacian_eq_sigmaDiv_sigmaGrad` in
  `Papers/arxiv_2411_14977/SigmaTransform.lean` (contrasted with `twoStageSigmaLaplacianLiteral`).

---

### 4. Repeated index $i$ in the Lagrange basis derivative formulas

- **Source location**: Section 4.3, Eqs. (58b)–(58c) (`sn-article.tex`, lines 517–518).
- **Note**: The nodal Lagrange polynomials satisfy $h_i(\mathbf{r}) = \sum_{a=1}^{N_p} (\mathcal{V}^T)^{-1}_{ia}\psi_a(\mathbf{r})$,
  so their derivatives expand as
  $\partial_r h_i(\mathbf{r}) = \sum_{a=1}^{N_p} (\mathcal{V}^T)^{-1}_{ia}\partial_r \psi_a(\mathbf{r}) = \sum_{j=1}^{N_p}\sum_{a=1}^{N_p} (\mathcal{V}^T)^{-1}_{ia}(\mathcal{V}_r)_{ja} h_j(\mathbf{r})$.
  Eqs. (58b)–(58c) write $\sum_{j=1}^{N_p} (\mathcal{V}^T)^{-1}_{ij}(\mathcal{V}_r)_{ij}\phi_j(\mathbf{r})$,
  repeating the outer index $i$ instead of contracting over the modal index $a$.
- **Lean witnesses**: `Papers.arxiv_2411_14977.erratum_eq33b_lagrange_deriv_mismatch_P1` and
  `erratum_eq33b_lagrange_deriv_mismatch_2D_P1` in `Papers/arxiv_2411_14977/SpectralFiltering.lean`.
- **Formalized statement**: Contract over the modal index (`deriv_lagrangeBasis1D`,
  `deriv_r_tensorLagrangeBasis2D`, and `deriv_s_tensorLagrangeBasis2D` in
  `Papers/arxiv_2411_14977/SpectralElement2D.lean`).

---

### 5. Matrix factor ordering and transpose in local element advection and stiffness matrices

- **Source location**: Section 4.3, Eqs. (61b)–(61c) (`sn-article.tex`, lines 540–541).
- **Note**: With $M_{ij} = \int_{\Omega^r} h_j h_i\, d\mathbf{r}$ and
  $D_{ij} = \partial_r h_j(\mathbf{r}_i)$, the weak advection matrix
  $\int_{\Omega^r} h_i \partial_r h_j\, d\mathbf{r}$ is $M D$ (not $D M \mathcal{I}$), and the
  symmetric stiffness matrix $\int_{\Omega^r} \partial_r h_i \partial_r h_j\, d\mathbf{r}$ is
  $D^T M D$ (not $D M D$). On the 1D $P_1$ Gauss–Lobatto–Legendre reference element $[-1, 1]$,
  $D M D = 0$ identically whereas $D^T M D = \frac{1}{2}\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$.
- **Lean witnesses**: `Papers.arxiv_2411_14977.erratum_eq37b_literal_advection_mismatch_P1` and
  `erratum_eq37c_literal_stiffness_zero_P1` in `Papers/arxiv_2411_14977/SpectralFiltering.lean`.
- **Formalized statement**: `semElemAdvectMatrix` ($|\mathcal{J}^n| M D$) and `semElemStiffMatrix`
  ($|\mathcal{J}^n| D^T M D$) in `Papers/arxiv_2411_14977/SpectralElement2D.lean`, proved equal to the
  exact quadrature integrals in `semElemAdvectMatrix_1D_eq_integral` and
  `semElemStiffMatrix_1D_eq_integral`.

---

### 6. Polynomial-order coarsening schedule fixed point at $P = 2$

- **Source location**: Section 5.1, Eq. (70) (`sn-article.tex`, line 633).
- **Note**: The recurrence $P_{n-1} = \lceil(P_n + 1)/2\rceil$ evaluates to $\lceil 3/2 \rceil = 2$
  when $P_n = 2$, so the hierarchy stabilizes at $P = 2$ (and at $(2, 1)$ under 2D semi-coarsening
  from $(3, 1)$) rather than reaching the coarsest linear grid $P_1 = 1$.
- **Lean witnesses**: `Papers.arxiv_2411_14977.pCoarsenStep_stalls_at_two` and
  `semiCoarsen2DStep_pCoarsenStep_stalls_three_one` in `Papers/arxiv_2411_14977/PMultigrid.lean`.
- **Formalized statement**: Use $P_{n-1} = \lceil P_n / 2 \rceil = \lfloor (P_n + 1) / 2 \rfloor$
  (`pCoarsenStepHalf` and `pCoarsenStepHalf_iterate_reaches_one` in
  `Papers/arxiv_2411_14977/PMultigrid.lean`).

---

### 7. Index-order transposition in the additive Schwarz multiplicity weight matrix

- **Source location**: Section 5.3, Eq. (79) (`sn-article.tex`, line 674).
- **Note**: For restriction matrices $\mathcal{R}_i \in \mathbb{R}^{m_i \times n}$ mapping
  global degrees of freedom to subdomain $i$, the matrix product $\mathcal{R}_i \mathcal{R}_i^T$ has
  local subdomain size $m_i \times m_i$, so $\sum_{i=1}^{N_{el}} \mathcal{R}_i \mathcal{R}_i^T$
  cannot left-multiply the $n \times n$ global operator in Eq. (78) and is undefined when
  subdomains have unequal sizes $m_i \neq m_j$.
- **Lean witnesses**: `Papers.arxiv_2411_14977.erratum_schwarzWeight_twoElem_1D_poisson` and
  `erratum_schwarzWeight_unequal_subdomains` in `Papers/arxiv_2411_14977/PMultigrid.lean`.
- **Formalized statement**: Define the global multiplicity weight matrix as
  $\mathcal{W} = (\sum_{i=1}^{N_{el}} \mathcal{R}_i^T \mathcal{R}_i)^{-1}$ (`schwarzMultiplicity`
  and `schwarzWeight` in `Papers/arxiv_2411_14977/PMultigrid.lean`).

---

### 8. Inverted preconditioner in the preconditioned defect-correction (PDC) step

- **Source location**: Section 5.4, Eq. (80) (`sn-article.tex`, line 680).
- **Note**: Writing the defect-correction preconditioning equation as
  $\mathcal{M}^{-1}\mathbf{e} = -\mathbf{r}$ yields $\mathbf{e} = -\mathcal{M}\mathbf{r}$ instead
  of $\mathbf{e} = -\mathcal{M}^{-1}\mathbf{r}$, causing the iteration
  $\mathbf{x}^{k+1} = \mathbf{x}^k - \mathcal{M}(\mathcal{A}\mathbf{x}^k - \mathbf{b})$ to
  diverge as $(-3)^k$ even for the exact preconditioner $\mathcal{M} = \mathcal{A} = 2 I$.
- **Lean witness**: `Papers.arxiv_2411_14977.erratum_pdc_literal_diverges_fin_two` in
  `Papers/arxiv_2411_14977/PMultigrid.lean`.
- **Formalized statement**: Solve $\mathcal{M}\mathbf{e} = -\mathbf{r}$, i.e.,
  $\mathbf{x}^{k+1} = \mathbf{x}^k - \mathcal{M}^{-1}(\mathcal{A}\mathbf{x}^k - \mathbf{b})$
  (`pdcStep` and `pdcStep_spec` in `Papers/arxiv_2411_14977/PMultigrid.lean`).

---

### 9. Typographical wave period $T = 0.02\text{ s}$ in the submerged-bar benchmark

- **Source location**: Section 6.2 (`sn-article.tex`, line 737).
- **Note**: The incident wave parameters for the Beji–Battjes submerged-bar test are printed
  as wave height $H = 0.02\text{ m}$, wavelength $L = 3.74\text{ m}$, dimensionless depth
  $kh = 0.67$, and period $T = 0.02\text{ s}$. Under linear Airy dispersion
  $\omega^2 = g k \tanh(kh)$ with $k = 2\pi / L$ and $g = 9.81\text{ m/s}^2$, $T = 0.02\text{ s}$
  gives $\omega^2 = (100\pi)^2 > 90{,}000\text{ s}^{-2}$ whereas $gk\tanh(kh) < 17\text{ s}^{-2}$; the
  physical period matching $L = 3.74\text{ m}$ and $kh = 0.67$ is $T \approx 2.02\text{ s}$ (repeating
  the digits of $H = 0.02\text{ m}$).
- **Lean witnesses**: `Papers.arxiv_2411_14977.submergedBar_reported_period_dispersion_discrepancy`
  and `airyDispersion_submergedBar_period_bounds` in `Papers/arxiv_2411_14977/WaveBenchmarks.lean`.

---

### 10. Omitted nodal vector $\hat{\eta}$ in the semi-discrete kinematic free-surface ODE

- **Source location**: Section 4.1 (`sn-article.tex`, line 390).
- **Note**: The semi-discrete Galerkin system is printed as
  $M \frac{\partial \eta_h}{\partial t} = -A_x^{\tilde{u}_h} + M \tilde{w}_h$,
  omitting the nodal elevation vector $\hat{\eta}$ multiplying the advection matrix $A_x^{\tilde{u}_h}$
  (and suppressing the `hat` notation on the nodal vectors $\tilde{w}_h$ and $\eta_h$).
- **Formalized statement**: Multiply `fsAdvectMatrix N u_fs x₁ x₂` by `η_hat`
  (`isWeakKinematicFreeSurface_nodal_iff` in `Papers/arxiv_2411_14977/TemporalAndWeakForm.lean`).

---

### 11. Volumetric and boundary-flux integrands in the single- and mixed-stage weak $\sigma$-Laplacian identities

- **Source location**: Section 4.2, Eq. (41) (`sn-article.tex`, lines 408–413) and Eq. (43)
  (`sn-article.tex`, lines 425–430).
- **Note**: Both printed integration-by-parts identities omit the mapping Jacobian
  $d = \eta + h$ between $\int_\Omega (\cdots)\,d\Omega$ and the reference element
  $\Omega^k$ (leaving a stray `d` in the boundary integrand at lines 412 and 429), and place
  $+v\sigma_{xx}\partial_\sigma f$ (respectively $+v\sigma_{xx}^{(k-1)}\partial_\sigma f$) inside
  $-\int_{\Omega^k}(\cdots)\,d\Omega^k$, reversing its sign relative to $\nabla_\sigma^2 f$
  (respectively $\nabla_\sigma^{(k)} \cdot \nabla_\sigma^{(k-1)} f$). In Eq. (41), this reversed
  sign on $v\sigma_{xx}\partial_\sigma f$ is the sole $v$-linear reference-domain volume
  discrepancy: since $\partial_\sigma(\sigma_x^2) = 2\sigma_x\partial_\sigma\sigma_x$,
  $\partial_\sigma(\sigma_z^2) = 0$, and $\sigma_{xx} = \partial_{x^*}\sigma_x + \sigma_x\partial_\sigma\sigma_x$,
  restoring $+v\sigma_{xx}\partial_\sigma f$ outside $-\int_{\Omega^k}$ makes the expanded
  $v$-linear metric-derivative terms collapse identically via
  $-\bigl(v\partial_\sigma(\sigma_x^2)\partial_\sigma f + v\partial_\sigma\sigma_x\,\partial_{x^*} f + v\partial_{x^*}\sigma_x\,\partial_\sigma f\bigr) + v\sigma_{xx}\partial_\sigma f = -v(\partial_\sigma\sigma_x)(\partial_{x^*} f + \sigma_x\partial_\sigma f)$
  to the exact remainder in `sigmaLaplacian_mul_divergence_identity`. In addition, Eq. (43) swaps
  the stage superscripts $(k-1)$ and $(k)$ between the $\partial_{x^*} f$ and $\partial_\sigma f$
  cross-terms in the boundary flux and volumetric integrand relative to
  $\nabla_\sigma^{(k)} \cdot \nabla_\sigma^{(k-1)} f$.
- **Formalized statement**: `Papers.arxiv_2411_14977.sigmaLaplacian_mul_divergence_identity` and
  `twoStageSigmaLaplacian_mul_divergence_identity` in
  `Papers/arxiv_2411_14977/TemporalAndWeakForm.lean` prove the exact pointwise divergence-form
  identities on reference coordinates $(x^*, \sigma)$ (with aligned stage indices in
  `F0`, `F1` and `stageAvgSigmaXSq`, `stageAvgSigmaZSq`).

---

### 12. Thirty-percent Battjes breaking steepness at $kh = 1$

- **Source location**: Section 6.3 (`sn-article.tex`, line 777) vs. Section 6, Eq. (82) (`sn-article.tex`, line 692).
- **Note**: At dimensionless water depth $kh = 1$, Battjes' maximum steepness formula
  $(H/L)_{\max} = 0.1401\tanh(0.8863\,kh)$ (Eq. 82) gives
  $0.30 \cdot (H/L)_{\max}(1) \approx 0.02982 < 0.0299$, whereas Section 6.3 (`sn-article.tex`,
  line 777) reports $(H/L) = 0.0301$ as $30\%$ of $(H/L)_{\max}$.
- **Lean witnesses**: `Papers.arxiv_2411_14977.thirty_percent_battjesMaxSteepness_one_bounds` and
  `thirty_percent_battjesMaxSteepness_one_lt` in `Papers/arxiv_2411_14977/WaveBenchmarks.lean`.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski, Spencer J.
Sherwin, and Allan P. Engsig-Karup, *"A $p$-Multigrid Accelerated Nodal Spectral Element Method for
Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water Waves"*, `arXiv:2411.14977v1`
(2024-11-22), <https://arxiv.org/abs/2411.14977>. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>), provided without
warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>). Modifications:
mathematical statements and derivations translated and formalized in Lean 4 (licensed under
Apache-2.0); no endorsement by the original authors is implied.
