# Stabilized Mixed MPM for Unified Free-Surface and Seepage Flow (`arXiv:2402.11719v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, variational and discrete matrix identities,
kernel-correction theory, time-step stability analyses, and analytical verification solutions of
`arXiv:2402.11719v1`.

## Formalization Notes

> **Source**: Bodhinanda Chandra, Ryota Hashimoto, Ken Kamrin, and Kenichi Soga, *Mixed material
> point method formulation, stabilization, and validation for a unified analysis of free-surface
> and seepage flow*, `arXiv:2402.11719v1` (submitted 2024-02-18; published in *Journal of
> Computational Physics* **519** (2024), 113457, DOI `10.1016/j.jcp.2024.113457`; compiled TeX
> source `article.tex`).

All core continuum, weak, discrete mixed-MPM, VMS stabilization, fractional-step, and 1D analytical
derivations in the main text and Appendices A, C.1–C.4, and D verify cleanly as stated. During
formalization of Appendices B and C.5 in `arXiv:2402.11719v1`, three localized typographical
discrepancies were identified in intermediate or transcribed appendix formulas (while the paper's
subsequent block-expanded implementation formula in Appendix B and transcendental interface
equation in Appendix C.5 use the intended forms). Each item below cites the exact compiled location
in `arXiv:2402.11719v1`, explains the discrepancy, links a compiling Lean counterexample satisfying
all standing and benchmark assumptions of the paper, and links the amended theorem proved under
standard Lean axioms.

---

### 1. Nodal Offset Argument in the Scalar WLS Correction Function (`arXiv:2402.11719v1`, Appendix B, Eq. (B.3))

1. **Source location**: Appendix B (`article.tex`, lines 1482–1494, Eq. (B.3)):
   $$\widehat{C}(\boldsymbol{x}, \boldsymbol{x}_I) := \boldsymbol{P}(\boldsymbol{x} - \boldsymbol{x}_p)\,\boldsymbol{M}^{-1}\,\boldsymbol{P}^T(\boldsymbol{x} - \boldsymbol{x}_p), \qquad \widehat{S}_{Ip} = \widehat{C}(\boldsymbol{x}_p, \boldsymbol{x}_I)\,S_{Ip}.$$
2. **Note**: On the right-hand side of Eq. (B.3),
   the column polynomial factor repeats $\boldsymbol{P}^T(\boldsymbol{x} - \boldsymbol{x}_p)$
   instead of the nodal offset $\boldsymbol{P}^T(\boldsymbol{x}_I - \boldsymbol{x}_p)$ of Nakamura
   et al. (2023). Evaluated literally at $\boldsymbol{x} = \boldsymbol{x}_p$ where
   $\boldsymbol{P}(\boldsymbol{0}) = [1, \boldsymbol{0}]$, the printed expression yields the
   node-independent scalar $C_1 = (\boldsymbol{M}^{-1})_{0,0}$, omitting the linear correction term
   $\boldsymbol{C}_2 \cdot (\boldsymbol{x}_I - \boldsymbol{x}_p)$ that the paper immediately writes
   and uses in the block-expanded operator Eq. (B.6) (lines
   1506–1514). At any boundary particle where the uncorrected quadratic B-spline stencil has
   nonzero first moment, scaling every nodal weight uniformly by $C_1$ fails both partition of
   unity and linear field reproduction.
3. **Lean counterexample on genuine quadratic B-spline boundary weights**
   (`Papers/arxiv-2402.11719/KernelCorrection.lean`):
   * `Papers.arxiv_2402_11719.printedWlsCorrectionFn_self` and
     `Papers.arxiv_2402_11719.boundary1D_printedWlsCorrectionFn_counterexample`: on the 1D
     boundary domain $[0, \infty)$ with grid spacing $h = 1$, active nodes $x_0 = 0, x_1 = 1$, and
     boundary particle $x_p = 1/4 \in [0, h/2)$ carrying quadratic B-spline weights
     $S_{0p} = 11/16 > 0$ and $S_{1p} = 9/32 > 0$ ($S_{0p} + S_{1p} = 31/32 < 1$),
     $\boldsymbol{M}(x_p)$ is symmetric positive definite and invertible, yet
     `printedWlsCorrectionFn` produces nodal sum $3193/3168 \ne 1$ and interpolated position
     $103/352 \ne 1/4$.
4. **Amended statement and Lean theorems** (`Papers/arxiv-2402.11719/KernelCorrection.lean`):
   * Replacing the column factor by $\boldsymbol{P}^T(\boldsymbol{x}_I - \boldsymbol{x}_p)$
     (`Papers.arxiv_2402_11719.repairedWlsCorrectionFn`) specializes at
     $\boldsymbol{x} = \boldsymbol{x}_p$ directly to
     $C_1 + \boldsymbol{C}_2 \cdot (\boldsymbol{x}_I - \boldsymbol{x}_p)$
     (`Papers.arxiv_2402_11719.repairedWlsCorrectionFn_self`,
     `Papers.arxiv_2402_11719.repairedWlsCorrectionFn_mul_eq_wlsCorrectedBasis`), matching Eq.
     (B.6) and satisfying partition of unity, affine field
     reproduction, and affine gradient reproduction
     (`Papers.arxiv_2402_11719.sum_wlsCorrectedBasis`,
     `Papers.arxiv_2402_11719.sum_wlsCorrectedBasis_smul_node`,
     `Papers.arxiv_2402_11719.sum_wlsCorrectedBasis_affine`,
     `Papers.arxiv_2402_11719.sum_wlsCorrectedGrad`,
     `Papers.arxiv_2402_11719.sum_affine_smul_wlsCorrectedGrad`).

---

### 2. Derivative Order in the Composite-Couette Interfacial Stress Jump Condition (`arXiv:2402.11719v1`, Appendix C.5, Eq. (C.25d))

1. **Source location**: Appendix C.5 (`article.tex`, line 1811, Eq. (C.25d)):
   $$\mu_e \left.\frac{\partial^2 v_{fp,x}}{\partial y^2}\right|_{y=0^+} - \mu \left.\frac{\partial^2 v_{ff,x}}{\partial y^2}\right|_{y=0^-} = \beta' \frac{\mu}{\sqrt{\tilde{k}}} v_{i,x} \quad \mathrm{at}\,\, y = 0.$$
2. **Note**: The Ochoa-Tapia–Whitaker (1995) tangential shear-stress jump
   condition across the porous interface $y = 0$ balances first-order normal velocity derivatives
   $\mu_e \partial_y v_{fp,x}|_{0^+} - \mu \partial_y v_{ff,x}|_{0^-}$ (units of stress,
   $\mathrm{Pa}$), whereas Eq. (C.25d) prints second-order derivatives
   $\partial^2 / \partial y^2$ (units of $\mathrm{Pa/m}$). Under the governing ODEs Eqs.
   (C.23)–(C.24),
   $\mu v_{ff,x}''(0) = 0$ and $\mu_e v_{fp,x}''(0) = \rho \theta (\widetilde{A} + \widetilde{B}|v_{i,x}|)v_{i,x}$;
   at tangential stress equilibrium $\beta' = 0$ (line 1815), the printed second-derivative
   relation forces $v_{i,x} = 0$, which contradicts the positive interface velocity determined by
   the paper's own transcendental shear-balance equation on line 1837.
3. **Lean counterexample on the Section 3.2 benchmark parameters**
   (`Papers/arxiv-2402.11719/CompositeCouette.lean`):
   * `Papers.arxiv_2402_11719.not_printedCouetteStressJumpBC_of_governingEqs` and
     `Papers.arxiv_2402_11719.section32Case1_not_printedCouetteStressJumpBC`: on the exact
     Section 3.2 Case (i) composite-channel benchmark ($H = 10^{-3}\,\mathrm{m}$,
     $\delta = 10^{-4}\,\mathrm{m}$, $L = 9 \times 10^{-4}\,\mathrm{m}$,
     $\rho = 1000\,\mathrm{kg/m^3}$, $\mu = \mu_e = 10^{-3}\,\mathrm{Pa\cdot s}$, $\theta = 0.5$,
     $k = 2.5 \times 10^{-9}\,\mathrm{m^2}$, $A = 150$, $B = 1.75$,
     $v_{\mathrm{bottom}} = 0.01\,\mathrm{m/s}$, $\beta' = 0$, satisfying $\mathrm{Da}_H = 10^{-2} < 1$
     and $\mathrm{Re} = 1$), the unique interface velocity $v_{i,x}$ is strictly positive and no
     pair $(v_{ff,x}, v_{fp,x})$ solving the governing equations at $y = 0$ with $v_{fp,x}(0) = v_{i,x}$
     satisfies `printedCouetteStressJumpBC`.
4. **Amended statement and Lean theorems** (`Papers/arxiv-2402.11719/CompositeCouette.lean`):
   * Formulating the Ochoa-Tapia–Whitaker jump condition with first-order derivatives
     $\mu_e v_{fp,x}'(0) - \mu v_{ff,x}'(0) = \beta' (\mu / \sqrt{\tilde{k}}) v_{i,x}$
     (`Papers.arxiv_2402_11719.repairedCouetteStressJumpBC`) yields the exact nondimensional
     transcendental interface equation on line 1837 and is satisfied by the scaled Kuznetsov
     analytical profile (`Papers.arxiv_2402_11719.repairedCouette_nondim_stressJump`,
     `Papers.arxiv_2402_11719.repairedCouette_satisfies_repairedCouetteStressJumpBC`).

---

### 3. Inverted $A'/B'$ Prefactor in the Composite-Couette Porous Velocity Profile (`arXiv:2402.11719v1`, Appendix C.5, Eq. (C.27)$_2$, Line 1827)

1. **Source location**: Appendix C.5 (`article.tex`, lines 1827–1833, porous branch of the steady
   Couette solution and Eq. (C.27)):
   $$\tilde{v}_{fp,x} = \frac{3}{2} \frac{A'}{B'} \left\{ \left[ \frac{D' \exp\left(\frac{\sqrt{B'}}{\gamma_e}\tilde{y}\right) - 1}{D' \exp\left(\frac{\sqrt{B'}}{\gamma_e}\tilde{y}\right) + 1} \right]^2 - 1 \right\}, \qquad A' = \frac{\mathrm{Re}_H F}{\sqrt{\mathrm{Da}_H}}, \quad B' = \frac{1}{\mathrm{Da}_H}, \quad D' = \frac{1 + \left(1 + \frac{2}{3}\frac{A'}{B'}\tilde{v}_{i,x}\right)^{1/2}}{1 - \left(1 + \frac{2}{3}\frac{A'}{B'}\tilde{v}_{i,x}\right)^{1/2}}.$$
2. **Note**: In Kuznetsov (1998, *Int. J. Heat Mass Transfer* **41**(16),
   2556–2560), the linear Darcy parameter is denoted $A$ and the nonlinear Forchheimer parameter is
   denoted $B$, whereas Eq. (C.27) assigns $A' = \mathrm{Re}_H F / \sqrt{\mathrm{Da}_H}$
   (nonlinear coefficient) and $B' = 1 / \mathrm{Da}_H$ (linear coefficient). While $D'$ and the
   interface equation on line 1837 were updated consistently to $\frac{2}{3}\frac{A'}{B'}\tilde{v}_{i,x}$
   and $\sqrt{B'}/\gamma_e$, the leading prefactor in line 1827 remained $\frac{3}{2}\frac{A'}{B'}$
   instead of $\frac{3}{2}\frac{B'}{A'}$. Because the bracketed factor at $\tilde{y} = 0$ equals
   $\frac{2}{3}\frac{A'}{B'}\tilde{v}_{i,x}$, multiplying by $\frac{3}{2}\frac{A'}{B'}$ evaluates at
   the interface to $\left(\frac{A'}{B'}\right)^2 \tilde{v}_{i,x}$ rather than $\tilde{v}_{i,x}$,
   violating both interface velocity continuity (Eq. (C.25c)) and the
   nonlinear Brinkman–Forchheimer ODE (Eq. (C.24)) whenever
   $A' \ne B'$.
3. **Lean counterexample on the Section 3.2 benchmark parameters**
   (`Papers/arxiv-2402.11719/CompositeCouette.lean`):
   * `Papers.arxiv_2402_11719.paperCouettePorousVel_zero`,
     `Papers.arxiv_2402_11719.paperCouettePorousVel_discrepancy_of_sq_ne_one`, and
     `Papers.arxiv_2402_11719.section32Case1_paperCouettePorousVel_counterexample`: on the exact
     Section 3.2 Case (i) parameters ($\mathrm{Da}_H = 10^{-2}$, $\mathrm{Re} = 1$, $\theta = 0.5$,
     $A = 150$, $B = 1.75$), $(A' / B')^2 = F^2 = 49 / 4800 \ne 1$ and $\tilde{v}_{i,x} > 0$, so
     `paperCouettePorousVel` violates both $\tilde{v}_{fp,x}(0) = \tilde{v}_{i,x}$ and
     $\gamma_e^2 \tilde{v}_{fp,x}''(0) = B' \tilde{v}_{fp,x}(0) + A' \tilde{v}_{fp,x}(0)^2$.
4. **Amended statement and Lean theorems** (`Papers/arxiv-2402.11719/CompositeCouette.lean`):
   * Restoring the prefactor $\frac{3}{2}\frac{B'}{A'}$
     (`Papers.arxiv_2402_11719.repairedCouettePorousVel`) yields a strictly positive, strictly
     decreasing, pole-free $C^\infty$ profile on $[0, \infty)$ satisfying
     $\tilde{v}_{fp,x}(0) = \tilde{v}_{i,x}$, the exact nonlinear Brinkman–Forchheimer ODE
     $\gamma_e^2 \tilde{v}_{fp,x}''(\tilde{y}) = B' \tilde{v}_{fp,x}(\tilde{y}) + A' \tilde{v}_{fp,x}(\tilde{y})^2$
     for all $\tilde{y} \ge 0$, far-field decay $\tilde{v}_{fp,x}(\tilde{y}) \to 0$ and
     $\tilde{v}_{fp,x}'(\tilde{y}) \to 0$ as $\tilde{y} \to \infty$, and the repaired
     Ochoa-Tapia–Whitaker interfacial stress jump condition
     (`Papers.arxiv_2402_11719.repairedKuznetsovSolution_spec`).

## Source & Attribution

- **Title**: *Mixed material point method formulation, stabilization, and validation for a unified analysis of free-surface and seepage flow*
- **Author(s)**: Bodhinanda Chandra, Ryota Hashimoto, Ken Kamrin, Kenichi Soga
- **Copyright**: Copyright © 2024 Bodhinanda Chandra, Ryota Hashimoto, Ken Kamrin, Kenichi Soga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11719 (`arXiv:2402.11719v1`, submitted 2024-02-18); DOI: https://doi.org/10.1016/j.jcp.2024.113457; *Journal of Computational Physics* **519** (2024), 113457 (compiled TeX `article.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

* **Axiomatic foundation**: Every declaration in `Papers.arxiv_2402_11719` (`namespace Papers.arxiv_2402_11719`)
  is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s, zero external pillar axioms, and zero open-conjecture assumptions.
* **Mathematical vs. empirical benchmark boundary**: This formalization covers the continuum PDEs
  and constitutive laws, weak variational formulations, quadratic B-spline and weighted
  least-squares (WLS) kernel-correction operators, blurred-interface porosity mappings, discrete
  Newmark-$\beta$ and Variational Multiscale (VMS) saddle-point matrix systems, Chorin
  fractional-step projection scheme, explicit-vs-implicit seepage time-step stability criteria,
  and analytical/ODE verification problems across Sections 2–3 and Appendices A–D of
  `arXiv:2402.11719v1`. Empirical computational and laboratory benchmarks reported in
  Sections 3.1–3.4—namely multi-thousand-particle PETSc Newton–Krylov simulation runs, empirical
  mesh-refinement slope regressions across blurred interfaces, and visual comparisons against
  2D/3D laboratory dam-break tank experiments (Liu et al., 1999; del Jesus et al., 2012)—are
  numerical/experimental evaluations rather than deductive theorems; the analytical reference
  solutions, macroscopic volume/centroid conservation formulas, and error functionals used in
  those benchmarks are formalized here.
* **Formalization notes**: Three localized typographical discrepancies in transcribed/intermediate
  formulas of Appendices B and C.5 in `arXiv:2402.11719v1` are documented with concrete benchmark
  counterexamples and sharp amended theorems in `## Formalization Notes`.

---

## Module Architecture and Section Mapping

| Module | Paper Sections & Labels (`article.tex`) | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2402.11719.lean` | Umbrella export | Re-exports all ten modules and summarizes scope and source correspondence |
| `Papers/arxiv-2402.11719/ContinuumBalance.lean` | Sec. 2.1–2.2 (Eqs. (2)–(17)), App. A (Eq. (A.1), Table A.1) | Domain boundary partitions ($\Gamma_{ff}$, $\Gamma_{fp}$, $\Gamma_i$), macroscopic porosity, MPM particle quadrature, static-porosity continuity $\nabla \cdot (\theta \boldsymbol{v}) = 0$, Brinkman shear stress, porosity-dependent viscosity $\widetilde{\mu}(\theta)$, Drumheller buoyancy cancellation $\nabla \cdot \boldsymbol{\sigma} + p\nabla\theta = -\theta\nabla p + \nabla \cdot \boldsymbol{s}$, Darcy–Forchheimer drag under Kozeny–Carman & Ergun closures, Table 4 conversions, and Navier–Stokes / Darcy–Brinkman–Forchheimer reductions |
| `Papers/arxiv-2402.11719/WeakFormulation.lean` | Sec. 2.2 (Eqs. (18)–(21)) | Dirichlet/Neumann boundary conditions, Frobenius tensor contractions (`TauCeti.Analysis.Matrix.Frobenius`), Galerkin weak momentum and mass residuals, skew-adjoint pressure–divergence coupling, Gauss–Green strong-to-weak consistency on $C^1$ domains, and concrete 3D ball hydrostatic instantiation with mixed hemisphere boundary conditions |
| `Papers/arxiv-2402.11719/QuadraticBSpline.lean` | Sec. 2.3 (Eq. (22)), App. B (Eqs. (B.1)–(B.2)) | Univariate and $d$-dimensional zero-centered quadratic B-spline basis functions, global $C^1 \setminus C^2$ regularity, nodal volume $\int_{\mathbb{R}^d} S_I = h^d$, 3-node stencil and $h\mathbb{Z}$ partition of unity and affine field/gradient reproduction, half-grid boundary defect on $[0, h/2)$, and equal-order FE interpolation |
| `Papers/arxiv-2402.11719/KernelCorrection.lean` | Sec. 2.5 (Eqs. (23), (29), Remark 1), Sec. 2.6 (Eq. (38)), App. B (Eqs. (B.3)–(B.6), Alg. 1) | WLS moment matrix symmetry/PSD, block-expanded WLS partition of unity and affine/gradient reproduction, Eq. (B.3) boundary counterexample and repair, single-step WLS negative-weight witnesses, iterative WLS Algorithm 1, and volume-normalized blurred-interface porosity mapping vs. Shepard over-extension |
| `Papers/arxiv-2402.11719/DiscreteMixedSystem.lean` | Sec. 2.6 (Eqs. (30)–(36)), Sec. 3.2 (L1152) | Discrete Galerkin–MPM residuals, 3D Voigt constitutive energy identity, Newmark-$\beta$ sensitivities and Couette bottom-plate displacement BC, Fréchet derivative of nonlinear Forchheimer drag, $\boldsymbol{K}_{pu} = -\frac{\gamma_N}{\beta_N \Delta t}\boldsymbol{K}_{up}^T$, and unstabilized equal-order checkerboard pressure nullmodes |
| `Papers/arxiv-2402.11719/DiscreteMixedVMS.lean` | Sec. 2.7–2.8 & 3 (Eqs. (42)–(55), incl. Eqs. (43), (49)) | Two-scale VMS weak formulation and zero-subscale reduction, ASGS stabilization parameters $\tau_1, \tau_2$, full VMS-stabilized Newton linear system (including $\boldsymbol{K}_{pu} + \widehat{\boldsymbol{K}}_{pu}$), weighted energy identity & unique solvability under PSPG absorption, free-fluid Newtonian VMS limit, and Newton–Krylov relative and energy convergence criteria |
| `Papers/arxiv-2402.11719/FractionalStep.lean` | Sec. 3.1.6 (Table 2), Remark 6, App. D (Eqs. (D.1)–(D.14)) | Chorin predictor–corrector elimination, solenoidal projection equivalence $\nabla \cdot (\theta \dot{\boldsymbol{u}}^{n+1}) = 0 \iff \text{PPE}$, Gauss–Green weak predictor & PPE derivations on mixed $\partial\Omega = \Gamma_D \cup \Gamma_N$ boundaries, discrete PPE Laplacian PSD & constant-pressure nullspace, explicit seepage CFL threshold $\Delta t \le \frac{2K}{\theta g}$ (diverging on Table 2 Set 2 sandy loam at $\Delta t = 1\,\mathrm{s}$), and A-stable contraction of implicit Newmark-$\beta$ for all $\Delta t > 0$ when $\gamma_N \ge 1/2$ |
| `Papers/arxiv-2402.11719/SeepageFlow1D.lean` | Sec. 3.1.1–3.1.3 (Eq. (56)), App. C.1 (Eq. (C.1)) | Particle center of mass, mass-averaged velocity, steady RMS error, Cases 1 & 2 saturated pore-height and resting-centroid laws, global uniqueness of the 1D Darcy–Forchheimer ODE, closed-form Darcian and non-Darcian Riccati velocity solutions, terminal-speed drag reduction, and $\widetilde{B} \to 0^+$ Darcian recovery |
| `Papers/arxiv-2402.11719/SharpInterface1D.lean` | Sec. 3.1.4–3.1.6, App. C.2–C.4 (Remarks 4–5, Table 5) | Sharp-interface flux jump laws, FTC height-kinematic identities, coupled-momentum $\leftrightarrow$ scalar nonlinear second-order ODE equivalences for Cases 4, 5, and 6 (with Case 6 specializing to Cases 4 and 5), and stiff Case 5 endpoint acceleration & jerk limits ($a(0) = g$, $j(0) = -\widetilde{A}g$, $a(t^*) = g/\theta$, and terminal jerk) matching Table 5 |
| `Papers/arxiv-2402.11719/CompositeCouette.lean` | Sec. 3.2, App. C.5 (Eqs. (C.23)–(C.28)) | 2D steady composite-channel Brinkman–Forchheimer Couette scaling, unique solvability and Darcy comparative statics of the transcendental interface velocity equation, benchmark counterexamples and repairs for Eqs. (C.25d) and (C.27)$_2$, analytical verification of the repaired Kuznetsov profile, and interfacial viscosity-kink characterization ($\mu_e = \mu$ vs. $\mu_e = 4\mu$) |
