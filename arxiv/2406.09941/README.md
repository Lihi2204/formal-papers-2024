# Convergence of Splitting Methods on Rotating Grids for the Magnetized Vlasov Equation (`arXiv:2406.09941`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of the mathematical
definitions, coordinate transformations, splitting propagators, local and global convergence bounds,
semi-Lagrangian solver algorithms, interpolation formulas, and analytical benchmark solutions of
`arXiv:2406.09941`.

## Formalization Notes

Source: Nils Schild, Mario Räth, Klaus Hallatschek, and Katharina Kormann, *Convergence of splitting
methods on rotating grids for the magnetized Vlasov equation*, `arXiv:2406.09941`
(`Paper.tex`).

Four display-formula discrepancies in `Paper.tex` (`arXiv:2406.09941`)
are noted below: the first three are accompanied by a compiling Lean 4 counterexample on the
intended Euclidean phase-space carriers, and all four have corresponding amended statements in
`namespace Papers.arxiv_2406_09941`.

---

### 1. Omitted Inverse Exponent on $\mathbf{D}_{\omega_c}(s)$ in Displayed Spatial Split Flow Map

1. **Source location**: `Paper.tex` (`arXiv:2406.09941`), Section 3.3,
   unlabelled display equation on line 744:
   $$\varphi_{t_0 + h, t_0}^{[\mathbf{x}]} : (\mathbf{x}, \mathbf{v}) \mapsto \left(\mathbf{x} + \int_{t_0}^{t_0+h} \mathbf{D}_{\omega_c}(s)\mathbf{v}\,\mathrm{d}s,\, \mathbf{v}\right).$$
2. **Explanation**: In Section 3.3 (rotating-frame split characteristic ODEs, line 708), the
   rotating-frame spatial split ODE is
   $\dot{\mathbf{X}}(t) = \mathbf{D}_{\omega_c}^{-1}(t)\mathbf{V}$, $\dot{\mathbf{V}}(t) = 0$, and
   the subsequent residual derivation on lines 781, 796, 816, 846, and 857 integrates
   $\mathbf{D}_{\omega_c}^{-1}(s)$. Omitting the ${}^{-1}$ exponent on line 744 substitutes
   $\mathbf{D}_{\omega_c}(s)$ for $\mathbf{D}_{\omega_c}^{-1}(s)$, introducing an $O(h)$ consistency
   discrepancy whenever $\omega_c \neq 0$ and $\sin(\omega_c t_0) \neq 0$ (for instance, at
   $\mathbf{E} = 0$, $\omega_c = 1$, $t_0 = \pi / 2$, and $\mathbf{v} = (1, 0, 0)$, the norm
   difference from the exact flow is $2 \lvert \sin h \rvert$ rather than $O(\lvert h \rvert^3)$).
   Similarly, line 824 displays the composition factors in reversed time order
   $\varphi_{t_0+h/2,t_0}^{[\mathbf{v}]} \circ \varphi_{t_0+h,t_0}^{[\mathbf{x}]} \circ \varphi_{t_0+h,t_0+h/2}^{[\mathbf{v}]}$,
   whereas the rotating-grid Strang splitting equation (line 751) states the intended order
   $\varphi_{t_0+h,t_0+h/2}^{[\mathbf{v}]} \circ \varphi_{t_0+h,t_0}^{[\mathbf{x}]} \circ \varphi_{t_0+h/2,t_0}^{[\mathbf{v}]}$.
3. **Lean counterexample**:
   `Papers.arxiv_2406_09941.erratum_line744_missing_inv_disproof` (on
   `Papers.arxiv_2406_09941.paperLine744PosMap`) in
   `Papers/arxiv_2406_09941/RotatingSubflows.lean`.
4. **Formalized statement**:
   `Papers.arxiv_2406_09941.rotPosSubflow`,
   `Papers.arxiv_2406_09941.hasDerivAt_rotPosSubflow`,
   `Papers.arxiv_2406_09941.rotVlasovFlow_zero_field_eq_rotPosSubflow`, and
   `Papers.arxiv_2406_09941.rotVlasovFlow_eq_rotStrangFlow_add_rotResidual` in
   `Papers/arxiv_2406_09941/RotatingSubflows.lean` (with local $O(\lvert h \rvert^3)$ and global
   $O(h^2)$ bounds in `RotatingResiduals.lean` and `RotatingSplitting.lean`).

---

### 2. Double-Negated Integration Limits in Rotating-Grid Backtracing Formulas

1. **Source location**: `Paper.tex` (`arXiv:2406.09941`), Section 3.3,
   rotating-grid backtracing equations, lines 978–985:
   $$X(0) = x - \left(\int_{t_0 + h}^{t_0} \mathbf{D}_{\omega_c}^{-1}(t)\,\mathrm{d}t\,\mathbf{v}\right)_x, \qquad
     V_x(0) = v_x - \left(\int_{t_0 + h}^{t_0} \mathbf{D}_{\omega_c}(t)\,\mathrm{d}t\,\mathbf{E}(\mathbf{x})\right)_{v_x}$$
   (and analogously for $Y(0), Z(0), V_y(0), V_z(0)$).
2. **Explanation**: In Section 3.2 (backward characteristic trajectory formula, line 657) and
   lines 429–430 and 454–455, tracing backward from $t_0 + h$ to $t_0$ adds
   $+\int_{t_0+h}^{t_0} = -\int_{t_0}^{t_0+h}$. Writing both a minus sign and reversed limits
   $\int_{t_0+h}^{t_0}$ on lines 978–985 double-negates the integral to $+\int_{t_0}^{t_0+h}$,
   stepping forward rather than inverting the forward subflow over $[t_0, t_0 + h]$ (for
   instance, at $\omega_c = 1$, $q/m = 1$, $t_0 = 0$, $h = \pi/2$, $\mathbf{v} = (1, 0, 0)$, and
   $\mathbf{E} = (1, 0, 0)$, composing the forward subflows after the double-negated map yields
   $2 \neq 0$ along the $x$- and $v_x$-coordinates).
3. **Lean counterexample**:
   `Papers.arxiv_2406_09941.erratum_rotBacktrace_double_neg_disproof` in
   `Papers/arxiv_2406_09941/RotatingStepMerging.lean`.
4. **Formalized statement**:
   `Papers.arxiv_2406_09941.repairedRotBacktracePos`,
   `Papers.arxiv_2406_09941.repairedRotBacktraceVel`, and
   `Papers.arxiv_2406_09941.repaired_rotBacktrace_inverts_subflows` in
   `Papers/arxiv_2406_09941/RotatingStepMerging.lean`.

---

### 3. Guiding-Center $\mathbf{E} \times \mathbf{B}$ Drift Velocity in Constant-Field Analytical Solution

1. **Source location**: `Paper.tex` (`arXiv:2406.09941`), Section 4.2
   (Solution of the Vlasov equation with constant background fields), lines 1094–1097:
   $$f(\mathbf{x}, \mathbf{v}, t) = f_0\!\left(\mathbf{x} + \int_t^0 \mathbf{D}_{\omega_c}(t')(\mathbf{v} + \mathbf{E}_0)\,\mathrm{d}t' - \mathbf{E}_0 t,\; \mathbf{D}_{\omega_c}(t)(\mathbf{v} + \mathbf{E}_0) - \mathbf{E}_0\right).$$
2. **Explanation**: For normalized ($q = m = 1$) constant fields $\mathbf{B}_0 = (0, 0, \omega_c)$
   ($\omega_c \neq 0$) and $\mathbf{E}_0 \perp \mathbf{B}_0$, the velocity characteristic ODE
   $\dot{\mathbf{V}}(s) = \mathbf{E}_0 + \mathbf{V}(s) \times \mathbf{B}_0$ has guiding-center
   $\mathbf{E} \times \mathbf{B}$ drift velocity
   $\mathbf{v}_E = (\mathbf{E}_0 \times \mathbf{B}_0) / \omega_c^2$, satisfying
   $\mathbf{E}_0 + \mathbf{v}_E \times \mathbf{B}_0 = \mathbf{0}$. For the benchmark parameters
   $\mathbf{B}_0 = (0, 0, 1)$ and $\mathbf{E}_0 = (E_0, 0, 0)$ ($E_0 = 0.1$, line 1072),
   $\mathbf{v}_E = (0, -E_0, 0)$, whereas lines 1094–1097 shift by $-\mathbf{E}_0 = (-E_0, 0, 0)$
   along the $x$-axis rather than $\mathbf{v}_E$ along the $y$-axis, leaving a nonzero Vlasov PDE
   residual at $(t = 0, \mathbf{v} = \mathbf{0})$.
3. **Lean counterexample**:
   `Papers.arxiv_2406_09941.not_isMagnetizedVlasovOn_paperConstFieldAnsatz` and
   `Papers.arxiv_2406_09941.erratum_paperConstFieldAnsatz_not_vlasov` in
   `Papers/arxiv_2406_09941/Benchmarks.lean` (proving `¬ IsMagnetizedVlasovOn` on the separable
   plane-wave $\times$ shifted-Gaussian initial condition for $\mathbf{B}_0 = (0, 0, 1)$,
   $\mathbf{E}_0 = (1/10, 0, 0)$, $\varepsilon = 1/10$, and all $k_x, k_y \in \mathbb{R}$).
4. **Formalized statement**:
   `Papers.arxiv_2406_09941.exbDriftVel`,
   `Papers.arxiv_2406_09941.repairedConstBgPhysSol`,
   `Papers.arxiv_2406_09941.isMagnetizedVlasovOn_repairedConstBgPhysSol`,
   `Papers.arxiv_2406_09941.isMagnetizedVlasovOn_repairedConstBgPhysSol_constBgInitialDist`,
   `Papers.arxiv_2406_09941.repairedConstBgRotSol`, and
   `Papers.arxiv_2406_09941.isRotatingFrameVlasovOn_repairedConstBgRotSol` in
   `Papers/arxiv_2406_09941/Benchmarks.lean`.

---

### 4. Missing Parentheses Around Imaginary Exponent in nIBW Initialization

1. **Source location**: `Paper.tex` (`arXiv:2406.09941`), Section 4.3 (Coupling the Vlasov equation
   to the quasi-neutrality equation), line 1204:
   $$\mathrm{Re}\!\left(e^{\mathrm{i} v_\perp k_y \sin(\gamma) - p\gamma + k_y y}\right).$$
2. **Explanation**: The displayed exponent omits parentheses around the full phase
   $v_\perp k_y \sin(\gamma) - p\gamma + k_y y$; read literally without parentheses, $-p\gamma + k_y y$
   would be a real exponential factor rather than part of the imaginary phase. In the
   formalization, the intended oscillatory phase
   $\mathrm{Re}\!\left(\exp(\mathrm{i}(v_\perp k_y \sin(\gamma) - p\gamma + k_y y))\right)$
   is realized directly as $\cos(v_\perp k_y \sin(\gamma) - p\gamma + k_y y)$.
3. **Formalized statement**:
   `Papers.arxiv_2406_09941.nibwInitialDist` and `Papers.arxiv_2406_09941.abs_nibwModeTerm_le` in
   `Papers/arxiv_2406_09941/IonBernsteinWaves.lean`.

## Source & Attribution

- **Title**: *Convergence of Splitting Methods on Rotating Grids for the Magnetized Vlasov Equation*
- **Author(s)**: Nils Schild, Mario Räth, Klaus Hallatschek, Katharina Kormann
- **Copyright**: Copyright © 2025 Nils Schild, Mario Räth, Klaus Hallatschek, Katharina Kormann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09941 (`arXiv:2406.09941v1`); DOI: https://doi.org/10.1137/24m1659327; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical statements in Sections 1–4 and Appendix A of `Paper.tex`
(`arXiv:2406.09941`) are formalized in `namespace Papers.arxiv_2406_09941` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero
open-conjecture hypotheses. Empirical numerical simulation curves produced by the external `BSL6D`
solver in Figures 1–5 are empirical computational plots rather than theorems; every analytical
solution, dispersion-excitation profile, gradient-driven PDE, and convergence-rate estimator used in
those sections is formalized.

Positions $\mathbf{x}$ and velocities $\mathbf{v}, \tilde{\mathbf{v}}$ are represented on the
three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)` equipped with its $L^2$ inner product,
Euclidean norm, Fréchet derivatives and gradients, and three-dimensional Lebesgue measure
`MeasureTheory.volume`, building on `TauCeti.Dynamics.Flow.OfLipschitz`,
`TauCeti.Analysis.ODE.Gronwall.Interior`, `TauCeti.Analysis.SpecialFunctions.BesselI`,
`PaperLib.Analysis.SpecialFunctions.Bessel`,
`PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting`, and
`PaperLib.NumericalAnalysis.SemiLagrangian.Trigonometric`.

## Section-to-Module Mapping

- **`Papers/arxiv-2406.09941.lean`**: Top-level umbrella re-exporting all leaf modules.
- **Sections 1, 2.1 & 2.2 — Rotating velocity frame and characteristic flows**:
  - `Papers/arxiv-2406.09941/CyclotronRotation.lean`: 3-D cross product `euclidCross`, axial
    cyclotron rotation matrix `cyclotronRotMatrix`, and `SO(3)` linear isometry equivalence
    `cyclotronRotEquiv` with Lebesgue measure invariance and time-derivative formulas.
  - `Papers/arxiv-2406.09941/RotatingFrame.lean`: Species and normalized magnetized Vlasov PDEs
    (`IsSpeciesVlasovOn`, `IsMagnetizedVlasovOn`), adiabatic-electron quasineutral coupling
    (`particleDensity`, `quasiNeutralElectricField`, `IsQuasiNeutralVlasovOn`), moving-mesh gradient
    and time-derivative chain rules, and exact equivalence with `IsRotatingFrameVlasovOn`.
  - `Papers/arxiv-2406.09941/CharacteristicFlows.lean`: Physical and rotating Vlasov characteristic
    ODEs, conservation along characteristics, semi-Lagrangian backtracing identities, and global
    two-parameter Lipschitz flows `physVlasovFlow` and `rotVlasovFlow`.
- **Section 3.1, Section 4.2 ($S_4$) & Appendix A — Operator splitting and 1-D interpolation**:
  - `Papers/arxiv-2406.09941/KoopmanAdvection.lean`: Directional advection operators `advectionOp`
    and `iterAdvectionOp`, integral-curve Taylor remainder bounds, and Koopman pullback propagators
    (`flowPullback`, `multiStagePullback`, `strangPullback`).
  - `Papers/arxiv-2406.09941/ExponentialSplitting.lean`: Lie splitting commutator defect `[D₁, D₂] g`
    and local $O(h^2)$ (Lie) and $O(\lvert h \rvert^3)$ (Strang) truncation bounds on
    `TauCeti.flowOfLipschitz`.
  - `Papers/arxiv-2406.09941/YoshidaInterpolation.lean`: Yoshida/Kraus fourth-order triple-jump
    composition (`yoshidaGamma1`, `yoshidaGamma2`, `yoshidaS4Auto`, `yoshidaS4Nonauto`), logarithmic
    convergence-rate estimator `empiricalConvRate`, and Appendix A odd/even uniform-grid Lagrange
    and periodic `Real.sinc` trigonometric interpolators (agreeing on $(0, 2\pi)$ with the smooth
    cardinal interpolant `NumericalAnalysis.periodicTrigInterpOne`, which resolves the removable
    $0/0$ quotient at $x - x_j \in 2\pi\mathbb{Z} \setminus \{0\}$).
- **Section 3.2 — Physical-frame directional splitting and Algorithm 1**:
  - `Papers/arxiv-2406.09941/PhysicalSplitting.lean`: Physical-frame 3-D spatial and velocity split
    flows, 3-D Strang $O(\lvert h \rvert^3)$ local accuracy, and invariance of `particleDensity` and
    `quasiNeutralElectricField` under velocity advection.
  - `Papers/arxiv-2406.09941/DirectionalSplitting.lean`: 1-D directional shifts and Lorentz shears,
    spatial commutativity, reduction of the 12-stage Strang propagator `physDirectionalStrang12` to
    the 9-stage propagator `physDirectionalStrang9`, non-commutativity of $v_x, v_y$ shears, and
    the gyro-shear angular-velocity excess (`trace = 3 - (\omega h)^2 < 1 + 2\cos(\omega h)` and
    $\lvert \omega h \rvert < \arccos(1 - (\omega h)^2 / 2)$).
  - `Papers/arxiv-2406.09941/PhysicalSolver.lean`: Algorithm 1 (`alg1PhysicalSLStep`,
    `alg1PhysicalSLRun`), self-consistent quasineutral field invariance across the closing velocity
    half-steps, constant preservation under stencil Lagrange interpolation, and concrete fifth-order
    local gyro-shear accuracy of the Yoshida $S_4$ composition.
- **Section 3.3 — Rotating-frame Strang splitting, $O(h^2)$ convergence, and FSAL step merging**:
  - `Papers/arxiv-2406.09941/RotatingSubflows.lean`: Rotating-frame split subflows (`rotPosSubflow`,
    `rotVelSubflow`), velocity-density invariance, and exact Strang residual decomposition
    `rotVlasovFlow = rotStrangFlow + R₁ + R₂ + R₃`.
  - `Papers/arxiv-2406.09941/RotatingStepMerging.lean`: Interior Grönwall trajectory bounds, 1-D
    axis commutativity in both space and velocity, FSAL 18-to-15 two-step and $(6N + 9)$ multi-step
    merging (`rotStrang1D_two_steps_eq_merged15`, `rotStrang1DIterate_eq_merged`), and rotating-grid
    backtracing formulas.
  - `Papers/arxiv-2406.09941/RotatingResiduals.lean`: Explicit $O(\lvert h \rvert^3)$ local bounds
    on $\lVert R_1(h) + R_3(h) \rVert$, $\lVert R_2(h) \rVert$, and $\lVert R(h) \rVert$.
  - `Papers/arxiv-2406.09941/RotatingSplitting.lean`: Global $O(h^2)$ multi-step convergence
    (`norm_rotStrangIterate_sub_rotVlasovFlow_le`) and intended-domain non-vacuity certification on
    the non-constant electrostatic wave field `rotWaveTestField`.
- **Sections 4.1, 4.2 & 4.3 — Analytical benchmarks and neutralized ion Bernstein waves**:
  - `Papers/arxiv-2406.09941/Benchmarks.lean`: Pure $\mathbf{v} \times \mathbf{B}_0$ gyration
    solution (`vxBPhysicalSol`), rotating-frame stationarity, $\pi$/$2\pi$ symmetry identities, and
    constant-background-field $\mathbf{E} \times \mathbf{B}$-drift analytical solutions
    (`repairedConstBgPhysSol`, `repairedConstBgRotSol`).
  - `Papers/arxiv-2406.09941/IonBernsteinWaves.lean`: Neutralized ion Bernstein wave Bessel-mode
    initial distribution (`nibwInitialDist` via `Real.besselJ` and `Real.besselI`) and rotational
    equivalence of the density- and temperature-gradient-driven Vlasov PDE
    (`isGradientDrivenVlasovOn_zAxis_iff`).

## Formalization Context

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Source statement discrepancies**: Documented in `## Formalization Notes`.
