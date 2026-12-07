# Approximation and Application of Minimizing Movements for Surface PDE

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results, variational formulations, discrete narrow-band
schemes, analytical benchmarks, and multiphase curvature-flow approximation operators in
`arXiv:2409.03139v1`.

## Formalization Notes

Source: Elliott Ginder, Karel Svadlenka, and Takuma Muramatsu, *"Approximation and application of minimizing movements for surface PDE"*, `arXiv:2409.03139v1` (`main.tex`).

### 1. Theorem 2 (`\label{na1}`, `main.tex:134-141` in `arXiv:2409.03139v1`)

- **Compiled source statement**: Theorem 2 (`\label{na1}`, `main.tex:134-141`) reads:
  *"Let $v$ be an arbitrary smooth vector field in $\mathbb{R}^3$ that is tangent to the surface $S$ or to a surface that is at a fixed distance from the surface $S$. Then, on the surface $S$, $\nabla \cdot v = \nabla_S \cdot v$ holds."*
- **Note**: Under a literal disjunctive reading (*"tangent to the surface $S$ or ..."*), tangency on $S$ alone leaves the normal derivative $\langle \partial_n v, n \rangle$ of the normal component unconstrained along $S$. As used immediately below Theorem 2 (`main.tex:147-150`, where $\nabla(u \circ C_S)$ is tangent to displaced level sets at all small fixed distances from $S$) and in the cited reference S. J. Ruuth and B. Merriman, *J. Comput. Phys.* **227**(3) (2008), 1943–1961 (Theorem 2), equality of ambient and surface divergences on $S$ requires $v$ to be tangent to $S$ **and** to the family of parallel surfaces at small fixed distances from $S$.
- **Counterexample in Lean**: `Papers.arxiv_2409_03139.radialVanishingField` and `Papers.arxiv_2409_03139.not_divergence_eq_surface_divergence_of_tangent_only` in `Papers/arxiv_2409_03139/ClosestPoint.lean` construct the smooth radial vector field $v(x) = (\lVert x \rVert^2 - 1) x$ on $\mathbb{R}^3$. On the round unit sphere $S^2 \subset \mathbb{R}^3$, $v$ vanishes identically (so it represents the zero tangent vector field on $(S^2, \mathcal{R}_2)$, whose intrinsic surface divergence is $0$), whereas its ambient Euclidean divergence equals $2 \neq 0$ at every point of $S^2$.
- **Amended statements in Lean**: `Papers.arxiv_2409_03139.divergence_eq_surface_divergence_of_parallel_tangent` and `Papers.arxiv_2409_03139.divergence_eq_surface_divergence_of_parallel_tangent_unitNormal` in `Papers/arxiv_2409_03139/ClosestPoint.lean` establish $\nabla \cdot v = \nabla_S \cdot v$ on $S$ whenever $v$ is tangent to $S$ and orthogonal to the normal bundle along normal rays in a neighborhood of $S$, which suffices unconditionally for all CPM Laplace–Beltrami identities (`laplacian_comp_normalRetraction_eq_laplaceBeltrami` and `laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami`).

### 2. Circular Surface HMCF Reference ODE (`\label{hmcf_surf_de}`, `main.tex:2415-2422` in `arXiv:2409.03139v1`)

- **Compiled source statement**: In Appendix 6.3 (`main.tex:2415-2422`), for a circle of Euclidean horizontal radius $r(t)$ constrained to the unit sphere $S^2$ evolving by hyperbolic mean curvature flow, the reference initial-value problem analogous to the circular Surface MCF equation $dr/dt = (r^2 - 1)/r$ (`\label{mcf_surf_de}`, `main.tex:2368-2373`) is written as
  $$\frac{d^2 r}{dt^2} = \frac{r^2 - 1}{r} \quad (t > 0), \qquad \left.\frac{dr}{dt}\right|_{t=0} = V_0, \qquad r(0) = r_0.$$
  (In addition, in `\label{surface_HMCF}` at `main.tex:978`, the initial velocity condition is written $\gamma_t^S(0, s) = v_0 \nu^S(t, s)$ with an unbound time variable $t$ on the right-hand side; `SolvesSurfaceHMCF` in `Papers/arxiv_2409_03139/CurvatureFlows.lean` evaluates the initial normal at $t = 0$, matching `\eqref{shmcf_eq}` at `main.tex:2352`.)
- **Note**: For a latitude circle $\gamma(t, \phi) = (\sin\theta(t)\cos\phi, \sin\theta(t)\sin\phi, \cos\theta(t))$ on $(S^2, \mathcal{R}_2)$ with horizontal radius $r(t) = \sin\theta(t) \in (0, 1)$, the outward geodesic curvature is $\cot\theta(t) = \sqrt{1 - r(t)^2}/r(t)$. Under first-order Surface MCF, $d\theta/dt = -\cot\theta$ implies $dr/dt = \cos\theta \, (d\theta/dt) = -\cos^2\theta / \sin\theta = (r^2 - 1)/r$ (`hasDerivAt_sin_of_circularSurfaceMCF`). Under second-order intrinsic Surface HMCF, however, the covariant acceleration along $(S^2, \mathcal{R}_2)$ gives $d^2\theta/dt^2 = -\cot\theta$ (`circularSurfaceHMCF_accel_iff`), and differentiating $r(t) = \sin\theta(t)$ twice introduces an extra centripetal-projection term:
  $$\frac{d^2 r}{dt^2} = \frac{r^2 - 1}{r} - r \left(\frac{d\theta}{dt}\right)^2 = \frac{r^2 - 1}{r} - \frac{r}{1 - r^2}\left(\frac{dr}{dt}\right)^2.$$
  Consequently, $d^2 r / dt^2$ coincides with $(r^2 - 1)/r$ at time $t$ if and only if $d\theta/dt(t) = 0$ (for example at $t = 0$ when starting from rest $V_0 = 0$).
- **Counterexamples in Lean**: In `Papers/arxiv_2409_03139/CircularFlows.lean`:
  1. `Papers.arxiv_2409_03139.circularSurfaceHMCF_counterexample_nonzero_vel` exhibits for any $\theta_0 \in (0, \pi/2)$ and $\omega_0 \neq 0$ a smooth family of latitude circles on $(S^2, \mathcal{R}_2)$ satisfying the exact intrinsic Surface HMCF acceleration equation at $t = 0$ while satisfying $d^2 r / dt^2(0) < (r(0)^2 - 1)/r(0)$.
  2. `Papers.arxiv_2409_03139.not_circularSurfaceHMCF_and_scalarTestODE_on_Ioo` proves that on any nonempty open interval $(0, \delta)$ ($\delta > 0$), no $C^2$ northern-hemisphere trajectory $\theta(t) \in (0, \pi/2)$ on $(S^2, \mathcal{R}_2)$ can simultaneously satisfy intrinsic Surface HMCF and $d^2 r / dt^2 = (r^2 - 1)/r$, even when initialized from rest ($V_0 = 0$).
- **Amended statements in Lean**: `Papers.arxiv_2409_03139.circularSurfaceHMCF_accel_iff`, `Papers.arxiv_2409_03139.deriv_deriv_sin_of_circularSurfaceHMCF`, `Papers.arxiv_2409_03139.deriv_deriv_sin_of_circularSurfaceHMCF_in_radius`, and `Papers.arxiv_2409_03139.deriv_deriv_sin_eq_testODE_iff` (together with `SolvesScalarCircularHMCFTestODE` and `hasDerivAt_scalarCircularHMCFTestEnergy` formalizing the standalone scalar test equation as written) in `Papers/arxiv_2409_03139/CircularFlows.lean`.

## Source & Attribution

- **Title**: *Approximation and application of minimizing movements for surface PDE*
- **Author(s)**: Elliott Ginder, Karel Svadlenka, Takuma Muramatsu
- **Copyright**: Copyright © 2024 Elliott Ginder, Karel Svadlenka, Takuma Muramatsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03139 (`arXiv:2409.03139v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean modules are isolated in `namespace Papers.arxiv_2409_03139` (exported via
`Papers/arxiv_2409_03139.lean`) and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero
open-conjecture hypotheses.

- **Formalized mathematical content**: Every analytical theorem, variational Euler–Lagrange
  derivation, continuous and discrete narrow-band minimizing-movement functional, Closest Point
  Method (CPM) differential identity, analytical unit-sphere heat/wave benchmark solution (`l = 1`
  and `l = 6` spherical harmonics, including icosahedral peak symmetry), finite-horizon simple-curve
  surface MCF/HMCF and multiphase junction system, circular sphere MCF/HMCF benchmark,
  empty/full-phase-safe multiphase surface signed distance vector field (Surface SDVF), `C²`
  regularized Heaviside volume functional, concrete area-penalty convergence bounds for both MBO and
  HMBO, and tubular volume-to-surface-area asymptotic across Sections 2–6 of `arXiv:2409.03139v1`.
- **Empirical simulation outputs not formalized as theorems**: Floating-point L-BFGS numerical
  error tables (`Tables 1–5`) and rendered discrete time-evolution plots (`Figures 4–5, 7–15, 18–19`)
  obtained from Julia software runs (`Optim.jl`, `ReverseDiff.jl`, `DifferentialEquations.jl`) in
  Sections 3.7, 3.10, 5.2–5.4, and 6.2–6.3.

## Section-to-Module Mapping

| Source section (`arXiv:2409.03139v1`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| §2.2, §3.1–3.3 (`main.tex:89-280, 415-432`) | `Papers/arxiv_2409_03139/Defs.lean` | Extrinsic surface gradient `extrinsicSurfaceGrad`; closest-point predicate `IsClosestPointMap`, existence on closed subsets, and unit-sphere radial projection `sphereClosestPoint`; classical `SolvesSurfaceHeat` & `SolvesSurfaceWave`; explicit intrinsic & CPM steps; narrow band `continuousBand`, degree-`p` bandwidth `cpmBandwidth`, and continuous CPM-MM functionals |
| §2.2, §3.1 (`main.tex:89-156, 217-250`) | `Papers/arxiv_2409_03139/ClosestPoint.lean` | Off-origin uniqueness, origin non-uniqueness, and 2D/3D formulas for `sphereClosestPoint`; Theorem 1 (`\label{na0}`: `gradient_eq_mgradient_of_const_along_normal`); Theorem 2 counterexample & parallel-tangent repair (`\label{na1}`: `not_divergence_eq_surface_divergence_of_tangent_only`, `divergence_eq_surface_divergence_of_parallel_tangent`); CPM Laplace–Beltrami & explicit step equivalences |
| §2.3, §3.2–3.3 (`main.tex:163-191, 261-550`) | `Papers/arxiv_2409_03139/MinimizingMovements.lean` | Flat & CPM-MM functionals; exact first variations (`hasDerivAt_cpmHeatMMFunctional`, `hasDerivAt_cpmWaveMMFunctional`), integration-by-parts weak forms, strong Euler–Lagrange equations (`cpmHeatMM_eulerLagrange`, `cpmWaveMM_eulerLagrange`), global convex optimality, stencil containment in `cpmBandwidth`, and 3D discrete narrow-band MM strict convexity & unique global minimizer existence |
| §3.3–3.10 (`main.tex:517-818`) | `Papers/arxiv_2409_03139/SphereBenchmarks.lean` | Surjective spherical parametrization `sphereParam` on `[0, π] × [0, 2π]`; eigenfunction separation of variables & CPM restriction of degree-`l` homogeneous harmonic polynomials (`laplaceBeltrami_sphere_of_homogeneous_harmonic`); exact `l = 1` (`cos θ`) and `l = 6` (`Y_6^0`, `Y_6^5`, `sphericalHarmonicCond2_icosahedral_peaks`) unit-sphere heat & wave solutions with temporal periods `2π/√2` and `2π/√42`; discrete `L_∞` closest-point error semi-metric |
| §4.1, §6.1 (`main.tex:964-989, 2334-2362`) | `Papers/arxiv_2409_03139/CurvatureFlows.lean` | Finite-horizon `[0, T)` simple-curve `SolvesSurfaceMCF` & `SolvesSurfaceHMCF`; symmetric-safe multiphase junction sets `otherInterfaces`, `connectedInterfaces`, and `interfaceJunctions` (with 2-phase empty-junction and 3-phase spherical meridian `{northPole, southPole}` theorems); multiphase `SolvesMultiphaseSurfaceHMCF` & `ambientNormalEulerStep` |
| §4.1, §6.2–6.3 (`main.tex:2363-2447`) | `Papers/arxiv_2409_03139/CircularFlows.lean` | Latitude-circle geodesic curvature `cos θ / sin θ` on `(S², 𝓡 2)`; circular MCF ODE `dr/dt = (r² - 1)/r`, closed-form `circularMCFRadius`, finite `circularMCFExtinctionTime`, uniqueness, and non-stationary `solvesSurfaceMCF_shrinkingLatitudeCircle`; point-cloud `averageHorizontalRadius`; intrinsic circular HMCF `θ'' = -cot θ`, conserved energy, and comparison with the scalar test ODE |
| §4.2–4.4 (`main.tex:990-1364`) | `Papers/arxiv_2409_03139/SurfaceSDVF.lean` | Intrinsic geodesic `surfaceSignedDist` (`1`-Lipschitz on preconnected Riemannian manifolds with `(frontier P).Nonempty`); boundary-guarded `phaseSDVFWeight` (`0` on `∅`, `1` on `univ`) and regular-simplex `surfaceSDVF` with exact pairwise projection and interior phase recovery (`mem_reconstructPhase_surfaceSDVF`); `cpmExtend`, `zeroLevelInterface`, and `hmboInitialWaveField` theorems |
| §4.3–4.4, §5.4–5.5, §6.4 (`main.tex:1138-1364, 2131-2316, 2449-2481`) | `Papers/arxiv_2409_03139/MultiphaseFlows.lean` | `C²` regularized Heaviside `regHeaviside`; continuous & discrete phase-volume bounds and concrete `\label{cons_param_mbo}` `consPhaseVolume`; area-penalized `multiphaseMBOFunctional` & `multiphaseHMBOFunctional`, `ρ = 0` componentwise splitting, and concrete `O(1/√ρ)` `areaPreservationError` convergence for MBO & HMBO; exact tubular volume identity `V = (2λ + 2λ³/3) A` and small-`λ` limit `V / (2λ) → A` on `S²` |
