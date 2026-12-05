# Numerical Boundary Control of Multi-Dimensional Hyperbolic Equations

Formalization in Lean 4 (`v4.36.0`, `module` system) of Michael Herty, Kai Hinzmann,
Siegfried Müller, and Ferdinand Thein, *Numerical Boundary Control of Multi-Dimensional Hyperbolic
Equations*, `arXiv:2410.21890v1`.

## Formalization Notes

All line numbers and theorem/equation numbers below refer to the compiled LaTeX source
`AIMS_HHMT-arxiv-v1.tex` (`arXiv:2410.21890v1`, before
`\end{document}`).

### 1. Opposing boundary point sign in Section 2.1, Lemma 2.5

- **Source location**: `AIMS_HHMT-arxiv-v1.tex`, Section 2.1, Lemma 2.5, line 477:
  `x_R^k = x_L^k - (\overline{b}_k - \overline{a}_k) e_k`.
- **Note**: Because `x_L^k` lies on the left face `x_k = \overline{a}_k` with
  `\overline{a}_k < \overline{b}_k`, subtracting `(\overline{b}_k - \overline{a}_k) e_k` shifts the
  point to `x_k = 2\overline{a}_k - \overline{b}_k < \overline{a}_k`, outside the box domain
  `[\overline{\mathbf{a}}, \overline{\mathbf{b}}]`, instead of to the right face
  `x_k = \overline{b}_k` used in the Gaussian divergence identity on lines 512–525.
- **Lean counterexample**: `Papers.arxiv_2410_21890.not_viscousLyapunov_le_of_literalOpposingRightPoint` in
  `ViscousDiffusion.lean` exhibits `Ω = [0, 1] ⊂ ℝ¹`, `a₁ = 1`, `q̄ = 1`, `T = 2`, `C_L = 1`,
  `μ(x) = -x₁`, and constant classical solution `w(t, x) = 1`, which satisfy every hypothesis of
  the Scalar IBVP with diffusion (eq. (9)), `a · ∇μ = -C_L` (eq. (11)), and the literal
  opposing-point feedback condition (`1 ≤ e`), yet `L(1) = L(0) > 0` and `R(s; 1) = 0`,
  contradicting eq. (13).
- **Formalized statement**: Using `x_R^k = x_L^k + (\overline{b}_k - \overline{a}_k) e_k`
  (`Papers.arxiv_2410_21890.opposingRightPoint`) makes the Gaussian divergence integral nonnegative and
  yields the bound `Papers.arxiv_2410_21890.viscousLyapunov_le_of_ibvp`.

### 2. Outflow time-stage index in Section 2.2, Theorem 2.7

- **Source location**: `AIMS_HHMT-arxiv-v1.tex`, Section 2.2, Theorem 2.7, eq. (26),
  lines 735–736.
- **Note**: On the outflow right-hand side of eq. (26),
  the preprint writes `w^n_{j ± (M_k + 1)e_k}` (the start-of-step state `w^{n,0}`) instead of the
  pre-sweep stage state `w^{n, k - 1}_{j ± (M_k + 1)e_k}` matching the ghost boundary definition in
  eq. (25) (lines 720–730) and the directional slice reduction in Section 3.2
  (lines 1237–1247).
- **Lean counterexample**: `Papers.arxiv_2410_21890.counterexample_literal_multid_control_fails` in
  `DiscreteMultiDimBenchmark.lean` constructs a 2D Lax--Friedrichs trajectory on `[0, 1]^2` with
  `M = (1, 1)`, `a = (1, 1)`, `q = (1, 1)`, `Δt = 1`, `C_L = 1/2`, `μ_k(x) = -x/4`, and `w₀ ≡ 1`.
  The `k = 0` sweep with `u^{0,0} = 0` clears the interior (`w^{0,1} = 0`), whereas the literal
  start-of-step condition compares `u^{0,1}` against `w^{0,0}`, allowing `u^{0,1} = exp(-1/8) > 0`
  and yielding `L¹ = exp(-1/2)`, which strictly exceeds the bound claimed in
  eq. (27) at `n = 1`.
- **Formalized statement**: Replacing `w^n` by the pre-sweep stage `w^{n, k - 1}` yields the valid
  decay theorems `Papers.arxiv_2410_21890.decay_discLyapunovMD` and
  `Papers.arxiv_2410_21890.decay_discLyapunovMD_wStage` in `DiscreteMultiDimDecay.lean`.

### 3. CFL time-step expression in Section 4.1

- **Source location**: `AIMS_HHMT-arxiv-v1.tex`, Section 4.1, lines 1329–1330.
- **Note**: With `a = 2` and `CFL = 0.5`, the preprint states
  `Δt = CFL · a / Δx` and writes `Δt = Δx` and `λ = Δt / Δx = 1` while asserting that
  eq. (36) (`(Δt / Δx) |a| ≤ 1`) holds. Both `λ = 1` (giving `λ |a| = 2 > 1`) and
  `Δt = CFL · a / Δx` (giving `λ |a| = 2 / Δx² > 1` for `Δx < √2`) violate the CFL bound,
  whereas the dimensional time-step formula `Δt = CFL · Δx / a = Δx / 4` satisfies
  `λ |a| = 0.5 ≤ 1`, consistent with the caption of Figure 1 (`q = λa = 0.5`, `q = (λa)² = 0.25`).
- **Lean verification**: `Papers.arxiv_2410_21890.literal_cfl_timestep_violates_cfl` in
  `DiscreteOneDimDecay.lean` establishes both literal CFL violations and verifies
  `(Δt_corrected / Δx) |a| = 0.5 ≤ 1` for every `Δx > 0`.

### 4. Trailing factor in the Section 4.2 quadrature formula

- **Source location**: `AIMS_HHMT-arxiv-v1.tex`, Section 4.2, quadrature definition of `\hat{L}(t)`,
  line 1533.
- **Note**: The quadrature equation for `\hat{L}(t)` appends an extraneous trailing factor
  `\hat{L}(t)` at the end of the right-hand side defining `\hat{L}(t)`.
- **Lean counterexample**: `Papers.arxiv_2410_21890.counterexample_literal_L_hat_fails` in
  `DiscreteMultiDimBenchmark.lean` evaluates the cellwise Gauss--Legendre sum on `[0, 1]^2` with
  one cell (`|C| = 1`), `P = 0` (`α₀ = 2`), `w = (1, 1)`, and `μ = 0`: the quadrature sum equals
  `2`, whereas the literal equation `Lhat = S * Lhat` forces `Lhat = 0 ≠ 2`.
- **Amended definition**: Omitting the trailing `\hat{L}(t)` factor yields
  `Papers.arxiv_2410_21890.gaussLegendreLyapunov2D` in `DiscreteMultiDimBenchmark.lean`.

## Source & Attribution

- **Title**: *Numerical Boundary Control of Multi-Dimensional Hyperbolic Equations*
- **Author(s)**: Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein
- **Copyright**: Copyright © 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein
  (retained under the source license)
- **Source**: [arXiv:2410.21890](https://arxiv.org/abs/2410.21890) (formalized version:
  `arXiv:2410.21890v1`, 2024-10-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without any
  representations or warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2410_21890.lean`,
  `Papers/arxiv_2410_21890/*.lean`, and `README.md`) is an AI-generated adaptation of
  the mathematical definitions, theorem statements, and proofs in `arXiv:2410.21890v1`. Adapted
  from the original preprint; no endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

Every mathematical definition, problem statement, lemma, theorem, remark, and analytical benchmark
configuration of `arXiv:2410.21890v1` is formalized and proved with zero `sorry`s under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional custom axioms. All
declarations live inside `namespace Papers.arxiv_2410_21890`.

* **Continuous hyperbolic and viscous problems (Sections 2 and 2.1)**: multi-dimensional
  diagonalizable linear hyperbolic IBVP, $L^2(\Omega)$ exponential stability, exponentially weighted
  $L^2$ Lyapunov stability (`ContinuousSystem.lean`, `ContinuousLyapunov.lean`), and the viscous
  scalar advection-diffusion IBVP on axis-aligned boxes with perturbed exponential Lyapunov decay
  (`ViscousDiffusion.lean`).
* **1D and multi-D discrete Lyapunov decay (Sections 2.2, 3.1, and 3.2)**: 1D scalar finite-volume
  3-point scheme, monotonicity / discrete maximum principle, six-term discrete residuals,
  non-exponential and exponential discrete Lyapunov decay, exact decay identity
  (`DiscreteOneDim.lean`, `DiscreteOneDimDecay.lean`), and the multi-dimensional Cartesian
  dimensional-splitting 3-point scheme, CFL monotonicity, Fubini slice decomposition, and polynomial
  and exponential discrete Lyapunov decay (`DiscreteMultiDim.lean`, `DiscreteMultiDimDecay.lean`).
* **Analytical test configurations, quadrature, EoC, and formalization notes (Sections 4.1 and 4.2)**:
  1D analytical benchmark (`DiscreteOneDimDecay.lean`), 2D analytical benchmark configuration on
  $(0, 1)^2$ and $B(0, 1)$ with closed-loop boundary feedback (`Benchmark2D.lean`), cellwise
  Gauss--Legendre Lyapunov quadrature, dyadic EoC identities, closed-loop finite-volume 2D
  benchmark, and counterexamples plus repairs for the statement discrepancies logged in
  `## Formalization Notes` (`DiscreteMultiDimBenchmark.lean`). Section 4 also displays C++
  `MultiWave` floating-point adaptive discontinuous Galerkin plots (Figures 1–5) and tables
  (Tables 1–2); the formalization verifies all exact analytical test configurations, feedback laws,
  quadrature and EoC formulas, and closed-loop finite-volume properties underlying those experiments.

## Module-to-Section Map

| Module | Source Sections & Results | Principal Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2410_21890.lean`](Papers/arxiv_2410_21890/) | Entrypoint re-export | Imports all 9 submodules |
| [`ContinuousSystem.lean`](Papers/arxiv_2410_21890/ContinuousSystem.lean) | Sec. 2 (General IBVP eq. (1), Def. 2.2, eq. (4)) | `IsHyperbolicIBVPSolution`, `IsL2ExpStable`, `lyapunovFunctional`, `matrix_lyapunov_condition_iff` |
| [`ContinuousLyapunov.lean`](Papers/arxiv_2410_21890/ContinuousLyapunov.lean) | Sec. 2, Thm. 2.3 (eqs. (2)–(8)) | `exponential_stability_lyapunov`, `exponential_stability_lyapunov_matrix`, `exponential_stability_lyapunov_lipschitz`, `l2NormSq_decay_of_lyapunov_decay` |
| [`ViscousDiffusion.lean`](Papers/arxiv_2410_21890/ViscousDiffusion.lean) | Sec. 2.1 (Scalar IBVP with diffusion eq. (9), Lemma 2.5, eqs. (10)–(13)) | `isViscousIBVPSolution`, `viscousLyapunov_le_of_pde`, `viscousLyapunov_le_of_ibvp`, `exists_viscous_ibvp_witness`, `not_viscousLyapunov_le_of_literalOpposingRightPoint` |
| [`DiscreteOneDim.lean`](Papers/arxiv_2410_21890/DiscreteOneDim.lean) | Sec. 3.1 (1D scalar IBVP eq. (28), eq. (29), Thm. 3.1 Parts I–II) | `solvesScalarIBVP1D`, `runThreePoint1D`, `runThreePoint1D_bounded`, `discLyapunov1D_diff_part1`, `discLyapunov1D_diff_le_part2` |
| [`DiscreteOneDimDecay.lean`](Papers/arxiv_2410_21890/DiscreteOneDimDecay.lean) | Sec. 3.1 (Thm. 3.1 Parts III–IV, Remark 3.2), Sec. 4.1 | `discLyapunov1D_nonexp_decay`, `decay_discr_Lyapunov_theorem_1D`, `equality_in_discr_rate_1D`, `test1D_benchmark_nonvacuous`, `literal_cfl_timestep_violates_cfl` |
| [`DiscreteMultiDim.lean`](Papers/arxiv_2410_21890/DiscreteMultiDim.lean) | Sec. 2.2 (Scalar IBVP eq. (16), eq. (18)), Sec. 3.2 | `isScalarIBVPSolutionMD`, `wStage`, `wStage_mem_Icc_of_cfl`, `discLyapunovMD`, `discLyapunovMD_eq_sum_slice`, `stageResidualMD` |
| [`DiscreteMultiDimDecay.lean`](Papers/arxiv_2410_21890/DiscreteMultiDimDecay.lean) | Sec. 2.2, Thm. 2.7 (eqs. (22)–(27)), Sec. 3.2 | `discLyapunovMD_stage_step`, `discLyapunovMD_poly_decay`, `decay_discLyapunovMD`, `decay_discLyapunovMD_wStage` |
| [`Benchmark2D.lean`](Papers/arxiv_2410_21890/Benchmark2D.lean) | Sec. 4.2 (2D feedback control integral and initial data `w₀`) | `unitSquare2D`, `testMu_satisfies_lyapunov_pde`, `testFeedbackControlScalar_inflow_eq_outflow`, `exists_nonvacuous_witness_unitSquare2D`, `exists_nonvacuous_witness_ball2D` |
| [`DiscreteMultiDimBenchmark.lean`](Papers/arxiv_2410_21890/DiscreteMultiDimBenchmark.lean) | Sec. 2.2 counterexample, Sec. 4.2 (quadrature `\hat{L}(t)` and empirical order of convergence) | `counterexample_literal_multid_control_fails`, `gaussLegendreLyapunov2D`, `counterexample_literal_L_hat_fails`, `empiricalConvergenceOrder_eq_log_div_log_four`, `empiricalConvergenceOrder_power_law`, `intended_domain_multid_benchmark` |
