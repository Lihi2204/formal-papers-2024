# `arxiv-2401.02919` — Optimal Strategy for Trail Running with Nutrition and Fatigue Factors

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of:

> Bogna Jaszczak and Łukasz Płociniczak, *Optimal strategy for trail running with nutrition and
> fatigue factors*, arXiv:2401.02919 (`main.tex`).

Exported via umbrella module `Papers/arxiv-2401.02919.lean` (`'Papers.arxiv_2401_02919'`) inside
`namespace Papers.arxiv_2401_02919`, depending exclusively on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

## Formalization Notes

Paper: Bogna Jaszczak and Łukasz Płociniczak, *Optimal strategy for trail running with nutrition
and fatigue factors* (`main.tex`).

Each entry below follows the 4-point Formalization notes:
(1) exact source location, (2) mathematical explanation of the error/counterexample,
(3) compiling Lean counterexample theorem(s) satisfying all remaining original hypotheses, and
(4) sharp compiling amended theorem(s).

---

### Note 1: Initial-Time Infeasibility of `E(0) = 1` under `E(t) ≤ 1` when `v(0) = 0` and `κ + φ N(0) > 0`

1. **Source location**: `main.tex`, Section 2.1, velocity, energy, fatigue, and energy-constraint
   equations (`eqn:VelocityEq`, line 108; `eqn:EnergyEq`, line 116; `eqn:FatigueEq`, line 120;
   `eqn:ConstraintEnergy`, line 211: `0 ≤ E ≤ E_0` with `E(0) = E_0`); Section 2.2, nondimensional
   state system (`eqn:MainEqNondim`, lines 255–264: `v(0) = 0`, `E(0) = 1`, `Q(0) = 0`,
   `dE/dt = κ - χ f v + φ N - ω Q`, `0 ≤ f ≤ 1`, `0 ≤ E ≤ 1`) and Table 5 (`tab:NondimConstants`,
   lines 266–283: `κ = 62.86 > 0`, `φ = 13.91 > 0`).
2. **Mathematical explanation**: At `t = 0`, the runner starts from rest (`v(0) = 0`) with zero
   fatigue (`Q(0) = 0`) and full energy (`E(0) = 1`). Regardless of the measurable control
   `f : ℝ → ℝ` with `f(t) ∈ [0, 1]` a.e., continuity of `v`, `Q`, and `N` forces mechanical work
   `χ f(t) v(t) → 0` and fatigue loss `ω Q(t) → 0` as `t → 0⁺`, while aerobic and nutritional supply
   satisfy `κ + φ N(0) > 0`. Consequently `E'(t) ≥ (κ + φ N(0)) / 2 > 0` for a.e. small `t > 0`, so
   `E(t) > 1` on `(0, δ]`, violating the upper tank constraint `E(t) ≤ 1` immediately! Thus the
   admissible set of `eqn:MainEqNondim` with strict initial equality `E(0) = 1` is empty
   for all positive physiological supply rates (including the paper's Table 5 benchmark).
   Physically, either the runner begins slightly below tank saturation (`E(0) = E₀ ∈ [0, 1)`) so an
   initial sprint draws `E` below `1`, or `E ≤ 1` acts as a physiological glycogen/anaerobic tank
   ceiling where excess supply at `E = 1` is spilled via a nonnegative Skorokhod overflow rate
   `w(t) ≥ 0` supported on `{t | E(t) = 1}` (`dE/dt = κ - χ f v + φ N - ω Q - w`).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2401.02919/Model.lean`):
   - `Papers.arxiv_2401_02919.not_exists_caratheodoryTrailProcess_unit_init`: proves `¬ ∃ x v E Q f,
     IsCaratheodoryTrailProcess ι β γ κ χ φ ω x₀ 0 1 0 α N x v E Q f` for every continuous `α`,
     continuous `N` on `[0, 1]`, and `0 < κ + φ * N 0` (covering all measurable controls
     `f(t) ∈ [0, 1]` a.e.).
   - `Papers.arxiv_2401_02919.not_exists_piecewiseTrailProcess_unit_init`: corollary refuting existence of any
     piecewise-`C¹` solution from `v(0) = 0, E(0) = 1, Q(0) = 0` when `0 < κ + φ * N 0`.
   - `Papers.arxiv_2401_02919.not_exists_caratheodoryTrailProcess_table4`: concrete refutation at the exact Table 5
     20 km benchmark parameters (`ι = 8686.57, β = 12718.69, γ = 97.97, κ = 62.86, χ = 70.02,
     φ = 13.91, ω = 24.45`).
4. **Sharp amended theorems** (`Papers/arxiv-2401.02919/Model.lean` and
   `Papers/arxiv-2401.02919/Existence.lean`):
   - **Sub-capacity repair (`0 ≤ E₀ < 1`)**: `Papers.arxiv_2401_02919.exists_piecewiseTrailProcess_of_subcap_init`
     (nonempty feasible sprint trajectory when `0 < E₀ < 1`) and
     `Papers.arxiv_2401_02919.exists_max_distance_caratheodoryTrailProcess_subcap` /
     `Papers.arxiv_2401_02919.exists_max_distance_caratheodoryTrailProcess_active_half` (Filippov global optimal
     solution existence).
   - **Tank-overflow repair (`E(0) = 1` with Skorokhod overflow `w ≥ 0`, `w(t)(1 - E(t)) = 0`)**:
     `Papers.arxiv_2401_02919.IsOverflowTrailProcess`, `Papers.arxiv_2401_02919.exists_overflowTrailProcess_unit_init`,
     `Papers.arxiv_2401_02919.exists_bounded_overflow_of_isOverflowTrailProcess`,
     `Papers.arxiv_2401_02919.exists_max_distance_overflowTrailProcess`, and
     `Papers.arxiv_2401_02919.exists_max_distance_overflowTrailProcess_unit_init` (unconditional optimal existence
     from `(0, 0, 1, 0)` on any Lipschitz mountain route).

---

### Note 2: Omitted Gravitational Term `-β λ_v sin(α(x))` in the Printed Hamiltonian (`eqn:Hamiltonian`)

1. **Source location**: `main.tex`, Section 3, printed Hamiltonian
   (`eqn:Hamiltonian`, lines 294–296) vs position costate equation (`eqn:lambdaX`, line 304).
2. **Mathematical explanation**: The printed Hamiltonian (`eqn:Hamiltonian`) writes
   `H = λ_x v + ι λ_v (f - v) + λ_E (κ - χ f v + φ N - ω Q) + λ_Q (f v) + η E (1 - E)`, omitting the
   gravitational drift `-β sin(α(x))` from the drag-free velocity equation `dv/dt = ι(f - v) -
   β sin(α(x))`. Because the printed expression has no dependence on `x`, its negative partial
   derivative `-∂H_printed/∂x` is identically `0`, contradicting the position costate equation (`eqn:lambdaX`,
   line 304: `dλ_x/dt = -∂H/∂x = β λ_v cos α (dα/dx)`) whenever `β ≠ 0`, `λ_v ≠ 0`, `cos α ≠ 0`,
   and `dα/dx ≠ 0`. Including `-β λ_v sin(α(x))` restores exact Pontryagin adjoint consistency across
   all four state variables `(x, v, E, Q)`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2401.02919/AdjointSwitching.lean`):
   - `Papers.arxiv_2401_02919.hasDerivAt_printedTrailHamiltonian_x` and
     `Papers.arxiv_2401_02919.printedTrailHamiltonian_neg_deriv_x_ne_adjoint`: proves `-∂H_printed/∂x = 0` and
     exhibits strictly positive parameters (`β > 0, lv ≠ 0, cos(α(x)) * α'(x) ≠ 0`) where
     `-∂H_printed/∂x ≠ β * lv * cos(α(x)) * α'(x)`.
4. **Sharp amended theorems** (`Papers/arxiv-2401.02919/AdjointSwitching.lean`):
   - `Papers.arxiv_2401_02919.trailHamiltonian`: defines the complete Pontryagin Hamiltonian including
     `-β * lv * Real.sin (α x)`.
   - `Papers.arxiv_2401_02919.hasDerivAt_trailHamiltonian_x`, `Papers.arxiv_2401_02919.hasDerivAt_trailHamiltonian_v`,
     `Papers.arxiv_2401_02919.hasDerivAt_trailHamiltonian_E`, and `Papers.arxiv_2401_02919.hasDerivAt_trailHamiltonian_Q`: prove
     that `-∂H/∂x`, `-∂H/∂v`, `-∂H/∂E`, and `-∂H/∂Q` match the four costate equations
     (`eqn:lambdaX`–`eqn:lambdaQ`) identically.

---

### Note 3: Unconditional `λ_E(t) > 0` and `λ_Q(t) < 0` on `[0, 1)` in Lemma 1 (`lem:lambdas`)

1. **Source location**: `main.tex`, Section 3, Lemma 1
   (`lem:lambdas`, lines 322–325: *"$\lambda_E(t)$ is positive and $\lambda_Q(t)$ is negative
   for $t \in [0, 1)$"*).
2. **Mathematical explanation**: Integrating the energy costate ODE (`eqn:lambdaE`: `dλ_E/dt = η (2E - 1)`) and
   fatigue costate ODE (`eqn:lambdaQ`: `dλ_Q/dt = ω λ_E`) backward from `λ_E(1) = 0, λ_Q(1) = 0` gives
   `λ_E(t) = ∫_t^1 η(s)(1 - 2E(s)) ds` and `λ_Q(t) = -ω ∫_t^1 λ_E(s) ds`. Two distinct failure modes
   occur under valid complementarity (`η ≥ 0`, `η E (1 - E) = 0`):
   - **Ample-energy interior regime**: if `0 < E(s) < 1` on `[t, 1]`, complementarity forces
     `η(s) = 0` on `[t, 1]`, so `λ_E(t) = 0` and `λ_Q(t) = 0` (neither strictly positive nor
     strictly negative).
   - **Terminal upper-boundary regime**: if `E(s) = 1` with `η(s) > 0` near the finish `[t_u, 1]`
     (and no later lower-boundary `E = 0` phase), then `1 - 2E(s) = -1 < 0`, so `λ_E(t) < 0` and
     `λ_Q(t) > 0` (the exact opposite signs of Lemma 1!).
   Strict positivity `λ_E(t) > 0` holds if and only if `∫_t^1 η(s)(1 - 2E(s)) ds > 0` (for example,
   when the race ends on or after an active lower-boundary depletion phase `E = 0, η > 0` not
   outweighed by upper-boundary `E = 1` penalty).
3. **Compiling Lean counterexamples** (`Papers/arxiv-2401.02919/AdjointSwitching.lean`):
   - `Papers.arxiv_2401_02919.counterexample_lemma1_interior_zero`: constructs a full primal/adjoint solution with
     `0 < E < 1` on `[0, 1]` satisfying `IsTrailComplementarityOn`, `IsTrailAdjointOn`, and
     `IsTrailAdjointTerminal` for which `λ_E(t) = 0` and `λ_Q(t) = 0` for all `t ∈ [0, 1]`.
   - `Papers.arxiv_2401_02919.counterexample_lemma1_upper_boundary_neg`: constructs a valid adjoint/complementarity
     trajectory with `0 < ω` and `E ≡ 1, η > 0` on `[0, 1]` satisfying `IsTrailComplementarityOn`,
     `IsTrailAdjointOn`, and `IsTrailAdjointTerminal` for which `λ_E(t) < 0` and `λ_Q(t) > 0` for
     all `t ∈ [0, 1)`.
4. **Sharp amended theorems** (`Papers/arxiv-2401.02919/AdjointSwitching.lean`):
   - `Papers.arxiv_2401_02919.trailAdjoint_lambdaE_eq_integral` and `Papers.arxiv_2401_02919.trailAdjoint_lambdaQ_eq_neg_mul_integral`
     (exact backward costate integral representations).
   - `Papers.arxiv_2401_02919.trailAdjoint_lambdaE_pos_iff`: `0 < λ_E(t) ↔ 0 < ∫ s in t..1, η s * (1 - 2 * E s)`.
   - `Papers.arxiv_2401_02919.trailAdjoint_lambdaE_pos_of_lt_one` and
     `Papers.arxiv_2401_02919.trailAdjoint_lambdaE_pos_of_terminal_zero_subarc` (sufficient conditions when no
     `E = 1` support occurs on `[t, 1]` and `η > 0` on a subinterval where `E = 0`) and
     `Papers.arxiv_2401_02919.trailAdjoint_lambdaQ_neg_of_lambdaE_pos` (`0 < ω` and `λ_E > 0` on `(t, 1)` imply
     `λ_Q(t) < 0`).

---

### Note 4: Qualitative Sufficiency, Flat-Route 5-Phase Necessity, and Uphill GLC Gaps in Theorem 1 (`thm:optimalSolution`)

1. **Source location**: `main.tex`, Section 3, Theorem 1
   (`thm:optimalSolution`) and its proof (lines 353–393, including `eqn:GLC` and lines
   388–392).
2. **Mathematical explanation**: Theorem 1 contains three distinct mathematical overstatements as
   written:
   - **(a) Flat-route 5-phase necessity fails in the high-supply / short-race regime**: Theorem 1
     asserts that when `α ≡ 0`, *"the optimal solution has precisely the following structure: the
     initial maximal-force subarcs, the interior arc followed by the maximal-energy subarc, again
     the interior subarc and finally the zero-energy subarc."* However, when `0 < E₀ < 1` (or
     `E₀ = 1` under tank overflow) and aerobic/nutritional supply relative to work/fatigue keeps
     `E(t) ∈ (0, 1)` throughout `[0, 1]` under full propulsion `f ≡ 1`, Duhamel velocity comparison
     implies `v(t) ≤ v_sprint(t)` pointwise for every measurable control `f(t) ∈ [0, 1]`, with
     equality `x(1) = x_sprint(1)` if and only if `f = 1` a.e. on `[0, 1]`. Thus the 1-phase pure
     sprint `f ≡ 1` is uniquely globally optimal, with zero interior or boundary singular subarcs!
   - **(b) Qualitative subarc composition is not sufficient without Pontryagin adjoint calibration**:
     Simply concatenating an initial maximal-force subarc `f = 1` with an interior singular-formula
     subarc `f = f_int` without matching the Pontryagin adjoint switching conditions `ψ(t) ≥ 0` on
     `f = 1` and `ψ(t) = 0` on singular arcs can switch strictly too early and yield strictly smaller
     distance than `f ≡ 1`.
   - **(c) Upper-boundary (`E = 1`) singular subarcs do not satisfy GLC for arbitrary `α₀ > 0`**:
     Lines 389–392 reduce the `E = 1` Generalized Legendre–Clebsch expression to
     `2 χ² v² η + (ι²/v) λ_x - (ι β / v)(χ λ_E - λ_Q) sin α ≥ 0` and claim the last summand is
     negative on `(-π/2, α₀)` for some `α₀ > 0`. On uphill slopes `0 < α < π/2`, `sin α > 0`, so
     `-(ι β / v)(χ λ_E - λ_Q) sin α < 0` when `χ λ_E - λ_Q > 0`; if `sin α` exceeds the explicit
     cutoff `(2 χ² v³ η + ι² λ_x) / (ι β (χ λ_E - λ_Q))` (or `(ι λ_x) / (β (χ λ_E - λ_Q))` for the
     quadratic calibration damping), both `trailGLC` and `trailCalibrationDamping` become strictly
     negative.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2401.02919/FlatSprint.lean` and
   `Papers/arxiv-2401.02919/Calibration.lean`):
   - `Papers.arxiv_2401_02919.counterexample_thm1_flat_one_phase_unique_optimal`,
     `Papers.arxiv_2401_02919.witness_flat_one_phase_unique_optimal`,
     `Papers.arxiv_2401_02919.counterexample_thm1_flat_one_phase_overflow_unique_optimal`, and
     `Papers.arxiv_2401_02919.witness_flat_one_phase_overflow_unique_optimal`: prove with **all six
     physiological parameters strictly positive** (`0 < ι, β, κ, χ, φ, ω`) and logistic nutrition
     `nutritionRate` from rest `v(0) = 0` on `α ≡ 0` that the 1-phase pure sprint `f ≡ 1` is the
     unique global distance maximizer (any multi-phase competitor with `f ≤ c < 1` on a nontrivial
     subinterval achieves strictly smaller distance).
   - `Papers.arxiv_2401_02919.counterexample_thm1_suboptimal_bang_singular_switch`: constructs a concrete 2-phase
     trajectory (`f = 1` on `[0, 1/2]` followed by interior effort on `(1/2, 1]`) with `0 < E < 1`
     everywhere and strictly positive parameters that achieves strictly less distance than `f ≡ 1`.
   - `Papers.arxiv_2401_02919.counterexample_thm1_uphill_glc_violation` and
     `Papers.arxiv_2401_02919.exists_not_trailCalibrationDamping_nonneg`: exhibit strictly positive physiological
     parameters (`0 < ι, β, χ, ω, v, lE, η`, `lQ < 0`, `lx = 1`) and uphill slope
     `α = π / 6 ∈ (0, π / 2)` satisfying `ψ = 0`, `ψ' = 0`, and `η = trailBoundaryPenalty` at
     `E = 1` for which `trailGLC < 0` and `trailCalibrationDamping < 0`.
4. **Sharp amended theorems** (`Papers/arxiv-2401.02919/Calibration.lean` and
   `Papers/arxiv-2401.02919/AdjointSwitching.lean`):
   - `Papers.arxiv_2401_02919.trailGLCUpperReduced_nonneg_iff` and
     `Papers.arxiv_2401_02919.trailCalibrationDamping_nonneg_of_upperBoundary_iff`: exact `↔` slope cutoffs on
     upper-boundary (`E = 1`) singular subarcs.
   - `Papers.arxiv_2401_02919.max_distance_of_calibrated_constantSlope`,
     `Papers.arxiv_2401_02919.max_distance_of_calibrated_constantSlope_overflow`, and
     `Papers.arxiv_2401_02919.eqOn_vel_pos_of_max_distance_calibrated_constantSlope`: global distance optimality
     and `(v, x)` trajectory uniqueness via the quadratic Pontryagin calibration potential
     `Papers.arxiv_2401_02919.trailCalibrationPotential`.
   - `Papers.arxiv_2401_02919.max_distance_and_unique_of_calibrated_subarc_constantSlope`,
     `Papers.arxiv_2401_02919.max_distance_and_unique_of_calibrated_flat`, and
     `Papers.arxiv_2401_02919.max_distance_of_calibrated_variableTerrain`: amended Theorem 1 proving that any
     Pontryagin-calibrated trajectory whose subarcs off `F_d` have `0 < lE` and lie in the bang /
     interior (`η = 0`), lower-boundary (`E = 0`), or slope-admissible upper-boundary (`E = 1`)
     regimes (including the 5-phase flat-route trajectory whenever primal-feasible, as well as
     interior singular trajectories witnessed in `Papers.arxiv_2401_02919.exists_calibrated_flat_singular_optimal`)
     satisfies `0 < trailCalibrationDamping`, `0 < trailGLC`, and unique global distance optimality.

---

### Informational Typographical Notes (No Extra Repair Hypotheses Required)

- **Nondimensional upper bound `1` vs `F` in `eqn:OptimalSolution` (line 348)**: The display
  (`eqn:OptimalSolution`) prints `F` in the `ψ(t) > 0` branch of the nondimensional candidate
  control, whereas lines 263 and 334 establish the nondimensional maximal force bound `1` (`f = F`
  before scaling corresponds to `f* = 1` after scaling). `Papers.arxiv_2401_02919.trailCandidateControl` uses the
  nondimensional bound `1` directly, matching line 334 and `eqn:MainEqNondim`.
- **Unit label for `k` in Table 1 (`tab:Model`, line 84) vs Table 3
  (`tab:carbs_oxidation_Nt`, lines 188–203)**: Table 1 lists `k = 1.353 1/s` from a curve
  fit plotted in minutes (`images/nutrition_curve.pdf`), whereas Table 3 corresponds to a multihour
  oxidation timescale (`k ≈ 2.62 h⁻¹`). All analytic carbohydrate oxidation theorems in
  `Papers/arxiv-2401.02919/Model.lean` (`Papers.arxiv_2401_02919.nutritionRate_eq_bernoulliLogisticIVP`,
  `Papers.arxiv_2401_02919.integral_nutritionRate`) are proved symbolically for arbitrary `0 < k`, `0 < M`,
  `0 < N₀`, and `0 ≤ T`.

## Source & Attribution

- **Title**: *Optimal strategy for trail running with nutrition and fatigue factors*
- **Author(s)**: Bogna Jaszczak, Łukasz Płociniczak
- **Copyright**: Copyright © 2024 Bogna Jaszczak, Łukasz Płociniczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02919v1 (`arXiv:2401.02919v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Breakdown

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| `Papers/arxiv-2401.02919/Model.lean` | 1,400 | Generalized dimensional Keller dynamics, `\dot{V}O_{2\max}` race-duration & altitude scaling, logistic carbohydrate oxidation via `PaperLib.Analysis.ODE.PeriodicBernoulli`, cumulative work–fatigue cancellation, 7-constant nondimensional scaling equivalence, Carathéodory / piecewise-`C¹` / Skorokhod tank-overflow processes, Note 1 infeasibility proofs & repairs |
| `Papers/arxiv-2401.02919/Existence.lean` | 1,325 | Uniform Grönwall velocity & state bounds, Skorokhod minimal-overflow `L¹` bound, standard Lean axioms Filippov optimal control existence via `PaperLib.Optimization.Control.TrajectoryCompactness`, sub-capacity & unit-initial overflow corollaries, open-control `(0, 1)` non-existence counterexample |
| `Papers/arxiv-2401.02919/AdjointSwitching.lean` | 1,451 | Note 2 refutation of omitted gravitational term in `eqn:Hamiltonian` & repaired Pontryagin Hamiltonian, state-constraint complementarity, costate ODEs & terminal conditions, backward costate integrals, Note 3 counterexamples & sharp `λ_E > 0, λ_Q < 0` characterization, switching function & 1st/2nd total derivatives, boundary/interior singular controls & terrain-curvature cancellation, Generalized Legendre–Clebsch conditions |
| `Papers/arxiv-2401.02919/Calibration.lean` | 1,303 | Quadratic Pontryagin calibration potential cancelling `(f - f*)(v - v*)` bilinear terms, calibration velocity-damping & GLC identity, Carathéodory integral dissipation identities, amended Theorem 1 global optimality & `(v, x)` uniqueness on constant-slope, flat, and `C¹` variable terrain, closed-form singular-control optimal witness |
| `Papers/arxiv-2401.02919/FlatSprint.lean` | 713 | Exact Duhamel flat-sprint distance-gap identity, a.e. uniqueness of full-sprint maximizers, Note 4 counterexamples to Theorem 1 (1-phase flat sprint unique global optimality for positive parameters, suboptimal uncalibrated bang+singular switch, steep-uphill `E = 1` GLC violation) |
| `Papers/arxiv-2401.02919/RaceBenchmarks.lean` | 954 | Distance-maximization vs finish-time-minimization equivalence, horizontal GPX `dx/dt = v cos α` vs trail arclength (`cos α = 1 ↔ α = 0`), 20 km flat-race nondimensional constant & aerodynamic drag ratio (`< 1.2%`) verification, 2023 Golden Trail World Series 5-race benchmark accuracy (`< 5%` on alpine marathons, `< 14%` overall) |

---

## Layer 1–3 Reuse (`Mathlib` & `PaperLib`)

Zero duplicate infrastructure was introduced; the formalization builds directly on canonical Layer 1
and Layer 3 modules:

- **`PaperLib.Analysis.ODE.PeriodicBernoulli`**: `ODE.IsBernoulliLogisticSolOn`,
  `ODE.bernoulliLogisticIVP`, uniqueness (`ODE.eqOn_bernoulliLogisticIVP_of_isBernoulliLogisticSolOn`),
  comparison (`ODE.bernoulliLogistic_upper_comparison_Ici`), and asymptotic saturation
  (`ODE.tendsto_abs_sub_bernoulliPeriodicSol_nhds_zero`) drive the exogenous carbohydrate oxidation
  ODE (`eqn:NutritionEq`–`eqn:Nutrition`).
- **`PaperLib.Analysis.ODE.Caratheodory`**: `AbsolutelyContinuousOnInterval` and Carathéodory
  integral-derivative equivalences (`ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral`)
  underpin the primal/adjoint calibration integral identities against general measurable competitors.
- **`PaperLib.Optimization.Control.TrajectoryCompactness`**: convex-valued Filippov trajectory
  compactness (`Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`, constructed via
  Mazur's lemma, Banach–Alaoglu in `L²`, and Arzelà–Ascoli) powers standard Lean axioms measurable optimal
  control existence for both standard and Skorokhod-overflow trail processes.
- **`PaperLib.Optimization.Control.MaximumPrinciple.Basic`**: Pontryagin Hamiltonian maximization
  conventions align with the state-constrained trail Hamiltonian and switching calculus.

---

## Source-to-Lean Correspondence Summary

| Source Item (`main.tex`) | Key Lean Declarations |
|:--- |:--- |
| Sec. 2.1 (`x(T) = ∫_0^T v`, time–distance duality) | `Papers.arxiv_2401_02919.isMaxDistanceAt_iff_isMinTimeForDistance`, `Papers.arxiv_2401_02919.isMaxDistanceAt_integral_iff_isMinTimeForDistance` |
| `eqn:VelocityEq`–`eqn:FatigueEq`, `eqn:ConstraintForce`–`eqn:ConstraintEnergy` | `Papers.arxiv_2401_02919.dimVelocityRHS`, `Papers.arxiv_2401_02919.dimEnergyRHS`, `Papers.arxiv_2401_02919.dimFatigueRHS`, `Papers.arxiv_2401_02919.IsDimTrailSolOn`, `Papers.arxiv_2401_02919.dimTrailSol_energy_add_fatigue_div` |
| `eq:fd`, `eq:fa`, `eqn:sigmaFract` | `Papers.arxiv_2401_02919.vo2maxToPower`, `Papers.arxiv_2401_02919.raceDurationFactor`, `Papers.arxiv_2401_02919.altitudeFactor`, `Papers.arxiv_2401_02919.effectiveMetabolicSupply` |
| `eqn:NutritionEq`, `eqn:Nutrition`, Table 3 | `Papers.arxiv_2401_02919.nutritionLogisticRHS`, `Papers.arxiv_2401_02919.nutritionRate`, `Papers.arxiv_2401_02919.nutritionRate_eq_bernoulliLogisticIVP`, `Papers.arxiv_2401_02919.integral_nutritionRate` |
| Sec. 2.2, Table 4 (`tab:scales`), `eqn:MainEqNondim`, Table 5 (`tab:NondimConstants`) | `Papers.arxiv_2401_02919.nondimIota`..`Papers.arxiv_2401_02919.nondimOmega`, `Papers.arxiv_2401_02919.isDimTrailSolOn_iff_nondim`, `Papers.arxiv_2401_02919.flat20km_nondim_constants_approx`, `Papers.arxiv_2401_02919.flat20km_drag_ratio_bounds`, `Papers.arxiv_2401_02919.not_exists_caratheodoryTrailProcess_unit_init` |
| Sec. 3, `eqn:OptimalControl` & Filippov existence | `Papers.arxiv_2401_02919.exists_max_distance_caratheodoryTrailProcess`, `Papers.arxiv_2401_02919.exists_max_distance_overflowTrailProcess`, `Papers.arxiv_2401_02919.exists_max_distance_overflowTrailProcess_unit_init` |
| `eqn:Hamiltonian`–`eqn:lambdaQ`, terminal costates | `Papers.arxiv_2401_02919.printedTrailHamiltonian_neg_deriv_x_ne_adjoint`, `Papers.arxiv_2401_02919.trailHamiltonian`, `Papers.arxiv_2401_02919.IsTrailComplementarityOn`, `Papers.arxiv_2401_02919.IsTrailAdjointOn`, `Papers.arxiv_2401_02919.IsTrailAdjointTerminal`, `Papers.arxiv_2401_02919.trailAdjoint_lambdaX_eq_one_of_alpha_deriv_zero` |
| Lemma 1 (`lem:lambdas`) | `Papers.arxiv_2401_02919.counterexample_lemma1_interior_zero`, `Papers.arxiv_2401_02919.counterexample_lemma1_upper_boundary_neg`, `Papers.arxiv_2401_02919.trailAdjoint_lambdaE_pos_iff`, `Papers.arxiv_2401_02919.trailAdjoint_lambdaE_pos_of_lt_one`, `Papers.arxiv_2401_02919.trailAdjoint_lambdaE_pos_of_terminal_zero_subarc`, `Papers.arxiv_2401_02919.trailAdjoint_lambdaQ_neg_of_lambdaE_pos` |
| `eqn:switchingFunction`, `eqn:OptimalSolution` | `Papers.arxiv_2401_02919.trailSwitching`, `Papers.arxiv_2401_02919.trailCandidateControl`, `Papers.arxiv_2401_02919.isMaxOn_trailHamiltonian_trailCandidateControl` |
| `eqn:fInterior`, `eqn:fBoundary`, `eqn:etaValue`, `eqn:GLC` | `Papers.arxiv_2401_02919.trailSwitchingDeriv`, `Papers.arxiv_2401_02919.trailSwitchingSecondDeriv`, `Papers.arxiv_2401_02919.trailBoundaryControl`, `Papers.arxiv_2401_02919.trailBoundaryPenalty`, `Papers.arxiv_2401_02919.trailInteriorControl`, `Papers.arxiv_2401_02919.trailGLC`, `Papers.arxiv_2401_02919.trailGLCUpperReduced_nonneg_iff` |
| Theorem 1 (`thm:optimalSolution`) | `Papers.arxiv_2401_02919.trailCalibrationPotential`, `Papers.arxiv_2401_02919.trailCalibrationDamping`, `Papers.arxiv_2401_02919.max_distance_of_calibrated_constantSlope`, `Papers.arxiv_2401_02919.max_distance_and_unique_of_calibrated_subarc_constantSlope`, `Papers.arxiv_2401_02919.max_distance_and_unique_of_calibrated_flat`, `Papers.arxiv_2401_02919.max_distance_of_calibrated_variableTerrain`, `Papers.arxiv_2401_02919.counterexample_thm1_flat_one_phase_unique_optimal`, `Papers.arxiv_2401_02919.counterexample_thm1_suboptimal_bang_singular_switch`, `Papers.arxiv_2401_02919.counterexample_thm1_uphill_glc_violation` |
| Sec. 4, `eqn:finalTimeXValue`, `eqn:distanceModified`, Tables 6–7 | `Papers.arxiv_2401_02919.IsHorizontalGPXDisplacementOn`, `Papers.arxiv_2401_02919.horizontalGPX_eq_arclength_iff_flat`, `Papers.arxiv_2401_02919.GoldenTrailRace2023`, `Papers.arxiv_2401_02919.relFinishTimeError_alpine_marathons_lt_five_percent`, `Papers.arxiv_2401_02919.relFinishTimeError_lt_fourteen_percent` |

---
