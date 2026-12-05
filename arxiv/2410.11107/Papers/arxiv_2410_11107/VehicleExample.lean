module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob W. Knaup, Panagiotis Tsiotras,
   "Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems
   Subject to Unbounded Disturbances", arXiv:2410.11107, https://arxiv.org/abs/2410.11107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_11107.Defs

import Mathlib.Analysis.Convex.Combination
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Numerical Example: Vehicle Lateral Control and Intended-Domain Non-Vacuity

Formalizes Section 4 (`Numerical Example`) of Knaup and Tsiotras (`arXiv:2410.11107`),
together with explicit intended-domain non-vacuity checks under standard Lean axioms.

## Main declarations

- `bicycleNonlinearDynamics`: Nonlinear kinematic bicycle dynamics in curvilinear coordinates
  `(e_ψ, e_y, s)`.
- `bicycleLinearizedLateral`: Small-angle lateral linearization `(ė_ψ, ė_y)` around a reference
  path.
- `vehicleSystemTuple`: Euler-discretized LTV system tuple `(A(v_x), B(v_x), D, r(v_x, ρ))` on
  state `x = [δ, e_ψ, e_y]ᵀ` and steering rate input `u = δ̇`.
- `vehicleStatePoly`, `vehicleControlPoly`, `vehicleCost`, `vehicleVertices`, `vehicleSetup`:
  Polytopic chance constraints, quadratic tracking cost, 4-corner parameter polytope, and CS-SMPC
  setup for the vehicle lateral control example.
- `vehicleSystemTuple_mem_convexHull`: Every operating point `(v_x, ρ) ∈ [1, 20] × [-0.025, 0.025]`
  lies in the convex hull of `vehicleVertices`.
- `vehiclePolytopes_wellPosed`: Well-posedness (`0 < p_i ≤ 1 / 2`) of `vehicleStatePoly` and
  `vehicleControlPoly`.
- `nondegenerate_ltv_smpc_nonvacuous`: Explicit 2-vertex non-degenerate LTV SMPC witness
  (`nx = 1, nu = 1, nw = 1, Np = 2`) verifying `TerminalCovSDPFeasible` via
  `Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂` and non-singleton membership in
  `uniformMaxRobustControlInvariantSet`.

## Source correspondence

- `main.tex` (Section 4, Numerical Example):
  - Nonlinear kinematic bicycle model: `bicycleNonlinearDynamics`.
  - Small-angle lateral linearization: `bicycleLinearizedLateral`, `vehicleSystemTuple_euler_eq`.
  - Discretized LTV system matrices `(A, B, D, r)`: `vehicleSystemTuple`.
  - State/input polytopes, parameter box hull, cost, and horizon: `vehicleStatePoly`,
    `vehicleControlPoly`, `vehicleCost`, `vehicleVertices`, `vehicleSetup`,
    `vehicleSystemTuple_mem_convexHull`, `vehiclePolytopes_wellPosed`.
  - Intended-domain non-vacuity witness for terminal covariance SDP and robust control
    invariance: `nondegenerate_ltv_smpc_nonvacuous`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_11107

open scoped Matrix
open MeasureTheory ProbabilityTheory

public section

/-! ### 1. Kinematic bicycle dynamics and small-angle lateral linearization -/

/-- Nonlinear kinematic bicycle dynamics `(ė_ψ, ė_y, ṡ)` in curvilinear coordinates
`x = [e_ψ, e_y, s]ᵀ`, with front/rear wheelbase lengths `lf, lr`, longitudinal speed `vx`,
reference curvature `ρ`, reference heading rate `ψRefDot`, steering angle `δ`, and lateral
acceleration `vyDot`, where `ν_y = ν_x δ lr / (lf + lr)` and `ψ̇ = tan(δ) ν_x / (lf + lr)`. -/
noncomputable def bicycleNonlinearDynamics (lf lr vx ρ ψRefDot δ vyDot : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let vy := vx * δ * (lr / (lf + lr))
  let ψDot := Real.tan δ * (vx / (lf + lr))
  toEucl
    ![ψDot - ψRefDot + vyDot / vx,
      vy * Real.cos (x.ofLp 0) + vx * Real.sin (x.ofLp 0),
      (vx * Real.cos (x.ofLp 0) - vy * Real.sin (x.ofLp 0)) / (1 - x.ofLp 1 * ρ)]

theorem bicycleNonlinearDynamics_def (lf lr vx ρ ψRefDot δ vyDot : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    bicycleNonlinearDynamics lf lr vx ρ ψRefDot δ vyDot x =
      toEucl
        ![Real.tan δ * (vx / (lf + lr)) - ψRefDot + vyDot / vx,
          vx * δ * (lr / (lf + lr)) * Real.cos (x.ofLp 0) + vx * Real.sin (x.ofLp 0),
          (vx * Real.cos (x.ofLp 0) - vx * δ * (lr / (lf + lr)) * Real.sin (x.ofLp 0)) /
            (1 - x.ofLp 1 * ρ)] := by
  rfl

/-- Small-angle lateral linearization `(ė_ψ, ė_y)` of the kinematic bicycle model around a
reference path of curvature `ρ` at speed `vx`, evaluated at state `x = [δ, e_ψ, e_y]ᵀ` and
steering rate `δDot`. -/
noncomputable def bicycleLinearizedLateral (lf lr vx ρ δDot : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  toEucl
    ![vx / (lf + lr) * x.ofLp 0 - vx * ρ + δDot * (lr / (lf + lr)),
      lr / (lf + lr) * vx * x.ofLp 0 + vx * x.ofLp 1]

theorem bicycleLinearizedLateral_def (lf lr vx ρ δDot : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    bicycleLinearizedLateral lf lr vx ρ δDot x =
      toEucl
        ![vx / (lf + lr) * x.ofLp 0 - vx * ρ + δDot * (lr / (lf + lr)),
          lr / (lf + lr) * vx * x.ofLp 0 + vx * x.ofLp 1] := by
  rfl

/-! ### 2. Euler-discretized LTV vehicle system, polytopes, and cost -/

/-- Euler-discretized LTV system tuple `(A(v_x), B(v_x), D, r(v_x, ρ))` for the vehicle lateral
control model with state `x = [δ, e_ψ, e_y]ᵀ`, control `u = δ̇`, time step `dt`, wheelbase
parameters `lf, lr`, and additive noise scales `θδ, θψ, θy`. -/
noncomputable def vehicleSystemTuple (lf lr dt θδ θψ θy vx ρ : ℝ) : SystemTuple 3 1 3 :=
  (!![1, 0, 0;
      vx / (lf + lr) * dt, 1, 0;
      lr / (lf + lr) * vx * dt, vx * dt, 1],
   !![dt;
      lr / (lf + lr) * dt;
      0],
   !![θδ * dt, 0, 0;
      0, θψ * dt, 0;
      0, 0, θy * dt],
   toEucl ![0, -ρ * vx * dt, 0])

theorem vehicleSystemTuple_def (lf lr dt θδ θψ θy vx ρ : ℝ) :
    vehicleSystemTuple lf lr dt θδ θψ θy vx ρ =
      (!![1, 0, 0;
          vx / (lf + lr) * dt, 1, 0;
          lr / (lf + lr) * vx * dt, vx * dt, 1],
       !![dt;
          lr / (lf + lr) * dt;
          0],
       !![θδ * dt, 0, 0;
          0, θψ * dt, 0;
          0, 0, θy * dt],
       toEucl ![0, -ρ * vx * dt, 0]) := by
  rfl

/-- Nominal transition `nextMean` of `vehicleSystemTuple` equals forward Euler integration of
`(δ̇, bicycleLinearizedLateral)` with step `dt`. -/
theorem vehicleSystemTuple_euler_eq (lf lr dt θδ θψ θy vx ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    nextMean (vehicleSystemTuple lf lr dt θδ θψ θy vx ρ) x u =
      x + dt • toEucl
        ![u.ofLp 0,
          (bicycleLinearizedLateral lf lr vx ρ (u.ofLp 0) x).ofLp 0,
          (bicycleLinearizedLateral lf lr vx ρ (u.ofLp 0) x).ofLp 1] := by
  ext i
  fin_cases i <;>
    simp [nextMean_def, vehicleSystemTuple_def, bicycleLinearizedLateral_def,
      dotProduct, Fin.sum_univ_three] <;>
    ring

/-- State box chance constraints `[-π/4, π/4] × [-π/4, π/4] × [-2, 2]` with per-face violation
tolerance `p_{x,i} = 0.025` for `i = 1, ..., 6`. -/
noncomputable def vehicleStatePoly : PolytopeConstraints 3 6 where
  α
    | 0 => toEucl ![1, 0, 0]
    | 1 => toEucl ![-1, 0, 0]
    | 2 => toEucl ![0, 1, 0]
    | 3 => toEucl ![0, -1, 0]
    | 4 => toEucl ![0, 0, 1]
    | 5 => toEucl ![0, 0, -1]
  β
    | 0 => Real.pi / 4
    | 1 => Real.pi / 4
    | 2 => Real.pi / 4
    | 3 => Real.pi / 4
    | 4 => 2
    | 5 => 2
  p _ := 0.025

/-- Characterization of the deterministic vehicle state box
`[-π/4, π/4] × [-π/4, π/4] × [-2, 2]`. -/
theorem mem_vehicleStatePoly_set_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ vehicleStatePoly.set ↔
      -Real.pi / 4 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ Real.pi / 4 ∧
      -Real.pi / 4 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ Real.pi / 4 ∧
      -2 ≤ x.ofLp 2 ∧ x.ofLp 2 ≤ 2 := by
  rw [PolytopeConstraints.mem_set_iff]
  constructor
  · intro h
    suffices x.ofLp 0 ≤ Real.pi / 4 ∧ -x.ofLp 0 ≤ Real.pi / 4 ∧
        x.ofLp 1 ≤ Real.pi / 4 ∧ -x.ofLp 1 ≤ Real.pi / 4 ∧
        x.ofLp 2 ≤ 2 ∧ -x.ofLp 2 ≤ 2 by
      rcases this with ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨by linarith, h0, by linarith, h2, by linarith, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [vehicleStatePoly, dotProduct, Fin.sum_univ_three] using h 0
    · simpa [vehicleStatePoly, dotProduct, Fin.sum_univ_three] using h 1
    · simpa [vehicleStatePoly, dotProduct, Fin.sum_univ_three] using h 2
    · simpa [vehicleStatePoly, dotProduct, Fin.sum_univ_three] using h 3
    · simpa [vehicleStatePoly, dotProduct, Fin.sum_univ_three] using h 4
    · simpa [vehicleStatePoly, dotProduct, Fin.sum_univ_three] using h 5
  · rintro ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ i
    fin_cases i <;>
      simp [vehicleStatePoly, dotProduct, Fin.sum_univ_three] <;>
      linarith

/-- Control box chance constraints `[-1, 1]` with per-face violation tolerance `p_{u,j} = 0.05`
for `j = 1, 2`. -/
noncomputable def vehicleControlPoly : PolytopeConstraints 1 2 where
  α
    | 0 => toEucl ![1]
    | 1 => toEucl ![-1]
  β _ := 1
  p _ := 0.05

/-- Characterization of the deterministic vehicle control interval `[-1, 1]`. -/
theorem mem_vehicleControlPoly_set_iff (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ vehicleControlPoly.set ↔ -1 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 1 := by
  rw [PolytopeConstraints.mem_set_iff, Fin.forall_fin_two]
  simp only [vehicleControlPoly, ofLp_toEucl, dotProduct, Fin.sum_univ_one,
    Matrix.cons_val_zero, one_mul, neg_mul]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, h0⟩
  · rintro ⟨hl, hu⟩
    exact ⟨hu, by linarith⟩

/-- Quadratic tracking cost for the vehicle lateral control example (`Q = I_3`, `R = 100`,
`x_g = 0`). -/
noncomputable def vehicleCost : QuadraticCost 3 1 where
  Q _ := 1
  R _ := !![(100 : ℝ)]
  xg _ := 0

/-- The 4 extreme LTV parameter vertices `S(v_min, ρ_min)`, `S(v_max, ρ_min)`,
`S(v_min, ρ_max)`, `S(v_max, ρ_max)` evaluated at `(1, -0.025)`, `(20, -0.025)`, `(1, 0.025)`,
`(20, 0.025)` with `dt = 0.1`, `lf = lr = 2.4`, and `θδ = θψ = θy = 0.1`. -/
noncomputable def vehicleVertices : Fin 4 → SystemTuple 3 1 3
  | 0 => vehicleSystemTuple 2.4 2.4 0.1 0.1 0.1 0.1 1 (-0.025)
  | 1 => vehicleSystemTuple 2.4 2.4 0.1 0.1 0.1 0.1 20 (-0.025)
  | 2 => vehicleSystemTuple 2.4 2.4 0.1 0.1 0.1 0.1 1 0.025
  | 3 => vehicleSystemTuple 2.4 2.4 0.1 0.1 0.1 0.1 20 0.025

/-- Complete CS-SMPC setup (`N = 4`) for the vehicle lateral control example. -/
noncomputable def vehicleSetup : SMPCSetup 3 1 3 4 6 2 where
  vertices := vehicleVertices
  statePoly := vehicleStatePoly
  controlPoly := vehicleControlPoly
  cost := vehicleCost
  horizon := 4
  horizon_pos := by decide

/-! ### 3. Polytopic hull inclusion and constraint well-posedness -/

/-- Every vehicle operating tuple `S(v_x, ρ)` with `v_x ∈ [1, 20]` and `ρ ∈ [-0.025, 0.025]`
belongs to `convexHull ℝ (Set.range vehicleVertices)` via the bilinear corner weights
`(1 - a)(1 - b)`, `a(1 - b)`, `(1 - a)b`, `a b`. -/
theorem vehicleSystemTuple_mem_convexHull {vx ρ : ℝ}
    (hvx : vx ∈ Set.Icc (1 : ℝ) 20) (hρ : ρ ∈ Set.Icc (-0.025 : ℝ) 0.025) :
    vehicleSystemTuple 2.4 2.4 0.1 0.1 0.1 0.1 vx ρ ∈
      convexHull ℝ (Set.range vehicleVertices) := by
  let a : ℝ := (vx - 1) / 19
  let b : ℝ := (ρ + 0.025) * 20
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [hvx.1]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [hvx.2]
  have hb0 : 0 ≤ b := by dsimp [b]; linarith [hρ.1]
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [hρ.2]
  let w : Fin 4 → ℝ
    | 0 => (1 - a) * (1 - b)
    | 1 => a * (1 - b)
    | 2 => (1 - a) * b
    | 3 => a * b
  have hw_nonneg : ∀ i : Fin 4, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
    · exact mul_nonneg ha0 (sub_nonneg.mpr hb1)
    · exact mul_nonneg (sub_nonneg.mpr ha1) hb0
    · exact mul_nonneg ha0 hb0
  have hw_sum : ∑ i : Fin 4, w i = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [w]
    ring
  have hcomb : Finset.univ.centerMass w vehicleVertices =
      vehicleSystemTuple 2.4 2.4 0.1 0.1 0.1 0.1 vx ρ := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fin.sum_univ_four]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [vehicleVertices, vehicleSystemTuple_def, w, a, b] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [vehicleVertices, vehicleSystemTuple_def, w, a, b]; ring
      · simp [vehicleVertices, vehicleSystemTuple_def, w, a, b]; ring
      · simp [vehicleVertices, vehicleSystemTuple_def, w, a, b]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [vehicleVertices, vehicleSystemTuple_def, w, a, b]
      all_goals ring
    · ext i
      fin_cases i <;> simp [vehicleVertices, vehicleSystemTuple_def, w, a, b]
      ring
  rw [← hcomb]
  exact Finset.univ.centerMass_mem_convexHull (fun i _ ↦ hw_nonneg i) (by linarith)
    (fun i _ ↦ Set.mem_range_self i)

/-- Both `vehicleStatePoly` and `vehicleControlPoly` satisfy `0 < p_i ≤ 1 / 2`. -/
theorem vehiclePolytopes_wellPosed :
    vehicleStatePoly.IsWellPosed ∧ vehicleControlPoly.IsWellPosed := by
  rw [PolytopeConstraints.isWellPosed_iff, PolytopeConstraints.isWellPosed_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp [vehicleStatePoly]
    norm_num
  · dsimp [vehicleControlPoly]
    norm_num

/-! ### 4. Intended-domain non-vacuity witness -/

private lemma posSemidef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h : 0 ≤ M 0 0) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial]
    have hsq : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
    nlinarith

private lemma posDef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h : 0 < M 0 0) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial]
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith

private lemma stdNormalQuantile_half : stdNormalQuantile (1 / 2) = 0 := by
  rw [stdNormalQuantile_def]
  exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero)
    ⟨by norm_num, by norm_num⟩

/-- Non-degenerate 2-vertex LTV system (`nx = 1, nu = 1, nw = 1, Np = 2`) with distinct vertices
`(A^1, B^1, D^1, r^1) = (1, 1, 1/4, 1/8)` and `(A^2, B^2, D^2, r^2) = (1/2, 1, 1/4, -1/8)`. -/
noncomputable def nondegenerateVertices : Fin 2 → SystemTuple 1 1 1
  | 0 => (!![(1 : ℝ)], !![(1 : ℝ)], !![(1 / 4 : ℝ)], toEucl ![(1 / 8 : ℝ)])
  | 1 => (!![(1 / 2 : ℝ)], !![(1 : ℝ)], !![(1 / 4 : ℝ)], toEucl ![(-1 / 8 : ℝ)])

/-- Box state constraints `[-1, 1]` with `p = 1 / 2` for the 1D non-vacuity witness. -/
noncomputable def nondegenerateStatePoly : PolytopeConstraints 1 2 where
  α
    | 0 => toEucl ![1]
    | 1 => toEucl ![-1]
  β _ := 1
  p _ := 1 / 2

/-- Box control constraints `[-1, 1]` with `p = 1 / 2` for the 1D non-vacuity witness. -/
noncomputable def nondegenerateControlPoly : PolytopeConstraints 1 2 where
  α
    | 0 => toEucl ![1]
    | 1 => toEucl ![-1]
  β _ := 1
  p _ := 1 / 2

/-- Quadratic stage cost (`Q = I_1`, `R = I_1`, `x_g = 0`) for the 1D non-vacuity witness. -/
noncomputable def nondegenerateCost : QuadraticCost 1 1 where
  Q _ := 1
  R _ := 1
  xg _ := 0

/-- Complete CS-SMPC setup (`nx = 1, nu = 1, nw = 1, Np = 2`, horizon `N = 2`) for the
non-degenerate 2-vertex witness. -/
noncomputable def nondegenerateSetup : SMPCSetup 1 1 1 2 2 2 where
  vertices := nondegenerateVertices
  statePoly := nondegenerateStatePoly
  controlPoly := nondegenerateControlPoly
  cost := nondegenerateCost
  horizon := 2
  horizon_pos := by decide

/-- Explicit positive-definite terminal covariance `Σ_f = !![1]` for `nondegenerateSetup`. -/
noncomputable def nondegenerateCovf : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]

/-- Explicit auxiliary feedback variable `Z = !![-3 / 4]` (`L = Z Σ_f⁻¹ = !![-3 / 4]`) for
`nondegenerateSetup`. -/
noncomputable def nondegenerateZ : Matrix (Fin 1) (Fin 1) ℝ := !![(-3 / 4 : ℝ)]

/-- Intended-domain non-vacuity theorem under standard Lean axioms: for the explicit 2-vertex
non-degenerate LTV system `nondegenerateSetup` (`nx = 1, nu = 1, nw = 1, Np = 2` with distinct
vertices `A^1 = 1, A^2 = 1/2`, `B^1 = B^2 = 1`, `D^1 = D^2 = 1/4`, `r^1 = 1/8, r^2 = -1/8`),
1. the two parameter vertices are distinct and the chance constraints are well-posed;
2. `TerminalCovSDPFeasible` holds at `(Σ_f, Z) = (!![1], !![-3 / 4])` (`Σ_f ≻ 0`), verified via
   Albert's nonsingular Schur complement equivalence `Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂`;
3. `uniformMaxRobustControlInvariantSet` contains both `0` and the entire non-singleton interval
   `[-1 / 2, 1 / 2]`. -/
theorem nondegenerate_ltv_smpc_nonvacuous :
    nondegenerateVertices 0 ≠ nondegenerateVertices 1 ∧
      nondegenerateSetup.statePoly.IsWellPosed ∧
      nondegenerateSetup.controlPoly.IsWellPosed ∧
      TerminalCovSDPFeasible nondegenerateSetup.vertices nondegenerateCovf nondegenerateZ ∧
      let Xsafe := stateSafeSet nondegenerateSetup.statePoly nondegenerateCovf
      let L := nondegenerateZ * nondegenerateCovf⁻¹
      let Usafe := controlSafeSet nondegenerateSetup.controlPoly
        (controlCov nondegenerateCovf L)
      let Xf := uniformMaxRobustControlInvariantSet nondegenerateSetup.vertices Xsafe Usafe
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Xf ∧
      {μ : EuclideanSpace ℝ (Fin 1) | -(1 / 2 : ℝ) ≤ μ.ofLp 0 ∧ μ.ofLp 0 ≤ 1 / 2} ⊆ Xf ∧
      Nontrivial {μ : EuclideanSpace ℝ (Fin 1) | -(1 / 2 : ℝ) ≤ μ.ofLp 0 ∧ μ.ofLp 0 ≤ 1 / 2} := by
  have hdist : nondegenerateVertices 0 ≠ nondegenerateVertices 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg Prod.fst h) 0) 0
    simp [nondegenerateVertices] at h00
  have hwpX : nondegenerateSetup.statePoly.IsWellPosed := by
    rw [PolytopeConstraints.isWellPosed_iff]
    intro i
    dsimp [nondegenerateSetup, nondegenerateStatePoly]
    norm_num
  have hwpU : nondegenerateSetup.controlPoly.IsWellPosed := by
    rw [PolytopeConstraints.isWellPosed_iff]
    intro j
    dsimp [nondegenerateSetup, nondegenerateControlPoly]
    norm_num
  have hCovf_eq_one : nondegenerateCovf = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [nondegenerateCovf]
  have hCovf_pd : nondegenerateCovf.PosDef := by
    rw [hCovf_eq_one]
    exact Matrix.PosDef.one
  have hsdp :
      TerminalCovSDPFeasible nondegenerateSetup.vertices nondegenerateCovf nondegenerateZ := by
    rw [terminalCovSDPFeasible_iff]
    refine ⟨hCovf_pd, fun l ↦ ?_⟩
    dsimp only
    have hconj :
        nondegenerateCovf * (nondegenerateSetup.vertices l).1ᵀ +
          nondegenerateZᵀ * (nondegenerateSetup.vertices l).2.1ᵀ =
        ((nondegenerateSetup.vertices l).1 * nondegenerateCovf +
          (nondegenerateSetup.vertices l).2.1 * nondegenerateZ)ᴴ := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
      ring
    rw [hconj, Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ hCovf_pd]
    refine posSemidef_fin_one ?_
    fin_cases l <;>
      simp [nondegenerateSetup, nondegenerateVertices, nondegenerateCovf, nondegenerateZ,
        Matrix.vecHead] <;>
      norm_num
  refine ⟨hdist, hwpX, hwpU, hsdp, ?_⟩
  intro Xsafe L Usafe Xf
  let X₀ : Set (EuclideanSpace ℝ (Fin 1)) :=
    {μ | -(1 / 2 : ℝ) ≤ μ.ofLp 0 ∧ μ.ofLp 0 ≤ 1 / 2}
  have hinv :
      IsUniformRobustControlInvariant nondegenerateSetup.vertices Xsafe Usafe X₀ := by
    rw [isUniformRobustControlInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro μ hμ
      rw [mem_stateSafeSet_iff, Fin.forall_fin_two]
      have hq : stdNormalQuantile (1 - (1 / 2 : ℝ)) = 0 := by
        norm_num [stdNormalQuantile_half]
      simp only [nondegenerateSetup, nondegenerateStatePoly, ofLp_toEucl,
        dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, neg_mul, hq, mul_zero,
        sub_zero]
      exact ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
    · intro μ hμ
      refine ⟨toEucl ![-(3 / 4 : ℝ) * μ.ofLp 0], ?_, ?_⟩
      · rw [mem_controlSafeSet_iff, Fin.forall_fin_two]
        have hq : stdNormalQuantile (1 - (1 / 2 : ℝ)) = 0 := by
          norm_num [stdNormalQuantile_half]
        simp only [nondegenerateSetup, nondegenerateControlPoly, ofLp_toEucl,
          dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, neg_mul, hq, mul_zero,
          sub_zero]
        exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
      · intro l
        fin_cases l
        · dsimp [X₀]
          simp only [nextMean_def, nondegenerateSetup, nondegenerateVertices, ofLp_toEucl,
            WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
          exact ⟨by linarith [hμ.1, hμ.2], by linarith [hμ.1, hμ.2]⟩
        · dsimp [X₀]
          simp only [nextMean_def, nondegenerateSetup, nondegenerateVertices, ofLp_toEucl,
            WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
          exact ⟨by linarith [hμ.1, hμ.2], by linarith [hμ.1, hμ.2]⟩
  have hsub : X₀ ⊆ Xf := by
    dsimp only [Xf]
    rw [uniformMaxRobustControlInvariantSet_def]
    exact Set.subset_sUnion_of_mem hinv
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X₀ := by
    simp [X₀]
  have hquarter : toEucl ![(1 / 4 : ℝ)] ∈ X₀ := by
    simp only [X₀, Set.mem_ofPred_eq, ofLp_toEucl, Matrix.cons_val_zero]
    norm_num
  have hne : (⟨0, h0⟩ : X₀) ≠ ⟨toEucl ![(1 / 4 : ℝ)], hquarter⟩ := by
    intro h
    have hval := congrArg (fun z : X₀ ↦ z.1.ofLp 0) h
    simp at hval
  exact ⟨hsub h0, hsub, ⟨⟨0, h0⟩, ⟨toEucl ![(1 / 4 : ℝ)], hquarter⟩, hne⟩⟩

end

end Papers.arxiv_2410_11107
