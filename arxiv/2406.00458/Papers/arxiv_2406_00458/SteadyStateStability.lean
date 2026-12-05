module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_00458.Defs
public import Papers.arxiv_2406_00458.HomogeneousODE
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Section 3.2: Steady-State Boundary Value Problem and Linear Spectral Stability

Formalizes Section 3.2 (`\label{subsect:pde}`, eqs. `\label{fixedPoint}`--`\label{quadratic}`) of
Hu, Yang, Johnson, and Li (`arXiv:2406.00458v1`), covering:

1. **Variation-of-constants integral operator `steadyVarConstOp` (`\hat{\mathcal{T}}`)**:
   reformulation of the steady-state ODE boundary value problem `u'(x) = f(u(x))` on `[0, L]`,
   `u(L) = D u(0)` as a fixed-point problem in `SpaceY p.L = C([0, L], ℝ)²` around the homogeneous
   equilibrium `u⋆ = (G⋆, I⋆)`.
2. **Lemma 3.4 (`steadyVarConstOp_ball_estimates`)**: uniform bounds on the
   linearized boundary profile `ξ₀⋆(x) = e^{B x} (D - e^{B L})⁻¹ (I - D) u⋆` and the quadratic
   nonlinear integral remainder of `\hat{\mathcal{T}}[u]`.
3. **Theorem 3.1 (`existsUnique_steadyState_near_eq`) & Erratum Witness**:
   under the smallness condition `4 c₀ C_quad < 1`, `\hat{\mathcal{T}}` maps the closed ball
   `closedBall u⋆ r` in `SpaceY p.L` into itself and is a strict contraction there (`K < 1`),
   yielding existence and uniqueness of a classical `C¹` steady-state solution `uBar` in
   `closedBall u⋆ r` as the limit of Picard iterates from `u₀ = u⋆ + ξ₀⋆`. We also prove
   `theorem31_radius_denominator_counterexample`, showing that omitting the quadratic coefficient
   `C_quad` from the denominator of `r` in eq. `\label{steadySol}` violates self-mapping.
4. **Theorem 3.2 (`charQuadRoot_stable`) & Spectral Stability Criterion**:
   if every root `Λ : ℂ` of `α₁ α₂ - Λ(α₁ b₂₂ + α₂ b₁₁) + Λ²(b₁₁ b₂₂ - b₁₂ b₂₁) = 0` satisfies
   `1 < ‖Λ‖`, then every eigenvalue `λ` satisfying `e^{-λ L} = Λ` has `Re(λ) < 0`. We also prove
   the complex-conjugate root modulus formula `‖Λ‖ = √(α₁ α₂ / (b₁₁ b₂₂ - b₁₂ b₂₁))` for
   nonpositive discriminant and verify `1 < ‖Λ‖` for the Table 1 numerical matrix.

## Main declarations

* `Papers.arxiv_2406_00458.xi0Star`, `Papers.arxiv_2406_00458.steadyBaseProfile`,
  `Papers.arxiv_2406_00458.steadyVarConstOp`: variation-of-constants operator and base profile.
* `Papers.arxiv_2406_00458.steadyVarConstOp_ball_estimates`: Lemma 3.4.
* `Papers.arxiv_2406_00458.IsClassicalSteadyStateSol`,
  `Papers.arxiv_2406_00458.existsUnique_steadyState_near_eq`,
  `steadyState_near_eq_nonvacuous_witness`: Theorem 3.1 and non-vacuity witness.
* `Papers.arxiv_2406_00458.theorem31_radius_denominator_counterexample`: erratum witness for the
  missing denominator factor in the quadratic root radius `r`.
* `Papers.arxiv_2406_00458.charQuadPoly`, `Papers.arxiv_2406_00458.charQuadRoot_stable`,
  `Papers.arxiv_2406_00458.linearizedEigenvalue_re_neg`,
  `Papers.arxiv_2406_00458.charQuadRoot_modulus_of_nonpos_disc`,
  `Papers.arxiv_2406_00458.tableOne_charQuad_roots_stable`: Theorem 3.2,
  differential eigenvalue bridge, conjugate-root modulus formula, and Table 1 stability.

## Source correspondence

* `PancModel_v04-2019.tex` (`arXiv:2406.00458v1`):
  - Section 3.2: `Papers.arxiv_2406_00458.xi0Star`,
    `Papers.arxiv_2406_00458.steadyBaseProfile`, `Papers.arxiv_2406_00458.steadyVarConstOp`.
  - Section 3.2 (Lemma 3.4):
    `Papers.arxiv_2406_00458.steadyVarConstOp_ball_estimates`.
  - Section 3.2 (Theorem 3.1):
    `Papers.arxiv_2406_00458.existsUnique_steadyState_near_eq`,
    `Papers.arxiv_2406_00458.steadyState_near_eq_nonvacuous_witness`,
    `Papers.arxiv_2406_00458.theorem31_radius_denominator_counterexample`.
  - Section 3.2 (Theorem 3.2):
    `Papers.arxiv_2406_00458.charQuadPoly`, `Papers.arxiv_2406_00458.charQuadRoot_stable`,
    `Papers.arxiv_2406_00458.linearizedEigenvalue_re_neg`,
    `Papers.arxiv_2406_00458.charQuadRoot_modulus_of_nonpos_disc`,
    `Papers.arxiv_2406_00458.tableOne_charQuad_roots_stable`.

## Formalization notes

* Theorem 3.1: the quadratic root formula for `r` omits the leading
  quadratic coefficient `C_quad` from the denominator `2 * C_quad`, writing `(1 - √(1 - 4 Δ)) / 2`
  instead of `(1 - √(1 - 4 Δ)) / (2 * C_quad)`; see
  `Papers.arxiv_2406_00458.theorem31_radius_denominator_counterexample` and
  `Papers/arxiv_2406_00458/README.md`.
-/

@[expose] public section

open Filter Set Metric
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### State--function space bridges and variation-of-constants operator -/

/-- Clamp a real coordinate `y : ℝ` to the spatial interval `Domain p.L = Set.Icc 0 p.L`. -/
noncomputable def clampDomain (p : Params) (y : ℝ) : Domain p.L :=
  ⟨max 0 (min p.L y), le_max_left 0 _, max_le p.L_nonneg (min_le_left p.L y)⟩

lemma clampDomain_def (p : Params) (y : ℝ) :
    clampDomain p y =
      ⟨max 0 (min p.L y), le_max_left 0 _, max_le p.L_nonneg (min_le_left p.L y)⟩ := rfl

lemma continuous_clampDomain (p : Params) : Continuous (clampDomain p) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampDomain_of_mem {p : Params} {y : ℝ} (hy : y ∈ Icc 0 p.L) :
    clampDomain p y = ⟨y, hy⟩ := by
  ext
  simp [clampDomain, min_eq_right hy.2, max_eq_right hy.1]

/-- Evaluate a function pair `u : SpaceY p.L` at `x : Domain p.L` as a `State` vector. -/
noncomputable def spaceYToState (p : Params) (u : SpaceY p.L) (x : Domain p.L) : State :=
  mkState (u.ofLp.1 x) (u.ofLp.2 x)

lemma spaceYToState_def (p : Params) (u : SpaceY p.L) (x : Domain p.L) :
    spaceYToState p u x = mkState (u.ofLp.1 x) (u.ofLp.2 x) := rfl

@[simp] lemma spaceYToState_apply_zero (p : Params) (u : SpaceY p.L) (x : Domain p.L) :
    spaceYToState p u x 0 = u.ofLp.1 x := rfl

@[simp] lemma spaceYToState_apply_one (p : Params) (u : SpaceY p.L) (x : Domain p.L) :
    spaceYToState p u x 1 = u.ofLp.2 x := rfl

lemma continuous_spaceYToState (p : Params) (u : SpaceY p.L) :
    Continuous (spaceYToState p u) := by
  have h1 : Continuous (fun x : Domain p.L ↦ ![u.ofLp.1 x, u.ofLp.2 x]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact u.ofLp.1.continuous
    · exact u.ofLp.2.continuous
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp h1

lemma spaceYToState_sub (p : Params) (u v : SpaceY p.L) (x : Domain p.L) :
    spaceYToState p (u - v) x = spaceYToState p u x - spaceYToState p v x := by
  ext i
  fin_cases i <;> rfl

lemma norm_spaceYToState_le (p : Params) (w : SpaceY p.L) (x : Domain p.L) :
    ‖spaceYToState p w x‖ ≤ ‖w‖ := by
  have h1 : (w.ofLp.1 x) ^ 2 ≤ ‖w.ofLp.1‖ ^ 2 := sq_le_sq.mpr
    ((BoundedContinuousFunction.norm_coe_le_norm w.ofLp.1 x).trans (le_abs_self _))
  have h2 : (w.ofLp.2 x) ^ 2 ≤ ‖w.ofLp.2‖ ^ 2 := sq_le_sq.mpr
    ((BoundedContinuousFunction.norm_coe_le_norm w.ofLp.2 x).trans (le_abs_self _))
  have hsq : ‖spaceYToState p w x‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [spaceYToState_def, norm_mkState_sq, norm_spaceY_sq]; linarith
  nlinarith [norm_nonneg (spaceYToState p w x), norm_nonneg w]

lemma norm_spaceY_le_of_pointwise (p : Params) (w : SpaceY p.L) {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ x : Domain p.L, ‖spaceYToState p w x‖ ≤ C) :
    ‖w‖ ≤ Real.sqrt 2 * C := by
  have h1 : ‖w.ofLp.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr fun x ↦
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (spaceYToState p w x) 0 :
      |w.ofLp.1 x| ≤ ‖spaceYToState p w x‖).trans (hpt x)
  have h2 : ‖w.ofLp.2‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr fun x ↦
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (spaceYToState p w x) 1 :
      |w.ofLp.2 x| ≤ ‖spaceYToState p w x‖).trans (hpt x)
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * C) ^ 2 := by
    rw [norm_spaceY_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg w.ofLp.1, norm_nonneg w.ofLp.2]
  nlinarith [norm_nonneg w, mul_nonneg (Real.sqrt_nonneg 2) hC]

/-- Embed a continuous `State`-valued function on `Domain p.L` into `SpaceY p.L`. -/
noncomputable def stateToSpaceY (p : Params) (f : Domain p.L → State)
    (hf : Continuous f) : SpaceY p.L :=
  WithLp.toLp 2
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ f x 0, (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hf⟩,
     BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ f x 1, (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hf⟩)

@[simp] lemma spaceYToState_stateToSpaceY (p : Params) (f : Domain p.L → State)
    (hf : Continuous f) (x : Domain p.L) :
    spaceYToState p (stateToSpaceY p f hf) x = f x := by
  ext i
  fin_cases i <;> rfl

/-- The constant equilibrium profile `x ↦ u⋆` viewed as an element of `SpaceY p.L`. -/
noncomputable def eqStateSpaceY (p : Params) : SpaceY p.L :=
  stateToSpaceY p (fun _ ↦ eqState p) continuous_const

lemma eqStateSpaceY_def (p : Params) :
    eqStateSpaceY p = stateToSpaceY p (fun _ ↦ eqState p) continuous_const := rfl

@[simp] lemma spaceYToState_eqStateSpaceY (p : Params) (x : Domain p.L) :
    spaceYToState p (eqStateSpaceY p) x = eqState p :=
  spaceYToState_stateToSpaceY p _ continuous_const x

/-- Supremum Euclidean state distance `sup_{x ∈ [0, L]} ‖u(x) - v‖`. -/
noncomputable def supStateDist (p : Params) (u : SpaceY p.L) (v : State) : ℝ :=
  ⨆ x : Domain p.L, ‖spaceYToState p u x - v‖

lemma supStateDist_def (p : Params) (u : SpaceY p.L) (v : State) :
    supStateDist p u v = ⨆ x : Domain p.L, ‖spaceYToState p u x - v‖ := rfl

private lemma bddAbove_range_stateDist (p : Params) (u : SpaceY p.L) (v : State) :
    BddAbove (range fun x : Domain p.L ↦ ‖spaceYToState p u x - v‖) := by
  refine ⟨‖u‖ + ‖v‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc ‖spaceYToState p u x - v‖
      ≤ ‖spaceYToState p u x‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖v‖ := add_le_add_left (norm_spaceYToState_le p u x) _

lemma norm_spaceYToState_sub_le_supStateDist (p : Params) (u : SpaceY p.L) (v : State)
    (x : Domain p.L) :
    ‖spaceYToState p u x - v‖ ≤ supStateDist p u v :=
  le_ciSup (bddAbove_range_stateDist p u v) x

lemma supStateDist_nonneg (p : Params) (u : SpaceY p.L) (v : State) :
    0 ≤ supStateDist p u v := by
  let x₀ : Domain p.L := ⟨0, left_mem_Icc.mpr p.L_nonneg⟩
  exact (norm_nonneg _).trans (norm_spaceYToState_sub_le_supStateDist p u v x₀)

lemma supStateDist_eqState_le_norm (p : Params) (u : SpaceY p.L) :
    supStateDist p u (eqState p) ≤ ‖u - eqStateSpaceY p‖ := by
  have : Nonempty (Domain p.L) := ⟨⟨0, left_mem_Icc.mpr p.L_nonneg⟩⟩
  refine ciSup_le fun x ↦ ?_
  calc ‖spaceYToState p u x - eqState p‖
      = ‖spaceYToState p (u - eqStateSpaceY p) x‖ := by
        rw [spaceYToState_sub, spaceYToState_eqStateSpaceY]
    _ ≤ ‖u - eqStateSpaceY p‖ := norm_spaceYToState_le p (u - eqStateSpaceY p) x

/-- Two-sided inverse specification for `D - e^{B L}` on `State →L[ℝ] State`. -/
def IsBoundaryInvertible (p : Params) (invDE : State →L[ℝ] State) : Prop :=
  (matrixToCLM (boundaryMatrix p) - NormedSpace.exp (p.L • eqJacobianCLM p)) * invDE = 1 ∧
  invDE * (matrixToCLM (boundaryMatrix p) - NormedSpace.exp (p.L • eqJacobianCLM p)) = 1

lemma isBoundaryInvertible_def (p : Params) (invDE : State →L[ℝ] State) :
    IsBoundaryInvertible p invDE =
      ((matrixToCLM (boundaryMatrix p) - NormedSpace.exp (p.L • eqJacobianCLM p)) * invDE = 1 ∧
       invDE * (matrixToCLM (boundaryMatrix p) - NormedSpace.exp (p.L • eqJacobianCLM p)) = 1) :=
  rfl

@[simp, grind =]
lemma isBoundaryInvertible_iff {p : Params} {invDE : State →L[ℝ] State} :
    IsBoundaryInvertible p invDE ↔
      (matrixToCLM (boundaryMatrix p) - NormedSpace.exp (p.L • eqJacobianCLM p)) * invDE = 1 ∧
      invDE * (matrixToCLM (boundaryMatrix p) - NormedSpace.exp (p.L • eqJacobianCLM p)) = 1 :=
  Iff.rfl

/-- Linearized boundary correction `ξ₀⋆(x) = e^{B x} (D - e^{B L})⁻¹ (I - D) u⋆`
(eq. `\label{fixedPoint}`, Section 3.2). -/
noncomputable def xi0Star (p : Params) (invDE : State →L[ℝ] State)
    (x : Domain p.L) : State :=
  NormedSpace.exp ((x : ℝ) • eqJacobianCLM p)
    (invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p)))

lemma xi0Star_def (p : Params) (invDE : State →L[ℝ] State) (x : Domain p.L) :
    xi0Star p invDE x =
      NormedSpace.exp ((x : ℝ) • eqJacobianCLM p)
        (invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))) := rfl

lemma continuous_xi0Star (p : Params) (invDE : State →L[ℝ] State) :
    Continuous (xi0Star p invDE) := by
  have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • eqJacobianCLM p)) :=
    (differentiable_exp_smul_const ℝ (eqJacobianCLM p)).continuous
  exact (hexp.comp continuous_subtype_val).clm_apply continuous_const

/-- Linearized steady-state base profile `u₀(x) = u⋆ + ξ₀⋆(x)` in `SpaceY p.L`. -/
noncomputable def steadyBaseProfile (p : Params) (invDE : State →L[ℝ] State) : SpaceY p.L :=
  stateToSpaceY p (fun x ↦ eqState p + xi0Star p invDE x)
    (continuous_const.add (continuous_xi0Star p invDE))

lemma steadyBaseProfile_def (p : Params) (invDE : State →L[ℝ] State) :
    steadyBaseProfile p invDE =
      stateToSpaceY p (fun x ↦ eqState p + xi0Star p invDE x)
        (continuous_const.add (continuous_xi0Star p invDE)) := rfl

@[simp] lemma spaceYToState_steadyBaseProfile (p : Params) (invDE : State →L[ℝ] State)
    (x : Domain p.L) :
    spaceYToState p (steadyBaseProfile p invDE) x = eqState p + xi0Star p invDE x :=
  spaceYToState_stateToSpaceY p _ _ x

private lemma commute_smul_clm (B : State →L[ℝ] State) (x y : ℝ) :
    Commute (x • B) (y • B) := by
  ext v
  simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]

private lemma exp_sub_smul_eq (B : State →L[ℝ] State) (x y : ℝ) :
    NormedSpace.exp ((x - y) • B) =
      NormedSpace.exp (x • B) * NormedSpace.exp ((-y) • B) := by
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) :=
    .restrictScalars ℚ ℝ (State →L[ℝ] State)
  rw [sub_eq_add_neg, add_smul x (-y) B,
    NormedSpace.exp_add_of_commute (commute_smul_clm B x (-y))]

/-- Nonlinear Taylor remainder evaluated along `u` clamped to `Domain p.L`. -/
noncomputable def remIntegrand (p : Params) (u : SpaceY p.L) (y : ℝ) : State :=
  nonlinearRemainder p (eqState p) (spaceYToState p u (clampDomain p y))

lemma remIntegrand_def (p : Params) (u : SpaceY p.L) (y : ℝ) :
    remIntegrand p u y =
      nonlinearRemainder p (eqState p) (spaceYToState p u (clampDomain p y)) := rfl

private lemma continuous_remIntegrand (p : Params) (u : SpaceY p.L) :
    Continuous (remIntegrand p u) := by
  have hu : Continuous (fun y : ℝ ↦ spaceYToState p u (clampDomain p y)) :=
    (continuous_spaceYToState p u).comp (continuous_clampDomain p)
  have hG : Continuous (fun y : ℝ ↦ spaceYToState p u (clampDomain p y) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hu
  have hI : Continuous (fun y : ℝ ↦ spaceYToState p u (clampDomain p y) 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hu
  have hpi : Continuous (fun y : ℝ ↦ ![
      -p.a * (spaceYToState p u (clampDomain p y) 1 - eqState p 1) *
        (spaceYToState p u (clampDomain p y) 0 - eqState p 0),
      p.σ * p.b ^ 2 * (spaceYToState p u (clampDomain p y) 0 - eqState p 0) ^ 2 /
        (p.b ^ 2 + eqState p 0 ^ 2) ^ 2 *
        (1 - (spaceYToState p u (clampDomain p y) 0 + eqState p 0) ^ 2 /
          (p.b ^ 2 + spaceYToState p u (clampDomain p y) 0 ^ 2))]) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact (continuous_const.mul (hI.sub continuous_const)).mul (hG.sub continuous_const)
    · refine ((continuous_const.mul ((hG.sub continuous_const).pow 2)).div_const _).mul
        (continuous_const.sub (((hG.add continuous_const).pow 2).div
          (continuous_const.add (hG.pow 2)) fun y ↦
            (denom_hill_pos p (spaceYToState p u (clampDomain p y) 0)).ne'))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

private lemma continuous_exp_neg_remIntegrand (p : Params) (u : SpaceY p.L) :
    Continuous (fun y : ℝ ↦ NormedSpace.exp ((-y) • eqJacobianCLM p) (remIntegrand p u y)) :=
  (((differentiable_exp_smul_const ℝ (eqJacobianCLM p)).continuous.comp continuous_neg).clm_apply
    (continuous_remIntegrand p u))

/-- Real-line extension of the variation-of-constants integral map `\hat{\mathcal{T}}[u](x)`
(eq. `\label{fixedPoint}`, Section 3.2). -/
noncomputable def varConstCurve (p : Params) (invDE : State →L[ℝ] State)
    (u : SpaceY p.L) (x : ℝ) : State :=
  eqState p +
    NormedSpace.exp (x • eqJacobianCLM p)
      (invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))) +
    (∫ y in (0 : ℝ)..x,
      NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)) +
    NormedSpace.exp (x • eqJacobianCLM p)
      (invDE (∫ y in (0 : ℝ)..p.L,
        NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p u y)))

lemma varConstCurve_def (p : Params) (invDE : State →L[ℝ] State)
    (u : SpaceY p.L) (x : ℝ) :
    varConstCurve p invDE u x =
      eqState p +
        NormedSpace.exp (x • eqJacobianCLM p)
          (invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))) +
        (∫ y in (0 : ℝ)..x,
          NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)) +
        NormedSpace.exp (x • eqJacobianCLM p)
          (invDE (∫ y in (0 : ℝ)..p.L,
            NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p u y))) := rfl

private lemma varConstCurve_factor_eq (p : Params) (invDE : State →L[ℝ] State)
    (u : SpaceY p.L) (x : ℝ) :
    varConstCurve p invDE u x =
      eqState p +
        NormedSpace.exp (x • eqJacobianCLM p)
          (invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p)) +
           invDE (∫ y in (0 : ℝ)..p.L,
             NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p u y)) +
           ∫ y in (0 : ℝ)..x,
             NormedSpace.exp ((-y) • eqJacobianCLM p) (remIntegrand p u y)) := by
  have hint :
      (∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)) =
      NormedSpace.exp (x • eqJacobianCLM p)
        (∫ y in (0 : ℝ)..x, NormedSpace.exp ((-y) • eqJacobianCLM p) (remIntegrand p u y)) := by
    rw [← (NormedSpace.exp (x • eqJacobianCLM p)).intervalIntegral_comp_comm
      ((continuous_exp_neg_remIntegrand p u).intervalIntegrable 0 x)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [exp_sub_smul_eq]; rfl
  dsimp only [varConstCurve]
  rw [hint, map_add, map_add]
  abel_nf

lemma continuous_varConstCurve (p : Params) (invDE : State →L[ℝ] State) (u : SpaceY p.L) :
    Continuous (varConstCurve p invDE u) := by
  rw [funext (varConstCurve_factor_eq p invDE u)]
  have hint_cont : Continuous (fun x : ℝ ↦
      ∫ y in (0 : ℝ)..x, NormedSpace.exp ((-y) • eqJacobianCLM p) (remIntegrand p u y)) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_exp_neg_remIntegrand p u).intervalIntegrable a b) 0
  exact continuous_const.add
    ((differentiable_exp_smul_const ℝ (eqJacobianCLM p)).continuous.clm_apply
      (continuous_const.add hint_cont))

/-- The variation-of-constants integral operator `\hat{\mathcal{T}} : SpaceY p.L → SpaceY p.L`
(eq. `\label{fixedPoint}`, Section 3.2). -/
noncomputable def steadyVarConstOp (p : Params) (invDE : State →L[ℝ] State)
    (u : SpaceY p.L) : SpaceY p.L :=
  stateToSpaceY p (fun x ↦ varConstCurve p invDE u x)
    ((continuous_varConstCurve p invDE u).comp continuous_subtype_val)

lemma steadyVarConstOp_def (p : Params) (invDE : State →L[ℝ] State) (u : SpaceY p.L) :
    steadyVarConstOp p invDE u =
      stateToSpaceY p (fun x ↦ varConstCurve p invDE u x)
        ((continuous_varConstCurve p invDE u).comp continuous_subtype_val) := rfl

@[simp] lemma spaceYToState_steadyVarConstOp (p : Params) (invDE : State →L[ℝ] State)
    (u : SpaceY p.L) (x : Domain p.L) :
    spaceYToState p (steadyVarConstOp p invDE u) x = varConstCurve p invDE u x :=
  spaceYToState_stateToSpaceY p _ _ x

lemma steadyVarConstOp_eqStateSpaceY (p : Params) (invDE : State →L[ℝ] State) :
    steadyVarConstOp p invDE (eqStateSpaceY p) = steadyBaseProfile p invDE := by
  have hpt : ∀ x : Domain p.L,
      spaceYToState p (steadyVarConstOp p invDE (eqStateSpaceY p)) x =
        spaceYToState p (steadyBaseProfile p invDE) x := fun x ↦ by
    rw [spaceYToState_steadyVarConstOp, spaceYToState_steadyBaseProfile]
    dsimp only [varConstCurve, xi0Star, remIntegrand]
    simp [nonlinearRemainder_self]
  apply WithLp.ofLp_injective
  ext1 <;> ext x
  · exact congrArg (fun v : State ↦ v 0) (hpt x)
  · exact congrArg (fun v : State ↦ v 1) (hpt x)

lemma hasDerivAt_varConstCurve (p : Params) (invDE : State →L[ℝ] State)
    (u : SpaceY p.L) (x : ℝ) :
    HasDerivAt (varConstCurve p invDE u)
      (eqJacobianCLM p (varConstCurve p invDE u x - eqState p) +
        nonlinearRemainder p (eqState p) (spaceYToState p u (clampDomain p x))) x := by
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  rw [funext (varConstCurve_factor_eq p invDE u)]
  let g : ℝ → State := fun y ↦ NormedSpace.exp ((-y) • eqJacobianCLM p) (remIntegrand p u y)
  have hcont_g : Continuous g := continuous_exp_neg_remIntegrand p u
  have hint_deriv : HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, g y) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 x)
      (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
  let w₀ : State := invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p)) +
    invDE (∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p u y))
  have hprod := ((hasDerivAt_exp_smul_const' (eqJacobianCLM p) x).clm_apply
    (hint_deriv.const_add w₀)).const_add (eqState p)
  refine hprod.congr_deriv ?_
  have h1 : (eqJacobianCLM p * NormedSpace.exp (x • eqJacobianCLM p))
      (w₀ + ∫ y in (0 : ℝ)..x, g y) =
      eqJacobianCLM p
        ((eqState p + NormedSpace.exp (x • eqJacobianCLM p)
          (w₀ + ∫ y in (0 : ℝ)..x, g y)) - eqState p) := by
    rw [add_sub_cancel_left]; rfl
  have h2 : NormedSpace.exp (x • eqJacobianCLM p) (g x) =
      nonlinearRemainder p (eqState p) (spaceYToState p u (clampDomain p x)) := by
    dsimp only [g, remIntegrand]
    change (NormedSpace.exp (x • eqJacobianCLM p) *
      NormedSpace.exp ((-x) • eqJacobianCLM p)) _ = _
    rw [← NormedSpace.exp_add_of_commute (commute_smul_clm (eqJacobianCLM p) x (-x)),
      ← add_smul x (-x) (eqJacobianCLM p), add_neg_cancel, zero_smul ℝ (eqJacobianCLM p),
      NormedSpace.exp_zero]
    rfl
  rw [h1, h2]

lemma varConstCurve_boundary (p : Params) (invDE : State →L[ℝ] State)
    (hinv : IsBoundaryInvertible p invDE) (u : SpaceY p.L) :
    varConstCurve p invDE u p.L = matrixToCLM (boundaryMatrix p) (varConstCurve p invDE u 0) := by
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) :=
    .restrictScalars ℚ ℝ (State →L[ℝ] State)
  let D : State →L[ℝ] State := matrixToCLM (boundaryMatrix p)
  let B : State →L[ℝ] State := eqJacobianCLM p
  let I_rem : State := ∫ y in (0 : ℝ)..p.L,
    NormedSpace.exp ((p.L - y) • B) (remIntegrand p u y)
  have h0 : varConstCurve p invDE u 0 =
      eqState p + invDE ((1 - D) (eqState p) + I_rem) := by
    dsimp only [varConstCurve]
    rw [zero_smul ℝ (eqJacobianCLM p), NormedSpace.exp_zero, intervalIntegral.integral_same,
      add_zero, map_add]
    simp only [one_apply_eq_self, add_assoc]
    rfl
  have hL : varConstCurve p invDE u p.L =
      eqState p + NormedSpace.exp (p.L • B) (invDE ((1 - D) (eqState p) + I_rem)) + I_rem := by
    dsimp only [varConstCurve]
    rw [map_add, map_add]
    change eqState p + NormedSpace.exp (p.L • B) (invDE ((1 - D) (eqState p))) + I_rem +
      NormedSpace.exp (p.L • B) (invDE I_rem) = _
    abel_nf
  have hcancel : (D - NormedSpace.exp (p.L • B)) (invDE ((1 - D) (eqState p) + I_rem)) =
      (1 - D) (eqState p) + I_rem := by
    have hmul := congrArg (fun T : State →L[ℝ] State ↦ T ((1 - D) (eqState p) + I_rem)) hinv.1
    simpa [D, B] using hmul
  change varConstCurve p invDE u p.L = D (varConstCurve p invDE u 0)
  rw [h0, hL, map_add D, ← sub_eq_zero]
  have hsub :
      eqState p + NormedSpace.exp (p.L • B) (invDE ((1 - D) (eqState p) + I_rem)) + I_rem -
        (D (eqState p) + D (invDE ((1 - D) (eqState p) + I_rem))) =
      ((1 - D) (eqState p) + I_rem) -
        (D - NormedSpace.exp (p.L • B)) (invDE ((1 - D) (eqState p) + I_rem)) := by
    simp only [sub_apply, one_apply_eq_self]
    abel_nf
  rw [hsub, hcancel, sub_self]

/-! ### Lemma 3.4: Operator ball and Lipschitz estimates -/

private lemma kRem_nonneg (p : Params) : 0 ≤ 2 * p.a + 2 * p.σ / p.b ^ 2 :=
  add_nonneg (mul_nonneg (by norm_num) p.ha.le)
    (div_nonneg (mul_nonneg (by norm_num) p.hσ.le) (sq_nonneg p.b))

private lemma norm_add_exp_invDE_le {B invDE : State →L[ℝ] State} {x M_B C : ℝ}
    (hMB : 0 ≤ M_B) (hexp : ‖NormedSpace.exp (x • B)‖ ≤ M_B)
    {I₁ I₂ : State} (hI₁ : ‖I₁‖ ≤ C * M_B) (hI₂ : ‖I₂‖ ≤ C * M_B) :
    ‖I₁ + NormedSpace.exp (x • B) (invDE I₂)‖ ≤ C * M_B * (M_B * ‖invDE‖ + 1) := by
  have h2 : ‖NormedSpace.exp (x • B) (invDE I₂)‖ ≤ M_B * (‖invDE‖ * (C * M_B)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hexp
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hI₂ (norm_nonneg _))) (norm_nonneg _) hMB)
  calc ‖I₁ + NormedSpace.exp (x • B) (invDE I₂)‖
      ≤ ‖I₁‖ + ‖NormedSpace.exp (x • B) (invDE I₂)‖ := norm_add_le _ _
    _ ≤ C * M_B + M_B * (‖invDE‖ * (C * M_B)) := add_le_add hI₁ h2
    _ = C * M_B * (M_B * ‖invDE‖ + 1) := by ring

private lemma norm_integral_exp_rem_le (p : Params) {M_B : ℝ} (hMB_nn : 0 ≤ M_B)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    (u : SpaceY p.L) {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ p.L) :
    ‖∫ y in (0 : ℝ)..x,
      NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)‖ ≤
      (2 * p.a + 2 * p.σ / p.b ^ 2) * (supStateDist p u (eqState p)) ^ 2 * x * M_B := by
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_nn : 0 ≤ k_rem := kRem_nonneg p
  have hbound : ∀ y ∈ uIoc 0 x,
      ‖NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)‖ ≤
        k_rem * M_B * (supStateDist p u (eqState p)) ^ 2 := by
    intro y hy
    rw [uIoc_of_le hx0] at hy
    have hexp_le : ‖NormedSpace.exp ((x - y) • eqJacobianCLM p)‖ ≤ M_B :=
      hMB_bound (x - y) (sub_nonneg.mpr hy.2) (by linarith [hy.1.le])
    have habs : |‖spaceYToState p u (clampDomain p y) - eqState p‖| ≤
        |supStateDist p u (eqState p)| := by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (supStateDist_nonneg p u _)]
      exact norm_spaceYToState_sub_le_supStateDist p u (eqState p) (clampDomain p y)
    have hrem_le : ‖remIntegrand p u y‖ ≤ k_rem * (supStateDist p u (eqState p)) ^ 2 :=
      (norm_nonlinearRemainder_le p (eqState p) _).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr habs) hk_nn)
    calc ‖NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)‖
        ≤ ‖NormedSpace.exp ((x - y) • eqJacobianCLM p)‖ * ‖remIntegrand p u y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_B * (k_rem * (supStateDist p u (eqState p)) ^ 2) :=
          mul_le_mul hexp_le hrem_le (norm_nonneg _) hMB_nn
      _ = k_rem * M_B * (supStateDist p u (eqState p)) ^ 2 := by ring
  calc ‖∫ y in (0 : ℝ)..x,
          NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)‖
      ≤ (k_rem * M_B * (supStateDist p u (eqState p)) ^ 2) * |x - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = k_rem * (supStateDist p u (eqState p)) ^ 2 * x * M_B := by
        rw [sub_zero, abs_of_nonneg hx0]; ring

/-- **Lemma 3.4**: uniform bounds on the linearized boundary profile
`ξ₀⋆` and the nonlinear integral remainder of `steadyVarConstOp p invDE u`. -/
theorem steadyVarConstOp_ball_estimates (p : Params) (invDE : State →L[ℝ] State)
    {M_B : ℝ} (hMB_one : 1 ≤ M_B)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B) :
    (∀ x : Domain p.L,
      ‖xi0Star p invDE x‖ ≤
        M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖) ∧
    (∀ (u : SpaceY p.L) (x : Domain p.L),
      ‖spaceYToState p (steadyVarConstOp p invDE u) x - (eqState p + xi0Star p invDE x)‖ ≤
        p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1) *
          (supStateDist p u (eqState p)) ^ 2) := by
  have hMB_nn : 0 ≤ M_B := zero_le_one.trans hMB_one
  refine ⟨fun x ↦ (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hMB_bound x x.2.1 x.2.2) (norm_nonneg _)), fun u x ↦ ?_⟩
  rw [spaceYToState_steadyVarConstOp]
  have hdiff : varConstCurve p invDE u x - (eqState p + xi0Star p invDE x) =
      (∫ y in (0 : ℝ)..(x : ℝ),
        NormedSpace.exp (((x : ℝ) - y) • eqJacobianCLM p) (remIntegrand p u y)) +
      NormedSpace.exp ((x : ℝ) • eqJacobianCLM p)
        (invDE (∫ y in (0 : ℝ)..p.L,
          NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p u y))) := by
    dsimp only [varConstCurve, xi0Star]; abel_nf
  rw [hdiff]
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_nn : 0 ≤ k_rem := kRem_nonneg p
  have hI₁ : ‖∫ y in (0 : ℝ)..(x : ℝ),
      NormedSpace.exp (((x : ℝ) - y) • eqJacobianCLM p) (remIntegrand p u y)‖ ≤
      (p.L * k_rem * (supStateDist p u (eqState p)) ^ 2) * M_B := by
    calc _ ≤ k_rem * (supStateDist p u (eqState p)) ^ 2 * (x : ℝ) * M_B :=
          norm_integral_exp_rem_le p hMB_nn hMB_bound u x.2.1 x.2.2
      _ ≤ (p.L * k_rem * (supStateDist p u (eqState p)) ^ 2) * M_B := by
          have := mul_le_mul_of_nonneg_left x.2.2
            (mul_nonneg hk_nn (sq_nonneg (supStateDist p u (eqState p))))
          nlinarith
  have hI₂ : ‖∫ y in (0 : ℝ)..p.L,
      NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p u y)‖ ≤
      (p.L * k_rem * (supStateDist p u (eqState p)) ^ 2) * M_B := by
    calc _ ≤ k_rem * (supStateDist p u (eqState p)) ^ 2 * p.L * M_B :=
          norm_integral_exp_rem_le p hMB_nn hMB_bound u p.L_nonneg le_rfl
      _ = (p.L * k_rem * (supStateDist p u (eqState p)) ^ 2) * M_B := by ring
  calc _ ≤ (p.L * k_rem * (supStateDist p u (eqState p)) ^ 2) * M_B * (M_B * ‖invDE‖ + 1) :=
        norm_add_exp_invDE_le hMB_nn (hMB_bound x x.2.1 x.2.2) hI₁ hI₂
    _ = p.L * k_rem * M_B * (M_B * ‖invDE‖ + 1) * (supStateDist p u (eqState p)) ^ 2 := by ring

private lemma norm_integral_exp_rem_sub_le (p : Params) {M_B : ℝ} (hMB_nn : 0 ≤ M_B)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    {r : ℝ} (hr : 0 ≤ r) {u v : SpaceY p.L}
    (hu : u ∈ Metric.closedBall (eqStateSpaceY p) r)
    (hv : v ∈ Metric.closedBall (eqStateSpaceY p) r)
    {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ p.L) :
    ‖(∫ y in (0 : ℝ)..x,
        NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)) -
      (∫ y in (0 : ℝ)..x,
        NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p v y))‖ ≤
      (2 * p.a + 2 * p.σ / p.b ^ 2) * r * ‖u - v‖ * x * M_B := by
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_nn : 0 ≤ k_rem := kRem_nonneg p
  have hcont_fn : ∀ w : SpaceY p.L, Continuous (fun y : ℝ ↦
      NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p w y)) := fun w ↦
    (((differentiable_exp_smul_const ℝ (eqJacobianCLM p)).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply (continuous_remIntegrand p w))
  rw [← intervalIntegral.integral_sub ((hcont_fn u).intervalIntegrable 0 x)
    ((hcont_fn v).intervalIntegrable 0 x)]
  have hu_dist : ‖u - eqStateSpaceY p‖ ≤ r := by simpa [dist_eq_norm] using hu
  have hv_dist : ‖v - eqStateSpaceY p‖ ≤ r := by simpa [dist_eq_norm] using hv
  have hbound : ∀ y ∈ uIoc 0 x,
      ‖NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y) -
        NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p v y)‖ ≤
        k_rem * r * M_B * ‖u - v‖ := by
    intro y hy
    rw [uIoc_of_le hx0] at hy; rw [← map_sub]
    have hpt_le : ∀ w : SpaceY p.L, ‖w - eqStateSpaceY p‖ ≤ r →
        ‖spaceYToState p w (clampDomain p y) - eqState p‖ ≤ r := fun w hw ↦ by
      rw [← spaceYToState_eqStateSpaceY p (clampDomain p y), ← spaceYToState_sub]
      exact (norm_spaceYToState_le p _ _).trans hw
    have huv_pt : ‖spaceYToState p u (clampDomain p y) - spaceYToState p v (clampDomain p y)‖ ≤
        ‖u - v‖ := by rw [← spaceYToState_sub]; exact norm_spaceYToState_le p _ _
    have hrem_le : ‖remIntegrand p u y - remIntegrand p v y‖ ≤ k_rem * r * ‖u - v‖ :=
      (norm_nonlinearRemainder_sub_le p (eqState p) hr
        (hpt_le u hu_dist) (hpt_le v hv_dist)).trans
        (mul_le_mul_of_nonneg_left huv_pt (mul_nonneg hk_nn hr))
    calc _ ≤ ‖NormedSpace.exp ((x - y) • eqJacobianCLM p)‖ *
            ‖remIntegrand p u y - remIntegrand p v y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_B * (k_rem * r * ‖u - v‖) := mul_le_mul
            (hMB_bound (x - y) (sub_nonneg.mpr hy.2) (by linarith [hy.1.le])) hrem_le
            (norm_nonneg _) hMB_nn
      _ = k_rem * r * M_B * ‖u - v‖ := by ring
  calc _ ≤ (k_rem * r * M_B * ‖u - v‖) * |x - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = k_rem * r * ‖u - v‖ * x * M_B := by rw [sub_zero, abs_of_nonneg hx0]; ring

private lemma norm_steadyVarConstOp_sub_le (p : Params) (invDE : State →L[ℝ] State)
    {M_B : ℝ} (hMB_one : 1 ≤ M_B)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    {r : ℝ} (hr : 0 ≤ r) {u v : SpaceY p.L}
    (hu : u ∈ Metric.closedBall (eqStateSpaceY p) r)
    (hv : v ∈ Metric.closedBall (eqStateSpaceY p) r) :
    ‖steadyVarConstOp p invDE u - steadyVarConstOp p invDE v‖ ≤
      (Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1)) * r) *
        ‖u - v‖ := by
  have hMB_nn : 0 ≤ M_B := zero_le_one.trans hMB_one
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_nn : 0 ≤ k_rem := kRem_nonneg p
  let L₀ := p.L * k_rem * M_B * (M_B * ‖invDE‖ + 1) * r
  have hL₀_nn : 0 ≤ L₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p.L_nonneg hk_nn) hMB_nn)
      (add_nonneg (mul_nonneg hMB_nn (norm_nonneg _)) zero_le_one)) hr
  refine (norm_spaceY_le_of_pointwise p _ (mul_nonneg hL₀_nn (norm_nonneg (u - v)))
    fun x ↦ ?_).trans ?_
  · rw [spaceYToState_sub, spaceYToState_steadyVarConstOp, spaceYToState_steadyVarConstOp]
    have hdiff : varConstCurve p invDE u x - varConstCurve p invDE v x =
        ((∫ y in (0 : ℝ)..(x : ℝ),
            NormedSpace.exp (((x : ℝ) - y) • eqJacobianCLM p) (remIntegrand p u y)) -
          (∫ y in (0 : ℝ)..(x : ℝ),
            NormedSpace.exp (((x : ℝ) - y) • eqJacobianCLM p) (remIntegrand p v y))) +
        NormedSpace.exp ((x : ℝ) • eqJacobianCLM p)
          (invDE ((∫ y in (0 : ℝ)..p.L,
              NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p u y)) -
            (∫ y in (0 : ℝ)..p.L,
              NormedSpace.exp ((p.L - y) • eqJacobianCLM p) (remIntegrand p v y)))) := by
      dsimp only [varConstCurve]; rw [map_sub, map_sub]; abel_nf
    rw [hdiff]
    have hcoeff_nn : 0 ≤ k_rem * r * ‖u - v‖ := mul_nonneg (mul_nonneg hk_nn hr) (norm_nonneg _)
    have hI₁ : _ ≤ (p.L * k_rem * r * ‖u - v‖) * M_B :=
      (norm_integral_exp_rem_sub_le p hMB_nn hMB_bound hr hu hv x.2.1 x.2.2).trans (by
        have := mul_le_mul_of_nonneg_left x.2.2 hcoeff_nn; nlinarith)
    have hI₂ : _ ≤ (p.L * k_rem * r * ‖u - v‖) * M_B :=
      (norm_integral_exp_rem_sub_le p hMB_nn hMB_bound hr hu hv p.L_nonneg le_rfl).trans
        (by apply le_of_eq; ring)
    calc _ ≤ (p.L * k_rem * r * ‖u - v‖) * M_B * (M_B * ‖invDE‖ + 1) :=
          norm_add_exp_invDE_le hMB_nn (hMB_bound x x.2.1 x.2.2) hI₁ hI₂
      _ = L₀ * ‖u - v‖ := by dsimp only [L₀, k_rem]; ring
  · apply le_of_eq; dsimp only [L₀, k_rem]; ring

/-! ### Theorem 3.1: Existence and uniqueness of a steady state near `u⋆` -/

/-- Classical `C¹` steady-state solution predicate on `[0, L]`:
`u'(x) = reactionVec p (u(x))` for all `x ∈ [0, L]` and `u(L) = D u(0)`
(eq. `\label{steadyEqua}`, Section 3.2). -/
def IsClassicalSteadyStateSol (p : Params) (u : ℝ → State) : Prop :=
  (∀ x ∈ Icc 0 p.L, HasDerivAt u (reactionVec p (u x)) x) ∧
  u p.L = matrixToCLM (boundaryMatrix p) (u 0)

lemma isClassicalSteadyStateSol_def (p : Params) (u : ℝ → State) :
    IsClassicalSteadyStateSol p u =
      ((∀ x ∈ Icc 0 p.L, HasDerivAt u (reactionVec p (u x)) x) ∧
       u p.L = matrixToCLM (boundaryMatrix p) (u 0)) := rfl

@[simp, grind =]
lemma isClassicalSteadyStateSol_iff {p : Params} {u : ℝ → State} :
    IsClassicalSteadyStateSol p u ↔
      (∀ x ∈ Icc 0 p.L, HasDerivAt u (reactionVec p (u x)) x) ∧
      u p.L = matrixToCLM (boundaryMatrix p) (u 0) := Iff.rfl

private lemma quad_root_identity {c₀ C_quad : ℝ} (hC : C_quad ≠ 0) (hΔ : 0 ≤ 1 - 4 * c₀ * C_quad) :
    let r := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad)
    c₀ + C_quad * r ^ 2 = r := by
  intro r
  have hsq : Real.sqrt (1 - 4 * c₀ * C_quad) ^ 2 = 1 - 4 * c₀ * C_quad := Real.sq_sqrt hΔ
  dsimp only [r]
  field_simp [hC]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- **Theorem 3.1**: under `4 c₀ C_quad < 1`, the variation-of-constants
operator `steadyVarConstOp p invDE` maps `closedBall (eqStateSpaceY p) r` into itself and is a
strict contraction (`K < 1`), yielding a unique fixed point `uBar` in
`closedBall (eqStateSpaceY p) r` that defines a classical `C¹` steady-state solution on `[0, L]`
and is the limit of Picard iterates from `steadyBaseProfile p invDE`. -/
theorem existsUnique_steadyState_near_eq (p : Params) (invDE : State →L[ℝ] State)
    (hinv : IsBoundaryInvertible p invDE)
    {M_B : ℝ} (hMB_one : 1 ≤ M_B)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    (hΔ : 4 * (Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)) *
      (Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))) < 1) :
    let c₀ := Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)
    let C_quad :=
      Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))
    let r := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad)
    ∃ (hsf : MapsTo (steadyVarConstOp p invDE)
        (Metric.closedBall (eqStateSpaceY p) r) (Metric.closedBall (eqStateSpaceY p) r))
      (K : ℝ≥0),
      (K : ℝ) < 1 ∧
      ContractingWith K (hsf.restrict (steadyVarConstOp p invDE) _ _) ∧
      ∃ uBar ∈ Metric.closedBall (eqStateSpaceY p) r,
        Function.IsFixedPt (steadyVarConstOp p invDE) uBar ∧
        (∀ v ∈ Metric.closedBall (eqStateSpaceY p) r,
          Function.IsFixedPt (steadyVarConstOp p invDE) v → v = uBar) ∧
        IsClassicalSteadyStateSol p (varConstCurve p invDE uBar) ∧
        (∀ x : Domain p.L, varConstCurve p invDE uBar x = spaceYToState p uBar x) ∧
        Tendsto (fun n ↦ (steadyVarConstOp p invDE)^[n] (steadyBaseProfile p invDE))
          atTop (𝓝 uBar) := by
  intro c₀ C_quad r
  have hMB_nn : 0 ≤ M_B := zero_le_one.trans hMB_one
  have hk_pos : 0 < 2 * p.a + 2 * p.σ / p.b ^ 2 :=
    add_pos (mul_pos (by norm_num) p.ha)
      (div_pos (mul_pos (by norm_num) p.hσ) (sq_pos_of_pos p.hb))
  let A := M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖
  let B := p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1)
  have hB_pos : 0 < B := mul_pos (mul_pos (mul_pos p.hL hk_pos)
    (zero_lt_one.trans_le hMB_one)) (by positivity)
  have hC_pos : 0 < C_quad := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hB_pos
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hMB_nn (norm_nonneg _))
  have hdisc_pos : 0 < 1 - 4 * c₀ * C_quad := sub_pos.mpr hΔ
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * c₀ * C_quad) := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_le_one : Real.sqrt (1 - 4 * c₀ * C_quad) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans Real.sqrt_one.le
  have hr_nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr hsqrt_le_one) (by positivity)
  have hquad_eq : c₀ + C_quad * r ^ 2 = r := quad_root_identity hC_pos.ne' hdisc_pos.le
  obtain ⟨hbound1, hbound2⟩ := steadyVarConstOp_ball_estimates p invDE hMB_one hMB_bound
  have hsf : MapsTo (steadyVarConstOp p invDE)
      (Metric.closedBall (eqStateSpaceY p) r) (Metric.closedBall (eqStateSpaceY p) r) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    have hsup_le : supStateDist p u (eqState p) ≤ r := (supStateDist_eqState_le_norm p u).trans hu
    have hpt : ∀ x : Domain p.L,
        ‖spaceYToState p (steadyVarConstOp p invDE u - eqStateSpaceY p) x‖ ≤ A + B * r ^ 2 := by
      intro x
      rw [spaceYToState_sub, spaceYToState_eqStateSpaceY]
      have hsplit : spaceYToState p (steadyVarConstOp p invDE u) x - eqState p =
          (spaceYToState p (steadyVarConstOp p invDE u) x - (eqState p + xi0Star p invDE x)) +
            xi0Star p invDE x := by abel_nf
      have htri : ‖spaceYToState p (steadyVarConstOp p invDE u) x - eqState p‖ ≤
          ‖spaceYToState p (steadyVarConstOp p invDE u) x - (eqState p + xi0Star p invDE x)‖ +
            ‖xi0Star p invDE x‖ := by rw [hsplit]; exact norm_add_le _ _
      have hsq_le : (supStateDist p u (eqState p)) ^ 2 ≤ r ^ 2 := by
        nlinarith [supStateDist_nonneg p u (eqState p)]
      have h2' : ‖spaceYToState p (steadyVarConstOp p invDE u) x -
          (eqState p + xi0Star p invDE x)‖ ≤ B * r ^ 2 :=
        (hbound2 u x).trans (mul_le_mul_of_nonneg_left hsq_le hB_pos.le)
      linarith [hbound1 x]
    have hnn_rhs : 0 ≤ A + B * r ^ 2 :=
      add_nonneg (mul_nonneg hMB_nn (norm_nonneg _)) (mul_nonneg hB_pos.le (sq_nonneg r))
    calc ‖steadyVarConstOp p invDE u - eqStateSpaceY p‖
        ≤ Real.sqrt 2 * (A + B * r ^ 2) := norm_spaceY_le_of_pointwise p _ hnn_rhs hpt
      _ = c₀ + C_quad * r ^ 2 := by dsimp only [c₀, C_quad, A, B]; ring
      _ = r := hquad_eq
  let K : ℝ≥0 := ⟨C_quad * r, mul_nonneg hC_pos.le hr_nn⟩
  have hK_lt_one : (K : ℝ) < 1 := by
    change C_quad * r < 1; dsimp only [r]
    have hne : 2 * C_quad ≠ 0 := by positivity
    calc C_quad * ((1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad))
        = (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / 2 := by field_simp [hne]
      _ < 1 := by linarith
  have hcontract : ContractingWith K (hsf.restrict (steadyVarConstOp p invDE) _ _) := by
    refine ⟨hK_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, K, C_quad]
    exact norm_steadyVarConstOp_sub_le p invDE hMB_one hMB_bound hr_nn u.2 v.2
  obtain ⟨uBar, huBar_mem, huBar_fix, huBar_tendsto, _⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
      (Metric.mem_closedBall_self hr_nn) (edist_ne_top _ _)
  refine ⟨hsf, K, hK_lt_one, hcontract, uBar, huBar_mem, huBar_fix, ?_, ?_, ?_, ?_⟩
  · intro v hv_mem hv_fix
    exact congrArg Subtype.val (hcontract.fixedPoint_unique' (x := ⟨v, hv_mem⟩)
      (y := ⟨uBar, huBar_mem⟩) (Subtype.ext hv_fix) (Subtype.ext huBar_fix))
  · refine ⟨fun x hx ↦ ?_, varConstCurve_boundary p invDE hinv uBar⟩
    have hderiv := hasDerivAt_varConstCurve p invDE uBar x
    have hclamp : spaceYToState p uBar (clampDomain p x) = varConstCurve p invDE uBar x := by
      rw [clampDomain_of_mem hx, ← spaceYToState_steadyVarConstOp p invDE uBar ⟨x, hx⟩,
        huBar_fix.eq]
    have hdecomp := reactionVec_sub_eq_jacobian_add_remainder p (eqState p)
      (varConstCurve p invDE uBar x)
    rw [eqState_spec p, sub_zero] at hdecomp
    change reactionVec p (varConstCurve p invDE uBar x) =
      eqJacobianCLM p (varConstCurve p invDE uBar x - eqState p) +
        nonlinearRemainder p (eqState p) (varConstCurve p invDE uBar x) at hdecomp
    rw [hclamp, ← hdecomp] at hderiv
    exact hderiv
  · intro x
    rw [← spaceYToState_steadyVarConstOp p invDE uBar x, huBar_fix.eq]
  · have hshift : (fun n ↦ (steadyVarConstOp p invDE)^[n] (steadyBaseProfile p invDE)) =
        (fun n ↦ (steadyVarConstOp p invDE)^[n + 1] (eqStateSpaceY p)) := by
      ext n; rw [Function.iterate_succ_apply, steadyVarConstOp_eqStateSpaceY]
    rw [hshift]
    exact (tendsto_add_atTop_iff_nat 1).mpr huBar_tendsto

/-- **Erratum counterexample for the radius denominator in Theorem 3.1**:
for `c₀ = 1/8` and `C_quad = 2` (satisfying `4 * c₀ * C_quad = 1 ≤ 1`), the source formula on
line 482 `r_source = (1 - √(1 - 4 c₀ C_quad)) / 2 = 1/2` omits `C_quad` from the denominator and
fails the self-mapping inequality `c₀ + C_quad * r_source ^ 2 ≤ r_source` (`5/8 > 1/2`), whereas
the repaired root `r = (1 - √(1 - 4 c₀ C_quad)) / (2 * C_quad) = 1/4` satisfies
`c₀ + C_quad * r ^ 2 = r`. -/
theorem theorem31_radius_denominator_counterexample :
    ∃ c₀ C_quad : ℝ,
      0 < c₀ ∧ 0 < C_quad ∧ 4 * c₀ * C_quad ≤ 1 ∧
      let r_source := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / 2
      let r_repaired := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad)
      ¬ (c₀ + C_quad * r_source ^ 2 ≤ r_source) ∧
      c₀ + C_quad * r_repaired ^ 2 = r_repaired := by
  refine ⟨1 / 8, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hdisc : (1 : ℝ) - 4 * (1 / 8) * 2 = 0 := by norm_num
  rw [hdisc, Real.sqrt_zero]
  constructor <;> norm_num

/-! ### Theorem 3.2: Spectral stability criterion and Table 1 verification -/

/-- The quadratic characteristic polynomial in `Λ = e^{-λ L}` for the linearized boundary-value
eigenvalue problem `det(D - e^{-λ L} M) = 0` (eqs. `\label{criteria}` and `\label{quadratic}`,
Section 3.2):
`P(Λ) = α₁ α₂ - Λ(α₁ b₂₂ + α₂ b₁₁) + Λ²(b₁₁ b₂₂ - b₁₂ b₂₁)`. -/
def charQuadPoly (α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) (Λ : ℂ) : ℂ :=
  (α₁ : ℂ) * (α₂ : ℂ) - Λ * ((α₁ : ℂ) * (b₂₂ : ℂ) + (α₂ : ℂ) * (b₁₁ : ℂ)) +
    Λ ^ 2 * ((b₁₁ : ℂ) * (b₂₂ : ℂ) - (b₁₂ : ℂ) * (b₂₁ : ℂ))

lemma charQuadPoly_def (α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) (Λ : ℂ) :
    charQuadPoly α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ Λ =
      (α₁ : ℂ) * (α₂ : ℂ) - Λ * ((α₁ : ℂ) * (b₂₂ : ℂ) + (α₂ : ℂ) * (b₁₁ : ℂ)) +
        Λ ^ 2 * ((b₁₁ : ℂ) * (b₂₂ : ℂ) - (b₁₂ : ℂ) * (b₂₁ : ℂ)) := rfl

/-- Exact `2 × 2` matrix determinant identity `det(D - Λ M) = charQuadPoly ... Λ` linking the
eigenvalue equation `det(D - e^{∫_0^L (B̄(y) - λ) dy}) = 0` to `\eqref{quadratic}`. -/
lemma det_boundarySub_eq_charQuadPoly (α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) (Λ : ℂ) :
    (Matrix.of ![![(α₁ : ℂ) - Λ * (b₁₁ : ℂ), -(Λ * (b₁₂ : ℂ))],
                 ![-(Λ * (b₂₁ : ℂ)), (α₂ : ℂ) - Λ * (b₂₂ : ℂ)]]).det =
      charQuadPoly α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ Λ := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, charQuadPoly]
  ring

/-- **Theorem 3.2**: if `L > 0`, `Λ = e^{-λ L}` is a root of `charQuadPoly`,
and every root of `charQuadPoly` has modulus strictly greater than `1`, then `Re(λ) < 0`. -/
theorem charQuadRoot_stable {L α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ} (hL : 0 < L) {lam : ℂ}
    (hroot : charQuadPoly α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ (Complex.exp (-lam * (L : ℂ))) = 0)
    (hgt : ∀ Λ : ℂ, charQuadPoly α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ Λ = 0 → 1 < ‖Λ‖) :
    lam.re < 0 := by
  have h1 : 1 < ‖Complex.exp (-lam * (L : ℂ))‖ := hgt _ hroot
  rw [Complex.norm_exp] at h1
  have hre : (-lam * (L : ℂ)).re = -lam.re * L := by
    simp [Complex.mul_re]
  rw [hre, Real.one_lt_exp_iff] at h1
  nlinarith

section
open scoped Matrix

private lemma hasDerivAt_mat_mulVec_const (Bbar Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    {x : ℝ} (hΨ : HasDerivAt Ψ (Bbar x * Ψ x) x) (v₀ : Fin 2 → ℂ) :
    HasDerivAt (fun t ↦ Ψ t *ᵥ v₀) (Bbar x *ᵥ (Ψ x *ᵥ v₀)) x := by
  rw [Matrix.mulVec_mulVec, hasDerivAt_pi]
  intro i
  have hentry : ∀ j : Fin 2, HasDerivAt (fun t ↦ Ψ t i j) ((Bbar x * Ψ x) i j) x := fun j ↦ by
    let evalij : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hlt := evalij.isBigOTVS_fun_comp.trans_isLittleOTVS
      (HasFDerivAtFilter.isLittleOTVS hΨ)
    refine ⟨?_⟩
    have hfun :
        (fun p : ℝ × ℝ ↦ Ψ p.1 i j - Ψ p.2 i j -
          (ContinuousLinearMap.toSpanSingleton ℝ ((Bbar x * Ψ x) i j)) (p.1 - p.2)) =
        (fun p : ℝ × ℝ ↦ evalij (Ψ p.1 - Ψ p.2 -
          (ContinuousLinearMap.toSpanSingleton ℝ (Bbar x * Ψ x)) (p.1 - p.2))) := by
      ext ⟨t₁, t₂⟩
      simp only [ContinuousLinearMap.toSpanSingleton_apply]
      rfl
    rw [hfun]
    exact hlt
  have hsum : HasDerivAt (fun t ↦ Ψ t i 0 * v₀ 0 + Ψ t i 1 * v₀ 1)
      ((Bbar x * Ψ x) i 0 * v₀ 0 + (Bbar x * Ψ x) i 1 * v₀ 1) x :=
    ((hentry 0).mul_const (v₀ 0)).add ((hentry 1).mul_const (v₀ 1))
  convert hsum using 1
  · ext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hasDerivAt_cexp_mul_real (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, id_eq, Complex.ofReal_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
  have harg : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa [mul_one] using hofReal.const_mul c
  have hexp := ((Complex.hasDerivAt_exp (c * (x : ℂ))).hasFDerivAt.restrictScalars
    ℝ).comp_hasDerivAt x harg
  convert hexp using 1
  · rfl
  · simp

/-- If `Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ` satisfies `Ψ'(x) = B̄(x) Ψ(x)` on `[a, b]`, then
`v(x) = e^{-λ x} Ψ(x) v₀` solves `-v'(x) + B̄(x) v(x) = λ v(x)` on `[a, b]`. -/
lemma fundMat_mulVec_solves_eigenODE (Bbar Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    {a b : ℝ} (hΨ_deriv : ∀ x ∈ Icc a b, HasDerivAt Ψ (Bbar x * Ψ x) x)
    (lam : ℂ) (v₀ : Fin 2 → ℂ) :
    ∀ x ∈ Icc a b,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) • (Ψ t *ᵥ v₀))
        (Bbar x *ᵥ (Complex.exp (-lam * (x : ℂ)) • (Ψ x *ᵥ v₀)) -
          lam • (Complex.exp (-lam * (x : ℂ)) • (Ψ x *ᵥ v₀))) x := by
  intro x hx
  have hexp := hasDerivAt_cexp_mul_real (-lam) x
  have hmv := hasDerivAt_mat_mulVec_const Bbar Ψ (hΨ_deriv x hx) v₀
  refine (hexp.smul hmv).congr_deriv ?_
  rw [Matrix.mulVec_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Uniqueness representation for the linearized eigenvalue ODE on `[0, L]`: if `B̄` is continuous
on `[0, L]`, `Ψ 0 = 1`, `Ψ'(x) = B̄(x) Ψ(x)` on `[0, L]`, and `-v'(x) + B̄(x) v(x) = λ v(x)` on
`[0, L]`, then `v(x) = e^{-λ x} Ψ(x) v(0)` for all `x ∈ [0, L]`. -/
lemma eigenfunction_eq_fundMat_mulVec {L : ℝ} (hL : 0 ≤ L)
    (Bbar : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hB_cont : ContinuousOn Bbar (Icc 0 L))
    (Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hΨ₀ : Ψ 0 = 1)
    (hΨ_deriv : ∀ x ∈ Icc 0 L, HasDerivAt Ψ (Bbar x * Ψ x) x)
    {lam : ℂ} {v : ℝ → Fin 2 → ℂ}
    (hv_ode : ∀ x ∈ Icc 0 L, HasDerivAt v (Bbar x *ᵥ v x - lam • v x) x) :
    ∀ x ∈ Icc 0 L, v x = Complex.exp (-lam * (x : ℂ)) • (Ψ x *ᵥ v 0) := by
  let w : ℝ → Fin 2 → ℂ := fun t ↦ Complex.exp (lam * (t : ℂ)) • v t - Ψ t *ᵥ v 0
  have hw₀ : w 0 = 0 := by
    dsimp only [w]
    simp [hΨ₀, Matrix.one_mulVec]
  have hw_deriv : ∀ x ∈ Icc 0 L, HasDerivAt w (Bbar x *ᵥ w x) x := by
    intro x hx
    have hexp := hasDerivAt_cexp_mul_real lam x
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) • v t)
        (Bbar x *ᵥ (Complex.exp (lam * (x : ℂ)) • v x)) x := by
      refine (hexp.smul (hv_ode x hx)).congr_deriv ?_
      rw [Matrix.mulVec_smul]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 := hasDerivAt_mat_mulVec_const Bbar Ψ (hΨ_deriv x hx) (v 0)
    refine (h1.sub h2).congr_deriv ?_
    rw [Matrix.mulVec_sub]
  have hB_cont_ij : ∀ i j : Fin 2, ContinuousOn (fun x ↦ Bbar x i j) (Icc 0 L) := fun i j ↦
    ((continuous_apply j).comp (continuous_apply i) :
      Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j).comp_continuousOn hB_cont
  have hB_bound : ∀ i j : Fin 2, ∃ Cij : ℝ, ∀ x ∈ Icc 0 L, ‖Bbar x i j‖ ≤ Cij := fun i j ↦
    isCompact_Icc.exists_bound_of_continuousOn (hB_cont_ij i j)
  choose Cij hCij using hB_bound
  let C : ℝ := max (max (Cij 0 0) (Cij 0 1)) (max (Cij 1 0) (Cij 1 1))
  have hC_nn : 0 ≤ C :=
    (norm_nonneg (Bbar 0 0 0)).trans ((hCij 0 0 0 (left_mem_Icc.mpr hL)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have hB_entry : ∀ x ∈ Icc 0 L, ∀ i j : Fin 2, ‖Bbar x i j‖ ≤ C := fun x hx i j ↦ by
    have hij := hCij i j x hx
    fin_cases i <;> fin_cases j
    · exact hij.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact hij.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact hij.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hij.trans ((le_max_right _ _).trans (le_max_right _ _))
  let g : ℝ → ℝ := fun t ↦ Complex.normSq (w t 0) + Complex.normSq (w t 1)
  let g' : ℝ → ℝ := fun t ↦
    2 * ((w t 0).re * ((Bbar t *ᵥ w t) 0).re + (w t 0).im * ((Bbar t *ᵥ w t) 0).im +
      (w t 1).re * ((Bbar t *ᵥ w t) 1).re + (w t 1).im * ((Bbar t *ᵥ w t) 1).im)
  have hg_deriv : ∀ x ∈ Icc 0 L, HasDerivAt g (g' x) x := by
    intro x hx
    have hc : ∀ i : Fin 2,
        HasDerivAt (fun t ↦ (w t i).re * (w t i).re + (w t i).im * (w t i).im)
          (2 * ((w x i).re * ((Bbar x *ᵥ w x) i).re + (w x i).im * ((Bbar x *ᵥ w x) i).im))
          x := by
      intro i
      have hwi : HasDerivAt (fun t ↦ w t i) ((Bbar x *ᵥ w x) i) x := by
        have h := hw_deriv x hx
        rw [hasDerivAt_pi] at h
        exact h i
      have hre : HasDerivAt (fun t ↦ (w t i).re) ((Bbar x *ᵥ w x) i).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hwi
      have him : HasDerivAt (fun t ↦ (w t i).im) ((Bbar x *ᵥ w x) i).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hwi
      convert (hre.mul hre).add (him.mul him) using 1
      ring
    have heq : g = fun t ↦ ((w t 0).re * (w t 0).re + (w t 0).im * (w t 0).im) +
        ((w t 1).re * (w t 1).re + (w t 1).im * (w t 1).im) := by
      ext t
      simp only [g, Complex.normSq_apply]
    rw [heq]
    convert (hc 0).add (hc 1) using 1
    dsimp only [g']
    ring
  have hg_bound : ∀ x ∈ Icc 0 L, g' x ≤ 8 * C * g x := by
    intro x hx
    have hrow : ∀ i : Fin 2, ‖(Bbar x *ᵥ w x) i‖ ≤ C * (‖w x 0‖ + ‖w x 1‖) := by
      intro i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc ‖Bbar x i 0 * w x 0 + Bbar x i 1 * w x 1‖
          ≤ ‖Bbar x i 0‖ * ‖w x 0‖ + ‖Bbar x i 1‖ * ‖w x 1‖ :=
            (norm_add_le _ _).trans (by simp only [norm_mul, le_rfl])
        _ ≤ C * ‖w x 0‖ + C * ‖w x 1‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hB_entry x hx i 0) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hB_entry x hx i 1) (norm_nonneg _))
        _ = C * (‖w x 0‖ + ‖w x 1‖) := by ring
    have hterm : ∀ (z u : ℂ), |z.re * u.re| + |z.im * u.im| ≤ 2 * ‖z‖ * ‖u‖ := fun z u ↦ by
      have h1 : |z.re * u.re| ≤ ‖z‖ * ‖u‖ := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_re_le_norm z) (Complex.abs_re_le_norm u)
          (abs_nonneg _) (norm_nonneg _)
      have h2 : |z.im * u.im| ≤ ‖z‖ * ‖u‖ := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_im_le_norm z) (Complex.abs_im_le_norm u)
          (abs_nonneg _) (norm_nonneg _)
      linarith
    have h0 := hterm (w x 0) ((Bbar x *ᵥ w x) 0)
    have h1 := hterm (w x 1) ((Bbar x *ᵥ w x) 1)
    have hsq0 : ‖w x 0‖ ^ 2 = Complex.normSq (w x 0) := (Complex.normSq_eq_norm_sq _).symm
    have hsq1 : ‖w x 1‖ ^ 2 = Complex.normSq (w x 1) := (Complex.normSq_eq_norm_sq _).symm
    have hm0 : 2 * ‖w x 0‖ * ‖(Bbar x *ᵥ w x) 0‖ ≤ 2 * C * (‖w x 0‖ * (‖w x 0‖ + ‖w x 1‖)) := by
      have := mul_le_mul_of_nonneg_left (hrow 0) (by positivity : 0 ≤ 2 * ‖w x 0‖)
      linarith
    have hm1 : 2 * ‖w x 1‖ * ‖(Bbar x *ᵥ w x) 1‖ ≤ 2 * C * (‖w x 1‖ * (‖w x 0‖ + ‖w x 1‖)) := by
      have := mul_le_mul_of_nonneg_left (hrow 1) (by positivity : 0 ≤ 2 * ‖w x 1‖)
      linarith
    have hsum_sq : (‖w x 0‖ + ‖w x 1‖) ^ 2 ≤ 2 * (‖w x 0‖ ^ 2 + ‖w x 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖w x 0‖ - ‖w x 1‖)]
    have h1' : (w x 0).re * ((Bbar x *ᵥ w x) 0).re + (w x 0).im * ((Bbar x *ᵥ w x) 0).im ≤
        2 * ‖w x 0‖ * ‖(Bbar x *ᵥ w x) 0‖ := by
      linarith [le_abs_self ((w x 0).re * ((Bbar x *ᵥ w x) 0).re),
        le_abs_self ((w x 0).im * ((Bbar x *ᵥ w x) 0).im)]
    have h2' : (w x 1).re * ((Bbar x *ᵥ w x) 1).re + (w x 1).im * ((Bbar x *ᵥ w x) 1).im ≤
        2 * ‖w x 1‖ * ‖(Bbar x *ᵥ w x) 1‖ := by
      linarith [le_abs_self ((w x 1).re * ((Bbar x *ᵥ w x) 1).re),
        le_abs_self ((w x 1).im * ((Bbar x *ᵥ w x) 1).im)]
    dsimp only [g', g]
    rw [← hsq0, ← hsq1]
    nlinarith [hC_nn]
  let h : ℝ → ℝ := fun t ↦ -Real.exp (-8 * C * t) * g t
  have hh_deriv : ∀ x ∈ Icc 0 L, HasDerivAt h (Real.exp (-8 * C * x) * (8 * C * g x - g' x)) x :=
    fun x hx ↦ by
      have hexp : HasDerivAt (fun t ↦ -Real.exp (-8 * C * t))
          (8 * C * Real.exp (-8 * C * x)) x := by
        have h1 : HasDerivAt (fun t ↦ Real.exp (-8 * C * t))
            (-8 * C * Real.exp (-8 * C * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-8 * C)).exp
        convert h1.neg using 1
        ring
      convert hexp.mul (hg_deriv x hx) using 1
      ring
  have hh_mono : MonotoneOn h (Icc 0 L) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hh_deriv x (interior_subset hx)).deriv]
        exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hg_bound x (interior_subset hx))))
  intro x hx
  have hh0 : h 0 = 0 := by simp [h, g, hw₀]
  have hle : h 0 ≤ h x := hh_mono (left_mem_Icc.mpr hL) hx hx.1
  rw [hh0] at hle
  have hgx_nn : 0 ≤ g x := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hgx_le : g x ≤ 0 := by
    have : Real.exp (-8 * C * x) * g x ≤ 0 := by
      linarith [show h x = -(Real.exp (-8 * C * x) * g x) by dsimp only [h]; ring]
    exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  have hgx_zero : g x = 0 := le_antisymm hgx_le hgx_nn
  have hw0 : Complex.normSq (w x 0) = 0 := by
    have := Complex.normSq_nonneg (w x 0)
    have := Complex.normSq_nonneg (w x 1)
    dsimp only [g] at hgx_zero; linarith
  have hw1 : Complex.normSq (w x 1) = 0 := by
    have := Complex.normSq_nonneg (w x 0)
    have := Complex.normSq_nonneg (w x 1)
    dsimp only [g] at hgx_zero; linarith
  have hwx : w x = 0 := by
    ext i; fin_cases i
    · exact Complex.normSq_eq_zero.mp hw0
    · exact Complex.normSq_eq_zero.mp hw1
  have hsmul_eq : Complex.exp (lam * (x : ℂ)) • v x = Ψ x *ᵥ v 0 := sub_eq_zero.mp hwx
  calc v x = (Complex.exp (-lam * (x : ℂ)) * Complex.exp (lam * (x : ℂ))) • v x := by
        rw [← Complex.exp_add]; have : -lam * (x : ℂ) + lam * (x : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, one_smul]
    _ = Complex.exp (-lam * (x : ℂ)) • (Complex.exp (lam * (x : ℂ)) • v x) := mul_smul _ _ _
    _ = Complex.exp (-lam * (x : ℂ)) • (Ψ x *ᵥ v 0) := by rw [hsmul_eq]

/-- Direct fundamental-matrix spectral stability bridge: if `Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ`
satisfies `Ψ 0 = 1` with `Ψ L` real, `v x = e^{-λ x} Ψ(x) v₀` with `v₀ ≠ 0` satisfies
`v(L) = diag(α₁, α₂) v(0)`, and every root `Λ : ℂ` of `charQuadPoly` for `Ψ(L)` satisfies
`1 < ‖Λ‖`, then `Re(λ) < 0`. -/
theorem linearizedEigenvalue_re_neg_of_fundMat {L α₁ α₂ : ℝ} (hL : 0 < L)
    (Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hΨ₀ : Ψ 0 = 1)
    (hΨ_real : ∀ i j : Fin 2, (Ψ L i j).im = 0)
    {lam : ℂ} {v₀ : Fin 2 → ℂ} (hv₀ : v₀ ≠ 0)
    (hbc : Complex.exp (-lam * (L : ℂ)) • (Ψ L *ᵥ v₀) =
      Matrix.of ![![(α₁ : ℂ), 0], ![0, (α₂ : ℂ)]] *ᵥ (Complex.exp (-lam * (0 : ℝ)) • (Ψ 0 *ᵥ v₀)))
    (hgt : ∀ Λ : ℂ,
      charQuadPoly α₁ α₂ (Ψ L 0 0).re (Ψ L 0 1).re (Ψ L 1 0).re (Ψ L 1 1).re Λ = 0 →
        1 < ‖Λ‖) :
    lam.re < 0 := by
  set Λ : ℂ := Complex.exp (-lam * (L : ℂ))
  let D_ℂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(α₁ : ℂ), 0], ![0, (α₂ : ℂ)]]
  have hbc' : (D_ℂ - Λ • Ψ L) *ᵥ v₀ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have h0 : Complex.exp (-lam * (0 : ℝ)) • (Ψ 0 *ᵥ v₀) = v₀ := by
      simp [hΨ₀, Matrix.one_mulVec]
    rw [h0] at hbc
    exact sub_eq_zero.mpr hbc.symm
  have hdet0 : (D_ℂ - Λ • Ψ L).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₀, hv₀, hbc'⟩
  have hmat_eq : D_ℂ - Λ • Ψ L =
      Matrix.of ![![(α₁ : ℂ) - Λ * ((Ψ L 0 0).re : ℂ), -(Λ * ((Ψ L 0 1).re : ℂ))],
                   ![-(Λ * ((Ψ L 1 0).re : ℂ)), (α₂ : ℂ) - Λ * ((Ψ L 1 1).re : ℂ)]] := by
    have hre : ∀ i j : Fin 2, ((Ψ L i j).re : ℂ) = Ψ L i j := fun i j ↦
      Complex.ext rfl (hΨ_real i j).symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D_ℂ, hre]
  have hroot : charQuadPoly α₁ α₂ (Ψ L 0 0).re (Ψ L 0 1).re (Ψ L 1 0).re (Ψ L 1 1).re Λ = 0 := by
    rw [← det_boundarySub_eq_charQuadPoly, ← hmat_eq]
    exact hdet0
  exact charQuadRoot_stable hL hroot hgt

/-- **Theorem 3.2 (differential boundary-value eigenvalue bridge,
`\label{spectral}`--`\label{quadratic}`)**:
if `Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ` is the fundamental matrix (`Ψ 0 = 1`, `Ψ'(x) = B̄(x) Ψ(x)` on
`[0, L]`) for a continuous matrix function `B̄` on `[0, L]` with `Ψ(L)` real, `v : ℝ → Fin 2 → ℂ`
is a nontrivial solution of `-v'(x) + B̄(x) v(x) = λ v(x)` on `[0, L]` with boundary condition
`v(L) = diag(α₁, α₂) v(0)` and `v(0) ≠ 0`, and every root `Λ : ℂ` of `charQuadPoly` for `Ψ(L)`
satisfies `1 < ‖Λ‖`, then `Re(λ) < 0`. -/
theorem linearizedEigenvalue_re_neg {L α₁ α₂ : ℝ} (hL : 0 < L)
    (Bbar : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hB_cont : ContinuousOn Bbar (Icc 0 L))
    (Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hΨ₀ : Ψ 0 = 1)
    (hΨ_deriv : ∀ x ∈ Icc 0 L, HasDerivAt Ψ (Bbar x * Ψ x) x)
    (hΨ_real : ∀ i j : Fin 2, (Ψ L i j).im = 0)
    {lam : ℂ} {v : ℝ → Fin 2 → ℂ}
    (hv_ode : ∀ x ∈ Icc 0 L, HasDerivAt v (Bbar x *ᵥ v x - lam • v x) x)
    (hv_bc : v L = Matrix.of ![![(α₁ : ℂ), 0], ![0, (α₂ : ℂ)]] *ᵥ v 0)
    (hv₀ : v 0 ≠ 0)
    (hgt : ∀ Λ : ℂ,
      charQuadPoly α₁ α₂ (Ψ L 0 0).re (Ψ L 0 1).re (Ψ L 1 0).re (Ψ L 1 1).re Λ = 0 →
        1 < ‖Λ‖) :
    lam.re < 0 := by
  have hv_repr := eigenfunction_eq_fundMat_mulVec hL.le Bbar hB_cont Ψ hΨ₀ hΨ_deriv hv_ode
  have hvL := hv_repr L (right_mem_Icc.mpr hL.le)
  have hbc : Complex.exp (-lam * (L : ℂ)) • (Ψ L *ᵥ v 0) =
      Matrix.of ![![(α₁ : ℂ), 0], ![0, (α₂ : ℂ)]] *ᵥ
        (Complex.exp (-lam * (0 : ℝ)) • (Ψ 0 *ᵥ v 0)) := by
    have h0 : Complex.exp (-lam * (0 : ℝ)) • (Ψ 0 *ᵥ v 0) = v 0 := by
      simp [hΨ₀, Matrix.one_mulVec]
    rw [h0, ← hvL, hv_bc]
  exact linearizedEigenvalue_re_neg_of_fundMat hL Ψ hΨ₀ hΨ_real hv₀ hbc hgt

end

private lemma realQuad_re_im_eq {c₂ c₁ c₀ : ℝ} {z : ℂ}
    (h : (c₂ : ℂ) * z ^ 2 + (c₁ : ℂ) * z + (c₀ : ℂ) = 0) :
    c₂ * (z.re ^ 2 - z.im ^ 2) + c₁ * z.re + c₀ = 0 ∧
      (2 * c₂ * z.re + c₁) * z.im = 0 := by
  refine ⟨?_, ?_⟩
  · have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq,
      Complex.zero_re] at h0
    linarith
  · have h0 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      sq, Complex.zero_im] at h0
    linarith

/-- **Complex-conjugate root modulus formula (eq. `\label{criteria}`, line 571)**:
when the quadratic discriminant is nonpositive and `α₁ α₂ > 0`, `b₁₁ b₂₂ - b₁₂ b₂₁ > 0`, every
root `Λ : ℂ` of `charQuadPoly` satisfies `‖Λ‖ = √(α₁ α₂ / (b₁₁ b₂₂ - b₁₂ b₂₁))`. -/
theorem charQuadRoot_modulus_of_nonpos_disc {α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ}
    (hdisc : (α₁ * b₂₂ + α₂ * b₁₁) ^ 2 - 4 * α₁ * α₂ * (b₁₁ * b₂₂ - b₁₂ * b₂₁) ≤ 0)
    (hα : 0 < α₁ * α₂) (hdet : 0 < b₁₁ * b₂₂ - b₁₂ * b₂₁) {Λ : ℂ}
    (hroot : charQuadPoly α₁ α₂ b₁₁ b₁₂ b₂₁ b₂₂ Λ = 0) :
    ‖Λ‖ = Real.sqrt (α₁ * α₂ / (b₁₁ * b₂₂ - b₁₂ * b₂₁)) := by
  set A : ℝ := b₁₁ * b₂₂ - b₁₂ * b₂₁
  set B : ℝ := -(α₁ * b₂₂ + α₂ * b₁₁)
  set C : ℝ := α₁ * α₂
  have hquad : (A : ℂ) * Λ ^ 2 + (B : ℂ) * Λ + (C : ℂ) = 0 := by
    rw [← hroot]; dsimp only [charQuadPoly, A, B, C]; push_cast; ring
  obtain ⟨hre_eq, him_eq⟩ := realQuad_re_im_eq hquad
  have hnormSq : Λ.re ^ 2 + Λ.im ^ 2 = C / A := by
    rcases eq_or_ne Λ.im 0 with hy0 | hyne
    · rw [hy0] at hre_eq ⊢
      have hre0 : A * Λ.re ^ 2 + B * Λ.re + C = 0 := by linarith [sq (0 : ℝ)]
      have hdisc' : B ^ 2 - 4 * A * C ≤ 0 := by dsimp only [A, B, C]; linarith
      have hid : (2 * A * Λ.re + B) ^ 2 =
          4 * A * (A * Λ.re ^ 2 + B * Λ.re + C) + (B ^ 2 - 4 * A * C) := by ring
      rw [hre0, mul_zero, zero_add] at hid
      have hlin0 : 2 * A * Λ.re + B = 0 := by nlinarith [sq_nonneg (2 * A * Λ.re + B)]
      have hdisc0 : B ^ 2 - 4 * A * C = 0 := by rw [hlin0] at hid; linarith
      have hid2 : 4 * A * (A * Λ.re ^ 2 - C) =
          (2 * A * Λ.re + B) * (2 * A * Λ.re - B) + (B ^ 2 - 4 * A * C) := by ring
      rw [hlin0, zero_mul, zero_add, hdisc0] at hid2
      have hsub0 : A * Λ.re ^ 2 - C = 0 := (mul_eq_zero.mp hid2).resolve_left (by positivity)
      rw [eq_div_iff hdet.ne']; linarith [sq (0 : ℝ)]
    · have hlin0 : 2 * A * Λ.re + B = 0 := (mul_eq_zero.mp him_eq).resolve_right hyne
      have hB : B = -2 * A * Λ.re := by linarith
      rw [hB] at hre_eq; rw [eq_div_iff hdet.ne']; linarith
  have hnorm_sq : ‖Λ‖ ^ 2 = C / A := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith [sq Λ.re, sq Λ.im]
  have hdiv_nn : 0 ≤ α₁ * α₂ / (b₁₁ * b₂₂ - b₁₂ * b₂₁) := div_nonneg hα.le hdet.le
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq hdiv_nn (norm_nonneg Λ)]
  dsimp only [C, A] at hnorm_sq
  linarith [sq ‖Λ‖]

/-- **Table 1 spectral stability verification (Section 3.2, lines 582--588)**:
for `α₁ = 1`, `α₂ = 2`, and the numerical monodromy matrix
`b₁₁ = 0.9978`, `b₁₂ = -0.0004`, `b₂₁ = 1.9048`, `b₂₂ = 0.8068`, every root `Λ : ℂ` of
`charQuadPoly` satisfies `1 < ‖Λ‖`. -/
theorem tableOne_charQuad_roots_stable :
    ∀ Λ : ℂ,
      charQuadPoly 1 2 (9978 / 10000) (-4 / 10000) (19048 / 10000) (8068 / 10000) Λ = 0 →
        1 < ‖Λ‖ := by
  intro Λ hroot
  let w : ℂ := Λ - 1
  have hΛ : Λ = 1 + w := by dsimp only [w]; ring
  rw [hΛ] at hroot
  set c₂ : ℝ := (9978 / 10000) * (8068 / 10000) - (-4 / 10000) * (19048 / 10000)
  set c₁ : ℝ := 2 * c₂ - (1 * (8068 / 10000) + 2 * (9978 / 10000))
  set c₀ : ℝ := c₂ - (1 * (8068 / 10000) + 2 * (9978 / 10000)) + 1 * 2
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; norm_num
  have hc₁ : c₁ < 0 := by dsimp only [c₁, c₂]; norm_num
  have hc₀ : 0 < c₀ := by dsimp only [c₀, c₂]; norm_num
  have hshift : (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) = 0 := by
    rw [← hroot]; dsimp only [charQuadPoly, c₀, c₁, c₂]; push_cast; ring
  obtain ⟨hre, him⟩ := realQuad_re_im_eq hshift
  have hw_re_pos : 0 < w.re := by
    rcases eq_or_ne w.im 0 with him0 | himne
    · rw [him0, sq (0 : ℝ), mul_zero, sub_zero] at hre
      have hpos_rhs : 0 < (-c₁) * w.re := by nlinarith [sq_nonneg w.re]
      have hneg_c₁ : 0 < -c₁ := neg_pos.mpr hc₁
      nlinarith
    · have hlin : 2 * c₂ * w.re + c₁ = 0 := (mul_eq_zero.mp him).resolve_right himne
      nlinarith
  have hΛ_re : 1 < Λ.re := by rw [hΛ]; simp only [Complex.add_re, Complex.one_re]; linarith
  exact (hΛ_re.trans_le (le_abs_self _)).trans_le (Complex.abs_re_le_norm Λ)

/-- **Non-vacuity witness for Theorem 3.1 (`existsUnique_steadyState_near_eq`)**:
for concrete parameters (`α₁ = 3 > 1`, `α₂ = 3 > 1`, `L = 1/3000`, `c = 1`, `G_in = 1`, `a = 1`,
`b = 1`, `d_i = 1`, `σ = 2`), the equilibrium is `(G⋆, I⋆) = (1, 1)`, the matrix exponential
satisfies `‖exp(x B)‖ ≤ 2` on `[0, L]`, `D - exp(L B)` is invertible with inverse
`invDE = (1/3) • Ring.inverse (1 - (1/3) • exp(L B))`, and `4 c₀ C_quad < 1`, yielding a unique
classical `C¹` steady-state solution `uBar` in `closedBall (eqStateSpaceY p) r` as the limit of
Picard iterates from `steadyBaseProfile p invDE`. -/
theorem steadyState_near_eq_nonvacuous_witness :
    let p : Params :=
      { L := 1 / 3000, c := 1, gIn := 1, a := 1, b := 1, dI := 1, σ := 2, α₁ := 3, α₂ := 3,
        hL := by norm_num, hc := by norm_num, hgIn := by norm_num, ha := by norm_num,
        hb := by norm_num, hdI := by norm_num, hσ := by norm_num,
        hα₁ := by norm_num, hα₂ := by norm_num }
    let invDE : State →L[ℝ] State :=
      (1 / 3 : ℝ) • Ring.inverse (1 - (1 / 3 : ℝ) • NormedSpace.exp (p.L • eqJacobianCLM p))
    let M_B : ℝ := 2
    let c₀ := Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)
    let C_quad :=
      Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))
    let r := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad)
    1 < p.α₁ ∧ 1 < p.α₂ ∧
      IsBoundaryInvertible p invDE ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B) ∧
      4 * c₀ * C_quad < 1 ∧
      ∃ uBar ∈ Metric.closedBall (eqStateSpaceY p) r,
        Function.IsFixedPt (steadyVarConstOp p invDE) uBar ∧
        (∀ v ∈ Metric.closedBall (eqStateSpaceY p) r,
          Function.IsFixedPt (steadyVarConstOp p invDE) v → v = uBar) ∧
        IsClassicalSteadyStateSol p (varConstCurve p invDE uBar) ∧
        (∀ x : Domain p.L, varConstCurve p invDE uBar x = spaceYToState p uBar x) ∧
        Tendsto (fun n ↦ (steadyVarConstOp p invDE)^[n] (steadyBaseProfile p invDE))
          atTop (𝓝 uBar) := by
  intro p invDE M_B c₀ C_quad r
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  have heq1 : IsHomogeneousEquilibrium p (mkState 1 1) := by
    rw [isHomogeneousEquilibrium_iff_cubic]
    refine ⟨by norm_num, ?_, by norm_num [p]⟩
    rw [equilibriumCubic_def]
    norm_num [p]
  have heqState : eqState p = mkState 1 1 := (eqState_unique p heq1).symm
  have hG : eqG p = 1 := by change eqState p 0 = 1; rw [heqState, mkState_apply_zero]
  have hI : eqI p = 1 := by change eqState p 1 = 1; rw [heqState, mkState_apply_one]
  have hJ_norm : ‖eqJacobianCLM p‖ ≤ 2 := by
    rw [eqJacobianCLM_def, jacobianCLM_def]
    refine (norm_matrixToCLM_le _).trans ?_
    simp only [jacobianMatrix_00, jacobianMatrix_01, jacobianMatrix_10, jacobianMatrix_11,
      hG, hI, p]
    rw [show ((-1 : ℝ) * 1) ^ 2 + ((-1 : ℝ) * 1) ^ 2 +
        (2 * 2 * 1 ^ 2 * 1 / (1 ^ 2 + 1 ^ 2) ^ 2) ^ 2 + (-1) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hexp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  have hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L →
      ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B := by
    intro x hx0 hxL
    have hxn : ‖x • eqJacobianCLM p‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx0]
      have hpL : p.L = 1 / 3000 := rfl
      calc x * ‖eqJacobianCLM p‖ ≤ p.L * 2 := mul_le_mul hxL hJ_norm (norm_nonneg _) p.L_nonneg
        _ ≤ 1 / 2 := by rw [hpL]; norm_num
    exact (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le (x • eqJacobianCLM p)).trans
      ((Real.exp_le_exp.mpr hxn).trans hexp_half_le_two)
  set E : State →L[ℝ] State := NormedSpace.exp (p.L • eqJacobianCLM p)
  set T : State →L[ℝ] State := (1 / 3 : ℝ) • E
  have hE_norm : ‖E‖ ≤ 2 := hMB_bound p.L p.L_nonneg le_rfl
  have hT_norm : ‖T‖ ≤ 2 / 3 := by
    dsimp only [T]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith
  have hUnit : IsUnit (1 - T) := isUnit_one_sub_of_norm_lt_one (by linarith)
  have hD_eq : matrixToCLM (boundaryMatrix p) = (3 : ℝ) • (1 : State →L[ℝ] State) := by
    ext v i
    fin_cases i <;>
      simp [matrixToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p]
  have hinv : IsBoundaryInvertible p invDE := by
    rw [isBoundaryInvertible_iff, hD_eq]
    have hfactor : (3 : ℝ) • (1 : State →L[ℝ] State) - E = (3 : ℝ) • (1 - T) := by
      dsimp only [T]
      rw [smul_sub, smul_smul]
      norm_num
    have h1 : (1 - T) * Ring.inverse (1 - T) = 1 := Ring.mul_inverse_cancel _ hUnit
    have h2 : Ring.inverse (1 - T) * (1 - T) = 1 := Ring.inverse_mul_cancel _ hUnit
    have hsmul_mul : ∀ A B : State →L[ℝ] State,
        ((3 : ℝ) • A) * ((1 / 3 : ℝ) • B) = A * B := fun A B ↦ by
      ext v
      simp [mul_apply_eq_comp, smul_smul]
    have hsmul_mul' : ∀ A B : State →L[ℝ] State,
        ((1 / 3 : ℝ) • A) * ((3 : ℝ) • B) = A * B := fun A B ↦ by
      ext v
      simp [mul_apply_eq_comp, smul_smul]
    change ((3 : ℝ) • (1 : State →L[ℝ] State) - E) * ((1 / 3 : ℝ) • Ring.inverse (1 - T)) = 1 ∧
      ((1 / 3 : ℝ) • Ring.inverse (1 - T)) * ((3 : ℝ) • (1 : State →L[ℝ] State) - E) = 1
    rw [hfactor, hsmul_mul, hsmul_mul']
    exact ⟨h1, h2⟩
  have hU_eq : Ring.inverse (1 - T) = 1 + T * Ring.inverse (1 - T) := by
    have h1 := Ring.mul_inverse_cancel _ hUnit
    calc Ring.inverse (1 - T) = 1 * Ring.inverse (1 - T) := (one_mul _).symm
      _ = ((1 - T) + T) * Ring.inverse (1 - T) := by rw [sub_add_cancel]
      _ = (1 - T) * Ring.inverse (1 - T) + T * Ring.inverse (1 - T) := add_mul _ _ _
      _ = 1 + T * Ring.inverse (1 - T) := by rw [h1]
  have hU_norm : ‖Ring.inverse (1 - T)‖ ≤ 3 := by
    have hle : ‖Ring.inverse (1 - T)‖ ≤ 1 + (2 / 3 : ℝ) * ‖Ring.inverse (1 - T)‖ := by
      calc ‖Ring.inverse (1 - T)‖ = ‖1 + T * Ring.inverse (1 - T)‖ := by rw [← hU_eq]
        _ ≤ ‖(1 : State →L[ℝ] State)‖ + ‖T * Ring.inverse (1 - T)‖ := norm_add_le _ _
        _ ≤ 1 + ‖T‖ * ‖Ring.inverse (1 - T)‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + (2 / 3 : ℝ) * ‖Ring.inverse (1 - T)‖ := by
            linarith [mul_le_mul_of_nonneg_right hT_norm (norm_nonneg (Ring.inverse (1 - T)))]
    linarith
  have hinv_norm : ‖invDE‖ ≤ 1 := by
    change ‖(1 / 3 : ℝ) • Ring.inverse (1 - T)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith
  have hv₀_eq : (1 - matrixToCLM (boundaryMatrix p)) (eqState p) = (-2 : ℝ) • eqState p := by
    rw [sub_apply, one_apply_eq_self, hD_eq, smul_apply, one_apply_eq_self]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have heqState_norm : ‖eqState p‖ = Real.sqrt 2 := by
    rw [heqState, norm_mkState]; norm_num
  have hv₀_norm : ‖(1 - matrixToCLM (boundaryMatrix p)) (eqState p)‖ = 2 * Real.sqrt 2 := by
    rw [hv₀_eq, norm_smul, Real.norm_eq_abs, heqState_norm]; norm_num
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀, M_B]; positivity
  have hc₀_le : c₀ ≤ 8 := by
    have hinv_v₀ : ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ ≤
        2 * Real.sqrt 2 := by
      calc _ ≤ ‖invDE‖ * ‖(1 - matrixToCLM (boundaryMatrix p)) (eqState p)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (2 * Real.sqrt 2) := by
            rw [hv₀_norm]
            exact mul_le_mul_of_nonneg_right hinv_norm (by positivity)
        _ = 2 * Real.sqrt 2 := one_mul _
    calc c₀ = Real.sqrt 2 * (2 * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖) := rfl
      _ ≤ Real.sqrt 2 * (2 * (2 * Real.sqrt 2)) := by gcongr
      _ = 4 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 8 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hC_nn : 0 ≤ C_quad := by
    have : 0 ≤ 2 * p.a + 2 * p.σ / p.b ^ 2 := kRem_nonneg p
    dsimp only [C_quad, M_B]; positivity
  have hC_le : C_quad ≤ 72 / 3000 := by
    have hk : 2 * p.a + 2 * p.σ / p.b ^ 2 = 6 := by dsimp only [p]; norm_num
    have hpL : p.L = 1 / 3000 := rfl
    have hfac : M_B * ‖invDE‖ + 1 ≤ 3 := by dsimp only [M_B]; linarith
    calc C_quad = Real.sqrt 2 * ((1 / 3000 : ℝ) * 6 * 2 * (M_B * ‖invDE‖ + 1)) := by
          dsimp only [C_quad, M_B]; rw [hpL, hk]
      _ ≤ 2 * ((1 / 3000 : ℝ) * 6 * 2 * 3) := by gcongr
      _ = 72 / 3000 := by norm_num
  have hΔ : 4 * c₀ * C_quad < 1 := by
    calc 4 * c₀ * C_quad ≤ 4 * 8 * (72 / 3000) := by gcongr
      _ < 1 := by norm_num
  obtain ⟨_, _, _, _, uBar, huBar_mem, huBar_fix, huBar_uniq, huBar_sol, huBar_eval,
      huBar_tendsto⟩ :=
    existsUnique_steadyState_near_eq p invDE hinv (by norm_num : (1 : ℝ) ≤ M_B) hMB_bound hΔ
  exact ⟨by dsimp only [p]; norm_num, by dsimp only [p]; norm_num, hinv, hMB_bound, hΔ,
    uBar, huBar_mem, huBar_fix, huBar_uniq, huBar_sol, huBar_eval, huBar_tendsto⟩

end Papers.arxiv_2406_00458
