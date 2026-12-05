module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison M. Carson, Jeffrey W. Banks,
   William D. Henshaw, Donald W. Schwendeman, "High-order Accurate Implicit-Explicit
   Time-Stepping Schemes for Wave Equations on Overset Grids", arXiv:2404.14592,
   https://arxiv.org/abs/2404.14592. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2404_14592.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvilinear Upwind Dissipation, Implicit First Time-Step, and Matrix Stability Formulation

This module formalizes the curvilinear mapping upwind dissipation operator, the second- and
fourth-order accurate implicit first time-step schemes with shared interior implicit operators,
periodic invertibility of the implicit time-stepping operators, and the multi-stage matrix
stability and block companion eigenvalue formulation for `arXiv:2404.14592v1`, proved under
standard Lean axioms:

1. **Curvilinear mapping difference and upwind dissipation operators**: parameter-space mapped
   first derivatives `curvilinearFirstDeriv`, metric gradient norm `metricGradNorm`, curvilinear
   upwind dissipation operator `curvilinearUpwindDissOp`, undivided-difference representation, and
   exact reduction to `upwindDissOp` on axis-aligned Cartesian grids.
2. **Implicit first time-step schemes and periodic operator invertibility**: second-order implicit
   operator `implicitOp2` and ghost-point elimination, fourth-order implicit operator `implicitOp4`,
   fourth-order centered initial velocity Taylor expansion `centralFirstDiff_taylor_isBigO`,
   fourth-order ghost-point auxiliary vector `firstStepAux4` and first-step operator equations, and
   Fourier diagonalization and bijectivity (`bijective_periodicImplicitOp2`,
   `bijective_periodicImplicitOp4`) on `PeriodicGrid nd N → ℂ`.
3. **Matrix stability compression and companion linearization**: multi-stage predictor-corrector
   matrix recursion compression `matrixPredictorCorrector_stage` and equivalence between the
   three-level quadratic matrix eigenvalue problem and the doubled-dimension block companion
   eigenproblem for `stabilityCompanionMatrix`.

## Main declarations

* `Papers.arxiv_2404_14592.metricGradNorm`,
  `Papers.arxiv_2404_14592.curvilinearFirstDeriv`,
  `Papers.arxiv_2404_14592.curvilinearUpwindDissOp`,
  `Papers.arxiv_2404_14592.curvilinearUpwindDissOp_cartesian`.
* `Papers.arxiv_2404_14592.implicitOp2`, `Papers.arxiv_2404_14592.implicitFirstStep2_iff`,
  `Papers.arxiv_2404_14592.implicitOp4`,
  `Papers.arxiv_2404_14592.centralFirstDiff_taylor_isBigO`,
  `Papers.arxiv_2404_14592.firstStepAux4`, `Papers.arxiv_2404_14592.implicitFirstStep4_aux_iff`,
  `Papers.arxiv_2404_14592.implicitFirstStep4_rhs_eq`,
  `Papers.arxiv_2404_14592.implicitFirstStep4_iff`.
* `Papers.arxiv_2404_14592.bijective_periodicImplicitOp2`,
  `Papers.arxiv_2404_14592.bijective_periodicImplicitOp4`,
  `Papers.arxiv_2404_14592.bijective_periodicImplicitOp4_of_ime4Bounds`.
* `Papers.arxiv_2404_14592.matrixPredictorCorrector_stage`,
  `Papers.arxiv_2404_14592.stabilityCompanionMatrix`,
  `Papers.arxiv_2404_14592.matrixQuadraticEig_iff_forall`,
  `Papers.arxiv_2404_14592.matrixQuadraticEig_iff_step`,
  `Papers.arxiv_2404_14592.stabilityCompanionMatrix_mulVec_eq_smul_iff`,
  `Papers.arxiv_2404_14592.sumElim_smul_ne_zero_iff`.

## Source correspondence

* `oversetGrids.tex` (`arXiv:2404.14592v1`):
  `\label{eq:dividedDiffr}`, `\label{eq:upwindDissSimpleCurvilinear}`:
  `curvilinearFirstDeriv`, `metricGradNorm`, `curvilinearUpwindDissOp`,
  `curvilinearUpwindDissOp_eq_sum_undivDiff`, `curvilinearUpwindDissOp_cartesian`.
* `implicitFirstStep.tex` (`arXiv:2404.14592v1`):
  `\label{eq:a2op}`, `\label{eq:impFirstStepOrder4}`:
  `implicitOp2`, `firstStepVel2_iff`, `implicitFirstStep2_iff`, `implicitOp4`,
  `centralFirstDiff_taylor_isBigO`, `firstStepAux4`, `firstStepVel4_iff`,
  `implicitFirstStep4_aux_iff`, `implicitFirstStep4_rhs_eq`, `implicitFirstStep4_iff`,
  `bijective_periodicImplicitOp2`, `bijective_periodicImplicitOp4`,
  `bijective_periodicImplicitOp4_of_ime4Bounds`.
* `matrixStability.tex` (`arXiv:2404.14592v1`):
  `\label{eq:matrixStabilityEquationsB}`, `\label{eq:matrixStabEigProblem}`:
  `matrixPredictorCorrector_stage`, `matrixPredictorCorrector_of_leftInv`,
  `stabilityCompanionMatrix`, `matrixQuadraticEig_iff_forall`, `matrixQuadraticEig_iff_step`,
  `stabilityCompanionMatrix_mulVec_eq_smul_iff`, `sumElim_smul_ne_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14592

open Asymptotics Topology
open scoped Matrix

/-! ### 1. Curvilinear Mapping Difference and Upwind Dissipation Operators -/

section CurvilinearUpwind

/-- Second-order mapped discrete partial derivative `D_{x_m, h} U(i)` on a curvilinear grid with
parameter spacings `dr`, grid shifts `e`, and metric Jacobian `rx i ℓ m = ∂r_ℓ / ∂x_m (i)`. -/
noncomputable def curvilinearFirstDeriv {nd : ℕ} {M : Type*} [AddCommGroup M]
    (dr : Fin nd → ℝ) (e : Fin nd → M) (rx : M → Fin nd → Fin nd → ℝ)
    (m : Fin nd) (U : M → ℂ) (i : M) : ℂ :=
  ∑ ℓ : Fin nd, (rx i ℓ m : ℂ) * centralSpaceDiff (dr ℓ) (e ℓ) U i

theorem curvilinearFirstDeriv_def {nd : ℕ} {M : Type*} [AddCommGroup M]
    (dr : Fin nd → ℝ) (e : Fin nd → M) (rx : M → Fin nd → Fin nd → ℝ)
    (m : Fin nd) (U : M → ℂ) (i : M) :
    curvilinearFirstDeriv dr e rx m U i =
      ∑ ℓ : Fin nd, (rx i ℓ m : ℂ) * centralSpaceDiff (dr ℓ) (e ℓ) U i := by rfl

/-- On an axis-aligned Cartesian mapping with `rx i ℓ m = (L ℓ)⁻¹ δ_{ℓ, m}` and physical grid
spacings `h ℓ = L ℓ * dr ℓ`, `curvilinearFirstDeriv` reduces to `centralSpaceDiff`. -/
theorem curvilinearFirstDeriv_cartesian {nd : ℕ} {M : Type*} [AddCommGroup M]
    (dr L h : Fin nd → ℝ) (e : Fin nd → M) (rx : M → Fin nd → Fin nd → ℝ)
    (m : Fin nd) (U : M → ℂ) (i : M)
    (hrx : ∀ ℓ, rx i ℓ m = if ℓ = m then (L ℓ)⁻¹ else 0) (hh : h m = L m * dr m) :
    curvilinearFirstDeriv dr e rx m U i = centralSpaceDiff (h m) (e m) U i := by
  rw [curvilinearFirstDeriv_def, Finset.sum_eq_single m
    (fun ℓ _ hℓm ↦ by rw [hrx ℓ, ite_eq_right_iff.mpr fun h' ↦ absurd h' hℓm]; simp)
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  rw [hrx m, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', centralSpaceDiff_apply,
    centralSpaceDiff_apply, hh]
  push_cast
  rw [← mul_assoc, ← mul_inv,
    show (L m : ℂ) * (2 * (dr m : ℂ)) = 2 * ((L m : ℂ) * (dr m : ℂ)) by ring]

/-- Euclidean norm `‖∇_x r_ℓ‖ = √(∑_m (∂r_ℓ / ∂x_m)²)` of the `ℓ`-th curvilinear metric gradient. -/
noncomputable def metricGradNorm {nd : ℕ} (rx : Fin nd → Fin nd → ℝ) (ℓ : Fin nd) : ℝ :=
  Real.sqrt (∑ m : Fin nd, rx ℓ m ^ 2)

theorem metricGradNorm_def {nd : ℕ} (rx : Fin nd → Fin nd → ℝ) (ℓ : Fin nd) :
    metricGradNorm rx ℓ = Real.sqrt (∑ m : Fin nd, rx ℓ m ^ 2) := by rfl

theorem metricGradNorm_nonneg {nd : ℕ} (rx : Fin nd → Fin nd → ℝ) (ℓ : Fin nd) :
    0 ≤ metricGradNorm rx ℓ :=
  Real.sqrt_nonneg _

@[simp] theorem metricGradNorm_sq {nd : ℕ} (rx : Fin nd → Fin nd → ℝ) (ℓ : Fin nd) :
    metricGradNorm rx ℓ ^ 2 = ∑ m : Fin nd, rx ℓ m ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a diagonal Cartesian metric `rx ℓ m = (L ℓ)⁻¹ δ_{ℓ, m}` with `0 < L ℓ`, the metric gradient
norm equals `(L ℓ)⁻¹`. -/
theorem metricGradNorm_diagonal {nd : ℕ} (rx : Fin nd → Fin nd → ℝ) (L : Fin nd → ℝ)
    (ℓ : Fin nd) (hL : 0 < L ℓ) (hrx : ∀ m, rx ℓ m = if ℓ = m then (L ℓ)⁻¹ else 0) :
    metricGradNorm rx ℓ = (L ℓ)⁻¹ := by
  rw [metricGradNorm_def, Finset.sum_eq_single ℓ
    (fun m _ hm ↦ by
      rw [hrx m, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm, zero_pow two_ne_zero])
    (fun hℓ ↦ absurd (Finset.mem_univ ℓ) hℓ)]
  rw [hrx ℓ, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', Real.sqrt_sq (inv_nonneg.mpr hL.le)]

/-- Curvilinear upwind dissipation operator
`Q_p U(i) = ∑_ℓ (c ‖∇_x r_ℓ(i)‖ / dr_ℓ) (-Δ_{+r_ℓ} Δ_{-r_ℓ})^(p / 2 + 1) U(i)`. -/
noncomputable def curvilinearUpwindDissOp {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (dr : Fin nd → ℝ) (e : Fin nd → M)
    (rx : M → Fin nd → Fin nd → ℝ) (U : M → ℂ) (i : M) : ℂ :=
  ∑ ℓ : Fin nd, ((c * metricGradNorm (rx i) ℓ / dr ℓ : ℝ) : ℂ) *
    ((-1 : ℂ) ^ (p / 2 + 1) * NumericalAnalysis.evenCenteredDiff (p / 2 + 1) (e ℓ) U i)

theorem curvilinearUpwindDissOp_def {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (dr : Fin nd → ℝ) (e : Fin nd → M)
    (rx : M → Fin nd → Fin nd → ℝ) (U : M → ℂ) (i : M) :
    curvilinearUpwindDissOp c p dr e rx U i =
      ∑ ℓ : Fin nd, ((c * metricGradNorm (rx i) ℓ / dr ℓ : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (p / 2 + 1) * NumericalAnalysis.evenCenteredDiff (p / 2 + 1) (e ℓ) U i) := by
  rfl

/-- Representation of `curvilinearUpwindDissOp` in terms of powers of undivided forward-backward
parameter differences `-(undivFwdDiff (e ℓ) * undivBwdDiff (e ℓ))`. -/
theorem curvilinearUpwindDissOp_eq_sum_undivDiff {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (dr : Fin nd → ℝ) (e : Fin nd → M)
    (rx : M → Fin nd → Fin nd → ℝ) (U : M → ℂ) (i : M) :
    curvilinearUpwindDissOp c p dr e rx U i =
      ∑ ℓ : Fin nd, ((c * metricGradNorm (rx i) ℓ / dr ℓ : ℝ) : ℂ) *
        ((-(undivFwdDiff (e ℓ) * undivBwdDiff (e ℓ))) ^ (p / 2 + 1)) U i := by
  rw [curvilinearUpwindDissOp_def]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [neg_undivFwdDiff_mul_undivBwdDiff_pow_apply]

/-- Constant grid functions are annihilated by `curvilinearUpwindDissOp`. -/
@[simp] theorem curvilinearUpwindDissOp_const {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (dr : Fin nd → ℝ) (e : Fin nd → M)
    (rx : M → Fin nd → Fin nd → ℝ) (z : ℂ) (i : M) :
    curvilinearUpwindDissOp c p dr e rx (fun _ ↦ z) i = 0 := by
  rw [curvilinearUpwindDissOp_def]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  rw [NumericalAnalysis.evenCenteredDiff_const (Nat.succ_pos _), mul_zero, mul_zero]

/-- On a Cartesian mapping `rx i ℓ m = (L ℓ)⁻¹ δ_{ℓ, m}` with `0 < L ℓ` and physical spacings
`h ℓ = L ℓ * dr ℓ`, `curvilinearUpwindDissOp` reduces identically to `upwindDissOp`. -/
theorem curvilinearUpwindDissOp_cartesian {nd : ℕ} {M : Type*} [AddCommGroup M]
    (c : ℝ) (p : ℕ) (dr L h : Fin nd → ℝ) (e : Fin nd → M)
    (rx : M → Fin nd → Fin nd → ℝ) (U : M → ℂ) (i : M)
    (hL : ∀ ℓ, 0 < L ℓ) (hrx : ∀ ℓ m, rx i ℓ m = if ℓ = m then (L ℓ)⁻¹ else 0)
    (hh : ∀ ℓ, h ℓ = L ℓ * dr ℓ) :
    curvilinearUpwindDissOp c p dr e rx U i = upwindDissOp c p h e U i := by
  rw [curvilinearUpwindDissOp_def, upwindDissOp_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [metricGradNorm_diagonal (rx i) L ℓ (hL ℓ) (hrx ℓ), hh ℓ,
    div_eq_mul_inv, mul_assoc c, ← mul_inv, ← div_eq_mul_inv]

end CurvilinearUpwind

/-! ### 2. Implicit First Time-Step Schemes and Periodic Operator Bijectivity -/

section ImplicitFirstStep

/-- Second-order implicit time-stepping operator `A₂ = I - α₂ dt² L₂`. -/
noncomputable def implicitOp2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt α₂ : ℝ) (L₂ : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  LinearMap.id - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₂

theorem implicitOp2_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt α₂ : ℝ) (L₂ : V →ₗ[ℂ] V) :
    implicitOp2 dt α₂ L₂ = LinearMap.id - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₂ := by rfl

@[simp, grind =] theorem implicitOp2_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt α₂ : ℝ) (L₂ : V →ₗ[ℂ] V) (u : V) :
    implicitOp2 dt α₂ L₂ u = u - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₂ u := by rfl

/-- Solving the centered initial velocity condition `(u₁ - uPrev) / (2 dt) = v₁` for the ghost
time level `uPrev` when `dt ≠ 0`. -/
theorem firstStepVel2_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {dt : ℝ} (hdt : dt ≠ 0) (uPrev u₁ v₁ : V) :
    (2 * dt : ℂ)⁻¹ • (u₁ - uPrev) = v₁ ↔ uPrev = u₁ - (2 * dt : ℂ) • v₁ := by
  have h2dt : (2 * dt : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hdt)
  rw [inv_smul_eq_iff₀ h2dt, sub_eq_iff_eq_add, eq_sub_iff_add_eq', add_comm, eq_comm]

/-- Second-order ghost-point elimination: when `dt ≠ 0` and `(u₁ - uPrev) / (2 dt) = v₁`, the
three-level IME2 step at `n = 0` is equivalent to the implicit first-step equation using `A₂`. -/
theorem implicitFirstStep2_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {dt : ℝ} (hdt : dt ≠ 0) (α₂ β₂ : ℝ) (L₂ : V →ₗ[ℂ] V)
    {uPrev u₀ u₁ v₁ : V} (hvel : (2 * dt : ℂ)⁻¹ • (u₁ - uPrev) = v₁) :
    ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (u₁ - (2 : ℂ) • u₀ + uPrev) =
      L₂ ((α₂ : ℂ) • u₁ + (β₂ : ℂ) • u₀ + (α₂ : ℂ) • uPrev) ↔
    implicitOp2 dt α₂ L₂ u₁ = u₀ + (dt : ℂ) • v₁ +
      ((dt ^ 2 : ℝ) : ℂ) • L₂ (((β₂ / 2 : ℝ) : ℂ) • u₀ - ((α₂ * dt : ℝ) : ℂ) • v₁) := by
  rw [(firstStepVel2_iff hdt uPrev u₁ v₁).mp hvel]
  have hdt2 : ((dt ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hdt)
  rw [inv_smul_eq_iff₀ hdt2]
  have htwo (x : V) : (2 : ℂ) • x = x + x := by rw [← one_add_one_eq_two, add_smul, one_smul]
  have hlhs : u₁ - (2 : ℂ) • u₀ + (u₁ - (2 * dt : ℂ) • v₁) =
      (2 : ℂ) • (u₁ - u₀ - (dt : ℂ) • v₁) := by
    rw [smul_sub, smul_sub, smul_smul, htwo u₁, htwo u₀]
    abel
  have hrhs : ((dt ^ 2 : ℝ) : ℂ) •
        L₂ ((α₂ : ℂ) • u₁ + (β₂ : ℂ) • u₀ + (α₂ : ℂ) • (u₁ - (2 * dt : ℂ) • v₁)) =
      (2 : ℂ) • (((α₂ * dt ^ 2 : ℝ) : ℂ) • L₂ u₁ +
        ((dt ^ 2 : ℝ) : ℂ) • L₂ (((β₂ / 2 : ℝ) : ℂ) • u₀ - ((α₂ * dt : ℝ) : ℂ) • v₁)) := by
    have harg : (α₂ : ℂ) • u₁ + (β₂ : ℂ) • u₀ + (α₂ : ℂ) • (u₁ - (2 * dt : ℂ) • v₁) =
        (2 : ℂ) • ((α₂ : ℂ) • u₁ + (((β₂ / 2 : ℝ) : ℂ) • u₀ - ((α₂ * dt : ℝ) : ℂ) • v₁)) := by
      simp only [smul_add, smul_sub, smul_smul]
      rw [show (2 : ℂ) * (α₂ : ℂ) = (α₂ : ℂ) + (α₂ : ℂ) by ring, add_smul,
        show (2 : ℂ) * ((β₂ / 2 : ℝ) : ℂ) = (β₂ : ℂ) by push_cast; ring,
        show (α₂ : ℂ) * (2 * (dt : ℂ)) = (2 : ℂ) * ((α₂ * dt : ℝ) : ℂ) by push_cast; ring]
      abel
    rw [harg, map_smul, map_add, map_smul, smul_comm ((dt ^ 2 : ℝ) : ℂ) (2 : ℂ), smul_add,
      smul_smul]
    congr 2
    rw [show ((dt ^ 2 : ℝ) : ℂ) * (α₂ : ℂ) = ((α₂ * dt ^ 2 : ℝ) : ℂ) by push_cast; ring]
  rw [hlhs, hrhs, smul_right_inj two_ne_zero, implicitOp2_apply,
    ← sub_eq_zero, ← sub_eq_zero (a := u₁ - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₂ u₁)]
  exact eq_iff_eq_cancel_right.mpr (by abel)

/-- Fourth-order implicit time-stepping operator `A₄ = I - α₂ dt² L₄ + α₄ dt⁴ L₂²`. -/
noncomputable def implicitOp4 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt α₂ α₄ : ℝ) (L₂ L₄ : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  LinearMap.id - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₄ + ((α₄ * dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2)

theorem implicitOp4_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt α₂ α₄ : ℝ) (L₂ L₄ : V →ₗ[ℂ] V) :
    implicitOp4 dt α₂ α₄ L₂ L₄ =
      LinearMap.id - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₄ + ((α₄ * dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) := by rfl

@[simp, grind =] theorem implicitOp4_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt α₂ α₄ : ℝ) (L₂ L₄ : V →ₗ[ℂ] V) (u : V) :
    implicitOp4 dt α₂ α₄ L₂ L₄ u =
      u - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₄ u + ((α₄ * dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) u := by rfl

/-- Fourth-order Taylor expansion of the centered first time-difference for `C^5` functions:
`D_{0t} u(t) = u'(t) + (dt² / 6) u'''(t) + O(dt⁴)`. -/
theorem centralFirstDiff_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (t : ℝ) :
    (fun dt : ℝ ↦ NumericalAnalysis.centralFirstDiff dt (fun k : ℤ ↦ u (t + (k : ℝ) * dt)) 0 -
      (deriv u t + (dt ^ 2 / 6) * iteratedDeriv 3 u t)) =O[𝓝[≠] 0] (fun dt ↦ dt ^ 4) := by
  have hO := NumericalAnalysis.oddAvgDiff_taylor_isBigO hu t
  refine ((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt⁻¹) (𝓝[≠] 0)).mul
    (hO.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
    rw [NumericalAnalysis.centralFirstDiff_def, NumericalAnalysis.oddAvgDiff_def,
      iteratedDeriv_one]
    simp only [zero_add, zero_sub, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul,
      ← sub_eq_add_neg, smul_eq_mul]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0); field_simp

/-- Fourth-order initial-step auxiliary vector `W = (2 dt) v₁ + (dt³ / 3) L₂ v₁`. -/
noncomputable def firstStepAux4 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt : ℝ) (L₂ : V →ₗ[ℂ] V) (v₁ : V) : V :=
  ((2 * dt : ℝ) : ℂ) • v₁ + ((dt ^ 3 / 3 : ℝ) : ℂ) • L₂ v₁

theorem firstStepAux4_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt : ℝ) (L₂ : V →ₗ[ℂ] V) (v₁ : V) :
    firstStepAux4 dt L₂ v₁ = ((2 * dt : ℝ) : ℂ) • v₁ + ((dt ^ 3 / 3 : ℝ) : ℂ) • L₂ v₁ := by rfl

/-- Half of `firstStepAux4 dt L₂ v₁` equals `dt • v₁ + (dt³ / 6) • L₂ v₁`. -/
theorem half_smul_firstStepAux4 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt : ℝ) (L₂ : V →ₗ[ℂ] V) (v₁ : V) :
    (2⁻¹ : ℂ) • firstStepAux4 dt L₂ v₁ =
      (dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁ := by
  rw [firstStepAux4_def, smul_add, smul_smul, smul_smul,
    show (2⁻¹ : ℂ) * ((2 * dt : ℝ) : ℂ) = (dt : ℂ) by push_cast; ring,
    show (2⁻¹ : ℂ) * ((dt ^ 3 / 3 : ℝ) : ℂ) = ((dt ^ 3 / 6 : ℝ) : ℂ) by push_cast; ring]

/-- Solving the fourth-order initial velocity approximation
`(u₁ - uPrev) / (2 dt) - (dt² / 6) L₂ v₁ = v₁` for `uPrev` in terms of `firstStepAux4`. -/
theorem firstStepVel4_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {dt : ℝ} (hdt : dt ≠ 0) (L₂ : V →ₗ[ℂ] V) (uPrev u₁ v₁ : V) :
    (2 * dt : ℂ)⁻¹ • (u₁ - uPrev) - ((dt ^ 2 / 6 : ℝ) : ℂ) • L₂ v₁ = v₁ ↔
      uPrev = u₁ - firstStepAux4 dt L₂ v₁ := by
  have h2dt : (2 * dt : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hdt)
  have hrhs : (2 * dt : ℂ) • (v₁ + ((dt ^ 2 / 6 : ℝ) : ℂ) • L₂ v₁) = firstStepAux4 dt L₂ v₁ := by
    rw [firstStepAux4_def, smul_add, smul_smul,
      show (2 * (dt : ℂ)) = ((2 * dt : ℝ) : ℂ) by push_cast; rfl,
      show ((2 * dt : ℝ) : ℂ) * ((dt ^ 2 / 6 : ℝ) : ℂ) = ((dt ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring]
  rw [sub_eq_iff_eq_add, inv_smul_eq_iff₀ h2dt, hrhs, sub_eq_iff_eq_add, eq_sub_iff_add_eq',
    add_comm, eq_comm]

/-- Under `uPrev = u₁ - W` and `dt ≠ 0`, the fourth-order three-level interior step at `n = 0` is
equivalent to the compact `implicitOp4` equation expressed in terms of `W`. -/
theorem implicitFirstStep4_aux_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {dt : ℝ} (hdt : dt ≠ 0) (α₂ β₂ α₄ β₄ : ℝ) (L₂ L₄ : V →ₗ[ℂ] V)
    {uPrev u₀ u₁ W : V} (hW : uPrev = u₁ - W) :
    ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (u₁ - (2 : ℂ) • u₀ + uPrev) =
      L₄ ((α₂ : ℂ) • u₁ + (β₂ : ℂ) • u₀ + (α₂ : ℂ) • uPrev) -
        ((dt ^ 2 : ℝ) : ℂ) • (L₂ ^ 2) ((α₄ : ℂ) • u₁ + (β₄ : ℂ) • u₀ + (α₄ : ℂ) • uPrev) ↔
    implicitOp4 dt α₂ α₄ L₂ L₄ u₁ =
      u₀ + (2⁻¹ : ℂ) • W +
        ((dt ^ 2 : ℝ) : ℂ) • L₄ (((β₂ / 2 : ℝ) : ℂ) • u₀ - ((α₂ / 2 : ℝ) : ℂ) • W) -
        ((dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) (((β₄ / 2 : ℝ) : ℂ) • u₀ - ((α₄ / 2 : ℝ) : ℂ) • W) := by
  rw [hW]
  have hdt2 : ((dt ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hdt)
  rw [inv_smul_eq_iff₀ hdt2]
  have htwo (x : V) : (2 : ℂ) • x = x + x := by rw [← one_add_one_eq_two, add_smul, one_smul]
  have hlhs : u₁ - (2 : ℂ) • u₀ + (u₁ - W) = (2 : ℂ) • (u₁ - u₀ - (2⁻¹ : ℂ) • W) := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, htwo u₁, htwo u₀]
    abel
  have havg (α β : ℝ) : (α : ℂ) • u₁ + (β : ℂ) • u₀ + (α : ℂ) • (u₁ - W) =
      (2 : ℂ) • ((α : ℂ) • u₁ + (((β / 2 : ℝ) : ℂ) • u₀ - ((α / 2 : ℝ) : ℂ) • W)) := by
    simp only [smul_add, smul_sub, smul_smul]
    rw [show (2 : ℂ) * (α : ℂ) = (α : ℂ) + (α : ℂ) by ring, add_smul,
      show (2 : ℂ) * ((β / 2 : ℝ) : ℂ) = (β : ℂ) by push_cast; ring,
      show (2 : ℂ) * ((α / 2 : ℝ) : ℂ) = (α : ℂ) by push_cast; ring]
    abel
  have hrhs : ((dt ^ 2 : ℝ) : ℂ) •
        (L₄ ((α₂ : ℂ) • u₁ + (β₂ : ℂ) • u₀ + (α₂ : ℂ) • (u₁ - W)) -
          ((dt ^ 2 : ℝ) : ℂ) • (L₂ ^ 2)
            ((α₄ : ℂ) • u₁ + (β₄ : ℂ) • u₀ + (α₄ : ℂ) • (u₁ - W))) =
      (2 : ℂ) • (((α₂ * dt ^ 2 : ℝ) : ℂ) • L₄ u₁ - ((α₄ * dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) u₁ +
        ((dt ^ 2 : ℝ) : ℂ) • L₄ (((β₂ / 2 : ℝ) : ℂ) • u₀ - ((α₂ / 2 : ℝ) : ℂ) • W) -
        ((dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2)
          (((β₄ / 2 : ℝ) : ℂ) • u₀ - ((α₄ / 2 : ℝ) : ℂ) • W)) := by
    rw [havg α₂ β₂, havg α₄ β₄, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
      smul_sub, smul_comm ((dt ^ 2 : ℝ) : ℂ) (2 : ℂ), smul_smul ((dt ^ 2 : ℝ) : ℂ)
        ((dt ^ 2 : ℝ) : ℂ), smul_comm (((dt ^ 2 : ℝ) : ℂ) * ((dt ^ 2 : ℝ) : ℂ)) (2 : ℂ),
      ← smul_sub, smul_add, smul_add, smul_smul, smul_smul]
    congr 1
    rw [show ((dt ^ 2 : ℝ) : ℂ) * (α₂ : ℂ) = ((α₂ * dt ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (((dt ^ 2 : ℝ) : ℂ) * ((dt ^ 2 : ℝ) : ℂ)) * (α₄ : ℂ) = ((α₄ * dt ^ 4 : ℝ) : ℂ) by
        push_cast; ring,
      show ((dt ^ 2 : ℝ) : ℂ) * ((dt ^ 2 : ℝ) : ℂ) = ((dt ^ 4 : ℝ) : ℂ) by push_cast; ring]
    abel
  rw [hlhs, hrhs, smul_right_inj two_ne_zero, implicitOp4_apply, ← sub_eq_zero,
    ← sub_eq_zero (a := u₁ - ((α₂ * dt ^ 2 : ℝ) : ℂ) • L₄ u₁ +
      ((α₄ * dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) u₁)]
  exact eq_iff_eq_cancel_right.mpr (by abel)

/-- Substituting `W = firstStepAux4 dt L₂ v₁` into the fourth-order implicit first-step right-hand
side yields the expanded velocity formula in terms of `v₁` and `L₂ v₁`. -/
theorem implicitFirstStep4_rhs_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dt α₂ β₂ α₄ β₄ : ℝ) (L₂ L₄ : V →ₗ[ℂ] V) (u₀ v₁ : V) :
    let W := firstStepAux4 dt L₂ v₁
    u₀ + (2⁻¹ : ℂ) • W +
      ((dt ^ 2 : ℝ) : ℂ) • L₄ (((β₂ / 2 : ℝ) : ℂ) • u₀ - ((α₂ / 2 : ℝ) : ℂ) • W) -
      ((dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) (((β₄ / 2 : ℝ) : ℂ) • u₀ - ((α₄ / 2 : ℝ) : ℂ) • W) =
    u₀ + (dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁ +
      ((dt ^ 2 : ℝ) : ℂ) • L₄ (((β₂ / 2 : ℝ) : ℂ) • u₀ -
        (α₂ : ℂ) • ((dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁)) -
      ((dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) (((β₄ / 2 : ℝ) : ℂ) • u₀ -
        (α₄ : ℂ) • ((dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁)) := by
  dsimp only
  have hscale (α : ℝ) : ((α / 2 : ℝ) : ℂ) • firstStepAux4 dt L₂ v₁ =
      (α : ℂ) • ((dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁) := by
    rw [← half_smul_firstStepAux4, smul_smul]
    congr 1; push_cast; ring
  rw [half_smul_firstStepAux4, hscale α₂, hscale α₄, ← add_assoc]

/-- End-to-end fourth-order ghost elimination: under `dt ≠ 0` and the fourth-order initial velocity
condition `(u₁ - uPrev) / (2 dt) - (dt² / 6) L₂ v₁ = v₁`, the IME4 step at `n = 0` holds if and
only if `u₁` satisfies the expanded `implicitOp4` update equation. -/
theorem implicitFirstStep4_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {dt : ℝ} (hdt : dt ≠ 0) (α₂ β₂ α₄ β₄ : ℝ) (L₂ L₄ : V →ₗ[ℂ] V)
    {uPrev u₀ u₁ v₁ : V}
    (hvel : (2 * dt : ℂ)⁻¹ • (u₁ - uPrev) - ((dt ^ 2 / 6 : ℝ) : ℂ) • L₂ v₁ = v₁) :
    ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (u₁ - (2 : ℂ) • u₀ + uPrev) =
      L₄ ((α₂ : ℂ) • u₁ + (β₂ : ℂ) • u₀ + (α₂ : ℂ) • uPrev) -
        ((dt ^ 2 : ℝ) : ℂ) • (L₂ ^ 2) ((α₄ : ℂ) • u₁ + (β₄ : ℂ) • u₀ + (α₄ : ℂ) • uPrev) ↔
    implicitOp4 dt α₂ α₄ L₂ L₄ u₁ =
      u₀ + (dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁ +
        ((dt ^ 2 : ℝ) : ℂ) • L₄ (((β₂ / 2 : ℝ) : ℂ) • u₀ -
          (α₂ : ℂ) • ((dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁)) -
        ((dt ^ 4 : ℝ) : ℂ) • (L₂ ^ 2) (((β₄ / 2 : ℝ) : ℂ) • u₀ -
          (α₄ : ℂ) • ((dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • L₂ v₁)) := by
  rw [implicitFirstStep4_aux_iff hdt α₂ β₂ α₄ β₄ L₂ L₄
    ((firstStepVel4_iff hdt L₂ uPrev u₁ v₁).mp hvel),
    implicitFirstStep4_rhs_eq dt α₂ β₂ α₄ β₄ L₂ L₄ u₀ v₁]

/-- Exact Fourier diagonalization of `implicitOp2` on `PeriodicGrid nd N`. -/
theorem periodicImplicitOp2_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt α₂ : ℝ) (k : PeriodicGrid nd N) :
    implicitOp2 dt α₂ (periodicWaveOp N c 2) (fourierMode N k) =
      ((1 + α₂ * dt ^ 2 * waveSymbolNeg N c 2 k : ℝ) : ℂ) • fourierMode N k := by
  ext j
  rw [implicitOp2_apply, periodicWaveOp_fourierMode]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Exact Fourier diagonalization of `implicitOp4` on `PeriodicGrid nd N`. -/
theorem periodicImplicitOp4_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt α₂ α₄ : ℝ) (k : PeriodicGrid nd N) :
    implicitOp4 dt α₂ α₄ (periodicWaveOp N c 2) (periodicWaveOp N c 4) (fourierMode N k) =
      ((1 + α₂ * dt ^ 2 * waveSymbolNeg N c 4 k +
        α₄ * dt ^ 4 * waveSymbolNeg N c 2 k ^ 2 : ℝ) : ℂ) • fourierMode N k := by
  ext j
  rw [implicitOp4_apply, periodicWaveOp_fourierMode, periodicWaveOp_sq_fourierMode]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

private def IsBilinearSymm {G : Type*} [Fintype G] (T : (G → ℂ) →ₗ[ℂ] (G → ℂ)) : Prop :=
  ∀ u v : G → ℂ, ∑ j : G, T u j * v j = ∑ j : G, u j * T v j

private lemma isBilinearSymm_id {G : Type*} [Fintype G] :
    IsBilinearSymm (LinearMap.id : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :=
  fun _ _ ↦ rfl

private lemma isBilinearSymm_zero {G : Type*} [Fintype G] :
    IsBilinearSymm (0 : (G → ℂ) →ₗ[ℂ] (G → ℂ)) := by
  intro u v; simp

private lemma isBilinearSymm_smul {G : Type*} [Fintype G] (a : ℂ)
    {T : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (hT : IsBilinearSymm T) : IsBilinearSymm (a • T) := by
  intro u v
  simp_rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ j : G, a * T u j * v j = a * ∑ j : G, T u j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have h2 : ∑ j : G, u j * (a * T v j) = a * ∑ j : G, u j * T v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [h1, h2, hT u v]

private lemma isBilinearSymm_add {G : Type*} [Fintype G]
    {T₁ T₂ : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (h₁ : IsBilinearSymm T₁) (h₂ : IsBilinearSymm T₂) :
    IsBilinearSymm (T₁ + T₂) := by
  intro u v
  simp_rw [LinearMap.add_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    h₁ u v, h₂ u v]

private lemma isBilinearSymm_sub {G : Type*} [Fintype G]
    {T₁ T₂ : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (h₁ : IsBilinearSymm T₁) (h₂ : IsBilinearSymm T₂) :
    IsBilinearSymm (T₁ - T₂) := by
  intro u v
  simp_rw [LinearMap.sub_apply, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    h₁ u v, h₂ u v]

private lemma isBilinearSymm_sum {G ι : Type*} [Fintype G] (s : Finset ι)
    (F : ι → (G → ℂ) →ₗ[ℂ] (G → ℂ)) (hF : ∀ i ∈ s, IsBilinearSymm (F i)) :
    IsBilinearSymm (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBilinearSymm_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBilinearSymm_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma isBilinearSymm_pow {G : Type*} [Fintype G]
    {T : (G → ℂ) →ₗ[ℂ] (G → ℂ)} (hT : IsBilinearSymm T) (m : ℕ) :
    IsBilinearSymm (T ^ m) := by
  induction m with
  | zero => exact isBilinearSymm_id
  | succ m ih =>
    intro u v
    rw [pow_succ', mul_apply_eq_comp, hT, ih _ _, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']

private lemma isBilinearSymm_fwd_mul_bwd {G : Type*} [AddCommGroup G] [Fintype G]
    (h : ℝ) (e : G) : IsBilinearSymm (fwdSpaceDiff h e * bwdSpaceDiff h e) := by
  intro u v
  simp_rw [fwdSpaceDiff_mul_bwdSpaceDiff_apply, NumericalAnalysis.evenCenteredDiff_one,
    nsmul_eq_mul, Nat.cast_ofNat]
  have hadd : ∑ j : G, u (j + e) * v j = ∑ j : G, u j * v (j - e) :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun j ↦ by simp
  have hsub : ∑ j : G, u (j - e) * v j = ∑ j : G, u j * v (j + e) :=
    Fintype.sum_equiv (Equiv.subRight e) _ _ fun j ↦ by simp
  have hl : ∑ j : G, ((h : ℂ) ^ 2)⁻¹ * (u (j + e) - 2 * u j + u (j - e)) * v j =
      ((h : ℂ) ^ 2)⁻¹ * (∑ j : G, u (j + e) * v j) -
        2 * ((h : ℂ) ^ 2)⁻¹ * (∑ j : G, u j * v j) +
        ((h : ℂ) ^ 2)⁻¹ * (∑ j : G, u (j - e) * v j) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr : ∑ j : G, u j * (((h : ℂ) ^ 2)⁻¹ * (v (j + e) - 2 * v j + v (j - e))) =
      ((h : ℂ) ^ 2)⁻¹ * (∑ j : G, u j * v (j + e)) -
        2 * ((h : ℂ) ^ 2)⁻¹ * (∑ j : G, u j * v j) +
        ((h : ℂ) ^ 2)⁻¹ * (∑ j : G, u j * v (j - e)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hl, hr]; linear_combination ((h : ℂ) ^ 2)⁻¹ * hadd + ((h : ℂ) ^ 2)⁻¹ * hsub

private lemma isBilinearSymm_periodicWaveOp {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c : ℝ) (p : ℕ) : IsBilinearSymm (periodicWaveOp N c p) := by
  rw [periodicWaveOp_def, compactWaveOp_def]
  exact isBilinearSymm_sum _ _ fun m _ ↦ isBilinearSymm_smul _ <|
    isBilinearSymm_sum _ _ fun d _ ↦ isBilinearSymm_smul _ <|
      isBilinearSymm_pow (isBilinearSymm_fwd_mul_bwd _ _) (m + 1)

private lemma bijective_of_isBilinearSymm_fourierMode {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    {T : (PeriodicGrid nd N → ℂ) →ₗ[ℂ] (PeriodicGrid nd N → ℂ)}
    (hT : IsBilinearSymm T) {eig : PeriodicGrid nd N → ℂ}
    (heig : ∀ k : PeriodicGrid nd N, T (fourierMode N k) = eig k • fourierMode N k)
    (hne : ∀ k : PeriodicGrid nd N, eig k ≠ 0) : Function.Bijective T := by
  have hInj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine eq_zero_of_forall_sum_mul_star_fourierMode_eq_zero N fun k ↦ ?_
    have hsum : eig (-k) * ∑ j : PeriodicGrid nd N, u j * star (fourierMode N k j) = 0 := by
      calc eig (-k) * ∑ j : PeriodicGrid nd N, u j * star (fourierMode N k j)
        _ = ∑ j : PeriodicGrid nd N, u j * (eig (-k) * fourierMode N (-k) j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [fourierMode_neg_left N k j]; ring
        _ = ∑ j : PeriodicGrid nd N, u j * T (fourierMode N (-k)) j := by
            simp_rw [heig (-k), Pi.smul_apply, smul_eq_mul]
        _ = ∑ j : PeriodicGrid nd N, T u j * fourierMode N (-k) j := (hT u _).symm
        _ = 0 := by rw [hu]; simp
    exact (mul_eq_zero.mp hsum).resolve_left (hne (-k))
  exact ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩

/-- Bijectivity of `implicitOp2` on `PeriodicGrid nd N → ℂ` for all `0 ≤ α₂`. -/
theorem bijective_periodicImplicitOp2 {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) :
    Function.Bijective (implicitOp2 dt α₂ (periodicWaveOp N c 2)) := by
  have hsymm : IsBilinearSymm (implicitOp2 dt α₂ (periodicWaveOp N c 2)) := by
    rw [implicitOp2_def]
    exact isBilinearSymm_sub isBilinearSymm_id
      (isBilinearSymm_smul _ (isBilinearSymm_periodicWaveOp N c 2))
  refine bijective_of_isBilinearSymm_fourierMode N hsymm
    (periodicImplicitOp2_fourierMode N c dt α₂) fun k ↦ Complex.ofReal_ne_zero.mpr ?_
  have hw := waveSymbolNeg_two_nonneg N c k
  positivity

/-- Bijectivity of `implicitOp4` on `PeriodicGrid nd N → ℂ` for all `0 ≤ α₂` and `0 ≤ α₄`. -/
theorem bijective_periodicImplicitOp4 {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) {α₂ α₄ : ℝ} (hα₂ : 0 ≤ α₂) (hα₄ : 0 ≤ α₄) :
    Function.Bijective (implicitOp4 dt α₂ α₄ (periodicWaveOp N c 2) (periodicWaveOp N c 4)) := by
  have hsymm : IsBilinearSymm
      (implicitOp4 dt α₂ α₄ (periodicWaveOp N c 2) (periodicWaveOp N c 4)) := by
    rw [implicitOp4_def]
    exact isBilinearSymm_add
      (isBilinearSymm_sub isBilinearSymm_id
        (isBilinearSymm_smul _ (isBilinearSymm_periodicWaveOp N c 4)))
      (isBilinearSymm_smul _ (isBilinearSymm_pow (isBilinearSymm_periodicWaveOp N c 2) 2))
  refine bijective_of_isBilinearSymm_fourierMode N hsymm
    (periodicImplicitOp4_fourierMode N c dt α₂ α₄) fun k ↦ Complex.ofReal_ne_zero.mpr ?_
  have hw4 := waveSymbolNeg_four_nonneg N c k
  positivity

/-- In particular, `implicitOp4` is bijective on `PeriodicGrid nd N → ℂ` across the entire
unconditional-stability parameter region `1 / 12 ≤ α₂` and `ime4Alpha4Bound α₂ ≤ α₄`. -/
theorem bijective_periodicImplicitOp4_of_ime4Bounds {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) {α₂ α₄ : ℝ} (hα₂ : 1 / 12 ≤ α₂) (hα₄ : ime4Alpha4Bound α₂ ≤ α₄) :
    Function.Bijective (implicitOp4 dt α₂ α₄ (periodicWaveOp N c 2) (periodicWaveOp N c 4)) :=
  bijective_periodicImplicitOp4 N c dt (by linarith)
    (le_trans (ime4Alpha4Bound_nonneg hα₂) hα₄)

/-- Unique solvability of the second-order implicit first time-step on `PeriodicGrid nd N → ℂ`
for any initial data `(u₀, v₁)` when `0 ≤ α₂`. -/
theorem existsUnique_periodicImplicitFirstStep2 {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (β₂ : ℝ) (u₀ v₁ : PeriodicGrid nd N → ℂ) :
    ∃! u₁ : PeriodicGrid nd N → ℂ,
      implicitOp2 dt α₂ (periodicWaveOp N c 2) u₁ =
        u₀ + (dt : ℂ) • v₁ + ((dt ^ 2 : ℝ) : ℂ) • periodicWaveOp N c 2
          (((β₂ / 2 : ℝ) : ℂ) • u₀ - ((α₂ * dt : ℝ) : ℂ) • v₁) :=
  (bijective_periodicImplicitOp2 N c dt hα₂).existsUnique _

/-- Unique solvability of the fourth-order implicit first time-step on `PeriodicGrid nd N → ℂ`
for any initial data `(u₀, v₁)` when `0 ≤ α₂` and `0 ≤ α₄`. -/
theorem existsUnique_periodicImplicitFirstStep4 {nd : ℕ} (N : Fin nd → ℕ) [∀ d, NeZero (N d)]
    (c dt : ℝ) {α₂ α₄ : ℝ} (hα₂ : 0 ≤ α₂) (hα₄ : 0 ≤ α₄) (β₂ β₄ : ℝ)
    (u₀ v₁ : PeriodicGrid nd N → ℂ) :
    ∃! u₁ : PeriodicGrid nd N → ℂ,
      implicitOp4 dt α₂ α₄ (periodicWaveOp N c 2) (periodicWaveOp N c 4) u₁ =
        u₀ + (dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • periodicWaveOp N c 2 v₁ +
          ((dt ^ 2 : ℝ) : ℂ) • periodicWaveOp N c 4 (((β₂ / 2 : ℝ) : ℂ) • u₀ -
            (α₂ : ℂ) • ((dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • periodicWaveOp N c 2 v₁)) -
          ((dt ^ 4 : ℝ) : ℂ) • (periodicWaveOp N c 2 ^ 2) (((β₄ / 2 : ℝ) : ℂ) • u₀ -
            (α₄ : ℂ) • ((dt : ℂ) • v₁ + ((dt ^ 3 / 6 : ℝ) : ℂ) • periodicWaveOp N c 2 v₁)) :=
  (bijective_periodicImplicitOp4 N c dt hα₂ hα₄).existsUnique _

end ImplicitFirstStep

/-! ### 3. Matrix Stability Compression and Block Companion Eigenproblem -/

section MatrixStability

/-- Multi-stage predictor-corrector matrix recursion compression: if the predictor stage satisfies
`uStage 0 = (Q₀inv * Q₁) *ᵥ uCurr + (Q₀inv * Q₂) *ᵥ uPrev` and each dissipation corrector stage
satisfies `uStage (k + 1) = (P₀inv * P₁) *ᵥ uStage k + (P₀inv * P₂) *ᵥ uPrev`, then after `n_u`
corrections `uStage n_u = A₁ *ᵥ uCurr + A₂ *ᵥ uPrev` with explicit coefficient matrices `A₁` and
`A₂`. -/
theorem matrixPredictorCorrector_stage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q₀inv Q₁ Q₂ P₀inv P₁ P₂ : Matrix ι ι ℂ) (uCurr uPrev : ι → ℂ)
    (uStage : ℕ → ι → ℂ)
    (h0 : uStage 0 = (Q₀inv * Q₁) *ᵥ uCurr + (Q₀inv * Q₂) *ᵥ uPrev)
    (hstep : ∀ k : ℕ, uStage (k + 1) = (P₀inv * P₁) *ᵥ uStage k + (P₀inv * P₂) *ᵥ uPrev)
    (n_u : ℕ) :
    uStage n_u =
      ((P₀inv * P₁) ^ n_u * (Q₀inv * Q₁)) *ᵥ uCurr +
        (((P₀inv * P₁) ^ n_u * (Q₀inv * Q₂) +
          (∑ j ∈ Finset.range n_u, (P₀inv * P₁) ^ j) * (P₀inv * P₂))) *ᵥ uPrev := by
  induction n_u with
  | zero => simpa using h0
  | succ k ih =>
    set M : Matrix ι ι ℂ := P₀inv * P₁
    have hsum : ∑ j ∈ Finset.range (k + 1), M ^ j = M * (∑ j ∈ Finset.range k, M ^ j) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ pow_succ' M j) rfl
    rw [hstep k, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_assoc]
    congr 1
    · rw [← mul_assoc, ← pow_succ']
    · rw [← Matrix.add_mulVec, hsum, mul_add, ← mul_assoc, ← pow_succ', add_mul, one_mul,
        ← mul_assoc (M : Matrix ι ι ℂ) (∑ j ∈ Finset.range k, M ^ j) (P₀inv * P₂), add_assoc]

/-- Matrix predictor-corrector compression starting directly from the implicit stage equations
`Q₀ *ᵥ uStage 0 = Q₁ *ᵥ uCurr + Q₂ *ᵥ uPrev` and
`P₀ *ᵥ uStage (k + 1) = P₁ *ᵥ uStage k + P₂ *ᵥ uPrev` given left inverses `Q₀inv * Q₀ = 1` and
`P₀inv * P₀ = 1`. -/
theorem matrixPredictorCorrector_of_leftInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q₀ Q₀inv Q₁ Q₂ P₀ P₀inv P₁ P₂ : Matrix ι ι ℂ}
    (hQ₀ : Q₀inv * Q₀ = 1) (hP₀ : P₀inv * P₀ = 1) (uCurr uPrev : ι → ℂ)
    (uStage : ℕ → ι → ℂ)
    (h0 : Q₀ *ᵥ uStage 0 = Q₁ *ᵥ uCurr + Q₂ *ᵥ uPrev)
    (hstep : ∀ k : ℕ, P₀ *ᵥ uStage (k + 1) = P₁ *ᵥ uStage k + P₂ *ᵥ uPrev) (n_u : ℕ) :
    uStage n_u =
      ((P₀inv * P₁) ^ n_u * (Q₀inv * Q₁)) *ᵥ uCurr +
        (((P₀inv * P₁) ^ n_u * (Q₀inv * Q₂) +
          (∑ j ∈ Finset.range n_u, (P₀inv * P₁) ^ j) * (P₀inv * P₂))) *ᵥ uPrev := by
  refine matrixPredictorCorrector_stage Q₀inv Q₁ Q₂ P₀inv P₁ P₂ uCurr uPrev uStage ?_ ?_ n_u
  · calc uStage 0 = (Q₀inv * Q₀) *ᵥ uStage 0 := by rw [hQ₀, Matrix.one_mulVec]
      _ = Q₀inv *ᵥ (Q₀ *ᵥ uStage 0) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Q₀inv * Q₁) *ᵥ uCurr + (Q₀inv * Q₂) *ᵥ uPrev := by
          rw [h0, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · intro k
    calc uStage (k + 1) = (P₀inv * P₀) *ᵥ uStage (k + 1) := by rw [hP₀, Matrix.one_mulVec]
      _ = P₀inv *ᵥ (P₀ *ᵥ uStage (k + 1)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (P₀inv * P₁) *ᵥ uStage k + (P₀inv * P₂) *ᵥ uPrev := by
          rw [hstep k, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Doubled-dimension `2 × 2` block companion matrix `[0, 1; B₂, B₁]` linearizing the three-level
matrix stability update `V (n + 2) = B₁ *ᵥ V (n + 1) + B₂ *ᵥ V n`. -/
def stabilityCompanionMatrix {ι : Type*} [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 1 B₂ B₁

theorem stabilityCompanionMatrix_def {ι : Type*} [DecidableEq ι] (B₁ B₂ : Matrix ι ι ℂ) :
    stabilityCompanionMatrix B₁ B₂ = Matrix.fromBlocks 0 1 B₂ B₁ := by rfl

@[simp] theorem stabilityCompanionMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℂ) (v₀ v₁ : ι → ℂ) :
    stabilityCompanionMatrix B₁ B₂ *ᵥ Sum.elim v₀ v₁ =
      Sum.elim v₁ (B₂ *ᵥ v₀ + B₁ *ᵥ v₁) := by
  rw [stabilityCompanionMatrix_def, Matrix.fromBlocks_mulVec]
  simp

private lemma quadMatrix_mulVec_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℂ) (a : ℂ) (v₀ : ι → ℂ) :
    (a ^ 2 • (1 : Matrix ι ι ℂ) - a • B₁ - B₂) *ᵥ v₀ = 0 ↔
      (a ^ 2) • v₀ = B₁ *ᵥ (a • v₀) + B₂ *ᵥ v₀ := by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, sub_sub, sub_eq_zero]

/-- An exponential sequence `n ↦ a^n • v₀` satisfies the three-level matrix recurrence
`V (n + 2) = B₁ *ᵥ V (n + 1) + B₂ *ᵥ V n` for all `n : ℕ` if and only if `(a, v₀)` solves the
quadratic eigenvalue equation `(a² I - a B₁ - B₂) *ᵥ v₀ = 0`. -/
theorem matrixQuadraticEig_iff_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℂ) (a : ℂ) (v₀ : ι → ℂ) :
    (∀ n : ℕ, (a ^ (n + 2)) • v₀ = B₁ *ᵥ ((a ^ (n + 1)) • v₀) + B₂ *ᵥ ((a ^ n) • v₀)) ↔
      (a ^ 2 • (1 : Matrix ι ι ℂ) - a • B₁ - B₂) *ᵥ v₀ = 0 := by
  rw [quadMatrix_mulVec_eq_zero_iff]
  constructor
  · intro h
    simpa [pow_zero, pow_one] using h 0
  · intro h n
    rw [pow_add, mul_smul, h, smul_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, smul_smul, pow_succ]

/-- Single-step characterization of exponential modes for `a ≠ 0`: at any step `n : ℕ`,
`a^(n + 2) • v₀ = B₁ *ᵥ (a^(n + 1) • v₀) + B₂ *ᵥ (a^n • v₀)` holds if and only if
`(a² I - a B₁ - B₂) *ᵥ v₀ = 0`. -/
theorem matrixQuadraticEig_iff_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℂ) {a : ℂ} (ha : a ≠ 0) (v₀ : ι → ℂ) (n : ℕ) :
    (a ^ (n + 2)) • v₀ = B₁ *ᵥ ((a ^ (n + 1)) • v₀) + B₂ *ᵥ ((a ^ n) • v₀) ↔
      (a ^ 2 • (1 : Matrix ι ι ℂ) - a • B₁ - B₂) *ᵥ v₀ = 0 := by
  rw [quadMatrix_mulVec_eq_zero_iff, pow_add a n 2, pow_add a n 1, pow_one,
    mul_smul (a ^ n) (a ^ 2), mul_smul (a ^ n) a v₀,
    Matrix.mulVec_smul B₁ (a ^ n) (a • v₀), Matrix.mulVec_smul B₂ (a ^ n) v₀,
    ← smul_add, smul_right_inj (pow_ne_zero n ha)]

/-- Exact equivalence between the doubled-dimension linear eigenproblem for
`stabilityCompanionMatrix B₁ B₂` and the quadratic eigenvalue problem `(a² I - a B₁ - B₂) v₀ = 0`
paired with `v₁ = a • v₀`. -/
theorem stabilityCompanionMatrix_mulVec_eq_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℂ) (a : ℂ) (v₀ v₁ : ι → ℂ) :
    stabilityCompanionMatrix B₁ B₂ *ᵥ Sum.elim v₀ v₁ = a • Sum.elim v₀ v₁ ↔
      v₁ = a • v₀ ∧ (a ^ 2 • (1 : Matrix ι ι ℂ) - a • B₁ - B₂) *ᵥ v₀ = 0 := by
  rw [stabilityCompanionMatrix_mulVec, quadMatrix_mulVec_eq_zero_iff]
  have helim (x₁ y₁ x₂ y₂ : ι → ℂ) :
      Sum.elim x₁ y₁ = Sum.elim x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
    ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun i ↦ congr_fun h (Sum.inr i)⟩,
      fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have hsmul : a • Sum.elim v₀ v₁ = Sum.elim (a • v₀) (a • v₁) := by
    ext (i | i) <;> simp
  rw [hsmul, helim]
  exact and_congr_right fun hv₁ ↦ by rw [hv₁, smul_smul, ← sq, add_comm, eq_comm]

/-- A companion eigenvector `Sum.elim v₀ (a • v₀)` is nonzero if and only if its base vector `v₀`
is nonzero. -/
theorem sumElim_smul_ne_zero_iff {ι : Type*} (a : ℂ) (v₀ : ι → ℂ) :
    Sum.elim v₀ (a • v₀) ≠ 0 ↔ v₀ ≠ 0 := by
  refine not_congr ⟨fun h ↦ funext fun i ↦ congr_fun h (Sum.inl i), fun hv₀ ↦ ?_⟩
  rw [hv₀, smul_zero]
  ext (i | i) <;> rfl

/-- Nontrivial eigenpairs of `stabilityCompanionMatrix B₁ B₂` correspond bijectively to nontrivial
solutions `v₀ ≠ 0` of the quadratic eigenvalue equation `(a² I - a B₁ - B₂) *ᵥ v₀ = 0`. -/
theorem exists_eigenvector_stabilityCompanionMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Matrix ι ι ℂ) (a : ℂ) :
    (∃ w : ι ⊕ ι → ℂ, w ≠ 0 ∧ stabilityCompanionMatrix B₁ B₂ *ᵥ w = a • w) ↔
      ∃ v₀ : ι → ℂ, v₀ ≠ 0 ∧ (a ^ 2 • (1 : Matrix ι ι ℂ) - a • B₁ - B₂) *ᵥ v₀ = 0 := by
  constructor
  · rintro ⟨w, hw_ne, hw⟩
    have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (i | i) <;> rfl
    rw [hw_elim, stabilityCompanionMatrix_mulVec_eq_smul_iff] at hw
    refine ⟨w ∘ Sum.inl, ?_, hw.2⟩
    rw [← sumElim_smul_ne_zero_iff a, ← hw.1, ← hw_elim]
    exact hw_ne
  · rintro ⟨v₀, hv₀, hquad⟩
    exact ⟨Sum.elim v₀ (a • v₀), (sumElim_smul_ne_zero_iff a v₀).mpr hv₀,
      (stabilityCompanionMatrix_mulVec_eq_smul_iff B₁ B₂ a v₀ (a • v₀)).mpr ⟨rfl, hquad⟩⟩

end MatrixStability

end Papers.arxiv_2404_14592
