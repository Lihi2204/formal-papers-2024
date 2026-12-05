module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_18950.FomControl
public import Papers.arxiv_2412_18950.PodOptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Papers.arxiv_2412_18950.PodModeStagnation
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Reduced-Order Surrogate Line-Search Algorithms and Mode-Selection Criteria

Formalization of Sections 4 and 5 of Tobias Breiten, Shubhaditya Burela, and Philipp Schulze,
*Optimal control for a class of linear transport-dominated systems via the shifted proper orthogonal
decomposition* (`arXiv:2412.18950v1`).

## Main declarations

- **Single-frame ($K = 1$) shift invariance**: `singleFrame_shift_inv_left`,
  `singleFrame_shift_inv_right`, `singleFrame_shift_norm_eq`,
  `singleFrame_shift_norm_sub_eq`, `singleFrame_hasDerivAt_of_zero`,
  `singleFrame_generator_skew`, `singleFrame_inv_deriv_eq_generator`,
  `singleFrame_deriv_inner_eq`,
  `singleFrame_deriv_intervalIntegral_inner_eq`,
  `singleFrame_equivariant_inner_eq`,
  `singleFrame_equivariant_deriv_inner_eq`, `singleFrameBasisV`,
  `singleFrameBasisW`, `singleFrameMass1`,
  `singleFrameMass2`, `singleFrameCoupling`,
  `singleFrameSystemA1`, `singleFrameSystemA2`,
  `singleFrameMass1_eq`–`singleFrameSystemA2_eq`,
  `singleFrameAdjointEquivariant_of_orthogonal`,
  `periodicCenteredDiffMatrix`, `periodicShiftExp`, and
  `periodicAdvection_singleFrame_invariance`.
- **Shift-grid precomputation & linear interpolation**: `shiftSampleStep`,
  `shiftSampleNode`, `shiftSampleCellIndex`,
  `linearMatrixInterpSegment`, `piecewiseLinearMatrixInterp`,
  `piecewiseLinearMatrixInterp_at_node`,
  `piecewiseLinearMatrixInterp_affine`,
  `abs_piecewiseLinearMatrixInterp_sub_le`,
  `abs_piecewiseLinearMatrixInterp_sub_le_of_contDiffOn`.
- **Surrogate two-way backtracking, stopping rules, and CFL**: `controlGradUpdate`,
  `shouldTerminateControlLoop`, `surrogateArmijoAccept`,
  `twoWayBacktrackShrinkStep`, `twoWayBacktrackExpandStep`,
  `cflTimeStep`, `surrogateArmijoAccept_iff_satisfiesArmijo`,
  `surrogateArmijoAccept_exists_shrink`,
  `twoWayBacktrackExpandStep_eventually_fails`,
  `twoWayBacktrackExpandStep_last_accepted`,
  `fom_cost_lt_of_surrogateArmijoAccept`,
  `surrogateArmijoAccept_not_eventually_of_nonneg_deriv`,
  `stagnation_twoMode_vs_oneMode_witness`, `cflTimeStep_paper_params`.
- **Tolerance-based mode selection & advection initial profiles**: `toleranceModeCount`,
  `matrixToleranceModeCount`,
  `matrixToleranceModeCount_eq_numericalRank`,
  `toleranceModeCount_anti`, `matrixToleranceModeCount_anti`,
  `one_le_matrixToleranceModeCount`,
  `matrixToleranceModeCount_le_rank`,
  `l2_opNorm_sub_truncatedSVD_toleranceModeCount_le`,
  `frobenius_norm_sub_truncatedSVD_toleranceModeCount_sq_le`,
  `tendsto_frobenius_norm_sub_truncatedSVD_toleranceModeCount_zero`,
  `matrixToleranceModeCount_diag_paper_witness`, `advectionInitBroad`, `advectionInitSharp`,
  `advectionInitSharp_lt_advectionInitBroad`, `hasDerivAt_advection_travelingWave`.

## Source correspondence

Anchored to `template.tex` (Sections 4–5, lines 521–855):
- `\label{alg:FOTR}`, `\label{alg:FOTR-PODG}` (Algorithms 1 & 2, lines 533–554, 601–622, 709):
  `controlGradUpdate`, `shouldTerminateControlLoop`, `surrogateArmijoAccept`.
- Remark 4.1 (`\label{alg:TWBT}`, lines 556–558): `twoWayBacktrackShrinkStep`,
  `twoWayBacktrackExpandStep`, `surrogateArmijoAccept_exists_shrink`,
  `twoWayBacktrackExpandStep_eventually_fails`, `twoWayBacktrackExpandStep_last_accepted`,
  `fom_cost_lt_of_surrogateArmijoAccept`.
- Remarks 4.2, 4.5, 5.1 (`\label{rem:FOTR_sPODG_precompute}`, lines 560–566, 595–599, 700–706):
  `shiftSampleStep`, `shiftSampleNode`, `piecewiseLinearMatrixInterp`,
  `piecewiseLinearMatrixInterp_affine`, `abs_piecewiseLinearMatrixInterp_sub_le`.
- Remark 4.3 (lines 569–583): Hilbert-space invariance, five constant system matrices, and
  `periodicAdvection_singleFrame_invariance`.
- Remarks 4.4 & 5.2 (`\label{rem:adaptive_shift_refine}`, lines 585–592, 711–715):
  `surrogateArmijoAccept_not_eventually_of_nonneg_deriv`,
  `surrogateArmijoAccept_false_of_nondecreasing`, `stagnation_twoMode_vs_oneMode_witness`.
- Section 5 CFL, Eq. `(27)`, & Table 1 (lines 627–698):
  `cflTimeStep`, `cflTimeStep_paper_params`, `paper_optimization_params_valid`,
  `advectionInitBroad`, `advectionInitSharp`, `hasDerivAt_advection_travelingWave`.
- Eq. `(29)` (`\label{eq_def:epsilon_criteria}`, lines 790–855, Tables 2–3, Remarks 5.3–5.4):
  `toleranceModeCount`, `matrixToleranceModeCount`, `matrixToleranceModeCount_eq_numericalRank`,
  `frobenius_norm_sub_truncatedSVD_toleranceModeCount_sq_le`,
  `tendsto_frobenius_norm_sub_truncatedSVD_toleranceModeCount_zero`,
  `matrixToleranceModeCount_diag_paper_witness`.
-/

public section

namespace Papers.arxiv_2412_18950

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Single-frame (K = 1) isometric equivariant shift invariance -/

section ContinuousShiftGroup

/-- Left-inverse property of a one-parameter shift group: `T (-z) (T z φ) = φ`. -/
theorem singleFrame_shift_inv_left {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {T : ℝ → H →ₗ[ℝ] H} (h0 : T 0 = LinearMap.id)
    (hadd : ∀ z₁ z₂ : ℝ, T (z₁ + z₂) = (T z₁).comp (T z₂)) (z : ℝ) (φ : H) :
    T (-z) (T z φ) = φ :=
  DFunLike.congr_fun (by rw [← hadd (-z) z, neg_add_cancel, h0] :
    (T (-z)).comp (T z) = LinearMap.id) φ

/-- Right-inverse property of a one-parameter shift group: `T z (T (-z) φ) = φ`. -/
theorem singleFrame_shift_inv_right {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {T : ℝ → H →ₗ[ℝ] H} (h0 : T 0 = LinearMap.id)
    (hadd : ∀ z₁ z₂ : ℝ, T (z₁ + z₂) = (T z₁).comp (T z₂)) (z : ℝ) (φ : H) :
    T z (T (-z) φ) = φ := by
  simpa only [neg_neg] using singleFrame_shift_inv_left h0 hadd (-z) φ

section HilbertShift
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An inner-product-preserving linear shift preserves vector norms: `‖T z φ‖ = ‖φ‖`. -/
theorem singleFrame_shift_norm_eq {T : ℝ → H →ₗ[ℝ] H}
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ) (z : ℝ) (φ : H) :
    ‖T z φ‖ = ‖φ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq (T z φ), ← real_inner_self_eq_norm_sq φ, hisom]

/-- Global Euclidean distance preservation under an isometric linear shift. -/
theorem singleFrame_shift_norm_sub_eq {T : ℝ → H →ₗ[ℝ] H}
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ) (z : ℝ) (x y : H) :
    ‖T z x - T z y‖ = ‖x - y‖ := by
  rw [← map_sub (T z) x y]; exact singleFrame_shift_norm_eq hisom z (x - y)

/-- Propagation of differentiability along a one-parameter isometric shift group. -/
theorem singleFrame_hasDerivAt_of_zero {T : ℝ → H →ₗ[ℝ] H} {G : H →ₗ[ℝ] H}
    (hadd : ∀ z₁ z₂ : ℝ, T (z₁ + z₂) = (T z₁).comp (T z₂))
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ)
    (hderiv0 : ∀ φ : H, HasDerivAt (fun s : ℝ ↦ T s φ) (G φ) 0) (z : ℝ) (φ : H) :
    HasDerivAt (fun s : ℝ ↦ T s φ) (T z (G φ)) z := by
  let L : H →L[ℝ] H := (T z).mkContinuous 1 fun ψ ↦ by
    rw [one_mul, singleFrame_shift_norm_eq hisom z ψ]
  have hL : HasDerivAt (fun s : ℝ ↦ T (z + s) φ) (T z (G φ)) 0 := by
    refine (L.hasFDerivAt.comp_hasDerivAt 0 (hderiv0 φ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    symm; change T z (T s φ) = T (z + s) φ; rw [hadd z s, LinearMap.comp_apply]
  have hcomp := hL.scomp_of_eq z ((hasDerivAt_id z).sub_const z) (sub_self z).symm
  rw [one_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [add_sub_cancel])

/-- Every differentiable one-parameter isometric shift group has a skew-symmetric generator `G`. -/
theorem singleFrame_generator_skew {T : ℝ → H →ₗ[ℝ] H} {G : H →ₗ[ℝ] H} (h0 : T 0 = LinearMap.id)
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ)
    (hderiv0 : ∀ φ : H, HasDerivAt (fun s : ℝ ↦ T s φ) (G φ) 0) (φ ψ : H) :
    ⟪G φ, ψ⟫_ℝ = -⟪φ, G ψ⟫_ℝ := by
  have hinner := (hderiv0 φ).inner ℝ (hderiv0 ψ)
  rw [show (fun s : ℝ ↦ ⟪T s φ, T s ψ⟫_ℝ) = fun _ : ℝ ↦ ⟪φ, ψ⟫_ℝ from
    funext fun s ↦ hisom s φ ψ] at hinner
  have heq := hinner.unique (hasDerivAt_const 0 _)
  rw [h0, LinearMap.id_apply, LinearMap.id_apply] at heq; linarith

/-- Shift-back independence of the derivative operator: `T (-z) (T' z φ) = G φ`. -/
theorem singleFrame_inv_deriv_eq_generator {T T' : ℝ → H →ₗ[ℝ] H} {G : H →ₗ[ℝ] H}
    (h0 : T 0 = LinearMap.id) (hadd : ∀ z₁ z₂ : ℝ, T (z₁ + z₂) = (T z₁).comp (T z₂))
    (hderiv : ∀ (z : ℝ) (φ : H), T' z φ = T z (G φ)) (z : ℝ) (φ : H) :
    T (-z) (T' z φ) = G φ := by
  rw [hderiv z φ]; exact singleFrame_shift_inv_left h0 hadd z (G φ)

/-- Derivative version of shift-back independence from `HasDerivAt` at every `z`. -/
theorem singleFrame_inv_deriv_eq_generator_of_hasDerivAt {T T' : ℝ → H →ₗ[ℝ] H} {G : H →ₗ[ℝ] H}
    (h0 : T 0 = LinearMap.id) (hadd : ∀ z₁ z₂ : ℝ, T (z₁ + z₂) = (T z₁).comp (T z₂))
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ)
    (hderiv0 : ∀ φ : H, HasDerivAt (fun s : ℝ ↦ T s φ) (G φ) 0)
    (hderiv : ∀ (z : ℝ) (φ : H), HasDerivAt (fun s : ℝ ↦ T s φ) (T' z φ) z)
    (z : ℝ) (φ : H) : T (-z) (T' z φ) = G φ := by
  rw [(hderiv z φ).unique (singleFrame_hasDerivAt_of_zero hadd hisom hderiv0 z φ)]
  exact singleFrame_shift_inv_left h0 hadd z (G φ)

/-- Pointwise inner-product invariance for scaled shift derivatives. -/
theorem singleFrame_deriv_inner_eq {T T' : ℝ → H →ₗ[ℝ] H} {G : H →ₗ[ℝ] H}
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ)
    (hderiv : ∀ (z : ℝ) (φ : H), T' z φ = T z (G φ)) (z g h : ℝ) (φ ψ : H) :
    ⟪g • T' z φ, h • T' z ψ⟫_ℝ = (g * h) * ⟪G φ, G ψ⟫_ℝ := by
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hderiv z φ, hderiv z ψ,
    hisom z (G φ) (G ψ)]; ring

/-- Time-integrated inner-product invariance on `(0, t_f)`, independent of the shift path `z`. -/
theorem singleFrame_deriv_intervalIntegral_inner_eq {T T' : ℝ → H →ₗ[ℝ] H} {G : H →ₗ[ℝ] H}
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ)
    (hderiv : ∀ (z : ℝ) (φ : H), T' z φ = T z (G φ)) (z g h : ℝ → ℝ) (t_f : ℝ) (φ ψ : H) :
    (∫ t in (0 : ℝ)..t_f, ⟪g t • T' (z t) φ, h t • T' (z t) ψ⟫_ℝ) =
      (∫ t in (0 : ℝ)..t_f, g t * h t) * ⟪G φ, G ψ⟫_ℝ := by
  have hfun : (fun t : ℝ ↦ ⟪g t • T' (z t) φ, h t • T' (z t) ψ⟫_ℝ) =
      fun t : ℝ ↦ (g t * h t) * ⟪G φ, G ψ⟫_ℝ :=
    funext fun t ↦ singleFrame_deriv_inner_eq hisom hderiv (z t) (g t) (h t) φ ψ
  rw [hfun, intervalIntegral.integral_mul_const]

/-- Equivariant operator inner-product invariance: `⟪T z φ, A (T z ψ)⟫_ℝ = ⟪φ, A ψ⟫_ℝ`. -/
theorem singleFrame_equivariant_inner_eq {T : ℝ → H →ₗ[ℝ] H} {A : H →ₗ[ℝ] H}
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ)
    (heq : ∀ z : ℝ, A.comp (T z) = (T z).comp A) (z : ℝ) (φ ψ : H) :
    ⟪T z φ, A (T z ψ)⟫_ℝ = ⟪φ, A ψ⟫_ℝ := by
  have hAT : A (T z ψ) = T z (A ψ) := by
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (heq z) ψ
  rw [hAT, hisom z φ (A ψ)]

/-- Equivariant operator derivative inner-product invariance:
`⟪T' z φ, A (T z ψ)⟫_ℝ = ⟪G φ, A ψ⟫_ℝ`. -/
theorem singleFrame_equivariant_deriv_inner_eq {T T' : ℝ → H →ₗ[ℝ] H} {G A : H →ₗ[ℝ] H}
    (hisom : ∀ (z : ℝ) (φ ψ : H), ⟪T z φ, T z ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ)
    (hderiv : ∀ (z : ℝ) (φ : H), T' z φ = T z (G φ))
    (heq : ∀ z : ℝ, A.comp (T z) = (T z).comp A) (z : ℝ) (φ ψ : H) :
    ⟪T' z φ, A (T z ψ)⟫_ℝ = ⟪G φ, A ψ⟫_ℝ := by
  have hAT : A (T z ψ) = T z (A ψ) := by
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (heq z) ψ
  rw [hderiv z φ, hAT, hisom z (G φ) (A ψ)]

end HilbertShift

end ContinuousShiftGroup

section MatrixShiftInvariance

variable {m r : Type*} [Fintype m]

/-- Single-frame shifted basis matrix `V_s(z) = T(z) * U`. -/
def singleFrameBasisV (T_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) : Matrix m r ℝ :=
  T_mat z * U

theorem singleFrameBasisV_def (T_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) :
    singleFrameBasisV T_mat U z = T_mat z * U := by rfl

theorem singleFrameBasisV_apply (T_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ)
    (i : m) (j : r) : singleFrameBasisV T_mat U z i j = (T_mat z * U) i j := by rfl

/-- Single-frame shifted basis derivative matrix `W_s(z) = T'(z) * U`. -/
def singleFrameBasisW (dT_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) : Matrix m r ℝ :=
  dT_mat z * U

theorem singleFrameBasisW_def (dT_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) :
    singleFrameBasisW dT_mat U z = dT_mat z * U := by rfl

theorem singleFrameBasisW_apply (dT_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ)
    (i : m) (j : r) : singleFrameBasisW dT_mat U z i j = (dT_mat z * U) i j := by rfl

/-- Single-frame shift-dependent mass matrix `M_{1,s}(z) = V_s(z)ᵀ * V_s(z)`. -/
def singleFrameMass1 (T_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) : Matrix r r ℝ :=
  (singleFrameBasisV T_mat U z)ᵀ * singleFrameBasisV T_mat U z

theorem singleFrameMass1_def (T_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) :
    singleFrameMass1 T_mat U z =
      (singleFrameBasisV T_mat U z)ᵀ * singleFrameBasisV T_mat U z := by rfl

/-- Single-frame derivative mass matrix `M_{2,s}(z) = W_s(z)ᵀ * W_s(z)`. -/
def singleFrameMass2 (dT_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) : Matrix r r ℝ :=
  (singleFrameBasisW dT_mat U z)ᵀ * singleFrameBasisW dT_mat U z

theorem singleFrameMass2_def (dT_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) :
    singleFrameMass2 dT_mat U z =
      (singleFrameBasisW dT_mat U z)ᵀ * singleFrameBasisW dT_mat U z := by rfl

/-- Single-frame coupling matrix `N_s(z) = V_s(z)ᵀ * W_s(z)`. -/
def singleFrameCoupling (T_mat dT_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) :
    Matrix r r ℝ := (singleFrameBasisV T_mat U z)ᵀ * singleFrameBasisW dT_mat U z

theorem singleFrameCoupling_def (T_mat dT_mat : ℝ → Matrix m m ℝ) (U : Matrix m r ℝ) (z : ℝ) :
    singleFrameCoupling T_mat dT_mat U z =
      (singleFrameBasisV T_mat U z)ᵀ * singleFrameBasisW dT_mat U z := by rfl

/-- Single-frame reduced state operator `A_{1,s}(z) = V_s(z)ᵀ * A * V_s(z)`. -/
def singleFrameSystemA1 (T_mat : ℝ → Matrix m m ℝ) (A : Matrix m m ℝ) (U : Matrix m r ℝ)
    (z : ℝ) : Matrix r r ℝ := (singleFrameBasisV T_mat U z)ᵀ * A * singleFrameBasisV T_mat U z

theorem singleFrameSystemA1_def (T_mat : ℝ → Matrix m m ℝ) (A : Matrix m m ℝ) (U : Matrix m r ℝ)
    (z : ℝ) : singleFrameSystemA1 T_mat A U z =
      (singleFrameBasisV T_mat U z)ᵀ * A * singleFrameBasisV T_mat U z := by rfl

/-- Single-frame reduced shift-equation operator `A_{2,s}(z) = W_s(z)ᵀ * A * V_s(z)`. -/
def singleFrameSystemA2 (T_mat dT_mat : ℝ → Matrix m m ℝ) (A : Matrix m m ℝ) (U : Matrix m r ℝ)
    (z : ℝ) : Matrix r r ℝ := (singleFrameBasisW dT_mat U z)ᵀ * A * singleFrameBasisV T_mat U z

theorem singleFrameSystemA2_def (T_mat dT_mat : ℝ → Matrix m m ℝ) (A : Matrix m m ℝ)
    (U : Matrix m r ℝ) (z : ℝ) : singleFrameSystemA2 T_mat dT_mat A U z =
      (singleFrameBasisW dT_mat U z)ᵀ * A * singleFrameBasisV T_mat U z := by rfl

section DecidableM
variable [DecidableEq m]

/-- Constancy of `M_{1,s}(z)`: `singleFrameMass1 T_mat U z = Uᵀ * U` when `T_mat z` is
orthogonal. -/
theorem singleFrameMass1_eq {T_mat : ℝ → Matrix m m ℝ}
    (horth : ∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) (U : Matrix m r ℝ) (z : ℝ) :
    singleFrameMass1 T_mat U z = Uᵀ * U := by
  simp only [singleFrameMass1_def, singleFrameBasisV_def, Matrix.transpose_mul]
  calc Uᵀ * (T_mat z)ᵀ * (T_mat z * U) = Uᵀ * ((T_mat z)ᵀ * T_mat z) * U := by
        simp only [Matrix.mul_assoc]
    _ = Uᵀ * U := by rw [horth z, Matrix.mul_one]

/-- When `Uᵀ * U = 1` and `T_mat z` is orthogonal, `singleFrameMass1 T_mat U z = 1`. -/
theorem singleFrameMass1_eq_one [DecidableEq r] {T_mat : ℝ → Matrix m m ℝ}
    (horth : ∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (z : ℝ) :
    singleFrameMass1 T_mat U z = 1 := (singleFrameMass1_eq horth U z).trans hU

/-- Constancy of `M_{2,s}(z)`: `singleFrameMass2 dT_mat U z = Uᵀ * Gᵀ * G * U`. -/
theorem singleFrameMass2_eq {T_mat dT_mat : ℝ → Matrix m m ℝ} {G : Matrix m m ℝ}
    (horth : ∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) (hdT : ∀ z : ℝ, dT_mat z = T_mat z * G)
    (U : Matrix m r ℝ) (z : ℝ) : singleFrameMass2 dT_mat U z = Uᵀ * Gᵀ * G * U := by
  simp only [singleFrameMass2_def, singleFrameBasisW_def, hdT z, Matrix.transpose_mul]
  calc Uᵀ * (Gᵀ * (T_mat z)ᵀ) * (T_mat z * G * U)
      = Uᵀ * Gᵀ * ((T_mat z)ᵀ * T_mat z) * G * U := by simp only [Matrix.mul_assoc]
    _ = Uᵀ * Gᵀ * G * U := by rw [horth z, Matrix.mul_one]

/-- Constancy of `N_s(z)`: `singleFrameCoupling T_mat dT_mat U z = Uᵀ * G * U`. -/
theorem singleFrameCoupling_eq {T_mat dT_mat : ℝ → Matrix m m ℝ} {G : Matrix m m ℝ}
    (horth : ∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) (hdT : ∀ z : ℝ, dT_mat z = T_mat z * G)
    (U : Matrix m r ℝ) (z : ℝ) : singleFrameCoupling T_mat dT_mat U z = Uᵀ * G * U := by
  simp only [singleFrameCoupling_def, singleFrameBasisV_def, singleFrameBasisW_def, hdT z,
    Matrix.transpose_mul]
  calc Uᵀ * (T_mat z)ᵀ * (T_mat z * G * U)
      = Uᵀ * ((T_mat z)ᵀ * T_mat z) * G * U := by simp only [Matrix.mul_assoc]
    _ = Uᵀ * G * U := by rw [horth z, Matrix.mul_one]

/-- Constancy of `A_{1,s}(z)`: `singleFrameSystemA1 T_mat A U z = Uᵀ * A * U`. -/
theorem singleFrameSystemA1_eq {T_mat : ℝ → Matrix m m ℝ} {A : Matrix m m ℝ}
    (horth : ∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) (heq : ∀ z : ℝ, A * T_mat z = T_mat z * A)
    (U : Matrix m r ℝ) (z : ℝ) : singleFrameSystemA1 T_mat A U z = Uᵀ * A * U := by
  simp only [singleFrameSystemA1_def, singleFrameBasisV_def, Matrix.transpose_mul]
  calc Uᵀ * (T_mat z)ᵀ * A * (T_mat z * U)
      = Uᵀ * (T_mat z)ᵀ * (A * T_mat z) * U := by simp only [Matrix.mul_assoc]
    _ = Uᵀ * ((T_mat z)ᵀ * T_mat z) * A * U := by rw [heq z]; simp only [Matrix.mul_assoc]
    _ = Uᵀ * A * U := by rw [horth z, Matrix.mul_one]

/-- Constancy of `A_{2,s}(z)`: `singleFrameSystemA2 T_mat dT_mat A U z = Uᵀ * Gᵀ * A * U`. -/
theorem singleFrameSystemA2_eq {T_mat dT_mat : ℝ → Matrix m m ℝ} {G A : Matrix m m ℝ}
    (horth : ∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) (hdT : ∀ z : ℝ, dT_mat z = T_mat z * G)
    (heq : ∀ z : ℝ, A * T_mat z = T_mat z * A) (U : Matrix m r ℝ) (z : ℝ) :
    singleFrameSystemA2 T_mat dT_mat A U z = Uᵀ * Gᵀ * A * U := by
  simp only [singleFrameSystemA2_def, singleFrameBasisW_def, singleFrameBasisV_def, hdT z,
    Matrix.transpose_mul]
  calc Uᵀ * (Gᵀ * (T_mat z)ᵀ) * A * (T_mat z * U)
      = Uᵀ * Gᵀ * (T_mat z)ᵀ * (A * T_mat z) * U := by simp only [Matrix.mul_assoc]
    _ = Uᵀ * Gᵀ * ((T_mat z)ᵀ * T_mat z) * A * U := by rw [heq z]; simp only [Matrix.mul_assoc]
    _ = Uᵀ * Gᵀ * A * U := by rw [horth z, Matrix.mul_one]

/-- Equivariance transfers to `Aᵀ` used in adjoint equations when `T_mat z` is orthogonal. -/
theorem singleFrameAdjointEquivariant_of_orthogonal {T_mat : ℝ → Matrix m m ℝ} {A : Matrix m m ℝ}
    (horth : ∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) (heq : ∀ z : ℝ, A * T_mat z = T_mat z * A)
    (z : ℝ) : Aᵀ * T_mat z = T_mat z * Aᵀ := by
  have hdet : IsUnit (T_mat z).det := isUnit_iff_exists_inv'.mpr
    ⟨(T_mat z)ᵀ.det, by rw [← Matrix.det_mul, horth z, Matrix.det_one]⟩
  have hinv : (T_mat z)ᵀ = (T_mat z)⁻¹ := by
    calc (T_mat z)ᵀ = (T_mat z)ᵀ * (T_mat z * (T_mat z)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = ((T_mat z)ᵀ * T_mat z) * (T_mat z)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (T_mat z)⁻¹ := by rw [horth z, Matrix.one_mul]
  have hcomm : T_mat z * (T_mat z)ᵀ = 1 := by rw [hinv, Matrix.mul_nonsing_inv _ hdet]
  have htr : (T_mat z)ᵀ * Aᵀ = Aᵀ * (T_mat z)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, heq z]
  calc Aᵀ * T_mat z = (T_mat z * (T_mat z)ᵀ) * (Aᵀ * T_mat z) := by rw [hcomm, Matrix.one_mul]
    _ = T_mat z * ((T_mat z)ᵀ * Aᵀ) * T_mat z := by simp only [Matrix.mul_assoc]
    _ = T_mat z * Aᵀ * ((T_mat z)ᵀ * T_mat z) := by rw [htr]; simp only [Matrix.mul_assoc]
    _ = T_mat z * Aᵀ := by rw [horth z, Matrix.mul_one]

end DecidableM

end MatrixShiftInvariance

section PeriodicAdvectionInstantiation

/-- Periodic centered finite-difference matrix on `Fin m`:
`((G *ᵥ w)_i) = (w_{i+1} - w_{i-1}) / (2 * dx)`. -/
noncomputable def periodicCenteredDiffMatrix (m : ℕ) [NeZero m] (dx : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then (1 : ℝ) else 0)) / (2 * dx)

theorem periodicCenteredDiffMatrix_def (m : ℕ) [NeZero m] (dx : ℝ) :
    periodicCenteredDiffMatrix m dx = Matrix.of fun i j ↦
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then (1 : ℝ) else 0)) / (2 * dx) := by
  rfl

theorem periodicCenteredDiffMatrix_apply (m : ℕ) [NeZero m] (dx : ℝ) (i j : Fin m) :
    periodicCenteredDiffMatrix m dx i j =
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then (1 : ℝ) else 0)) / (2 * dx) := by
  rfl

/-- Action of `periodicCenteredDiffMatrix` on a grid vector `w : Fin m → ℝ`. -/
theorem periodicCenteredDiffMatrix_mulVec (m : ℕ) [NeZero m] (dx : ℝ) (w : Fin m → ℝ)
    (i : Fin m) :
    (periodicCenteredDiffMatrix m dx *ᵥ w) i = (w (i + 1) - w (i - 1)) / (2 * dx) := by
  simp only [Matrix.mulVec, dotProduct, periodicCenteredDiffMatrix_apply]
  have hterm (j : Fin m) :
      ((if j = i + 1 then (1 : ℝ) else 0) - (if j = i - 1 then (1 : ℝ) else 0)) / (2 * dx) * w j =
        (if j = i + 1 then w j / (2 * dx) else 0) -
          (if j = i - 1 then w j / (2 * dx) else 0) := by
    rw [sub_div, sub_mul]; congr 1 <;> split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Skew-symmetry of the periodic centered difference matrix: `Gᵀ = -G`. -/
theorem periodicCenteredDiffMatrix_transpose (m : ℕ) [NeZero m] (dx : ℝ) :
    (periodicCenteredDiffMatrix m dx)ᵀ = -periodicCenteredDiffMatrix m dx := by
  ext i j
  have h1 : i = j + 1 ↔ j = i - 1 := ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h]; abel⟩
  have h2 : i = j - 1 ↔ j = i + 1 := ⟨fun h ↦ by rw [h]; abel, fun h ↦ eq_sub_of_add_eq h.symm⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, periodicCenteredDiffMatrix_apply, h1, h2]
  ring

/-- Non-degeneracy of the periodic centered difference matrix for `3 ≤ m` and `dx ≠ 0`. -/
theorem periodicCenteredDiffMatrix_ne_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) {dx : ℝ}
    (hdx : dx ≠ 0) : periodicCenteredDiffMatrix m dx ≠ 0 := by
  intro hzero
  have h01 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M 0 1) hzero
  have hne : (1 : Fin m) ≠ 0 - 1 := fun heq ↦ by
    have hsum : (1 : Fin m) + 1 = 0 := by nth_rw 1 [heq]; exact sub_add_cancel 0 1
    have hval := congrArg Fin.val hsum
    simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m)]
      at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  simp only [periodicCenteredDiffMatrix_apply, zero_add, ↓reduceIte, hne, sub_zero,
    Matrix.zero_apply] at h01
  exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hdx) h01

section ExpShift
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Matrix-exponential one-parameter shift group `T_mat(z) = exp(z • G)`. -/
noncomputable def periodicShiftExp (G : Matrix m m ℝ) (z : ℝ) : Matrix m m ℝ :=
  NormedSpace.exp (z • G)

theorem periodicShiftExp_def (G : Matrix m m ℝ) (z : ℝ) :
    periodicShiftExp G z = NormedSpace.exp (z • G) := by rfl

@[simp, grind =]
theorem periodicShiftExp_zero (G : Matrix m m ℝ) : periodicShiftExp G 0 = 1 := by
  rw [periodicShiftExp_def, zero_smul, NormedSpace.exp_zero]

/-- Group law for `periodicShiftExp`: `T_mat(z₁ + z₂) = T_mat(z₁) * T_mat(z₂)`. -/
theorem periodicShiftExp_add (G : Matrix m m ℝ) (z₁ z₂ : ℝ) :
    periodicShiftExp G (z₁ + z₂) = periodicShiftExp G z₁ * periodicShiftExp G z₂ := by
  rw [periodicShiftExp_def, periodicShiftExp_def, periodicShiftExp_def, add_smul]
  exact Matrix.exp_add_of_commute (z₁ • G) (z₂ • G)
    (((Commute.refl G).smul_left z₁).smul_right z₂)

/-- Orthogonality of `periodicShiftExp` whenever `G` is skew-symmetric (`Gᵀ = -G`). -/
theorem periodicShiftExp_transpose_mul_self {G : Matrix m m ℝ} (hskew : Gᵀ = -G) (z : ℝ) :
    (periodicShiftExp G z)ᵀ * periodicShiftExp G z = 1 := by
  rw [periodicShiftExp_def, ← Matrix.exp_transpose, Matrix.transpose_smul, hskew, smul_neg,
    ← Matrix.exp_add_of_commute]
  · rw [neg_add_cancel, NormedSpace.exp_zero]
  · exact (((Commute.refl G).smul_left z).neg_left).smul_right z

open scoped Matrix.Norms.L2Operator in
/-- Derivative identity `d/dz exp(z • G) = exp(z • G) * G` in the `L²` matrix operator norm. -/
theorem periodicShiftExp_hasDerivAt (G : Matrix m m ℝ) (z : ℝ) :
    HasDerivAt (periodicShiftExp G) (periodicShiftExp G z * G) z := by
  exact hasDerivAt_exp_smul_const G z

/-- Entrywise derivative identity `d/dz (exp(z • G))_{ij} = (exp(z • G) * G)_{ij}`. -/
theorem periodicShiftExp_hasDerivAt_entry (G : Matrix m m ℝ) (z : ℝ) (i j : m) :
    HasDerivAt (fun s : ℝ ↦ periodicShiftExp G s i j) ((periodicShiftExp G z * G) i j) z := by
  open scoped Matrix.Norms.L2Operator in
  let evalCLM : Matrix m m ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact evalCLM.hasFDerivAt.comp_hasDerivAt z (periodicShiftExp_hasDerivAt G z)

/-- Equivariance of the discrete advection matrix `A = (-v) • G` with `periodicShiftExp G z`. -/
theorem advectionMatrix_commute_periodicShiftExp (G : Matrix m m ℝ) (v z : ℝ) :
    ((-v) • G) * periodicShiftExp G z = periodicShiftExp G z * ((-v) • G) := by
  open scoped Matrix.Norms.L2Operator in
  rw [periodicShiftExp_def]
  exact (((Commute.refl G).smul_left (-v)).smul_right z).exp_right.eq

end ExpShift

/-- **Complete periodic advection single-frame invariance** for `A = (-v) • G` and
`T_mat z = exp(z • G)` on `Fin m` (`3 ≤ m`, `dx ≠ 0`). -/
theorem periodicAdvection_singleFrame_invariance {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {dx : ℝ} (hdx : dx ≠ 0) (v : ℝ) {r : Type*} (U : Matrix (Fin m) r ℝ) :
    let G := periodicCenteredDiffMatrix m dx
    let A := (-v) • G
    let T_mat := periodicShiftExp G
    let dT_mat := fun z : ℝ ↦ T_mat z * G
    G ≠ 0 ∧ (∀ z : ℝ, (T_mat z)ᵀ * T_mat z = 1) ∧
      (∀ z : ℝ, open scoped Matrix.Norms.L2Operator in HasDerivAt T_mat (dT_mat z) z) ∧
      (∀ z : ℝ, A * T_mat z = T_mat z * A) ∧ (∀ z : ℝ, singleFrameMass1 T_mat U z = Uᵀ * U) ∧
      (∀ z : ℝ, singleFrameMass2 dT_mat U z = Uᵀ * Gᵀ * G * U) ∧
      (∀ z : ℝ, singleFrameCoupling T_mat dT_mat U z = Uᵀ * G * U) ∧
      (∀ z : ℝ, singleFrameSystemA1 T_mat A U z = Uᵀ * A * U) ∧
      (∀ z : ℝ, singleFrameSystemA2 T_mat dT_mat A U z = Uᵀ * Gᵀ * A * U) := by
  intro G A T_mat dT_mat
  have horth := periodicShiftExp_transpose_mul_self (periodicCenteredDiffMatrix_transpose m dx)
  have hdT : ∀ z : ℝ, dT_mat z = T_mat z * G := fun _ ↦ rfl
  have heq := advectionMatrix_commute_periodicShiftExp G v
  exact ⟨periodicCenteredDiffMatrix_ne_zero hm hdx, horth, periodicShiftExp_hasDerivAt G, heq,
    singleFrameMass1_eq horth U, singleFrameMass2_eq horth hdT U,
    singleFrameCoupling_eq horth hdT U, singleFrameSystemA1_eq horth heq U,
    singleFrameSystemA2_eq horth hdT heq U⟩

end PeriodicAdvectionInstantiation

/-! ### 2. Precomputation and piecewise-linear interpolation on uniform shift grids -/

section ShiftGridInterpolation

/-- Uniform step size `Δz = (z_max - z_min) / (n_samples - 1)` for `n_samples` shift samples. -/
noncomputable def shiftSampleStep (z_min z_max : ℝ) (n_samples : ℕ) : ℝ :=
  (z_max - z_min) / ((n_samples - 1 : ℕ) : ℝ)

theorem shiftSampleStep_def (z_min z_max : ℝ) (n_samples : ℕ) :
    shiftSampleStep z_min z_max n_samples = (z_max - z_min) / ((n_samples - 1 : ℕ) : ℝ) := by
  rfl

/-- Positivity of `shiftSampleStep` when `z_min < z_max` and `2 ≤ n_samples`. -/
theorem shiftSampleStep_pos {z_min z_max : ℝ} (hz : z_min < z_max) {n_samples : ℕ}
    (hn : 2 ≤ n_samples) : 0 < shiftSampleStep z_min z_max n_samples := by
  exact div_pos (sub_pos.mpr hz) (Nat.cast_pos.mpr (by omega))

/-- `j`-th uniform shift sample node `z_j = z_min + j * Δz` on `[z_min, z_max]`. -/
noncomputable def shiftSampleNode (z_min z_max : ℝ) (n_samples : ℕ) (j : ℕ) : ℝ :=
  z_min + (j : ℝ) * shiftSampleStep z_min z_max n_samples

theorem shiftSampleNode_def (z_min z_max : ℝ) (n_samples : ℕ) (j : ℕ) :
    shiftSampleNode z_min z_max n_samples j =
      z_min + (j : ℝ) * shiftSampleStep z_min z_max n_samples := by rfl

@[simp, grind =]
theorem shiftSampleNode_zero (z_min z_max : ℝ) (n_samples : ℕ) :
    shiftSampleNode z_min z_max n_samples 0 = z_min := by
  rw [shiftSampleNode_def, Nat.cast_zero, zero_mul, add_zero]

/-- The final shift sample node `j = n_samples - 1` hits `z_max` when `2 ≤ n_samples`. -/
theorem shiftSampleNode_last (z_min z_max : ℝ) {n_samples : ℕ} (hn : 2 ≤ n_samples) :
    shiftSampleNode z_min z_max n_samples (n_samples - 1) = z_max := by
  have hne : ((n_samples - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [shiftSampleNode_def, shiftSampleStep_def, mul_div_cancel₀ _ hne]; ring

/-- Adjacent sample nodes differ by `shiftSampleStep z_min z_max n_samples`. -/
theorem shiftSampleNode_succ_sub (z_min z_max : ℝ) (n_samples j : ℕ) :
    shiftSampleNode z_min z_max n_samples (j + 1) - shiftSampleNode z_min z_max n_samples j =
      shiftSampleStep z_min z_max n_samples := by
  simp only [shiftSampleNode_def, Nat.cast_add, Nat.cast_one]; ring

/-- Every node `j < n_samples` lies in `[z_min, z_max]` when `z_min ≤ z_max` and `2 ≤ n_samples`. -/
theorem shiftSampleNode_mem_Icc {z_min z_max : ℝ} (hz : z_min ≤ z_max) {n_samples : ℕ}
    (hn : 2 ≤ n_samples) {j : ℕ} (hj : j < n_samples) :
    shiftSampleNode z_min z_max n_samples j ∈ Set.Icc z_min z_max := by
  have hstep : 0 ≤ shiftSampleStep z_min z_max n_samples :=
    div_nonneg (sub_nonneg.mpr hz) (Nat.cast_nonneg _)
  refine ⟨by rw [shiftSampleNode_def]; linarith [mul_nonneg (Nat.cast_nonneg j) hstep], ?_⟩
  have hle : (j : ℝ) ≤ ((n_samples - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt hj
  calc shiftSampleNode z_min z_max n_samples j
      = z_min + (j : ℝ) * shiftSampleStep z_min z_max n_samples := rfl
    _ ≤ z_min + ((n_samples - 1 : ℕ) : ℝ) * shiftSampleStep z_min z_max n_samples := by gcongr
    _ = z_max := shiftSampleNode_last z_min z_max hn

/-- Cell index `j ≤ n_samples - 2` locating `z ∈ [z_min, z_max]` within `[z_j, z_{j+1}]`. -/
noncomputable def shiftSampleCellIndex (z_min z_max : ℝ) (n_samples : ℕ) (z : ℝ) : ℕ :=
  min (n_samples - 2) (Nat.floor ((z - z_min) / shiftSampleStep z_min z_max n_samples))

theorem shiftSampleCellIndex_def (z_min z_max : ℝ) (n_samples : ℕ) (z : ℝ) :
    shiftSampleCellIndex z_min z_max n_samples z =
      min (n_samples - 2) (Nat.floor ((z - z_min) / shiftSampleStep z_min z_max n_samples)) := by
  rfl

private lemma shiftSampleCellIndex_add_one_lt {z_min z_max : ℝ} {n_samples : ℕ}
    (hn : 2 ≤ n_samples) (z : ℝ) :
    shiftSampleCellIndex z_min z_max n_samples z + 1 < n_samples := by
  have hle : shiftSampleCellIndex z_min z_max n_samples z ≤ n_samples - 2 := min_le_left _ _
  omega

/-- Every `z ∈ [z_min, z_max]` belongs to its bracketing cell `[z_j, z_{j+1}]`. -/
theorem mem_Icc_shiftSampleNode_cell {z_min z_max : ℝ} (hz : z_min < z_max) {n_samples : ℕ}
    (hn : 2 ≤ n_samples) {z : ℝ} (hmem : z ∈ Set.Icc z_min z_max) :
    z ∈ Set.Icc
      (shiftSampleNode z_min z_max n_samples (shiftSampleCellIndex z_min z_max n_samples z))
      (shiftSampleNode z_min z_max n_samples
        (shiftSampleCellIndex z_min z_max n_samples z + 1)) := by
  set Δz := shiftSampleStep z_min z_max n_samples
  have hΔz : 0 < Δz := shiftSampleStep_pos hz hn
  set q : ℝ := (z - z_min) / Δz
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hmem.1) hΔz.le
  have hlast : z_max - z_min = ((n_samples - 1 : ℕ) : ℝ) * Δz := by
    have hne : ((n_samples - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [Δz, shiftSampleStep]; field_simp [hne]
  have hq_max : q ≤ ((n_samples - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hΔz, ← hlast]; linarith [hmem.2]
  rw [shiftSampleCellIndex_def]
  by_cases hlt : Nat.floor q ≤ n_samples - 2
  · rw [min_eq_right hlt, shiftSampleNode_def, shiftSampleNode_def]
    refine ⟨by linarith [(le_div_iff₀ hΔz).mp (Nat.floor_le hq0)], ?_⟩
    have hmul := (div_lt_iff₀ hΔz).mp (Nat.lt_floor_add_one q); push_cast; linarith
  · push Not at hlt
    have hq_eq : q = ((n_samples - 1 : ℕ) : ℝ) :=
      le_antisymm hq_max ((Nat.le_floor_iff hq0).mp (by omega))
    have hz_eq : z = z_max := by linarith [(div_eq_iff hΔz.ne').mp hq_eq]
    rw [min_eq_left (by omega : n_samples - 2 ≤ Nat.floor q),
      show n_samples - 2 + 1 = n_samples - 1 by omega,
      shiftSampleNode_last z_min z_max hn, hz_eq, shiftSampleNode_def]
    refine ⟨?_, le_rfl⟩
    have hle : ((n_samples - 2 : ℕ) : ℝ) ≤ ((n_samples - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n_samples - 2 ≤ n_samples - 1)
    calc z_min + ((n_samples - 2 : ℕ) : ℝ) * Δz ≤ z_min + ((n_samples - 1 : ℕ) : ℝ) * Δz := by
          gcongr
      _ = z_max := by linarith [hlast]

section MatrixInterp
variable {p q : Type*}

/-- Affine interpolation between matrices `M₀` at `z₀` and `M₁` at `z₁`. -/
noncomputable def linearMatrixInterpSegment (M₀ M₁ : Matrix p q ℝ) (z₀ z₁ z : ℝ) : Matrix p q ℝ :=
  ((z₁ - z) / (z₁ - z₀)) • M₀ + ((z - z₀) / (z₁ - z₀)) • M₁

theorem linearMatrixInterpSegment_def (M₀ M₁ : Matrix p q ℝ) (z₀ z₁ z : ℝ) :
    linearMatrixInterpSegment M₀ M₁ z₀ z₁ z =
      ((z₁ - z) / (z₁ - z₀)) • M₀ + ((z - z₀) / (z₁ - z₀)) • M₁ := by rfl

theorem linearMatrixInterpSegment_apply (M₀ M₁ : Matrix p q ℝ) (z₀ z₁ z : ℝ) (a : p) (b : q) :
    linearMatrixInterpSegment M₀ M₁ z₀ z₁ z a b =
      ((z₁ - z) / (z₁ - z₀)) * M₀ a b + ((z - z₀) / (z₁ - z₀)) * M₁ a b := by rfl

/-- Piecewise-linear interpolation of `M : ℝ → Matrix p q ℝ` on `n_samples` uniform nodes. -/
noncomputable def piecewiseLinearMatrixInterp (M : ℝ → Matrix p q ℝ) (z_min z_max : ℝ)
    (n_samples : ℕ) (z : ℝ) : Matrix p q ℝ :=
  let j := shiftSampleCellIndex z_min z_max n_samples z
  let z₀ := shiftSampleNode z_min z_max n_samples j
  let z₁ := shiftSampleNode z_min z_max n_samples (j + 1)
  linearMatrixInterpSegment (M z₀) (M z₁) z₀ z₁ z

theorem piecewiseLinearMatrixInterp_def (M : ℝ → Matrix p q ℝ) (z_min z_max : ℝ)
    (n_samples : ℕ) (z : ℝ) :
    piecewiseLinearMatrixInterp M z_min z_max n_samples z =
      let j := shiftSampleCellIndex z_min z_max n_samples z
      let z₀ := shiftSampleNode z_min z_max n_samples j
      let z₁ := shiftSampleNode z_min z_max n_samples (j + 1)
      linearMatrixInterpSegment (M z₀) (M z₁) z₀ z₁ z := by rfl

/-- Exact node interpolation at every uniform sample node `z_k` (`k < n_samples`). -/
theorem piecewiseLinearMatrixInterp_at_node (M : ℝ → Matrix p q ℝ)
    {z_min z_max : ℝ} (hz : z_min < z_max) {n_samples : ℕ} (hn : 2 ≤ n_samples)
    {k : ℕ} (hk : k < n_samples) :
    piecewiseLinearMatrixInterp M z_min z_max n_samples
        (shiftSampleNode z_min z_max n_samples k) =
      M (shiftSampleNode z_min z_max n_samples k) := by
  have hΔz : 0 < shiftSampleStep z_min z_max n_samples := shiftSampleStep_pos hz hn
  have hq : (shiftSampleNode z_min z_max n_samples k - z_min) /
      shiftSampleStep z_min z_max n_samples = (k : ℝ) := by
    rw [shiftSampleNode_def, add_sub_cancel_left, mul_div_cancel_right₀ _ hΔz.ne']
  rw [piecewiseLinearMatrixInterp_def]; dsimp only
  rw [shiftSampleCellIndex_def, hq, Nat.floor_natCast]
  by_cases hkn : k ≤ n_samples - 2
  · rw [min_eq_right hkn, linearMatrixInterpSegment_def,
      shiftSampleNode_succ_sub z_min z_max n_samples k, sub_self, zero_div, zero_smul, add_zero,
      div_self hΔz.ne', one_smul]
  · have hsucc : n_samples - 2 + 1 = k := by omega
    rw [min_eq_left (by omega : n_samples - 2 ≤ k), hsucc, linearMatrixInterpSegment_def]
    have hdiff : shiftSampleNode z_min z_max n_samples k -
        shiftSampleNode z_min z_max n_samples (n_samples - 2) =
        shiftSampleStep z_min z_max n_samples := by
      simpa only [hsucc] using shiftSampleNode_succ_sub z_min z_max n_samples (n_samples - 2)
    rw [hdiff, sub_self, zero_div, zero_smul, zero_add, div_self hΔz.ne', one_smul]

/-- Exact affine reproduction: `piecewiseLinearMatrixInterp (fun s ↦ M₀ + s • M₁) ... z =
M₀ + z • M₁` whenever `z_min < z_max` and `2 ≤ n_samples`. -/
theorem piecewiseLinearMatrixInterp_affine (M₀ M₁ : Matrix p q ℝ) {z_min z_max : ℝ}
    (hz : z_min < z_max) {n_samples : ℕ} (hn : 2 ≤ n_samples) (z : ℝ) :
    piecewiseLinearMatrixInterp (fun s ↦ M₀ + s • M₁) z_min z_max n_samples z =
      M₀ + z • M₁ := by
  have hΔz := (shiftSampleStep_pos hz hn).ne'
  rw [piecewiseLinearMatrixInterp_def]; dsimp only
  have hdiff := shiftSampleNode_succ_sub z_min z_max n_samples
    (shiftSampleCellIndex z_min z_max n_samples z)
  have hz1 : shiftSampleNode z_min z_max n_samples
      (shiftSampleCellIndex z_min z_max n_samples z + 1) =
      shiftSampleNode z_min z_max n_samples (shiftSampleCellIndex z_min z_max n_samples z) +
        shiftSampleStep z_min z_max n_samples := by linarith
  ext a b
  simp only [linearMatrixInterpSegment_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hdiff, hz1]; field_simp [hΔz]; ring

private lemma abs_linearInterp_sub_le_of_hasDerivAt {f f' f'' : ℝ → ℝ} {a b z L₂ : ℝ}
    (hab : a < b) (hz : z ∈ Set.Icc a b) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Ioo a b, HasDerivAt f' (f'' t) t)
    (hL₂ : ∀ t ∈ Set.Ioo a b, |f'' t| ≤ L₂) :
    |((b - z) / (b - a)) * f a + ((z - a) / (b - a)) * f b - f z| ≤
      (1 / 8) * L₂ * (b - a) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hL2_nn : 0 ≤ L₂ := by
    obtain ⟨m, hm⟩ := exists_between hab; exact (abs_nonneg _).trans (hL₂ m hm)
  rcases eq_or_lt_of_le hz.1 with rfl | haz
  · rw [sub_self, zero_div, zero_mul, add_zero, div_self hba.ne', one_mul, sub_self, abs_zero]
    positivity
  rcases eq_or_lt_of_le hz.2 with rfl | hzb
  · rw [sub_self, zero_div, zero_mul, zero_add, div_self hba.ne', one_mul, sub_self, abs_zero]
    positivity
  set ℓ : ℝ → ℝ := fun t ↦ ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b
  set ℓ' : ℝ := (f b - f a) / (b - a)
  have hℓ (t : ℝ) : HasDerivAt ℓ ℓ' t :=
    ((((((hasDerivAt_id t).const_sub b).div_const (b - a)).mul_const (f a)).add
      ((((hasDerivAt_id t).sub_const a).div_const (b - a)).mul_const (f b))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [ℓ']; ring)
  have hdenom : 0 < (z - a) * (b - z) := mul_pos (sub_pos.mpr haz) (sub_pos.mpr hzb)
  set c : ℝ := (f z - ℓ z) / ((z - a) * (b - z))
  set φ : ℝ → ℝ := fun t ↦ (f t - ℓ t) - c * ((t - a) * (b - t))
  set φ' : ℝ → ℝ := fun t ↦ (f' t - ℓ') - c * ((a + b) - 2 * t)
  have hφ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ (s - a) * (b - s)) (a + b - 2 * t) t :=
      (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).const_sub b)).congr_deriv
        (by dsimp only [id_eq]; ring)
    exact ((hf t ht).sub (hℓ t)).sub (hp.const_mul c)
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφa : φ a = 0 := by dsimp [φ, ℓ]; field_simp [hba.ne']; ring
  have hφz : φ z = 0 := by dsimp [φ, c]; field_simp [hdenom.ne']; ring
  have hφb : φ b = 0 := by dsimp [φ, ℓ]; field_simp [hba.ne']; ring
  obtain ⟨ξ₁, hξ₁, hφ'₁⟩ := exists_hasDerivAt_eq_zero haz
    (hφ_cont.mono (Set.Icc_subset_Icc_right hzb.le)) (hφa.trans hφz.symm)
    fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le.trans hzb.le⟩
  obtain ⟨ξ₂, hξ₂, hφ'₂⟩ := exists_hasDerivAt_eq_zero hzb
    (hφ_cont.mono (Set.Icc_subset_Icc_left haz.le)) (hφz.trans hφb.symm)
    fun t ht ↦ hφ_deriv t ⟨haz.le.trans ht.1.le, ht.2.le⟩
  have hξ_sub : Set.Icc ξ₁ ξ₂ ⊆ Set.Ioo a b :=
    fun t ht ↦ ⟨hξ₁.1.trans_le ht.1, ht.2.trans_lt hξ₂.2⟩
  have hφ''_deriv : ∀ t ∈ Set.Icc ξ₁ ξ₂, HasDerivAt φ' (f'' t + 2 * c) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * ((a + b) - 2 * s)) (-2 * c) t :=
      (((hasDerivAt_const t (a + b)).sub ((hasDerivAt_id t).const_mul 2)).const_mul c).congr_deriv
        (by ring)
    exact (((hf' t (hξ_sub ht)).sub (hasDerivAt_const t ℓ')).sub hlin).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hφ''⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1)
    (fun t ht ↦ (hφ''_deriv t ht).continuousAt.continuousWithinAt) (hφ'₁.trans hφ'₂.symm)
    fun t ht ↦ hφ''_deriv t ⟨ht.1.le, ht.2.le⟩
  have hc_eq : c = -(1 / 2) * f'' ξ := by linarith
  have hcz : f z - ℓ z = c * ((z - a) * (b - z)) := by dsimp [c]; field_simp [hdenom.ne']
  have hdiff_eq : ℓ z - f z = (1 / 2) * f'' ξ * ((z - a) * (b - z)) := by
    linarith [hcz, show c * ((z - a) * (b - z)) = -(1 / 2) * f'' ξ * ((z - a) * (b - z)) by
      rw [hc_eq]]
  have hquad : (z - a) * (b - z) ≤ (1 / 4) * (b - a) ^ 2 := by
    nlinarith [sq_nonneg ((z - a) - (b - z))]
  calc |((b - z) / (b - a)) * f a + ((z - a) / (b - a)) * f b - f z|
      = |(1 / 2) * f'' ξ * ((z - a) * (b - z))| := by rw [← hdiff_eq]
    _ = (1 / 2) * |f'' ξ| * ((z - a) * (b - z)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hdenom]
    _ ≤ (1 / 2) * L₂ * ((1 / 4) * (b - a) ^ 2) := by
        gcongr; exact hL₂ ξ (hξ_sub ⟨hξ.1.le, hξ.2.le⟩)
    _ = (1 / 8) * L₂ * (b - a) ^ 2 := by ring

/-- **Entrywise `O(Δz²)` error bound for piecewise-linear shift-matrix interpolation**. -/
theorem abs_piecewiseLinearMatrixInterp_sub_le (M M' M'' : ℝ → Matrix p q ℝ)
    {z_min z_max L₂ : ℝ} (hz : z_min < z_max) {n_samples : ℕ} (hn : 2 ≤ n_samples)
    (a : p) (b : q) (hM : ∀ t ∈ Set.Icc z_min z_max, HasDerivAt (fun s ↦ M s a b) (M' t a b) t)
    (hM' : ∀ t ∈ Set.Ioo z_min z_max, HasDerivAt (fun s ↦ M' s a b) (M'' t a b) t)
    (hL₂ : ∀ t ∈ Set.Ioo z_min z_max, |M'' t a b| ≤ L₂) {z : ℝ} (hmem : z ∈ Set.Icc z_min z_max) :
    |piecewiseLinearMatrixInterp M z_min z_max n_samples z a b - M z a b| ≤
      (1 / 8) * L₂ * (shiftSampleStep z_min z_max n_samples) ^ 2 := by
  have hcell := mem_Icc_shiftSampleNode_cell hz hn hmem
  have hdiff := shiftSampleNode_succ_sub z_min z_max n_samples
    (shiftSampleCellIndex z_min z_max n_samples z)
  have hz₀₁ :
      shiftSampleNode z_min z_max n_samples (shiftSampleCellIndex z_min z_max n_samples z) <
        shiftSampleNode z_min z_max n_samples
          (shiftSampleCellIndex z_min z_max n_samples z + 1) := by
    rw [← sub_pos, hdiff]; exact shiftSampleStep_pos hz hn
  have hj_lt := shiftSampleCellIndex_add_one_lt (z_min := z_min) (z_max := z_max) hn z
  have hz₀_mem := shiftSampleNode_mem_Icc hz.le hn (Nat.lt_of_succ_lt hj_lt)
  have hz₁_mem := shiftSampleNode_mem_Icc hz.le hn hj_lt
  have hsub_Icc := Set.Icc_subset_Icc hz₀_mem.1 hz₁_mem.2
  have hsub_Ioo : Set.Ioo _ _ ⊆ Set.Ioo z_min z_max :=
    fun _ ht ↦ ⟨hz₀_mem.1.trans_lt ht.1, ht.2.trans_le hz₁_mem.2⟩
  rw [piecewiseLinearMatrixInterp_def]; dsimp only; rw [linearMatrixInterpSegment_apply]
  simpa only [hdiff] using abs_linearInterp_sub_le_of_hasDerivAt hz₀₁ hcell
    (fun t ht ↦ hM t (hsub_Icc ht)) (fun t ht ↦ hM' t (hsub_Ioo ht))
    (fun t ht ↦ hL₂ t (hsub_Ioo ht))

/-- `ContDiff ℝ 2` corollary of the `O(Δz²)` piecewise-linear matrix interpolation error bound. -/
theorem abs_piecewiseLinearMatrixInterp_sub_le_of_contDiffOn (M : ℝ → Matrix p q ℝ)
    {z_min z_max L₂ : ℝ} (hz : z_min < z_max) {n_samples : ℕ} (hn : 2 ≤ n_samples)
    (a : p) (b : q) (hcont : ContDiff ℝ 2 (fun s ↦ M s a b))
    (hL₂ : ∀ t ∈ Set.Ioo z_min z_max, |iteratedDeriv 2 (fun s ↦ M s a b) t| ≤ L₂)
    {z : ℝ} (hmem : z ∈ Set.Icc z_min z_max) :
    |piecewiseLinearMatrixInterp M z_min z_max n_samples z a b - M z a b| ≤
      (1 / 8) * L₂ * (shiftSampleStep z_min z_max n_samples) ^ 2 := by
  let M' : ℝ → Matrix p q ℝ := fun s _ _ ↦ iteratedDeriv 1 (fun t ↦ M t a b) s
  let M'' : ℝ → Matrix p q ℝ := fun s _ _ ↦ iteratedDeriv 2 (fun t ↦ M t a b) s
  have h1 : ∀ t ∈ Set.Icc z_min z_max, HasDerivAt (fun s ↦ M s a b) (M' t a b) t := fun t _ ↦ by
    simpa only [M', iteratedDeriv_one] using (hcont.differentiable (by norm_num) t).hasDerivAt
  have h2 : ∀ t ∈ Set.Ioo z_min z_max, HasDerivAt (fun s ↦ M' s a b) (M'' t a b) t := fun t _ ↦ by
    have hd := hcont.differentiable_iteratedDeriv 1 (by norm_num)
    simpa only [M', M'', iteratedDeriv_succ] using (hd t).hasDerivAt
  exact abs_piecewiseLinearMatrixInterp_sub_le M M' M'' hz hn a b h1 h2 hL₂ hmem

end MatrixInterp

end ShiftGridInterpolation

/-! ### 3. Surrogate two-way backtracking line search, stopping criteria, and CFL parameters -/

section ControlLineSearch

/-- Steepest-descent control update `u^{i+1} = u^i - ω^i • g`. -/
def controlGradUpdate {U : Type*} [Sub U] [SMul ℝ U] (u g : U) (ω : ℝ) : U := u - ω • g

theorem controlGradUpdate_def {U : Type*} [Sub U] [SMul ℝ U] (u g : U) (ω : ℝ) :
    controlGradUpdate u g ω = u - ω • g := by rfl

theorem controlGradUpdate_apply {T : Type*} (u g : T → ℝ) (ω : ℝ) (t : T) :
    controlGradUpdate u g ω t = u t - ω * g t := by rfl

@[simp, grind =]
theorem controlGradUpdate_zero {U : Type*} [AddCommGroup U] [Module ℝ U] (u g : U) :
    controlGradUpdate u g 0 = u := by rw [controlGradUpdate_def, zero_smul, sub_zero]

/-- Relative gradient stopping criterion for the outer optimal-control loop. -/
def shouldTerminateControlLoop (i n_iter : ℕ) (g_i_norm g_1_norm δ : ℝ) : Prop :=
  n_iter ≤ i ∨ (0 < g_1_norm ∧ g_i_norm / g_1_norm < δ)

theorem shouldTerminateControlLoop_def (i n_iter : ℕ) (g_i_norm g_1_norm δ : ℝ) :
    shouldTerminateControlLoop i n_iter g_i_norm g_1_norm δ =
      (n_iter ≤ i ∨ (0 < g_1_norm ∧ g_i_norm / g_1_norm < δ)) := by rfl

/-- Logical equivalence unfolding `shouldTerminateControlLoop`. -/
theorem shouldTerminateControlLoop_iff (i n_iter : ℕ) (g_i_norm g_1_norm δ : ℝ) :
    shouldTerminateControlLoop i n_iter g_i_norm g_1_norm δ ↔
      n_iter ≤ i ∨ (0 < g_1_norm ∧ g_i_norm / g_1_norm < δ) := by exact Iff.rfl

/-- Finite-horizon termination at `i = n_iter`. -/
theorem shouldTerminateControlLoop_self (n_iter : ℕ) (g_i_norm g_1_norm δ : ℝ) :
    shouldTerminateControlLoop n_iter n_iter g_i_norm g_1_norm δ := by exact Or.inl le_rfl

/-- Monotonicity of `shouldTerminateControlLoop` in the relative tolerance `δ`. -/
theorem shouldTerminateControlLoop_mono_tol {i n_iter : ℕ} {g_i_norm g_1_norm δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (h : shouldTerminateControlLoop i n_iter g_i_norm g_1_norm δ₁) :
    shouldTerminateControlLoop i n_iter g_i_norm g_1_norm δ₂ := by
  exact h.elim Or.inl fun ⟨hg, hratio⟩ ↦ Or.inr ⟨hg, hratio.trans_le hδ⟩

/-- Product-form stopping criterion when `i < n_iter` and `0 < g_1_norm`. -/
theorem shouldTerminateControlLoop_iff_mul_of_lt {i n_iter : ℕ} (hi : i < n_iter)
    {g_i_norm g_1_norm δ : ℝ} (hg : 0 < g_1_norm) :
    shouldTerminateControlLoop i n_iter g_i_norm g_1_norm δ ↔ g_i_norm < δ * g_1_norm := by
  rw [shouldTerminateControlLoop_iff, or_iff_right (not_le_of_gt hi), and_iff_right hg,
    div_lt_iff₀ hg]

/-- Backward contraction iterate `ω_k = β ^ k * ω_prev` in two-way backtracking. -/
noncomputable def twoWayBacktrackShrinkStep (β ω_prev : ℝ) (k : ℕ) : ℝ := β ^ k * ω_prev

theorem twoWayBacktrackShrinkStep_def (β ω_prev : ℝ) (k : ℕ) :
    twoWayBacktrackShrinkStep β ω_prev k = β ^ k * ω_prev := by rfl

@[simp, grind =]
theorem twoWayBacktrackShrinkStep_zero (β ω_prev : ℝ) :
    twoWayBacktrackShrinkStep β ω_prev 0 = ω_prev := by
  rw [twoWayBacktrackShrinkStep_def, pow_zero, one_mul]

/-- Forward expansion iterate `ω_k = (β⁻¹) ^ k * ω_prev` in two-way backtracking. -/
noncomputable def twoWayBacktrackExpandStep (β ω_prev : ℝ) (k : ℕ) : ℝ := (β⁻¹) ^ k * ω_prev

theorem twoWayBacktrackExpandStep_def (β ω_prev : ℝ) (k : ℕ) :
    twoWayBacktrackExpandStep β ω_prev k = (β⁻¹) ^ k * ω_prev := by rfl

@[simp, grind =]
theorem twoWayBacktrackExpandStep_zero (β ω_prev : ℝ) :
    twoWayBacktrackExpandStep β ω_prev 0 = ω_prev := by
  rw [twoWayBacktrackExpandStep_def, pow_zero, one_mul]

section ArmijoSurrogate

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Armijo sufficient-decrease acceptance condition for a surrogate cost functional `J_surr`. -/
def surrogateArmijoAccept (J_surr : U → ℝ) (u g : U) (c₁ ω : ℝ) : Prop :=
  0 < ω ∧ J_surr (controlGradUpdate u g ω) ≤ J_surr u - c₁ * ω * ‖g‖ ^ 2

theorem surrogateArmijoAccept_def (J_surr : U → ℝ) (u g : U) (c₁ ω : ℝ) :
    surrogateArmijoAccept J_surr u g c₁ ω =
      (0 < ω ∧ J_surr (controlGradUpdate u g ω) ≤ J_surr u - c₁ * ω * ‖g‖ ^ 2) := by rfl

/-- Logical equivalence unfolding `surrogateArmijoAccept`. -/
theorem surrogateArmijoAccept_iff (J_surr : U → ℝ) (u g : U) (c₁ ω : ℝ) :
    surrogateArmijoAccept J_surr u g c₁ ω ↔
      0 < ω ∧ J_surr (controlGradUpdate u g ω) ≤ J_surr u - c₁ * ω * ‖g‖ ^ 2 := by
  exact Iff.rfl

/-- Strict cost decrease for `surrogateArmijoAccept` whenever `0 < c₁` and `g ≠ 0`. -/
theorem surrogateArmijoAccept_lt_cost {J_surr : U → ℝ} {u g : U} {c₁ ω : ℝ}
    (h : surrogateArmijoAccept J_surr u g c₁ ω) (hc₁ : 0 < c₁) (hg : g ≠ 0) :
    J_surr (controlGradUpdate u g ω) < J_surr u := by
  have hdec : 0 < c₁ * ω * ‖g‖ ^ 2 :=
    mul_pos (mul_pos hc₁ h.1) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  linarith [h.2]

/-- Exact equivalence between `surrogateArmijoAccept` and `Optimization.SatisfiesArmijo`. -/
theorem surrogateArmijoAccept_iff_satisfiesArmijo {J_surr : U → ℝ} {u g : U} {c₁ ω : ℝ}
    (hderiv : HasDerivAt (fun t : ℝ ↦ J_surr (controlGradUpdate u g t)) (-(‖g‖ ^ 2)) 0) :
    surrogateArmijoAccept J_surr u g c₁ ω ↔
      Optimization.SatisfiesArmijo (fun t : ℝ ↦ J_surr (controlGradUpdate u g t)) c₁ ω := by
  rw [surrogateArmijoAccept_iff, Optimization.satisfiesArmijo_iff_of_hasDerivAt hderiv,
    controlGradUpdate_zero]
  ring_nf

private lemma hasDerivAt_armijoExcess {J : U → ℝ} {u g : U} {c₁ d₀ : ℝ}
    (hderiv : HasDerivAt (fun t : ℝ ↦ J (controlGradUpdate u g t)) d₀ 0) :
    HasDerivAt (fun t : ℝ ↦ J (controlGradUpdate u g t) - (J u - c₁ * t * ‖g‖ ^ 2))
      (d₀ + c₁ * ‖g‖ ^ 2) 0 := by
  have hm : HasDerivAt (fun t : ℝ ↦ J u - c₁ * t * ‖g‖ ^ 2) (-(c₁ * ‖g‖ ^ 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ J u - (c₁ * ‖g‖ ^ 2) * t) (0 - c₁ * ‖g‖ ^ 2 * 1) 0 :=
      (hasDerivAt_const 0 (J u)).sub ((hasDerivAt_id (0 : ℝ)).const_mul (c₁ * ‖g‖ ^ 2))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)
  exact (hderiv.sub hm).congr_deriv (by ring)

/-- **Finite termination of Armijo backtracking**: finitely many contraction steps produce an
accepted step satisfying both `surrogateArmijoAccept` and `Optimization.SatisfiesArmijo`. -/
theorem surrogateArmijoAccept_exists_shrink {J : U → ℝ} {u g : U} (hg : g ≠ 0)
    {c₁ β ω₀ : ℝ} (hc₁ : c₁ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hω₀ : 0 < ω₀)
    (hderiv : HasDerivAt (fun t : ℝ ↦ J (controlGradUpdate u g t)) (-(‖g‖ ^ 2)) 0) :
    ∃ k : ℕ,
      surrogateArmijoAccept J u g c₁ (twoWayBacktrackShrinkStep β ω₀ k) ∧
        Optimization.SatisfiesArmijo (fun t : ℝ ↦ J (controlGradUpdate u g t)) c₁
          (twoWayBacktrackShrinkStep β ω₀ k) := by
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hneg : -(‖g‖ ^ 2) + c₁ * ‖g‖ ^ 2 < 0 := by nlinarith [sub_pos.mpr hc₁]
  have h0 : J (controlGradUpdate u g 0) - (J u - c₁ * 0 * ‖g‖ ^ 2) = 0 := by simp
  have hev := (hasDerivAt_armijoExcess (c₁ := c₁) hderiv).tendsto_slope_zero_right.eventually
    (gt_mem_nhds hneg)
  simp only [h0, zero_add, sub_zero, smul_eq_mul] at hev
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨δ, hδ_pos, hsub⟩
  have htend : Tendsto (fun k : ℕ ↦ β ^ k * ω₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const ω₀
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  have hpos : 0 < twoWayBacktrackShrinkStep β ω₀ k := mul_pos (pow_pos hβ0 k) hω₀
  have hle : J (controlGradUpdate u g (twoWayBacktrackShrinkStep β ω₀ k)) -
      (J u - c₁ * twoWayBacktrackShrinkStep β ω₀ k * ‖g‖ ^ 2) ≤ 0 := by
    rcases mul_neg_iff.mp (hsub ⟨hpos, hk⟩) with ⟨_, hlt⟩ | ⟨hneg_inv, _⟩
    · exact hlt.le
    · linarith [inv_pos.mpr hpos]
  have hacc : surrogateArmijoAccept J u g c₁ (twoWayBacktrackShrinkStep β ω₀ k) :=
    ⟨hpos, sub_nonpos.mp hle⟩
  exact ⟨k, hacc, (surrogateArmijoAccept_iff_satisfiesArmijo hderiv).mp hacc⟩

/-- **Finite termination of two-way forward expansion**: when `t ↦ J (u - t • g)` is bounded
below on `[0, ∞)`, expanding steps `(β⁻¹) ^ k * ω₀` eventually fail Armijo. -/
theorem twoWayBacktrackExpandStep_eventually_fails {J : U → ℝ} {u g : U} (hg : g ≠ 0)
    {c₁ β ω₀ : ℝ} (hc₁ : 0 < c₁) (hβ0 : 0 < β) (hβ1 : β < 1) (hω₀ : 0 < ω₀)
    (hbdd : BddBelow ((fun t : ℝ ↦ J (controlGradUpdate u g t)) '' Set.Ici 0)) :
    ∃ k : ℕ, ¬ surrogateArmijoAccept J u g c₁ (twoWayBacktrackExpandStep β ω₀ k) := by
  rcases hbdd with ⟨M, hM⟩
  have htend : Tendsto (twoWayBacktrackExpandStep β ω₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hβ0).mpr hβ1)).atTop_mul_const hω₀
  have hcoef : 0 < c₁ * ‖g‖ ^ 2 := mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr hg))
  let B : ℝ := (J u - M) / (c₁ * ‖g‖ ^ 2) + 1
  obtain ⟨k, hk⟩ := (htend.eventually_ge_atTop B).exists
  refine ⟨k, fun hacc ↦ ?_⟩
  have hMk : M ≤ J (controlGradUpdate u g (twoWayBacktrackExpandStep β ω₀ k)) :=
    hM ⟨twoWayBacktrackExpandStep β ω₀ k, hacc.1.le, rfl⟩
  have hmul : (c₁ * ‖g‖ ^ 2) * B ≤ c₁ * twoWayBacktrackExpandStep β ω₀ k * ‖g‖ ^ 2 := by
    calc (c₁ * ‖g‖ ^ 2) * B ≤ (c₁ * ‖g‖ ^ 2) * twoWayBacktrackExpandStep β ω₀ k :=
          mul_le_mul_of_nonneg_left hk hcoef.le
      _ = c₁ * twoWayBacktrackExpandStep β ω₀ k * ‖g‖ ^ 2 := by ring
  have hcalc : (c₁ * ‖g‖ ^ 2) * B = J u - M + c₁ * ‖g‖ ^ 2 := by
    dsimp [B]; field_simp [hcoef.ne']
  linarith [hacc.2, hMk, hmul, hcalc]

/-- Maximal accepted forward-expansion iterate when warm-started `ω₀` already satisfies Armijo. -/
theorem twoWayBacktrackExpandStep_last_accepted {J : U → ℝ} {u g : U} (hg : g ≠ 0)
    {c₁ β ω₀ : ℝ} (hc₁ : 0 < c₁) (hβ0 : 0 < β) (hβ1 : β < 1) (hω₀ : 0 < ω₀)
    (hbdd : BddBelow ((fun t : ℝ ↦ J (controlGradUpdate u g t)) '' Set.Ici 0))
    (hstart : surrogateArmijoAccept J u g c₁ ω₀) :
    ∃ k : ℕ,
      surrogateArmijoAccept J u g c₁ (twoWayBacktrackExpandStep β ω₀ k) ∧
        ¬ surrogateArmijoAccept J u g c₁ (twoWayBacktrackExpandStep β ω₀ (k + 1)) := by
  classical
  have hex := twoWayBacktrackExpandStep_eventually_fails hg hc₁ hβ0 hβ1 hω₀ hbdd
  set kfail := Nat.find hex
  have hfail : ¬ surrogateArmijoAccept J u g c₁ (twoWayBacktrackExpandStep β ω₀ kfail) :=
    Nat.find_spec hex
  have hkpos : 0 < kfail := by
    by_contra hk0
    have h0 : kfail = 0 := Nat.eq_zero_of_not_pos hk0
    rw [h0, twoWayBacktrackExpandStep_zero] at hfail; exact hfail hstart
  refine ⟨kfail - 1, not_not.mp (Nat.find_min hex (Nat.sub_lt hkpos zero_lt_one)), ?_⟩
  simpa only [show kfail - 1 + 1 = kfail by omega] using hfail

/-- Quantitative FOM descent transfer from a surrogate Armijo step. -/
theorem fom_cost_le_of_surrogateArmijoAccept {J_FOM J_surr : U → ℝ} {u g : U}
    {c₁ ω ε₀ ε₁ : ℝ} (hacc : surrogateArmijoAccept J_surr u g c₁ ω)
    (herr₀ : |J_FOM u - J_surr u| ≤ ε₀)
    (herr₁ : |J_FOM (controlGradUpdate u g ω) - J_surr (controlGradUpdate u g ω)| ≤ ε₁) :
    J_FOM (controlGradUpdate u g ω) ≤ J_FOM u - (c₁ * ω * ‖g‖ ^ 2 - (ε₀ + ε₁)) := by
  linarith [(abs_le.mp herr₀).1, (abs_le.mp herr₁).2, hacc.2]

/-- Strict FOM descent transfer when `c₁ * ω * ‖g‖ ^ 2` exceeds the surrogate error `ε₀ + ε₁`. -/
theorem fom_cost_lt_of_surrogateArmijoAccept {J_FOM J_surr : U → ℝ} {u g : U}
    {c₁ ω ε₀ ε₁ : ℝ} (hacc : surrogateArmijoAccept J_surr u g c₁ ω)
    (herr₀ : |J_FOM u - J_surr u| ≤ ε₀)
    (herr₁ : |J_FOM (controlGradUpdate u g ω) - J_surr (controlGradUpdate u g ω)| ≤ ε₁)
    (hgap : ε₀ + ε₁ < c₁ * ω * ‖g‖ ^ 2) :
    J_FOM (controlGradUpdate u g ω) < J_FOM u := by
  linarith [fom_cost_le_of_surrogateArmijoAccept hacc herr₀ herr₁]

/-- Surrogate stagnation under non-negative directional slope `d₀ ≥ 0`: Armijo fails on `(0, δ)`. -/
theorem surrogateArmijoAccept_not_eventually_of_nonneg_deriv {J_surr : U → ℝ} {u g : U}
    (hg : g ≠ 0) {c₁ d₀ : ℝ} (hc₁ : 0 < c₁) (hd₀ : 0 ≤ d₀)
    (hderiv : HasDerivAt (fun t : ℝ ↦ J_surr (controlGradUpdate u g t)) d₀ 0) :
    ∃ δ > 0, ∀ ω ∈ Set.Ioo 0 δ, ¬ surrogateArmijoAccept J_surr u g c₁ ω := by
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hpos_slope : 0 < d₀ + c₁ * ‖g‖ ^ 2 := by nlinarith
  have h0 : J_surr (controlGradUpdate u g 0) - (J_surr u - c₁ * 0 * ‖g‖ ^ 2) = 0 := by simp
  have hev := (hasDerivAt_armijoExcess (c₁ := c₁) hderiv).tendsto_slope_zero_right.eventually
    (lt_mem_nhds hpos_slope)
  simp only [h0, zero_add, sub_zero, smul_eq_mul] at hev
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun ω hω hacc ↦ ?_⟩
  have hψ_pos : 0 < J_surr (controlGradUpdate u g ω) - (J_surr u - c₁ * ω * ‖g‖ ^ 2) := by
    rcases mul_pos_iff.mp (hsub hω) with ⟨_, hgt⟩ | ⟨hneg, _⟩
    · exact hgt
    · linarith [inv_pos.mpr hω.1]
  linarith [hacc.2]

/-- Global Armijo failure when `J_surr` is non-decreasing along `-g`. -/
theorem surrogateArmijoAccept_false_of_nondecreasing {J_surr : U → ℝ} {u g : U} (hg : g ≠ 0)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hmon : ∀ ω : ℝ, 0 < ω → J_surr u ≤ J_surr (controlGradUpdate u g ω)) (ω : ℝ) :
    ¬ surrogateArmijoAccept J_surr u g c₁ ω := by
  exact fun hacc ↦ (surrogateArmijoAccept_lt_cost hacc hc₁ hg).not_ge (hmon ω hacc.1)

end ArmijoSurrogate

/-- **Concrete 2-mode vs. 1-mode POD-G surrogate stagnation witness**: on a non-degenerate `Fin 2`
FOM/POD-G optimal-control system on `[0, 1]` with singular values `σ₂ = ![2, 1]`, the 2-mode POD-G
surrogate accepts `ω = 1` for every `0 < c₁ ≤ 9 / 20`, whereas the 1-mode truncated POD-G surrogate
strictly increases for every `ω ≠ 0` and fails both FOM-gradient and `SatisfiesArmijo` checks. -/
theorem stagnation_twoMode_vs_oneMode_witness :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (q₀ : Fin 2 → ℝ) (q_d u₀ q p : ℝ → Fin 2 → ℝ)
      (μ t_f : ℝ) (t_grid : Fin 2 → ℝ)
      (U₂ : Matrix (Fin 2) (Fin 2) ℝ) (σ₂ : Fin 2 → ℝ) (V₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (σ₁ : Fin 1 → ℝ) (V₁ : Matrix (Fin 2) (Fin 1) ℝ)
      (a₂ : ℝ → ℝ → Fin 2 → ℝ) (a₁ : ℝ → ℝ → Fin 1 → ℝ),
      let g : ℝ → Fin 2 → ℝ := fomReducedGrad B μ u₀ p
      let uStep : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ u₀ t - ω • g t
      let gNormSq : ℝ := ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (g t)
      let J₂ : ℝ → ℝ := fun ω ↦ podCost C U₂ q_d μ t_f (a₂ ω) (uStep ω)
      let J₁ : ℝ → ℝ := fun ω ↦ podCost C U₁ q_d μ t_f (a₁ ω) (uStep ω)
      B ≠ 0 ∧ C ≠ 0 ∧ q₀ ≠ 0 ∧ 0 < μ ∧ 0 < t_f ∧ 0 < gNormSq ∧
        (∀ j, t_grid j ∈ Icc 0 t_f) ∧
        IsFomStateSol A B q₀ t_f q u₀ ∧
        IsFomAdjointSol A C q_d t_f q p ∧
        0 < σ₂ 1 ∧ σ₂ 1 < σ₂ 0 ∧
        (∀ i : Fin 2, U₁ i 0 = U₂ i 0) ∧
        IsPodSVDApprox (podSnapshotMatrix q t_grid) U₂ σ₂ V₂ ∧
        IsPodSVDApprox (podSnapshotMatrix q t_grid) U₁ σ₁ V₁ ∧
        (∀ ω : ℝ, IsPodStateSol U₂ A B q₀ t_f (a₂ ω) (uStep ω)) ∧
        (∀ ω : ℝ, IsPodStateSol U₁ A B q₀ t_f (a₁ ω) (uStep ω)) ∧
        (∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 9 / 20 →
          J₂ 1 ≤ J₂ 0 - c₁ * 1 * gNormSq ∧ Optimization.SatisfiesArmijo J₂ c₁ 1) ∧
        (∀ ω : ℝ, ω ≠ 0 → J₁ 0 < J₁ ω) ∧
        (∀ c₁ ω : ℝ, 0 < c₁ → 0 < ω → ¬ (J₁ ω ≤ J₁ 0 - c₁ * ω * gNormSq)) ∧
        (∀ c₁ ω : ℝ, ¬ Optimization.SatisfiesArmijo J₁ c₁ ω) := by
  obtain ⟨hfom, hadj, hgNorm, hsnap, hpod₂, hpod₁, hJ₂, hJ₁⟩ :=
    podStagnation_twoMode_vs_oneMode_cost_formulas
  obtain ⟨hsvd₂, hsvd₁⟩ := isPodSVDApprox_diagonal_fin2 (σ₀ := 2) (σ₁ := 1) (by norm_num)
    (by norm_num)
  refine ⟨0, 1, 1, ![2, 0], fun t ↦ ![2 * (1 - t) ^ 2 - 4, t + 2], fun t ↦ ![4 * (t - 1), 1],
    fun t ↦ ![2 * (1 - t) ^ 2, t], fun t ↦ ![4 * (1 - t), 2 * (t - 1)], 1, 1, ![0, 1],
    1, ![2, 1], 1, Matrix.of ![![1], ![0]], ![2], Matrix.of ![![1], ![0]],
    fun ω t ↦ ![2 * (1 - t) ^ 2, t + ω * t * (1 - t)], fun _ t ↦ ![2 * (1 - t) ^ 2],
    fun h ↦ by simpa using congr_fun (congr_fun h 0) 0,
    fun h ↦ by simpa using congr_fun (congr_fun h 0) 0,
    fun h ↦ by have := congr_fun h 0; norm_num at this, zero_lt_one, zero_lt_one,
    by rw [hgNorm]; norm_num, fun j ↦ by fin_cases j <;> simp, hfom, hadj, by simp,
    by norm_num, fun i ↦ by fin_cases i <;> rfl, by rw [hsnap]; exact hsvd₂,
    by rw [hsnap]; exact hsvd₁, hpod₂, hpod₁,
    fun c₁ _ hc₁ ↦ ⟨by have h2 := hJ₂ 1; dsimp only at h2 ⊢; rw [hgNorm]; linarith,
      (satisfiesArmijo_iff_of_quad_sub hJ₂).mpr ⟨zero_lt_one, by linarith⟩⟩,
    fun ω hω ↦ by have h1 := hJ₁ ω; dsimp only at h1 ⊢; linarith [h1, sq_pos_of_ne_zero hω],
    fun c₁ ω hc₁ hω ↦ by
      have h1 := hJ₁ ω; dsimp only at h1 ⊢; rw [hgNorm]; nlinarith [sq_pos_of_pos hω],
    fun c₁ ω h ↦ by
      obtain ⟨hω, hle⟩ := (satisfiesArmijo_iff_of_quad_sub hJ₁).mp h
      nlinarith [sq_pos_of_pos hω]⟩

/-- CFL time-step relation `dt = cfl * (dx / c)`. -/
noncomputable def cflTimeStep (cfl dx c : ℝ) : ℝ := cfl * (dx / c)

theorem cflTimeStep_def (cfl dx c : ℝ) : cflTimeStep cfl dx c = cfl * (dx / c) := by rfl

theorem cflTimeStep_apply (cfl dx c : ℝ) : cflTimeStep cfl dx c = cfl * (dx / c) := by rfl

/-- Positivity of the CFL time step under positive CFL number, grid spacing, and wave speed. -/
theorem cflTimeStep_pos {cfl dx c : ℝ} (hcfl : 0 < cfl) (hdx : 0 < dx) (hc : 0 < c) :
    0 < cflTimeStep cfl dx c := by exact mul_pos hcfl (div_pos hdx hc)

/-- Verification of the discretization parameters: `l = 100`, `m = 3200`, `dx = 0.03125`,
`cfl = 4 / 3`, `c = 1`, `dt = 1 / 24`, and `t_f / dt = 3360`. -/
theorem cflTimeStep_paper_params :
    let l : ℝ := 100; let m : ℕ := 3200; let dx : ℝ := l / (m : ℝ)
    let cfl : ℝ := 4 / 3; let c : ℝ := 1; let t_f : ℝ := 140
    dx = 0.03125 ∧ cflTimeStep cfl dx c = 1 / 24 ∧ t_f / cflTimeStep cfl dx c = 3360 := by
  norm_num [cflTimeStep_def]

/-- Positivity and validity verification of the optimization hyperparameter table. -/
theorem paper_optimization_params_valid :
    let μ : ℝ := (10 : ℝ) ^ (-3 : ℤ); let δ : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    let ω₀ : ℝ := 1; let β : ℝ := 0.5; let n_iter : ℕ := 100000; let n_samples : ℕ := 800
    0 < μ ∧ 0 < δ ∧ δ < 1 ∧ 0 < ω₀ ∧ 0 < β ∧ β < 1 ∧ 1 ≤ n_iter ∧ 2 ≤ n_samples := by
  norm_num

end ControlLineSearch

/-! ### 4. Tolerance-based dynamic mode selection -/

section ModeSelection

/-- Number of singular values `s_i` satisfying the relative tolerance threshold `s_i / s₁ > ε`. -/
noncomputable def toleranceModeCount (d : ℕ) (s : Fin d → ℝ) (s₁ ε : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ ε < s i / s₁).card

theorem toleranceModeCount_def (d : ℕ) (s : Fin d → ℝ) (s₁ ε : ℝ) :
    toleranceModeCount d s s₁ ε = (Finset.univ.filter fun i : Fin d ↦ ε < s i / s₁).card := by rfl

@[simp, grind =]
theorem toleranceModeCount_zero_dim (s : Fin 0 → ℝ) (s₁ ε : ℝ) :
    toleranceModeCount 0 s s₁ ε = 0 := by
  rw [toleranceModeCount_def, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]

/-- Antitonicity of `toleranceModeCount` with respect to the relative tolerance `ε`. -/
theorem toleranceModeCount_anti (d : ℕ) (s : Fin d → ℝ) (s₁ : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    toleranceModeCount d s s₁ ε₂ ≤ toleranceModeCount d s s₁ ε₁ := by
  rw [toleranceModeCount_def, toleranceModeCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hε.trans_lt hi

section MatrixModeCount

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Matrix specialization of tolerance-based mode selection, guarded by `0 < σ₀(Q)` so the zero
matrix yields `0`. -/
noncomputable def matrixToleranceModeCount (Q : Matrix m n ℝ) (ε : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (min (Fintype.card n) (Fintype.card m)) ↦
    0 < (Matrix.toEuclideanLin Q).singularValues 0 ∧
      ε < (Matrix.toEuclideanLin Q).singularValues i /
        (Matrix.toEuclideanLin Q).singularValues 0).card

theorem matrixToleranceModeCount_def (Q : Matrix m n ℝ) (ε : ℝ) :
    matrixToleranceModeCount Q ε =
      (Finset.univ.filter fun i : Fin (min (Fintype.card n) (Fintype.card m)) ↦
        0 < (Matrix.toEuclideanLin Q).singularValues 0 ∧
          ε < (Matrix.toEuclideanLin Q).singularValues i /
            (Matrix.toEuclideanLin Q).singularValues 0).card := by rfl

@[simp, grind =]
theorem matrixToleranceModeCount_zero (ε : ℝ) :
    matrixToleranceModeCount (0 : Matrix m n ℝ) ε = 0 := by
  rw [matrixToleranceModeCount_def]
  have hempty :
      (Finset.univ.filter fun i : Fin (min (Fintype.card n) (Fintype.card m)) ↦
        0 < (Matrix.toEuclideanLin (0 : Matrix m n ℝ)).singularValues 0 ∧
          ε < (Matrix.toEuclideanLin (0 : Matrix m n ℝ)).singularValues i /
            (Matrix.toEuclideanLin (0 : Matrix m n ℝ)).singularValues 0) = ∅ := by
    ext i; simp [map_zero, LinearMap.singularValues_zero]
  rw [hempty, Finset.card_empty]

private lemma singularValues_zero_pos_of_ne_zero {Q : Matrix m n ℝ} (hQ : Q ≠ 0) :
    0 < (Matrix.toEuclideanLin Q).singularValues 0 := by
  have hlin : Matrix.toEuclideanLin Q ≠ 0 :=
    fun h0 ↦ hQ (Matrix.toEuclideanLin.injective (h0.trans (map_zero _).symm))
  have hclm : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q) ≠ 0 :=
    fun h0 ↦ hlin (LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x)
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  exact norm_pos_iff.mpr hclm

/-- For nonzero `Q`, `matrixToleranceModeCount Q ε` equals `toleranceModeCount` on singular values
normalized by `σ₀(Q)`. -/
theorem matrixToleranceModeCount_eq_toleranceModeCount {Q : Matrix m n ℝ} (hQ : Q ≠ 0) (ε : ℝ) :
    matrixToleranceModeCount Q ε =
      toleranceModeCount (min (Fintype.card n) (Fintype.card m))
        (fun i ↦ (Matrix.toEuclideanLin Q).singularValues i)
        ((Matrix.toEuclideanLin Q).singularValues 0) ε := by
  have hs0 := singularValues_zero_pos_of_ne_zero hQ
  rw [matrixToleranceModeCount_def, toleranceModeCount_def]; congr 1; ext i; simp [hs0]

/-- Operator-norm formulation using `‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)‖`
as `s₁`. -/
theorem matrixToleranceModeCount_eq_toleranceModeCount_opNorm {Q : Matrix m n ℝ} (hQ : Q ≠ 0)
    (ε : ℝ) :
    matrixToleranceModeCount Q ε =
      toleranceModeCount (min (Fintype.card n) (Fintype.card m))
        (fun i ↦ (Matrix.toEuclideanLin Q).singularValues i)
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)‖ ε := by
  rw [matrixToleranceModeCount_eq_toleranceModeCount hQ,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- **Exact bridge to `Matrix.numericalRank`**: for nonzero `Q` and `0 ≤ ε`,
`matrixToleranceModeCount Q ε = Q.numericalRank (ε * σ₀(Q))`. -/
theorem matrixToleranceModeCount_eq_numericalRank {Q : Matrix m n ℝ} (hQ : Q ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    matrixToleranceModeCount Q ε =
      Q.numericalRank (ε * (Matrix.toEuclideanLin Q).singularValues 0) := by
  have hs0 := singularValues_zero_pos_of_ne_zero hQ
  rw [matrixToleranceModeCount_eq_toleranceModeCount hQ, toleranceModeCount_def,
    Matrix.numericalRank_eq_card_singularValues_gt Q (mul_nonneg hε hs0.le)]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact lt_div_iff₀ hs0

/-- Antitonicity of `matrixToleranceModeCount` in the tolerance parameter `ε`. -/
theorem matrixToleranceModeCount_anti (Q : Matrix m n ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    matrixToleranceModeCount Q ε₂ ≤ matrixToleranceModeCount Q ε₁ := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [matrixToleranceModeCount_eq_toleranceModeCount hQ,
      matrixToleranceModeCount_eq_toleranceModeCount hQ]
    exact toleranceModeCount_anti _ _ _ hε

/-- Every nonzero matrix retains at least one mode when `ε < 1`. -/
theorem one_le_matrixToleranceModeCount {Q : Matrix m n ℝ} (hQ : Q ≠ 0) {ε : ℝ} (hε1 : ε < 1) :
    1 ≤ matrixToleranceModeCount Q ε := by
  have hs0 := singularValues_zero_pos_of_ne_zero hQ
  have hmin : 0 < min (Fintype.card n) (Fintype.card m) := by
    by_contra h0
    rcases min_eq_iff.mp (Nat.eq_zero_of_not_pos h0) with ⟨hn, _⟩ | ⟨hm, _⟩
    · exact have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn; hQ (Subsingleton.elim _ _)
    · exact have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm; hQ (Subsingleton.elim _ _)
  rw [matrixToleranceModeCount_eq_toleranceModeCount hQ, toleranceModeCount_def]
  refine Finset.card_pos.mpr ⟨⟨0, hmin⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_self hs0.ne']
  exact hε1

/-- Upper bound by algebraic rank (`matrixToleranceModeCount Q ε ≤ Q.rank`) for `0 ≤ ε`. -/
theorem matrixToleranceModeCount_le_rank (Q : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    matrixToleranceModeCount Q ε ≤ Q.rank := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [matrixToleranceModeCount_eq_numericalRank hQ hε]; exact Matrix.numericalRank_le_rank Q _

/-- Upper bound by `min (Fintype.card m) (Fintype.card n)` for `0 ≤ ε`. -/
theorem matrixToleranceModeCount_le_min_card (Q : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    matrixToleranceModeCount Q ε ≤ min (Fintype.card m) (Fintype.card n) :=
  (matrixToleranceModeCount_le_rank Q hε).trans
    (le_min Q.rank_le_card_height Q.rank_le_card_width)

open scoped Matrix.Norms.L2Operator in
/-- **Spectral truncation error bound** at `d = matrixToleranceModeCount Q ε`:
`‖Q - Q.truncatedSVD d‖ ≤ ε * σ₀(Q)` for `Q ≠ 0` and `0 ≤ ε`. -/
theorem l2_opNorm_sub_truncatedSVD_toleranceModeCount_le {Q : Matrix m n ℝ} (hQ : Q ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ‖Q - Q.truncatedSVD (matrixToleranceModeCount Q ε)‖ ≤
      ε * (Matrix.toEuclideanLin Q).singularValues 0 := by
  have hs0 := singularValues_zero_pos_of_ne_zero hQ
  rw [matrixToleranceModeCount_eq_numericalRank hQ hε]
  exact Matrix.l2_opNorm_sub_truncatedSVD_numericalRank_le Q (mul_nonneg hε hs0.le)

open scoped Matrix.Norms.Frobenius in
/-- **Explicit Frobenius truncation error bound** at `d = matrixToleranceModeCount Q ε`:
`‖Q - Q.truncatedSVD d‖ ^ 2 ≤ (min (Fintype.card n) (Fintype.card m) - d : ℝ) * (ε * σ₀(Q)) ^ 2`. -/
theorem frobenius_norm_sub_truncatedSVD_toleranceModeCount_sq_le {Q : Matrix m n ℝ} (hQ : Q ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let d := matrixToleranceModeCount Q ε
    ‖Q - Q.truncatedSVD d‖ ^ 2 ≤
      ((min (Fintype.card n) (Fintype.card m) - d : ℕ) : ℝ) *
        (ε * (Matrix.toEuclideanLin Q).singularValues 0) ^ 2 := by
  intro d
  have hs0 := singularValues_zero_pos_of_ne_zero hQ
  have htol_nn := mul_nonneg hε hs0.le
  have hd_tail : (Matrix.toEuclideanLin Q).singularValues d ≤
      ε * (Matrix.toEuclideanLin Q).singularValues 0 := by
    rw [show d = Q.numericalRank (ε * (Matrix.toEuclideanLin Q).singularValues 0) from
      matrixToleranceModeCount_eq_numericalRank hQ hε]
    exact (Matrix.numericalRank_le_iff Q htol_nn _).mp le_rfl
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq Q d]
  have hsum :
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ d ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin Q).singularValues j) ^ 2 ≤
      ∑ _j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ d ≤ (j : ℕ)),
        (ε * (Matrix.toEuclideanLin Q).singularValues 0) ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le := ((Matrix.toEuclideanLin Q).singularValues_antitone
      (Finset.mem_filter.mp hj).2).trans hd_tail
    exact (sq_le_sq₀ (LinearMap.singularValues_nonneg _ _) htol_nn).mpr hj_le
  have hcard :
      (Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ d ≤ (j : ℕ))).card =
      min (Fintype.card n) (Fintype.card m) - d := by
    have hd_le : d ≤ min (Fintype.card n) (Fintype.card m) :=
      (matrixToleranceModeCount_le_min_card Q hε).trans_eq (min_comm _ _)
    have hfilt :
        (Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ d ≤ (j : ℕ))) =
        (Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < d))ᶜ := by
      ext j; simp
    rw [hfilt, Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hd_le]
  exact hsum.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard])

open scoped Matrix.Norms.Frobenius in
/-- Convergence of the tolerance-selected Frobenius truncation error to `0` as `ε → 0⁺`. -/
theorem tendsto_frobenius_norm_sub_truncatedSVD_toleranceModeCount_zero (Q : Matrix m n ℝ) :
    Tendsto (fun ε : ℝ ↦ ‖Q - Q.truncatedSVD (matrixToleranceModeCount Q ε)‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · refine squeeze_zero'
      (g := fun ε : ℝ ↦ (min (Fintype.card n) (Fintype.card m) : ℝ) *
        (ε * (Matrix.toEuclideanLin Q).singularValues 0) ^ 2)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ sq_nonneg _)
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun ε hε ↦ ?_) ?_
    · have hle : ((min (Fintype.card n) (Fintype.card m) -
          matrixToleranceModeCount Q ε : ℕ) : ℝ) ≤
          (min (Fintype.card n) (Fintype.card m) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact (frobenius_norm_sub_truncatedSVD_toleranceModeCount_sq_le hQ
        (Set.mem_Ioi.mp hε).le).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    · have hcont : Continuous (fun ε : ℝ ↦
          (min (Fintype.card n) (Fintype.card m) : ℝ) *
            (ε * (Matrix.toEuclideanLin Q).singularValues 0) ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

open scoped Matrix.Norms.L2Operator in
/-- Convergence of the tolerance-selected `L²` spectral truncation error to `0` as `ε → 0⁺`. -/
theorem tendsto_l2_opNorm_sub_truncatedSVD_toleranceModeCount_zero (Q : Matrix m n ℝ) :
    Tendsto (fun ε : ℝ ↦ ‖Q - Q.truncatedSVD (matrixToleranceModeCount Q ε)‖)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun ε hε ↦
        l2_opNorm_sub_truncatedSVD_toleranceModeCount_le hQ (Set.mem_Ioi.mp hε).le) ?_
    have hcont : Continuous (fun ε : ℝ ↦ ε * (Matrix.toEuclideanLin Q).singularValues 0) :=
      continuous_id.mul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

end MatrixModeCount

/-- Concrete tolerance-selection witness at `ε = 0.01` and `ε = 0.001` on `diag(1, 1 / 200)`. -/
theorem matrixToleranceModeCount_diag_paper_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 200]
    matrixToleranceModeCount Q (1 / 100) = 1 ∧
      matrixToleranceModeCount Q (1 / 1000) = 2 ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖Q - Q.truncatedSVD (matrixToleranceModeCount Q (1 / 100))‖ ≤ 1 / 100) ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖Q - Q.truncatedSVD (matrixToleranceModeCount Q (1 / 1000))‖ ≤ 1 / 1000) := by
  intro Q
  have hQ0 : Q ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [Q] at h00
  have hd_anti : Antitone fun i : Fin 2 ↦ ‖(![(1 : ℝ), 1 / 200] : Fin 2 → ℝ) i‖ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have hσ (j : Fin 2) :
      (Matrix.toEuclideanLin Q).singularValues j = ‖(![(1 : ℝ), 1 / 200] : Fin 2 → ℝ) j‖ := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
      ![(1 : ℝ), 1 / 200] (Equiv.refl (Fin 2)) hd_anti j
  have hσ0 : (Matrix.toEuclideanLin Q).singularValues 0 = 1 := by
    simpa only [Fin.val_zero, Matrix.cons_val_zero, norm_one] using hσ 0
  have h1 : matrixToleranceModeCount Q (1 / 100) = 1 := by
    rw [matrixToleranceModeCount_eq_numericalRank hQ0 (by norm_num), hσ0, mul_one,
      Matrix.numericalRank_diagonal_of_antitone _ hd_anti (by norm_num)]
    have hfilt : Finset.univ.filter
        (fun i : Fin 2 ↦ (1 / 100 : ℝ) < ‖(![(1 : ℝ), 1 / 200] : Fin 2 → ℝ) i‖) = {0} := by
      ext i; fin_cases i <;> simp <;> norm_num
    rw [hfilt, Finset.card_singleton]
  have h2 : matrixToleranceModeCount Q (1 / 1000) = 2 := by
    rw [matrixToleranceModeCount_eq_numericalRank hQ0 (by norm_num), hσ0, mul_one,
      Matrix.numericalRank_diagonal_of_antitone _ hd_anti (by norm_num)]
    have hfilt : Finset.univ.filter
        (fun i : Fin 2 ↦ (1 / 1000 : ℝ) < ‖(![(1 : ℝ), 1 / 200] : Fin 2 → ℝ) i‖) =
        Finset.univ := by
      ext i; fin_cases i <;> simp <;> norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  exact ⟨h1, h2,
    by simpa only [hσ0, mul_one] using
      l2_opNorm_sub_truncatedSVD_toleranceModeCount_le hQ0 (ε := 1 / 100) (by norm_num),
    by simpa only [hσ0, mul_one] using
      l2_opNorm_sub_truncatedSVD_toleranceModeCount_le hQ0 (ε := 1 / 1000) (by norm_num)⟩

end ModeSelection

/-! ### 5. Gaussian advection initial profiles and traveling-wave propagation (Eq. 27) -/

section AdvectionInitialProfiles

/-- Broad Gaussian initial profile `exp(-(x - ℓ / 12)² / 7)` for Section 5 Example 1
(Eq. `(27)`). -/
noncomputable def advectionInitBroad (ℓ x : ℝ) : ℝ :=
  Real.exp (-(x - ℓ / 12) ^ 2 / 7)

theorem advectionInitBroad_def (ℓ x : ℝ) :
    advectionInitBroad ℓ x = Real.exp (-(x - ℓ / 12) ^ 2 / 7) := by rfl

theorem advectionInitBroad_apply (ℓ x : ℝ) :
    advectionInitBroad ℓ x = Real.exp (-(x - ℓ / 12) ^ 2 / 7) := by rfl

/-- Sharp Gaussian initial profile `exp(-(x - ℓ / 30)² / 0.5)` for Section 5 Examples 2 and 3
(Eq. `(27)`). -/
noncomputable def advectionInitSharp (ℓ x : ℝ) : ℝ :=
  Real.exp (-(x - ℓ / 30) ^ 2 / (1 / 2))

theorem advectionInitSharp_def (ℓ x : ℝ) :
    advectionInitSharp ℓ x = Real.exp (-(x - ℓ / 30) ^ 2 / (1 / 2)) := by rfl

theorem advectionInitSharp_apply (ℓ x : ℝ) :
    advectionInitSharp ℓ x = Real.exp (-(x - ℓ / 30) ^ 2 / (1 / 2)) := by rfl

/-- Peak normalization `q₀ = 1` at the broad center `x = ℓ / 12` (Example 1). -/
theorem advectionInitBroad_center (ℓ : ℝ) : advectionInitBroad ℓ (ℓ / 12) = 1 := by
  rw [advectionInitBroad_apply]; simp

/-- Peak normalization `q₀ = 1` at the sharp center `x = ℓ / 30` (Examples 2 and 3). -/
theorem advectionInitSharp_center (ℓ : ℝ) : advectionInitSharp ℓ (ℓ / 30) = 1 := by
  rw [advectionInitSharp_apply]; simp

/-- Strict positivity and unit-interval upper bound for both Eq. `(27)` initial profiles. -/
theorem advectionInitBroad_mem_Ioc (ℓ x : ℝ) :
    advectionInitBroad ℓ x ∈ Ioc (0 : ℝ) 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩

/-- Strict positivity and unit-interval upper bound for the sharp initial profile. -/
theorem advectionInitSharp_mem_Ioc (ℓ x : ℝ) :
    advectionInitSharp ℓ x ∈ Ioc (0 : ℝ) 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩

/-- At any nonzero displacement `δ ≠ 0` from their respective centers, the sharp profile of
Examples 2–3 decays strictly faster than the broad profile of Example 1. -/
theorem advectionInitSharp_lt_advectionInitBroad (ℓ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    advectionInitSharp ℓ (ℓ / 30 + δ) < advectionInitBroad ℓ (ℓ / 12 + δ) := by
  simp only [advectionInitSharp_apply, advectionInitBroad_apply, add_sub_cancel_left]
  refine Real.exp_lt_exp.mpr ?_
  have hsq : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  linarith

open scoped ContDiff in
/-- Smoothness (`C^∞`) of the broad Eq. `(27)` Gaussian initial profile. -/
theorem contDiff_advectionInitBroad (ℓ : ℝ) : ContDiff ℝ ∞ (advectionInitBroad ℓ) := by
  unfold advectionInitBroad; fun_prop

open scoped ContDiff in
/-- Smoothness (`C^∞`) of the sharp Eq. `(27)` Gaussian initial profile. -/
theorem contDiff_advectionInitSharp (ℓ : ℝ) : ContDiff ℝ ∞ (advectionInitSharp ℓ) := by
  unfold advectionInitSharp; fun_prop

/-- **Uncontrolled 1D linear advection traveling-wave identity** (`u = 0`, Section 5 line 631): for
any differentiable initial profile `q₀ : ℝ → ℝ` and propagation velocity `v : ℝ`, the shifted wave
`q(t, x) = q₀(x - v * t)` satisfies `q(0, x) = q₀(x)` and `∂_t q(t, x) + v * ∂_x q(t, x) = 0`. -/
theorem hasDerivAt_advection_travelingWave {q₀ : ℝ → ℝ} {dq₀ : ℝ} (v t x : ℝ)
    (hq₀ : HasDerivAt q₀ dq₀ (x - v * t)) :
    q₀ (x - v * 0) = q₀ x ∧
      HasDerivAt (fun s ↦ q₀ (x - v * s)) (-v * dq₀) t ∧
      HasDerivAt (fun y ↦ q₀ (y - v * t)) dq₀ x ∧
      (-v * dq₀) + v * dq₀ = 0 := by
  refine ⟨by simp, ?_, ?_, by ring⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ x - v * s) (0 - v * 1) t :=
      (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul v)
    exact (hq₀.scomp t hlin).congr_deriv (by ring)
  · have hlin : HasDerivAt (fun y : ℝ ↦ y - v * t) 1 x :=
      (hasDerivAt_id x).sub_const (v * t)
    exact (hq₀.scomp x hlin).congr_deriv (by ring)

end AdvectionInitialProfiles

end Papers.arxiv_2412_18950
