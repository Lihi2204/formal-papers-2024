module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10990.ConvolutionTheorems
public import Papers.arxiv_2405_10990.MustardAndProductDecompositions
public import Papers.arxiv_2405_10990.TwoSidedConvolutionDecomposition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Closed-Form Gaussian Calculus and $C\ell_{3,1}$ Trace Infrastructure

This module develops closed-form complex and real Gaussian Fourier/LCST identities on
`SpaceTime = ℝ × EuclideanSpace ℝ (Fin 3)` with values in `STA` ($C\ell_{3,1}$), together with
scalar trace formulas, continuity lemmas, and complex fractional-power sign criteria used by the
joint non-vacuity witnesses and errata counterexamples for `arXiv:2405.10990v1`.

## Main definitions and results

* `Papers.arxiv_2405_10990.gaussReal`, `gaussKern`, `gaussSftCoeff`: separable real and complex
  space-time Gaussians and their spectral scaling amplitude.
* `Papers.arxiv_2405_10990.sft_gaussKern`, `sft_gaussReal`, `sft_gaussReal_one`,
  `invSft_gaussKern`: closed-form SFT and inverse SFT evaluations for `STA`-valued Gaussians.
* `Papers.arxiv_2405_10990.stConv_gaussReal_one`, `eightTermSplitConv_gaussReal_one`:
  closed-form space-time and eight-term split convolutions of unit Gaussians.
* `Papers.arxiv_2405_10990.sft_shift_spaceTime`, `integrable_sft_shift_spaceTime`:
  space-time translation invariance of SFT integrability.
* `Papers.arxiv_2405_10990.integrable_twoSidedLcst_gaussReal_one`: integrability of the
  two-sided LCST on unit Gaussians for all $B_1, B_2 \neq 0$.
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Algebraic trace and non-commutativity helpers on `STA` -/

theorem staTrace_eₜ : staTrace eₜ = 0 := by
  have h1 : staTrace eₜ = -staTrace eₜ := by
    calc staTrace eₜ = staTrace (eₜ * (e₁ * e₁)) := by rw [e₁_mul_e₁, mul_one]
      _ = staTrace ((eₜ * e₁) * e₁) := by rw [mul_assoc]
      _ = staTrace (e₁ * (eₜ * e₁)) := staTrace_mul_comm _ _
      _ = staTrace ((e₁ * eₜ) * e₁) := by rw [mul_assoc]
      _ = staTrace (-(eₜ * e₁) * e₁) := by rw [e₁_mul_eₜ]
      _ = -staTrace (eₜ * (e₁ * e₁)) := by rw [neg_mul, map_neg, mul_assoc]
      _ = -staTrace eₜ := by rw [e₁_mul_e₁, mul_one]
  linarith

theorem staTrace_e₁ : staTrace e₁ = 0 := by
  have h1 : staTrace e₁ = -staTrace e₁ := by
    calc staTrace e₁ = staTrace (e₁ * (e₂ * e₂)) := by rw [e₂_mul_e₂, mul_one]
      _ = staTrace ((e₁ * e₂) * e₂) := by rw [mul_assoc]
      _ = staTrace (e₂ * (e₁ * e₂)) := staTrace_mul_comm _ _
      _ = staTrace ((e₂ * e₁) * e₂) := by rw [mul_assoc]
      _ = staTrace (-(e₁ * e₂) * e₂) := by rw [e₂_mul_e₁]
      _ = -staTrace (e₁ * (e₂ * e₂)) := by rw [neg_mul, map_neg, mul_assoc]
      _ = -staTrace e₁ := by rw [e₂_mul_e₂, mul_one]
  linarith

theorem staTrace_e₂ : staTrace e₂ = 0 := by
  have h1 : staTrace e₂ = -staTrace e₂ := by
    calc staTrace e₂ = staTrace (e₂ * (e₁ * e₁)) := by rw [e₁_mul_e₁, mul_one]
      _ = staTrace ((e₂ * e₁) * e₁) := by rw [mul_assoc]
      _ = staTrace (e₁ * (e₂ * e₁)) := staTrace_mul_comm _ _
      _ = staTrace ((e₁ * e₂) * e₁) := by rw [mul_assoc]
      _ = staTrace (-(e₂ * e₁) * e₁) := by rw [e₁_mul_e₂]
      _ = -staTrace (e₂ * (e₁ * e₁)) := by rw [neg_mul, map_neg, mul_assoc]
      _ = -staTrace e₂ := by rw [e₁_mul_e₁, mul_one]
  linarith

theorem staTrace_e₃ : staTrace e₃ = 0 := by
  have h1 : staTrace e₃ = -staTrace e₃ := by
    calc staTrace e₃ = staTrace (e₃ * (e₁ * e₁)) := by rw [e₁_mul_e₁, mul_one]
      _ = staTrace ((e₃ * e₁) * e₁) := by rw [mul_assoc]
      _ = staTrace (e₁ * (e₃ * e₁)) := staTrace_mul_comm _ _
      _ = staTrace ((e₁ * e₃) * e₁) := by rw [mul_assoc]
      _ = staTrace (-(e₃ * e₁) * e₁) := by rw [e₁_mul_e₃]
      _ = -staTrace (e₃ * (e₁ * e₁)) := by rw [neg_mul, map_neg, mul_assoc]
      _ = -staTrace e₃ := by rw [e₁_mul_e₁, mul_one]
  linarith

theorem staTrace_i₃ : staTrace i₃ = 0 := by
  have h1 : staTrace i₃ = -staTrace i₃ := by
    calc staTrace i₃ = -staTrace (i₃ * (eₜ * eₜ)) := by rw [eₜ_mul_eₜ]; simp
      _ = -staTrace ((i₃ * eₜ) * eₜ) := by rw [mul_assoc]
      _ = -staTrace (eₜ * (i₃ * eₜ)) := by rw [staTrace_mul_comm (i₃ * eₜ) eₜ]
      _ = -staTrace ((eₜ * i₃) * eₜ) := by rw [mul_assoc]
      _ = -staTrace (-(i₃ * eₜ) * eₜ) := by rw [eₜ_mul_i₃]
      _ = staTrace (i₃ * (eₜ * eₜ)) := by rw [neg_mul, map_neg, neg_neg, mul_assoc]
      _ = -staTrace i₃ := by rw [eₜ_mul_eₜ]; simp
  linarith

theorem staTrace_iₛₜ : staTrace iₛₜ = 0 := by
  have h1 : staTrace iₛₜ = -staTrace iₛₜ := by
    calc staTrace iₛₜ = staTrace (eₜ * i₃) := by rw [iₛₜ_def]
      _ = staTrace (i₃ * eₜ) := staTrace_mul_comm eₜ i₃
      _ = staTrace (-(eₜ * i₃)) := by rw [i₃_mul_eₜ]
      _ = -staTrace iₛₜ := by rw [map_neg, iₛₜ_def]
  linarith

theorem staTrace_eₜ_mul_e₂ : staTrace (eₜ * e₂) = 0 := by
  have h1 : staTrace (eₜ * e₂) = -staTrace (eₜ * e₂) := by
    calc staTrace (eₜ * e₂) = staTrace (e₂ * eₜ) := staTrace_mul_comm _ _
      _ = -staTrace (eₜ * e₂) := by rw [e₂_mul_eₜ, map_neg]
  linarith

theorem staTrace_e₁_mul_eₜ : staTrace (e₁ * eₜ) = 0 := by
  have h1 : staTrace (e₁ * eₜ) = -staTrace (e₁ * eₜ) := by
    calc staTrace (e₁ * eₜ) = staTrace (eₜ * e₁) := staTrace_mul_comm _ _
      _ = -staTrace (e₁ * eₜ) := by rw [eₜ_mul_e₁, map_neg]
  linarith

theorem staTrace_e₁_mul_e₂ : staTrace (e₁ * e₂) = 0 := by
  have h1 : staTrace (e₁ * e₂) = -staTrace (e₁ * e₂) := by
    calc staTrace (e₁ * e₂) = staTrace (e₂ * e₁) := staTrace_mul_comm _ _
      _ = -staTrace (e₁ * e₂) := by rw [e₂_mul_e₁, map_neg]
  linarith

theorem staTrace_e₂_mul_e₃ : staTrace (e₂ * e₃) = 0 := by
  have h1 : staTrace (e₂ * e₃) = -staTrace (e₂ * e₃) := by
    calc staTrace (e₂ * e₃) = staTrace (e₃ * e₂) := staTrace_mul_comm _ _
      _ = -staTrace (e₂ * e₃) := by rw [e₃_mul_e₂, map_neg]
  linarith

theorem staTrace_e₁_mul_e₃ : staTrace (e₁ * e₃) = 0 := by
  have h1 : staTrace (e₁ * e₃) = -staTrace (e₁ * e₃) := by
    calc staTrace (e₁ * e₃) = staTrace (e₃ * e₁) := staTrace_mul_comm _ _
      _ = -staTrace (e₁ * e₃) := by rw [e₃_mul_e₁, map_neg]
  linarith

theorem staTrace_eₜ_mul_e₁ : staTrace (eₜ * e₁) = 0 := by
  rw [eₜ_mul_e₁, map_neg, staTrace_e₁_mul_eₜ, neg_zero]

theorem staTrace_eₜ_mul_i₃ : staTrace (eₜ * i₃) = 0 := by
  simpa [iₛₜ_def] using staTrace_iₛₜ

theorem staTrace_i₃_mul_eₜ : staTrace (i₃ * eₜ) = 0 := by
  rw [i₃_mul_eₜ, map_neg, staTrace_eₜ_mul_i₃, neg_zero]

theorem staTrace_eₜ_mul_e₂_mul_e₃ : staTrace (eₜ * e₂ * e₃) = 0 := by
  have hflip : e₁ * (eₜ * e₂ * e₃) * e₁ = -(eₜ * e₂ * e₃) := by
    calc e₁ * (eₜ * e₂ * e₃) * e₁ = (e₁ * eₜ) * e₂ * (e₃ * e₁) := by noncomm_ring
      _ = -(eₜ * e₁) * e₂ * (-(e₁ * e₃)) := by rw [e₁_mul_eₜ, e₃_mul_e₁]
      _ = eₜ * (e₁ * e₂) * (e₁ * e₃) := by noncomm_ring
      _ = eₜ * (-(e₂ * e₁)) * (e₁ * e₃) := by rw [e₁_mul_e₂]
      _ = -((eₜ * e₂) * (e₁ * e₁) * e₃) := by noncomm_ring
      _ = -(eₜ * e₂ * e₃) := by rw [e₁_mul_e₁]; noncomm_ring
  have h1 : staTrace (eₜ * e₂ * e₃) = -staTrace (eₜ * e₂ * e₃) := by
    calc staTrace (eₜ * e₂ * e₃) = staTrace ((eₜ * e₂ * e₃) * (e₁ * e₁)) := by
          rw [e₁_mul_e₁, mul_one]
      _ = staTrace (((eₜ * e₂ * e₃) * e₁) * e₁) := by rw [← mul_assoc]
      _ = staTrace (e₁ * ((eₜ * e₂ * e₃) * e₁)) := staTrace_mul_comm _ _
      _ = staTrace (e₁ * (eₜ * e₂ * e₃) * e₁) := by rw [← mul_assoc]
      _ = -staTrace (eₜ * e₂ * e₃) := by rw [hflip, map_neg]
  linarith

theorem staTrace_eₜ_mul_e₁_mul_e₂ : staTrace (eₜ * e₁ * e₂) = 0 := by
  have hflip : e₃ * (eₜ * e₁ * e₂) * e₃ = -(eₜ * e₁ * e₂) := by
    calc e₃ * (eₜ * e₁ * e₂) * e₃ = (e₃ * eₜ) * e₁ * (e₂ * e₃) := by noncomm_ring
      _ = -(eₜ * e₃) * e₁ * (-(e₃ * e₂)) := by rw [e₃_mul_eₜ, e₂_mul_e₃]
      _ = eₜ * (e₃ * e₁) * (e₃ * e₂) := by noncomm_ring
      _ = eₜ * (-(e₁ * e₃)) * (e₃ * e₂) := by rw [e₃_mul_e₁]
      _ = -((eₜ * e₁) * (e₃ * e₃) * e₂) := by noncomm_ring
      _ = -(eₜ * e₁ * e₂) := by rw [e₃_mul_e₃]; noncomm_ring
  have h1 : staTrace (eₜ * e₁ * e₂) = -staTrace (eₜ * e₁ * e₂) := by
    calc staTrace (eₜ * e₁ * e₂) = staTrace ((eₜ * e₁ * e₂) * (e₃ * e₃)) := by
          rw [e₃_mul_e₃, mul_one]
      _ = staTrace (((eₜ * e₁ * e₂) * e₃) * e₃) := by rw [← mul_assoc]
      _ = staTrace (e₃ * ((eₜ * e₁ * e₂) * e₃)) := staTrace_mul_comm _ _
      _ = staTrace (e₃ * (eₜ * e₁ * e₂) * e₃) := by rw [← mul_assoc]
      _ = -staTrace (eₜ * e₁ * e₂) := by rw [hflip, map_neg]
  linarith

theorem staTrace_e₁_mul_iₛₜ : staTrace (e₁ * iₛₜ) = 0 := by
  have h : e₁ * iₛₜ = -(eₜ * e₂ * e₃) := by
    calc e₁ * iₛₜ = (e₁ * eₜ) * (e₁ * e₂ * e₃) := by rw [iₛₜ_def, i₃_def]; noncomm_ring
      _ = -(eₜ * (e₁ * e₁) * e₂ * e₃) := by rw [e₁_mul_eₜ]; noncomm_ring
      _ = -(eₜ * e₂ * e₃) := by rw [e₁_mul_e₁]; noncomm_ring
  rw [h, map_neg, staTrace_eₜ_mul_e₂_mul_e₃, neg_zero]

theorem staTrace_eₜ_mul_iₛₜ : staTrace (eₜ * iₛₜ) = 0 := by
  have h : eₜ * iₛₜ = -i₃ := by
    rw [iₛₜ_def, ← mul_assoc, eₜ_mul_eₜ, neg_one_mul]
  rw [h, map_neg, staTrace_i₃, neg_zero]

theorem staTrace_expEt (α : ℝ) : staTrace (expEt α) = Real.cos α := by
  simp [expEt_def, map_add, map_smul, staTrace_eₜ]

theorem staTrace_expI3 (α : ℝ) : staTrace (expI3 α) = Real.cos α := by
  simp [expI3_def, map_add, map_smul, staTrace_i₃]

theorem staTrace_expI3_mul_neg_i₃ (α : ℝ) :
    staTrace (expI3 α * (-i₃)) = Real.sin α := by
  have heq : expI3 α * (-i₃) = Real.sin α • (1 : STA) - Real.cos α • i₃ := by
    simp only [expI3_def, add_mul, smul_mul_assoc, one_mul, mul_neg, i₃_mul_i₃, smul_neg]
    module
  rw [heq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, staTrace_one, staTrace_i₃]
  ring

theorem staTrace_expEt_mul_neg_eₜ (α : ℝ) :
    staTrace (expEt α * (-eₜ)) = Real.sin α := by
  have heq : expEt α * (-eₜ) = Real.sin α • (1 : STA) - Real.cos α • eₜ := by
    simp only [expEt_def, add_mul, smul_mul_assoc, one_mul, mul_neg, eₜ_mul_eₜ, smul_neg]
    module
  rw [heq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, staTrace_one, staTrace_eₜ]
  ring

theorem e₁_ne_zero : (e₁ : STA) ≠ 0 := by
  intro h0
  have h1 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = staTrace (0 * e₁) := by rw [zero_mul, map_zero]
      _ = staTrace (e₁ * e₁) := by rw [h0]
      _ = 1 := by rw [e₁_mul_e₁, staTrace_one]
  exact zero_ne_one h1

theorem eₜ_ne_zero : (eₜ : STA) ≠ 0 := by
  intro h0
  have h1 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = staTrace (0 * (-eₜ)) := by rw [zero_mul, map_zero]
      _ = staTrace (eₜ * (-eₜ)) := by rw [h0]
      _ = 1 := by rw [mul_neg, eₜ_mul_eₜ, neg_neg, staTrace_one]
  exact zero_ne_one h1

theorem not_commute_eₜ_i₃ : ¬Commute eₜ i₃ := by
  intro h
  have heq : eₜ * i₃ = -(eₜ * i₃) := by
    conv_lhs => rw [h.eq, i₃_mul_eₜ]
  have h2 : (2 : ℝ) • (eₜ * i₃) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp heq
  have h0 : eₜ * i₃ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcalc : (eₜ * i₃) * (-i₃ * eₜ) = -1 := by
    calc (eₜ * i₃) * (-i₃ * eₜ) = eₜ * (-(i₃ * i₃)) * eₜ := by noncomm_ring
      _ = eₜ * eₜ := by rw [i₃_mul_i₃]; noncomm_ring
      _ = -1 := eₜ_mul_eₜ
  have hneg : (-1 : STA) = 0 := by
    calc (-1 : STA) = (eₜ * i₃) * (-i₃ * eₜ) := hcalc.symm
      _ = 0 * (-i₃ * eₜ) := by rw [h0]
      _ = 0 := zero_mul _
  have ht := congrArg staTrace hneg
  simp only [map_neg, staTrace_one, map_zero] at ht
  norm_num at ht

theorem expEt_mul_expI3 (α β : ℝ) :
    expEt α * expI3 β =
      (Real.cos α * Real.cos β) • (1 : STA) +
        (Real.cos α * Real.sin β) • i₃ +
        (Real.sin α * Real.cos β) • eₜ +
        (Real.sin α * Real.sin β) • (eₜ * i₃) := by
  simp only [expEt_def, expI3_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]
  module

theorem eₜ_mul_expI3 (θ : ℝ) : eₜ * expI3 θ = expI3 (-θ) * eₜ := by
  simp only [expI3_def, Real.cos_neg, Real.sin_neg, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul, eₜ_mul_i₃]
  module

theorem expEt_mul_i₃ (α : ℝ) : expEt α * i₃ = i₃ * expEt (-α) := by
  simp only [expEt_def, Real.cos_neg, Real.sin_neg, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, eₜ_mul_i₃]
  module

/-! ### Complex scalar tower and continuity helpers on `STA` -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

theorem continuous_expEt : Continuous expEt := by
  have h : expEt = fun α : ℝ ↦ Real.cos α • (1 : STA) + Real.sin α • eₜ := funext expEt_def
  rw [h]
  fun_prop

theorem continuous_expI3 : Continuous expI3 := by
  have h : expI3 = fun α : ℝ ↦ Real.cos α • (1 : STA) + Real.sin α • i₃ := funext expI3_def
  rw [h]
  fun_prop

theorem continuous_expEt_mul_expI3 :
    Continuous (fun p : ℝ × ℝ ↦ expEt p.1 * expI3 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ expEt p.1 * expI3 p.2) =
      fun p ↦ (Real.cos p.1 * Real.cos p.2) • (1 : STA) +
        (Real.cos p.1 * Real.sin p.2) • i₃ +
        (Real.sin p.1 * Real.cos p.2) • eₜ +
        (Real.sin p.1 * Real.sin p.2) • (eₜ * i₃) :=
    funext fun p ↦ expEt_mul_expI3 p.1 p.2
  rw [heq]
  fun_prop

theorem norm_expEt_mul_mul_expI3 (α α' : ℝ) (h : STA) :
    ‖expEt α * h * expI3 α'‖ = ‖h‖ := by
  simp [norm_eq_staNorm, staNorm_expEt_mul_mul_expI3]

theorem norm_expEt_mul (α : ℝ) (h : STA) : ‖expEt α * h‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 α 0 h

theorem norm_mul_expI3 (α' : ℝ) (h : STA) : ‖h * expI3 α'‖ = ‖h‖ := by
  simpa using norm_expEt_mul_mul_expI3 0 α' h

/-- Continuous $\mathbb{R}$-linear map $z \mapsto z \cdot v$ from $\mathbb{C}$ into `STA`
induced by $e_t^2 = -1$. -/
noncomputable def complexSmulCLM (v : STA) : ℂ →L[ℝ] STA :=
  ({ toFun := fun z ↦ z • v
     map_add' := fun z w ↦ add_smul z w v
     map_smul' := fun r z ↦ by
       simp only [RingHom.id_apply]
       exact IsScalarTower.smul_assoc r z v } : ℂ →ₗ[ℝ] STA).toContinuousLinearMap

theorem integral_complex_smul_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℂ) (v : STA) (hφ : Integrable φ μ) :
    ∫ a : α, φ a • v ∂μ = (∫ a : α, φ a ∂μ) • v := by
  simpa [complexSmulCLM] using (complexSmulCLM v).integral_comp_comm hφ

theorem splitPlus_complexSMul (z : ℂ) (v : STA) :
    splitPlus (z • v) = z • splitPlus v := by
  rw [complexSMul_apply, complexSMul_apply, map_add, map_smul, map_smul]
  congr 2
  simp only [splitPlus_apply, Algebra.mul_smul_comm, mul_add]
  congr 1
  noncomm_ring

theorem splitMinus_complexSMul (z : ℂ) (v : STA) :
    splitMinus (z • v) = z • splitMinus v := by
  rw [complexSMul_apply, complexSMul_apply, map_add, map_smul, map_smul]
  congr 2
  simp only [splitMinus_apply, Algebra.mul_smul_comm, mul_sub]
  congr 1
  noncomm_ring

theorem expEt_mul_complexSMul (θ : ℝ) (z : ℂ) (v : STA) :
    expEt θ * (z • v) = (Complex.exp ((θ : ℂ) * Complex.I) * z) • v := by
  rw [expEt_mul_eq_cexp_smul, mul_smul]

theorem complexSMul_splitPlus_mul_expI3 (z : ℂ) (v : STA) (θ : ℝ) :
    (z • splitPlus v) * expI3 θ =
      (Complex.exp (-((θ : ℂ) * Complex.I)) * z) • splitPlus v := by
  have hs : z • splitPlus v = splitPlus (z • v) := (splitPlus_complexSMul z v).symm
  rw [hs, splitPlus_mul_expI3, expEt_mul_eq_cexp_smul, ← hs, mul_smul]
  simp only [ofReal_neg, neg_mul]

theorem complexSMul_splitMinus_mul_expI3 (z : ℂ) (v : STA) (θ : ℝ) :
    (z • splitMinus v) * expI3 θ =
      (Complex.exp ((θ : ℂ) * Complex.I) * z) • splitMinus v := by
  have hs : z • splitMinus v = splitMinus (z • v) := (splitMinus_complexSMul z v).symm
  rw [hs, splitMinus_mul_expI3, expEt_mul_eq_cexp_smul, ← hs, mul_smul]

theorem complexSMul_ofReal (r : ℝ) (v : STA) : (r : ℂ) • v = r • v := by
  rw [complexSMul_apply, ofReal_re, ofReal_im, zero_smul, add_zero]

/-! ### Complex fractional-power sign criteria -/

theorem re_cpow_half_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  have hlog_re : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, Complex.log_im]
    ring
  rw [hlog_re]
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [abs_lt] at harg
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> linarith

theorem cpow_half_sq {z : ℂ} : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem cpow_three_halves_eq {z : ℂ} : z ^ (3 / 2 : ℂ) = (z ^ (1 / 2 : ℂ)) ^ 3 := by
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem im_cpow_three_halves_pos_of_pos {z : ℂ} (hz_re : 0 < z.re) (hz_im : 0 < z.im) :
    0 < (z ^ (3 / 2 : ℂ)).im := by
  set w := z ^ (1 / 2 : ℂ)
  have hw_re : 0 < w.re := re_cpow_half_pos hz_re
  have hw_sq : w ^ 2 = z := cpow_half_sq
  have hsq_re : w.re ^ 2 - w.im ^ 2 = z.re := by
    have h := congrArg Complex.re hw_sq
    simpa [sq, Complex.mul_re] using h
  have hsq_im : 2 * w.re * w.im = z.im := by
    have h := congrArg Complex.im hw_sq
    simp only [sq, Complex.mul_im] at h
    linarith
  have hw_im : 0 < w.im := by nlinarith
  have hw_cub : (w ^ 3).im = w.im * (3 * w.re ^ 2 - w.im ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
    ring
  rw [cpow_three_halves_eq]
  change 0 < (w ^ 3).im
  rw [hw_cub]
  exact mul_pos hw_im (by nlinarith)

theorem norm_cpow_three_halves {z : ℂ} (hz : z ≠ 0) :
    ‖z ^ (3 / 2 : ℂ)‖ = ‖z‖ ^ (3 / 2 : ℝ) := by
  rw [Complex.norm_cpow_of_ne_zero hz]
  have hre : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  have him : (3 / 2 : ℂ).im = 0 := by norm_num
  rw [hre, him, mul_zero, Real.exp_zero, div_one]

/-! ### Closed-form Gaussian Calculus on `SpaceTime` -/

/-- Separable real space-time Gaussian $\exp(-\alpha_t t^2 - \alpha_s \|\underline{x}\|^2)$. -/
noncomputable def gaussReal (αₜ αₛ : ℝ) (x : SpaceTime) : ℝ :=
  Real.exp (-αₜ * x.1 ^ 2 - αₛ * ‖x.2‖ ^ 2)

theorem gaussReal_apply (αₜ αₛ : ℝ) (x : SpaceTime) :
    gaussReal αₜ αₛ x = Real.exp (-αₜ * x.1 ^ 2 - αₛ * ‖x.2‖ ^ 2) := by rfl

/-- Separable complex space-time Gaussian $\exp(-\alpha_t t^2 - \alpha_s \|\underline{x}\|^2)$. -/
noncomputable def gaussKern (αₜ αₛ : ℂ) (x : SpaceTime) : ℂ :=
  Complex.exp (-αₜ * (x.1 : ℂ) ^ 2 - αₛ * (‖x.2‖ : ℂ) ^ 2)

theorem gaussKern_apply (αₜ αₛ : ℂ) (x : SpaceTime) :
    gaussKern αₜ αₛ x = Complex.exp (-αₜ * (x.1 : ℂ) ^ 2 - αₛ * (‖x.2‖ : ℂ) ^ 2) := by rfl

theorem gaussKern_ofReal (αₜ αₛ : ℝ) (x : SpaceTime) :
    gaussKern (αₜ : ℂ) (αₛ : ℂ) x = (gaussReal αₜ αₛ x : ℂ) := by
  simp only [gaussKern_apply, gaussReal_apply, ofReal_exp, ofReal_sub, ofReal_mul, ofReal_neg,
    ofReal_pow]

theorem gaussKern_mul_gaussKern (αₜ αₛ βₜ βₛ : ℂ) (x : SpaceTime) :
    gaussKern αₜ αₛ x * gaussKern βₜ βₛ x = gaussKern (αₜ + βₜ) (αₛ + βₛ) x := by
  simp only [gaussKern_apply, ← Complex.exp_add]
  congr 1
  ring

theorem gaussKern_neg (αₜ αₛ : ℂ) (x : SpaceTime) :
    gaussKern αₜ αₛ (-x) = gaussKern αₜ αₛ x := by
  simp [gaussKern_apply]

theorem gaussReal_neg (αₜ αₛ : ℝ) (x : SpaceTime) :
    gaussReal αₜ αₛ (-x) = gaussReal αₜ αₛ x := by
  simp [gaussReal_apply]

theorem continuous_gaussKern (αₜ αₛ : ℂ) : Continuous (gaussKern αₜ αₛ) := by
  have heq : gaussKern αₜ αₛ =
      fun x : SpaceTime ↦ Complex.exp (-αₜ * (x.1 : ℂ) ^ 2 - αₛ * (‖x.2‖ : ℂ) ^ 2) :=
    funext (gaussKern_apply αₜ αₛ)
  rw [heq]
  fun_prop

theorem continuous_gaussReal (αₜ αₛ : ℝ) : Continuous (gaussReal αₜ αₛ) := by
  have heq : gaussReal αₜ αₛ =
      fun x : SpaceTime ↦ Real.exp (-αₜ * x.1 ^ 2 - αₛ * ‖x.2‖ ^ 2) :=
    funext (gaussReal_apply αₜ αₛ)
  rw [heq]
  fun_prop

theorem re_inv_four_mul_pos {α : ℂ} (hα : 0 < α.re) : 0 < (1 / (4 * α)).re := by
  have hne : (4 * α) ≠ 0 := by
    intro h0
    have hr := congrArg Complex.re h0
    simp at hr
    linarith
  rw [one_div, Complex.inv_re]
  refine div_pos ?_ (Complex.normSq_pos.mpr hne)
  simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hα

theorem re_div_sq_pos {γ : ℂ} (hγ : 0 < γ.re) {b : ℝ} (hb : b ≠ 0) :
    0 < (γ / (b : ℂ) ^ 2).re := by
  rw [show (b : ℂ) ^ 2 = ((b ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]
  exact div_pos hγ (sq_pos_of_ne_zero hb)

theorem integrable_gaussKern {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re) :
    Integrable (gaussKern αₜ αₛ) := by
  have h1 : Integrable (fun t : ℝ ↦ Complex.exp (-αₜ * (t : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq hαₜ
  have h2 : Integrable (fun u : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-αₛ * (‖u‖ : ℂ) ^ 2)) := by
    simpa using
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hαₛ 0 (0 : EuclideanSpace ℝ (Fin 3))
  have hprod : Integrable (fun x : SpaceTime ↦
      Complex.exp (-αₜ * (x.1 : ℂ) ^ 2) * Complex.exp (-αₛ * (‖x.2‖ : ℂ) ^ 2)) := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  refine hprod.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [gaussKern_apply, ← Complex.exp_add]
  congr 1
  ring

theorem integrable_gaussReal {αₜ αₛ : ℝ} (hαₜ : 0 < αₜ) (hαₛ : 0 < αₛ) :
    Integrable (gaussReal αₜ αₛ) := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (-αₜ * t ^ 2)) :=
    integrable_exp_neg_mul_sq hαₜ
  have h2 : Integrable (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-αₛ * ‖u‖ ^ 2)) := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (show 0 < (αₛ : ℂ).re from hαₛ)
      0 (0 : EuclideanSpace ℝ (Fin 3))
    refine hc.re.congr (.of_forall fun u ↦ ?_)
    simp only [zero_mul, add_zero, ← ofReal_neg, ← ofReal_pow, ← ofReal_mul, ← ofReal_exp]
    rfl
  have hprod : Integrable (fun x : SpaceTime ↦
      Real.exp (-αₜ * x.1 ^ 2) * Real.exp (-αₛ * ‖x.2‖ ^ 2)) := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  refine hprod.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [gaussReal_apply, ← Real.exp_add]
  congr 1
  ring

theorem integrable_gaussKern_smul {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re)
    (v : STA) : Integrable (fun x : SpaceTime ↦ gaussKern αₜ αₛ x • v) :=
  (complexSmulCLM v).integrable_comp (integrable_gaussKern hαₜ hαₛ)

theorem integrable_gaussReal_smul {αₜ αₛ : ℝ} (hαₜ : 0 < αₜ) (hαₛ : 0 < αₛ)
    (v : STA) : Integrable (fun x : SpaceTime ↦ gaussReal αₜ αₛ x • v) :=
  (integrable_gaussReal hαₜ hαₛ).smul_const v

theorem memLp_gaussReal_two {αₜ αₛ : ℝ} (hαₜ : 0 < αₜ) (hαₛ : 0 < αₛ) (v : STA) :
    MemLp (fun x : SpaceTime ↦ gaussReal αₜ αₛ x • v) 2 volume := by
  have hcont : Continuous (fun x : SpaceTime ↦ gaussReal αₜ αₛ x • v) :=
    (continuous_gaussReal αₜ αₛ).smul continuous_const
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hint : Integrable (fun x : SpaceTime ↦ gaussReal (2 * αₜ) (2 * αₛ) x * ‖v‖ ^ 2) :=
    (integrable_gaussReal (by positivity) (by positivity)).mul_const (‖v‖ ^ 2)
  refine hint.congr (.of_forall fun x ↦ ?_)
  simp only [norm_smul, gaussReal_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- Complex Fourier-Gaussian amplitude $(\pi/\alpha_t)^{1/2}(\pi/\alpha_s)^{3/2}$. -/
noncomputable def gaussSftCoeff (αₜ αₛ : ℂ) : ℂ :=
  (Real.pi / αₜ) ^ (1 / 2 : ℂ) * (Real.pi / αₛ) ^ (3 / 2 : ℂ)

theorem gaussSftCoeff_apply (αₜ αₛ : ℂ) :
    gaussSftCoeff αₜ αₛ = (Real.pi / αₜ) ^ (1 / 2 : ℂ) * (Real.pi / αₛ) ^ (3 / 2 : ℂ) := by rfl

theorem gaussSftCoeff_ne_zero {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re) :
    gaussSftCoeff αₜ αₛ ≠ 0 := by
  have h1 : αₜ ≠ 0 := fun h ↦ by simp [h] at hαₜ
  have h2 : αₛ ≠ 0 := fun h ↦ by simp [h] at hαₛ
  have hd1 : (Real.pi : ℂ) / αₜ ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) h1
  have hd2 : (Real.pi : ℂ) / αₛ ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) h2
  rw [gaussSftCoeff]
  exact mul_ne_zero ((cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hd1)
    ((cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hd2)

theorem integral_gaussKern_phase {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re)
    (w : SpaceTime) (cₛ : ℂ) (hcₛ : cₛ ^ 2 = -1) :
    ∫ x : SpaceTime,
        Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) *
          gaussKern αₜ αₛ x * Complex.exp (cₛ * (⟪x.2, w.2⟫ : ℂ)) =
      gaussSftCoeff αₜ αₛ * gaussKern (1 / (4 * αₜ)) (1 / (4 * αₛ)) w := by
  have hαₜ_ne : αₜ ≠ 0 := fun h ↦ by simp [h] at hαₜ
  have hαₛ_ne : αₛ ≠ 0 := fun h ↦ by simp [h] at hαₛ
  have hrew : (fun x : SpaceTime ↦
        Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) *
          gaussKern αₜ αₛ x * Complex.exp (cₛ * (⟪x.2, w.2⟫ : ℂ))) =
      fun x : SpaceTime ↦
        Complex.exp (-αₜ * (x.1 : ℂ) ^ 2 + (-(w.1 : ℂ) * Complex.I) * (x.1 : ℂ) + 0) *
          Complex.exp (-αₛ * (‖x.2‖ : ℂ) ^ 2 + cₛ * (⟪w.2, x.2⟫ : ℂ)) := by
    funext x
    rw [gaussKern_apply, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      real_inner_comm w.2 x.2]
    congr 1
    simp only [ofReal_mul, ofReal_neg, add_zero]
    ring
  rw [hrew, Measure.volume_eq_prod, integral_prod_mul
    (fun t : ℝ ↦ Complex.exp (-αₜ * (t : ℂ) ^ 2 + (-(w.1 : ℂ) * Complex.I) * (t : ℂ) + 0))
    (fun u : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-αₛ * (‖u‖ : ℂ) ^ 2 + cₛ * (⟪w.2, u⟫ : ℂ)))]
  have ht : ∫ t : ℝ,
        Complex.exp (-αₜ * (t : ℂ) ^ 2 + (-(w.1 : ℂ) * Complex.I) * (t : ℂ) + 0) =
      (Real.pi / αₜ) ^ (1 / 2 : ℂ) * Complex.exp (-(1 / (4 * αₜ)) * (w.1 : ℂ) ^ 2) := by
    rw [integral_cexp_quadratic (show (-αₜ).re < 0 by simpa using hαₜ), neg_neg, zero_sub]
    congr 2
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp [hαₜ_ne]
    rw [hI2]
    ring
  have hs : ∫ u : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-αₛ * (‖u‖ : ℂ) ^ 2 + cₛ * (⟪w.2, u⟫ : ℂ)) =
      (Real.pi / αₛ) ^ (3 / 2 : ℂ) * Complex.exp (-(1 / (4 * αₛ)) * (‖w.2‖ : ℂ) ^ 2) := by
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hαₛ cₛ w.2, finrank_euclideanSpace_fin]
    congr 2
    rw [hcₛ]
    field_simp [hαₛ_ne]
  rw [ht, hs, gaussSftCoeff, gaussKern_apply, sub_eq_add_neg, Complex.exp_add]
  ring

theorem integral_gaussKern_zero {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re) :
    ∫ x : SpaceTime, gaussKern αₜ αₛ x = gaussSftCoeff αₜ αₛ := by
  have h := integral_gaussKern_phase hαₜ hαₛ 0 Complex.I Complex.I_sq
  have h0 : gaussKern (1 / (4 * αₜ)) (1 / (4 * αₛ)) 0 = 1 := by simp [gaussKern_apply]
  have heq : (fun x : SpaceTime ↦
        Complex.exp ((-((0 : SpaceTime).1) * x.1 : ℝ) * Complex.I) *
          gaussKern αₜ αₛ x * Complex.exp (Complex.I * (⟪x.2, (0 : SpaceTime).2⟫ : ℂ))) =
      gaussKern αₜ αₛ := by
    funext x; simp
  rw [heq, h0, mul_one] at h
  exact h

/-- Master SFT formula for complex space-time Gaussians with `STA` amplitude `v`. -/
theorem sft_gaussKern {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re)
    (v : STA) (w : SpaceTime) :
    sft (fun x ↦ gaussKern αₜ αₛ x • v) w =
      (gaussSftCoeff αₜ αₛ * gaussKern (1 / (4 * αₜ)) (1 / (4 * αₛ)) w) • v := by
  have hsplit_v : v = splitPlus v + splitMinus v := (splitPlus_add_splitMinus v).symm
  have hintegrand : (fun x : SpaceTime ↦
        expEt (-w.1 * x.1) * (gaussKern αₜ αₛ x • v) * expI3 (-⟪x.2, w.2⟫)) =
      fun x : SpaceTime ↦
        (Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
            Complex.exp ((⟪x.2, w.2⟫ : ℂ) * Complex.I)) • splitPlus v +
          (Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
            Complex.exp (-((⟪x.2, w.2⟫ : ℂ) * Complex.I))) • splitMinus v := by
    funext x
    conv_lhs => rw [hsplit_v, smul_add, mul_add, add_mul]
    rw [expEt_mul_complexSMul, complexSMul_splitPlus_mul_expI3,
      expEt_mul_complexSMul, complexSMul_splitMinus_mul_expI3]
    congr 2
    · simp only [ofReal_neg, neg_mul, neg_neg]; ring
    · simp only [ofReal_neg, neg_mul]; ring
  have h1 : Integrable (fun x : SpaceTime ↦
      Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
        Complex.exp ((⟪x.2, w.2⟫ : ℂ) * Complex.I)) := by
    have hrew : (fun x : SpaceTime ↦
          Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
            Complex.exp ((⟪x.2, w.2⟫ : ℂ) * Complex.I)) =
        fun x : SpaceTime ↦
          Complex.exp (-αₜ * (x.1 : ℂ) ^ 2 + (-(w.1 : ℂ) * Complex.I) * (x.1 : ℂ) + 0) *
            Complex.exp (-αₛ * (‖x.2‖ : ℂ) ^ 2 + Complex.I * (⟪w.2, x.2⟫ : ℂ)) := by
      funext x
      rw [gaussKern_apply, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        real_inner_comm w.2 x.2]
      congr 1; simp only [ofReal_mul, ofReal_neg, add_zero]; ring
    rw [hrew, Measure.volume_eq_prod]
    exact (integrable_cexp_quadratic hαₜ (-(w.1 : ℂ) * Complex.I) 0).mul_prod
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hαₛ Complex.I w.2)
  have h2 : Integrable (fun x : SpaceTime ↦
      Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
        Complex.exp (-((⟪x.2, w.2⟫ : ℂ) * Complex.I))) := by
    have hrew : (fun x : SpaceTime ↦
          Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
            Complex.exp (-((⟪x.2, w.2⟫ : ℂ) * Complex.I))) =
        fun x : SpaceTime ↦
          Complex.exp (-αₜ * (x.1 : ℂ) ^ 2 + (-(w.1 : ℂ) * Complex.I) * (x.1 : ℂ) + 0) *
            Complex.exp (-αₛ * (‖x.2‖ : ℂ) ^ 2 + (-Complex.I) * (⟪w.2, x.2⟫ : ℂ)) := by
      funext x
      rw [gaussKern_apply, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        real_inner_comm w.2 x.2]
      congr 1; simp only [ofReal_mul, ofReal_neg, add_zero]; ring
    rw [hrew, Measure.volume_eq_prod]
    exact (integrable_cexp_quadratic hαₜ (-(w.1 : ℂ) * Complex.I) 0).mul_prod
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hαₛ (-Complex.I) w.2)
  have hi1 : Integrable (fun x : SpaceTime ↦
      (Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
        Complex.exp ((⟪x.2, w.2⟫ : ℂ) * Complex.I)) • splitPlus v) :=
    (complexSmulCLM (splitPlus v)).integrable_comp h1
  have hi2 : Integrable (fun x : SpaceTime ↦
      (Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
        Complex.exp (-((⟪x.2, w.2⟫ : ℂ) * Complex.I))) • splitMinus v) :=
    (complexSmulCLM (splitMinus v)).integrable_comp h2
  rw [sft_apply, hintegrand, integral_add hi1 hi2,
    integral_complex_smul_const volume _ (splitPlus v) h1,
    integral_complex_smul_const volume _ (splitMinus v) h2]
  have hp := integral_gaussKern_phase hαₜ hαₛ w Complex.I Complex.I_sq
  have hm := integral_gaussKern_phase hαₜ hαₛ w (-Complex.I) (by rw [neg_sq, Complex.I_sq])
  have hpeq : (fun x : SpaceTime ↦
        Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
          Complex.exp (Complex.I * (⟪x.2, w.2⟫ : ℂ))) =
      fun x : SpaceTime ↦
        Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
          Complex.exp ((⟪x.2, w.2⟫ : ℂ) * Complex.I) := by
    funext x; rw [mul_comm Complex.I]
  have hmeq : (fun x : SpaceTime ↦
        Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
          Complex.exp ((-Complex.I) * (⟪x.2, w.2⟫ : ℂ))) =
      fun x : SpaceTime ↦
        Complex.exp ((-w.1 * x.1 : ℝ) * Complex.I) * gaussKern αₜ αₛ x *
          Complex.exp (-((⟪x.2, w.2⟫ : ℂ) * Complex.I)) := by
    funext x
    rw [show (-Complex.I) * (⟪x.2, w.2⟫ : ℂ) = -((⟪x.2, w.2⟫ : ℂ) * Complex.I) by ring]
  rw [← hpeq, ← hmeq, hp, hm, ← smul_add, ← hsplit_v]

theorem sft_gaussReal {αₜ αₛ : ℝ} (hαₜ : 0 < αₜ) (hαₛ : 0 < αₛ)
    (v : STA) (w : SpaceTime) :
    sft (fun x ↦ gaussReal αₜ αₛ x • v) w =
      (((Real.pi / αₜ) ^ (1 / 2 : ℝ) * (Real.pi / αₛ) ^ (3 / 2 : ℝ) *
        gaussReal (1 / (4 * αₜ)) (1 / (4 * αₛ)) w) • v) := by
  have hfn : (fun x : SpaceTime ↦ gaussReal αₜ αₛ x • v) =
      fun x ↦ gaussKern (αₜ : ℂ) (αₛ : ℂ) x • v := by
    funext x
    rw [gaussKern_ofReal, complexSMul_ofReal]
  rw [hfn, sft_gaussKern (show 0 < (αₜ : ℂ).re from hαₜ) (show 0 < (αₛ : ℂ).re from hαₛ) v w]
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have hcoe : gaussSftCoeff (αₜ : ℂ) (αₛ : ℂ) *
        gaussKern (1 / (4 * (αₜ : ℂ))) (1 / (4 * (αₛ : ℂ))) w =
      (((Real.pi / αₜ) ^ (1 / 2 : ℝ) * (Real.pi / αₛ) ^ (3 / 2 : ℝ) *
        gaussReal (1 / (4 * αₜ)) (1 / (4 * αₛ)) w : ℝ) : ℂ) := by
    rw [gaussSftCoeff, h12, h32, ← ofReal_div, ← ofReal_div,
      ← ofReal_cpow (div_pos Real.pi_pos hαₜ).le, ← ofReal_cpow (div_pos Real.pi_pos hαₛ).le,
      show (1 / (4 * (αₜ : ℂ))) = ((1 / (4 * αₜ) : ℝ) : ℂ) by push_cast; rfl,
      show (1 / (4 * (αₛ : ℂ))) = ((1 / (4 * αₛ) : ℝ) : ℂ) by push_cast; rfl,
      gaussKern_ofReal]
    push_cast
    rfl
  rw [hcoe, complexSMul_ofReal]

theorem sft_gaussReal_one (v : STA) (w : SpaceTime) :
    sft (fun x ↦ gaussReal 1 1 x • v) w = (Real.pi ^ 2 * gaussReal (1 / 4) (1 / 4) w) • v := by
  rw [sft_gaussReal one_pos one_pos]
  congr 1
  have hr : (Real.pi / 1) ^ (1 / 2 : ℝ) * (Real.pi / 1) ^ (3 / 2 : ℝ) = Real.pi ^ 2 := by
    rw [div_one, ← Real.rpow_add Real.pi_pos]
    norm_num
  rw [hr]
  norm_num

theorem invSft_eq_sft_neg (F : SpaceTime → STA) (x : SpaceTime) :
    invSft F x = ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • sft F (-x) := by
  rw [invSft_apply, sft_apply]
  congr 2
  funext w
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, inner_neg_right, real_inner_comm]
  rw [mul_comm w.1 x.1]

theorem invSft_gaussKern {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re)
    (v : STA) (x : SpaceTime) :
    invSft (fun w ↦ gaussKern αₜ αₛ w • v) x =
      (((1 / (2 * Real.pi)) ^ (4 : ℕ) : ℂ) * gaussSftCoeff αₜ αₛ *
        gaussKern (1 / (4 * αₜ)) (1 / (4 * αₛ)) x) • v := by
  rw [invSft_eq_sft_neg, sft_gaussKern hαₜ hαₛ, gaussKern_neg, ← complexSMul_ofReal, smul_smul]
  congr 1
  push_cast
  ring

theorem integrable_sft_gaussKern {αₜ αₛ : ℂ} (hαₜ : 0 < αₜ.re) (hαₛ : 0 < αₛ.re)
    (v : STA) : Integrable (sft (fun x ↦ gaussKern αₜ αₛ x • v)) := by
  have heq : sft (fun x ↦ gaussKern αₜ αₛ x • v) =
      fun w ↦ gaussKern (1 / (4 * αₜ)) (1 / (4 * αₛ)) w • (gaussSftCoeff αₜ αₛ • v) := by
    funext w
    rw [sft_gaussKern hαₜ hαₛ, mul_comm, ← smul_smul]
  rw [heq]
  exact integrable_gaussKern_smul (re_inv_four_mul_pos hαₜ) (re_inv_four_mul_pos hαₛ) _

theorem integrable_sft_gaussReal {αₜ αₛ : ℝ} (hαₜ : 0 < αₜ) (hαₛ : 0 < αₛ)
    (v : STA) : Integrable (sft (fun x ↦ gaussReal αₜ αₛ x • v)) := by
  have hfn : (fun x : SpaceTime ↦ gaussReal αₜ αₛ x • v) =
      fun x ↦ gaussKern (αₜ : ℂ) (αₛ : ℂ) x • v := by
    funext x; rw [gaussKern_ofReal, complexSMul_ofReal]
  rw [hfn]
  exact integrable_sft_gaussKern (show 0 < (αₜ : ℂ).re from hαₜ)
    (show 0 < (αₛ : ℂ).re from hαₛ) v

theorem sft_shift_spaceTime (φ : SpaceTime → STA) (t₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3)) (w : SpaceTime) :
    sft (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀)) w =
      expEt (-w.1 * t₀) * sft φ w * expI3 (⟪u₀, w.2⟫) := by
  have hmp1 : MeasurePreserving (fun t : ℝ ↦ t + t₀) volume volume :=
    (MeasurePreserving.id volume).add_right volume t₀
  have hmp2 : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 3) ↦ u + (-u₀)) volume volume :=
    (MeasurePreserving.id volume).add_right volume (-u₀)
  let e : SpaceTime ≃ₜ SpaceTime :=
    Homeomorph.prodCongr (Homeomorph.addRight t₀) (Homeomorph.addRight (-u₀))
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact hmp1.prod hmp2
  rw [sft_apply, sft_apply]
  have hcomp : ∫ z' : SpaceTime,
        expEt (-w.1 * z'.1) * φ (z'.1 - t₀, z'.2 + u₀) * expI3 (-⟪z'.2, w.2⟫) =
      ∫ a : SpaceTime,
        expEt (-w.1 * (a.1 + t₀)) * φ a * expI3 (-⟪a.2 - u₀, w.2⟫) := by
    have hch := hmp.integral_comp e.measurableEmbedding
      (fun z' : SpaceTime ↦ expEt (-w.1 * z'.1) * φ (z'.1 - t₀, z'.2 + u₀) * expI3 (-⟪z'.2, w.2⟫))
    simpa [e, Homeomorph.addRight, sub_eq_add_neg] using hch.symm
  rw [hcomp]
  have hrew : (fun a : SpaceTime ↦
        expEt (-w.1 * (a.1 + t₀)) * φ a * expI3 (-⟪a.2 - u₀, w.2⟫)) =
      fun a : SpaceTime ↦
        expEt (-w.1 * t₀) * (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫)) *
          expI3 (⟪u₀, w.2⟫) := by
    funext a
    have h1 : expEt (-w.1 * (a.1 + t₀)) = expEt (-w.1 * t₀) * expEt (-w.1 * a.1) := by
      rw [← expEt_add]; congr 1; ring
    have h2 : expI3 (-⟪a.2 - u₀, w.2⟫) = expI3 (-⟪a.2, w.2⟫) * expI3 (⟪u₀, w.2⟫) := by
      rw [← expI3_add, inner_sub_left]; congr 1; ring
    rw [h1, h2]
    noncomm_ring
  rw [hrew]
  let L : STA →L[ℝ] STA := (LinearMap.mulLeft ℝ (expEt (-w.1 * t₀))).toContinuousLinearMap
  let R : STA →L[ℝ] STA := (LinearMap.mulRight ℝ (expI3 (⟪u₀, w.2⟫))).toContinuousLinearMap
  by_cases hint : Integrable (fun a : SpaceTime ↦ expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫))
  · have hL := L.integral_comp_comm hint
    have hR := R.integral_comp_comm (L.integrable_comp hint)
    have hL' : ∫ a : SpaceTime, L (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫)) =
        expEt (-w.1 * t₀) * ∫ a : SpaceTime, expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫) :=
      hL
    have hR' : ∫ a : SpaceTime, R (L (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫))) =
        (∫ a : SpaceTime, L (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫))) *
          expI3 (⟪u₀, w.2⟫) :=
      hR
    have hfun : (fun a : SpaceTime ↦
          expEt (-w.1 * t₀) * (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫)) *
            expI3 (⟪u₀, w.2⟫)) =
        fun a : SpaceTime ↦ R (L (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫))) := by
      funext a; rfl
    rw [hfun, hR', hL']
  · have hnot : ¬Integrable (fun a : SpaceTime ↦
        expEt (-w.1 * t₀) * (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫)) *
          expI3 (⟪u₀, w.2⟫)) := by
      intro hgood
      apply hint
      let L' : STA →L[ℝ] STA := (LinearMap.mulLeft ℝ (expEt (w.1 * t₀))).toContinuousLinearMap
      let R' : STA →L[ℝ] STA :=
        (LinearMap.mulRight ℝ (expI3 (-⟪u₀, w.2⟫))).toContinuousLinearMap
      have hg := R'.integrable_comp (L'.integrable_comp hgood)
      refine hg.congr (.of_forall fun a ↦ ?_)
      simp only [L', R', LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      calc (expEt (w.1 * t₀) *
            (expEt (-w.1 * t₀) * (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫)) *
              expI3 (⟪u₀, w.2⟫))) * expI3 (-⟪u₀, w.2⟫)
          = (expEt (w.1 * t₀) * expEt (-w.1 * t₀)) *
              (expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫)) *
              (expI3 (⟪u₀, w.2⟫) * expI3 (-⟪u₀, w.2⟫)) := by noncomm_ring
        _ = expEt (-w.1 * a.1) * φ a * expI3 (-⟪a.2, w.2⟫) := by
            rw [← expEt_add, neg_mul, add_neg_cancel, expEt_zero, expI3_mul_neg]; noncomm_ring
    rw [integral_undef hint, integral_undef hnot, mul_zero, zero_mul]

theorem integrable_sft_shift_spaceTime {φ : SpaceTime → STA} (t₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3)) (hφ : Integrable φ) (hs : Integrable (sft φ)) :
    Integrable (sft (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀))) := by
  have heq : sft (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀)) =
      fun w ↦ expEt (-w.1 * t₀) * sft φ w * expI3 (⟪u₀, w.2⟫) :=
    funext (sft_shift_spaceTime φ t₀ u₀)
  rw [heq]
  have hcont : Continuous (fun w : SpaceTime ↦
      expEt (-w.1 * t₀) * sft φ w * expI3 (⟪u₀, w.2⟫)) := by
    rw [← heq, show sft (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀)) =
      fun w : SpaceTime ↦ ∫ z' : SpaceTime,
        expEt (-w.1 * z'.1) * φ (z'.1 - t₀, z'.2 + u₀) * expI3 (-⟪z'.2, w.2⟫) from
      funext (sft_apply _)]
    refine continuous_of_dominated
      (bound := fun z' : SpaceTime ↦ ‖φ (z'.1 - t₀, z'.2 + u₀)‖) ?_ ?_ ?_ ?_
    · intro w
      have hc1 : Continuous (fun z' : SpaceTime ↦ expEt (-w.1 * z'.1)) :=
        continuous_expEt.comp (continuous_const.mul continuous_fst)
      have hc2 : Continuous (fun z' : SpaceTime ↦ expI3 (-⟪z'.2, w.2⟫)) :=
        continuous_expI3.comp (continuous_snd.inner continuous_const).neg
      have hφ_shift : AEStronglyMeasurable (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀))
          volume := by
        let e : SpaceTime ≃ₜ SpaceTime :=
          Homeomorph.prodCongr (Homeomorph.addRight (-t₀)) (Homeomorph.addRight u₀)
        have hmp : MeasurePreserving e volume volume := by
          rw [Measure.volume_eq_prod]
          exact ((MeasurePreserving.id volume).add_right volume (-t₀)).prod
            ((MeasurePreserving.id volume).add_right volume u₀)
        have hcomp : (fun z' : SpaceTime ↦ φ (z'.1 - t₀, z'.2 + u₀)) = fun z' ↦ φ (e z') := by
          funext z'; rw [sub_eq_add_neg]; rfl
        rw [hcomp]
        exact (hmp.integrable_comp_of_integrable hφ).aestronglyMeasurable
      exact (hc1.aestronglyMeasurable.mul hφ_shift).mul hc2.aestronglyMeasurable
    · intro w
      exact .of_forall fun z' ↦ le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
    · let e : SpaceTime ≃ₜ SpaceTime :=
        Homeomorph.prodCongr (Homeomorph.addRight (-t₀)) (Homeomorph.addRight u₀)
      have hmp : MeasurePreserving e volume volume := by
        rw [Measure.volume_eq_prod]
        exact ((MeasurePreserving.id volume).add_right volume (-t₀)).prod
          ((MeasurePreserving.id volume).add_right volume u₀)
      exact (hmp.integrable_comp_of_integrable hφ.norm).congr
        (.of_forall fun z' ↦ by dsimp only; rw [sub_eq_add_neg]; rfl)
    · refine .of_forall fun z' ↦ ?_
      have hc1 : Continuous (fun w : SpaceTime ↦ expEt (-w.1 * z'.1)) :=
        continuous_expEt.comp (continuous_fst.neg.mul continuous_const)
      have hc2 : Continuous (fun w : SpaceTime ↦ expI3 (-⟪z'.2, w.2⟫)) :=
        continuous_expI3.comp (continuous_const.inner continuous_snd).neg
      exact (hc1.mul continuous_const).mul hc2
  refine hs.norm.mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)

/-- Closed-form space-time convolution of two unit Gaussians. -/
theorem stConv_gaussReal_one (u₁ u₂ : STA) (x : SpaceTime) :
    stConv (fun y ↦ gaussReal 1 1 y • u₁) (fun z ↦ gaussReal 1 1 z • u₂) x =
      (Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) x) • (u₁ * u₂) := by
  rw [stConv_apply]
  have hrew : (fun y : SpaceTime ↦
        (gaussReal 1 1 y • u₁) * (gaussReal 1 1 (x - y) • u₂)) =
      fun y : SpaceTime ↦
        (Real.exp (-2 * (y.1 - x.1 / 2) ^ 2 - 2 * ‖y.2 - (1 / 2 : ℝ) • x.2‖ ^ 2) *
          gaussReal (1 / 2) (1 / 2) x) • (u₁ * u₂) := by
    funext y
    rw [smul_mul_smul_comm, gaussReal_apply, gaussReal_apply, gaussReal_apply, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    have hsp : ‖x.2 - y.2‖ ^ 2 + ‖y.2‖ ^ 2 =
        2 * ‖y.2 - (1 / 2 : ℝ) • x.2‖ ^ 2 + (1 / 2 : ℝ) * ‖x.2‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow, inner_smul_right,
        real_inner_comm y.2 x.2]
      ring
    simp only [Prod.fst_sub, Prod.snd_sub, one_mul, neg_mul]
    linarith [hsp]
  rw [hrew, integral_smul_const]
  congr 1
  let e : SpaceTime ≃ₜ SpaceTime :=
    Homeomorph.prodCongr (Homeomorph.addRight (x.1 / 2)) (Homeomorph.addRight ((1 / 2 : ℝ) • x.2))
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact ((MeasurePreserving.id volume).add_right volume (x.1 / 2)).prod
      ((MeasurePreserving.id volume).add_right volume ((1 / 2 : ℝ) • x.2))
  have hshift : ∫ y : SpaceTime,
        Real.exp (-2 * (y.1 - x.1 / 2) ^ 2 - 2 * ‖y.2 - (1 / 2 : ℝ) • x.2‖ ^ 2) *
          gaussReal (1 / 2) (1 / 2) x =
      (∫ a : SpaceTime, Real.exp (-2 * a.1 ^ 2 - 2 * ‖a.2‖ ^ 2)) *
        gaussReal (1 / 2) (1 / 2) x := by
    rw [integral_mul_const]
    congr 1
    have hcomp := hmp.integral_comp e.measurableEmbedding
      (fun y : SpaceTime ↦
        Real.exp (-2 * (y.1 - x.1 / 2) ^ 2 - 2 * ‖y.2 - (1 / 2 : ℝ) • x.2‖ ^ 2))
    rw [← hcomp]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    simp [e, add_sub_cancel_right]
  rw [hshift, mul_comm]
  have hval : ∫ a : SpaceTime, Real.exp (-2 * a.1 ^ 2 - 2 * ‖a.2‖ ^ 2) = Real.pi ^ 2 / 4 := by
    have hprod : (fun a : SpaceTime ↦ Real.exp (-2 * a.1 ^ 2 - 2 * ‖a.2‖ ^ 2)) =
        fun a : SpaceTime ↦ Real.exp (-2 * a.1 ^ 2) * Real.exp (-2 * ‖a.2‖ ^ 2) := by
      funext a; rw [← Real.exp_add]; congr 1; ring
    rw [hprod, Measure.volume_eq_prod,
      integral_prod_mul (fun t : ℝ ↦ Real.exp (-2 * t ^ 2))
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-2 * ‖u‖ ^ 2)),
      integral_gaussian, GaussianFourier.integral_rexp_neg_mul_sq_norm two_pos,
      finrank_euclideanSpace_fin]
    have h1 : Real.sqrt (Real.pi / 2) = (Real.pi / 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [h1, ← Real.rpow_add (by positivity)]
    norm_num
    ring
  rw [hval]
  ring

/-- Exact closed-form evaluation of `eightTermSplitConv` on unit Gaussians. -/
theorem eightTermSplitConv_gaussReal_one (u₁ u₂ : STA) (x : SpaceTime) :
    eightTermSplitConv (fun y ↦ gaussReal 1 1 y • u₁) (fun z ↦ gaussReal 1 1 z • u₂) x =
      (Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) x) • (u₁ * u₂) := by
  have hrefl : ∀ (φ₁ φ₂ : Fin 2) (w : STA),
      reflectST φ₁ φ₂ (fun z ↦ gaussReal 1 1 z • w) = fun z ↦ gaussReal 1 1 z • w := by
    intro φ₁ φ₂ w
    funext z
    rw [reflectST_apply]
    congr 1
    rw [gaussReal_apply, gaussReal_apply]
    split_ifs <;> simp
  have hsp : ∀ (φ : STA →ₗ[ℝ] STA) (w : STA),
      (fun y : SpaceTime ↦ φ (gaussReal 1 1 y • w)) = fun y ↦ gaussReal 1 1 y • φ w := by
    intro φ w; funext y; exact map_smul φ _ _
  have hrx : gaussReal (1 / 2) (1 / 2) (x.1, -x.2) = gaussReal (1 / 2) (1 / 2) x := by
    simp [gaussReal_apply]
  rw [eightTermSplitConv_apply]
  dsimp only
  simp only [hrefl, stConv_gaussReal_one, hrx, map_smul, ← smul_add]
  congr 1
  have hu₁ : u₁ = splitPlus u₁ + splitMinus u₁ := (splitPlus_add_splitMinus u₁).symm
  have hu₂ : u₂ = splitPlus u₂ + splitMinus u₂ := (splitPlus_add_splitMinus u₂).symm
  have hs11 := (splitPlus_add_splitMinus (splitPlus u₁ * splitPlus u₂)).symm
  have hs10 := (splitPlus_add_splitMinus (splitPlus u₁ * splitMinus u₂)).symm
  have hs01 := (splitPlus_add_splitMinus (splitMinus u₁ * splitPlus u₂)).symm
  have hs00 := (splitPlus_add_splitMinus (splitMinus u₁ * splitMinus u₂)).symm
  calc splitPlus (splitPlus u₁ * splitPlus u₂) + splitMinus (splitPlus u₁ * splitPlus u₂) +
          splitPlus (splitPlus u₁ * splitMinus u₂) + splitMinus (splitPlus u₁ * splitMinus u₂) +
          splitPlus (splitMinus u₁ * splitPlus u₂) + splitMinus (splitMinus u₁ * splitPlus u₂) +
          splitPlus (splitMinus u₁ * splitMinus u₂) + splitMinus (splitMinus u₁ * splitMinus u₂)
      = (splitPlus (splitPlus u₁ * splitPlus u₂) + splitMinus (splitPlus u₁ * splitPlus u₂)) +
          (splitPlus (splitPlus u₁ * splitMinus u₂) + splitMinus (splitPlus u₁ * splitMinus u₂)) +
          (splitPlus (splitMinus u₁ * splitPlus u₂) + splitMinus (splitMinus u₁ * splitPlus u₂)) +
          (splitPlus (splitMinus u₁ * splitMinus u₂) +
            splitMinus (splitMinus u₁ * splitMinus u₂)) := by abel
    _ = splitPlus u₁ * splitPlus u₂ + splitPlus u₁ * splitMinus u₂ +
          splitMinus u₁ * splitPlus u₂ + splitMinus u₁ * splitMinus u₂ := by
          rw [← hs11, ← hs10, ← hs01, ← hs00]
    _ = (splitPlus u₁ + splitMinus u₁) * (splitPlus u₂ + splitMinus u₂) := by noncomm_ring
    _ = u₁ * u₂ := by rw [← hu₁, ← hu₂]

/-! ### Closed-form Chirped Gaussian Two-Sided LCST and Integrability -/

theorem gaussKern_scale (γₜ γₛ : ℂ) (b₁ b₂ : ℝ) (w : SpaceTime) :
    gaussKern γₜ γₛ (w.1 / b₁, (1 / b₂) • w.2) =
      gaussKern (γₜ / (b₁ : ℂ) ^ 2) (γₛ / (b₂ : ℂ) ^ 2) w := by
  have hn : (‖(1 / b₂) • w.2‖ : ℂ) ^ 2 = ((1 / b₂ : ℝ) : ℂ) ^ 2 * (‖w.2‖ : ℂ) ^ 2 := by
    rw [← ofReal_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  rw [gaussKern_apply, gaussKern_apply]
  dsimp only
  rw [hn]
  push_cast
  congr 1
  ring

private theorem re_one_add_I_mul (r : ℝ) : ((1 : ℂ) + Complex.I * (r : ℂ)).re = 1 := by
  simp

private theorem re_one_sub_I_mul (r : ℝ) : ((1 : ℂ) - Complex.I * (r : ℂ)).re = 1 := by
  simp

/-- Closed-form two-sided LCST evaluation on unit Gaussians `fun x ↦ gaussReal 1 1 x • v`
for any $B_1, B_2 \neq 0$. -/
theorem twoSidedLcst_gaussReal_one {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (v : STA) (w : SpaceTime) :
    let c : ℝ := (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)
    let β₁ : ℂ := (1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ)
    let β₂p : ℂ := (1 : ℂ) + Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
    let β₂m : ℂ := (1 : ℂ) - Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
    twoSidedLcst M₁ M₂ (fun x ↦ gaussReal 1 1 x • v) w =
      c • (expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) *
        (gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2)
            ((1 / (4 * β₂p)) / (M₂ 0 1 : ℂ) ^ 2) w •
            (gaussSftCoeff β₁ β₂p • splitPlus v) +
          gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2)
            ((1 / (4 * β₂m)) / (M₂ 0 1 : ℂ) ^ 2) w •
            (gaussSftCoeff β₁ β₂m • splitMinus v)) *
        expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) := by
  intro c β₁ β₂p β₂m
  have hβ₁ : 0 < β₁.re := by rw [show β₁.re = 1 from re_one_sub_I_mul _]; exact one_pos
  have hβ₂p : 0 < β₂p.re := by rw [show β₂p.re = 1 from re_one_add_I_mul _]; exact one_pos
  have hβ₂m : 0 < β₂m.re := by rw [show β₂m.re = 1 from re_one_sub_I_mul _]; exact one_pos
  have hchirp_eq : (fun x : SpaceTime ↦
        expEt (M₁ 0 0 * x.1 ^ 2 / (2 * M₁ 0 1)) * (gaussReal 1 1 x • v) *
          expI3 (M₂ 0 0 / (2 * M₂ 0 1) * ‖x.2‖ ^ 2)) =
      fun x : SpaceTime ↦
        gaussKern β₁ β₂p x • splitPlus v + gaussKern β₁ β₂m x • splitMinus v := by
    funext x
    have hv : v = splitPlus v + splitMinus v := (splitPlus_add_splitMinus v).symm
    conv_lhs => rw [hv, smul_add, mul_add, add_mul, ← complexSMul_ofReal, ← complexSMul_ofReal]
    rw [expEt_mul_complexSMul, complexSMul_splitPlus_mul_expI3,
      expEt_mul_complexSMul, complexSMul_splitMinus_mul_expI3]
    congr 2
    · rw [gaussKern_apply, gaussReal_apply, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [β₁, β₂p, ofReal_div, ofReal_sub, ofReal_mul, ofReal_neg, ofReal_one, ofReal_pow,
        ofReal_ofNat]
      ring
    · rw [gaussKern_apply, gaussReal_apply, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [β₁, β₂m, ofReal_div, ofReal_sub, ofReal_mul, ofReal_neg, ofReal_one, ofReal_pow,
        ofReal_ofNat]
      ring
  have hsft_add : ∀ u : SpaceTime,
      sft (fun x ↦ gaussKern β₁ β₂p x • splitPlus v + gaussKern β₁ β₂m x • splitMinus v) u =
        sft (fun x ↦ gaussKern β₁ β₂p x • splitPlus v) u +
          sft (fun x ↦ gaussKern β₁ β₂m x • splitMinus v) u := by
    intro u
    have hint : ∀ (γ₁ γ₂ : ℂ) (q : STA), 0 < γ₁.re → 0 < γ₂.re →
        Integrable (fun x : SpaceTime ↦
          expEt (-u.1 * x.1) * (gaussKern γ₁ γ₂ x • q) * expI3 (-⟪x.2, u.2⟫)) := by
      intro γ₁ γ₂ q h1 h2
      refine (integrable_gaussKern_smul h1 h2 q).norm.mono' ?_ (.of_forall fun x ↦ ?_)
      · have hc1 : Continuous (fun x : SpaceTime ↦ expEt (-u.1 * x.1)) :=
          continuous_expEt.comp (continuous_const.mul continuous_fst)
        have hc2 : Continuous (fun x : SpaceTime ↦ expI3 (-⟪x.2, u.2⟫)) :=
          continuous_expI3.comp (continuous_snd.inner continuous_const).neg
        have hgq : Continuous (fun x : SpaceTime ↦ gaussKern γ₁ γ₂ x • q) :=
          (complexSmulCLM q).continuous.comp (continuous_gaussKern γ₁ γ₂)
        exact (hc1.aestronglyMeasurable.mul hgq.aestronglyMeasurable).mul
          hc2.aestronglyMeasurable
      · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
    rw [sft_apply, sft_apply, sft_apply,
      ← integral_add (hint β₁ β₂p (splitPlus v) hβ₁ hβ₂p)
        (hint β₁ β₂m (splitMinus v) hβ₁ hβ₂m)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    noncomm_ring
  rw [twoSidedLcst_eq_sft_chirp hb₁ hb₂, hchirp_eq, hsft_add,
    sft_gaussKern hβ₁ hβ₂p, sft_gaussKern hβ₁ hβ₂m, gaussKern_scale, gaussKern_scale]
  simp only [c, mul_comm (gaussSftCoeff _ _), ← smul_smul]

/-- Integrability of `twoSidedLcst M₁ M₂ (fun x ↦ gaussReal 1 1 x • v)` for $B_1, B_2 \neq 0$.
-/
theorem integrable_twoSidedLcst_gaussReal_one {M₁ M₂ : SL(2, ℝ)}
    (hb₁ : M₁ 0 1 ≠ 0) (hb₂ : M₂ 0 1 ≠ 0) (v : STA) :
    Integrable (twoSidedLcst M₁ M₂ (fun x ↦ gaussReal 1 1 x • v)) := by
  let c : ℝ := (1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|)) * lcstScale (M₂ 0 1)
  let β₁ : ℂ := (1 : ℂ) - Complex.I * ((M₁ 0 0 / (2 * M₁ 0 1) : ℝ) : ℂ)
  let β₂p : ℂ := (1 : ℂ) + Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
  let β₂m : ℂ := (1 : ℂ) - Complex.I * ((M₂ 0 0 / (2 * M₂ 0 1) : ℝ) : ℂ)
  have hβ₁ : 0 < β₁.re := by rw [show β₁.re = 1 from re_one_sub_I_mul _]; exact one_pos
  have hβ₂p : 0 < β₂p.re := by rw [show β₂p.re = 1 from re_one_add_I_mul _]; exact one_pos
  have hβ₂m : 0 < β₂m.re := by rw [show β₂m.re = 1 from re_one_sub_I_mul _]; exact one_pos
  let gScaled : SpaceTime → STA := fun w ↦
    gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2) ((1 / (4 * β₂p)) / (M₂ 0 1 : ℂ) ^ 2) w •
      (gaussSftCoeff β₁ β₂p • splitPlus v) +
    gaussKern ((1 / (4 * β₁)) / (M₁ 0 1 : ℂ) ^ 2) ((1 / (4 * β₂m)) / (M₂ 0 1 : ℂ) ^ 2) w •
      (gaussSftCoeff β₁ β₂m • splitMinus v)
  have hgScaled_int : Integrable gScaled :=
    (integrable_gaussKern_smul (re_div_sq_pos (re_inv_four_mul_pos hβ₁) hb₁)
      (re_div_sq_pos (re_inv_four_mul_pos hβ₂p) hb₂) _).add
      (integrable_gaussKern_smul (re_div_sq_pos (re_inv_four_mul_pos hβ₁) hb₁)
        (re_div_sq_pos (re_inv_four_mul_pos hβ₂m) hb₂) _)
  have htwo_eq : twoSidedLcst M₁ M₂ (fun x ↦ gaussReal 1 1 x • v) =
      fun w ↦ c • (expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1)) * gScaled w *
        expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) :=
    funext (twoSidedLcst_gaussReal_one hb₁ hb₂ v)
  rw [htwo_eq]
  refine (hgScaled_int.norm.const_mul |c|).mono' ?_ (.of_forall fun w ↦ ?_)
  · have hc1 : Continuous (fun w : SpaceTime ↦ expEt (M₁ 1 1 * w.1 ^ 2 / (2 * M₁ 0 1))) :=
      continuous_expEt.comp (by fun_prop)
    have hc2 : Continuous (fun w : SpaceTime ↦ expI3 (M₂ 1 1 / (2 * M₂ 0 1) * ‖w.2‖ ^ 2)) :=
      continuous_expI3.comp (by fun_prop)
    exact ((hc1.aestronglyMeasurable.mul hgScaled_int.aestronglyMeasurable).mul
      hc2.aestronglyMeasurable).const_smul c
  · rw [norm_smul, Real.norm_eq_abs, norm_expEt_mul_mul_expI3]

end Papers.arxiv_2405_10990
