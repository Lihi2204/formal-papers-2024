module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.ProbabilityFlowODE
public import Papers.arxiv_2410_23285.ProbabilityFlowInvariance

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Probability Flow Jacobian Determinant ODE and Log-Density Evolution

Formalizes Jacobi's determinant ODE along the probability flow ODE (`eq:partial-derivative-x`),
positivity of the flow Jacobian determinants, change-of-variables density transformation, and
the exact log-density derivative along ODE trajectories (`proof-lemma-score-derivative.tex`).

## Main declarations

* `hasDerivAt_det_fderiv_probFlowHeat`, `det_fderiv_probFlowHeat_pos`, `det_fderiv_probFlow_pos`
* `hasDerivAt_log_det_fderiv_rescaled_probFlow`, `det_fderiv_rescaled_probFlow_eq`
* `tildeDensity_comp_probFlow_mul_abs_det`, `hasDerivAt_log_rescaledDensity_probFlow`,
  `sub_log_tildeDensity_probFlow_eq`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Operator NNReal RealInnerProductSpace
open scoped Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory Real

/-! ### Jacobian Determinant ODE (`eq:partial-derivative-x`) and Log-Density Derivative -/

section JacobianAndDensity

private lemma det_fderiv_probFlowHeat_ne_zero {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (fderiv ℝ (probFlowHeat P₀ s₀ s) y₀ :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcomp : (fderiv ℝ (probFlowHeat P₀ s s₀) (probFlowHeat P₀ s₀ s y₀)).comp
      (fderiv ℝ (probFlowHeat P₀ s₀ s) y₀) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp y₀ ((contDiff_probFlowHeat P₀ hs hs₀).differentiable (by simp) _)
        ((contDiff_probFlowHeat P₀ hs₀ hs).differentiable (by simp) y₀),
      show probFlowHeat P₀ s s₀ ∘ probFlowHeat P₀ s₀ s = id from
        funext (probFlowHeat_inv P₀ hs₀ hs), fderiv_id]
  have hdet := congrArg (fun T : E →L[ℝ] E ↦ LinearMap.det (T : E →ₗ[ℝ] E)) hcomp
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

/-- Jacobi derivative formula for the spatial Jacobian determinant of `probFlowHeat`:
`d/ds det (D_y probFlowHeat P₀ s₀ s y₀) = -tr(D_y gradLogHeatConv P₀ s y_s) * det(...)`. -/
theorem hasDerivAt_det_fderiv_probFlowHeat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ LinearMap.det (fderiv ℝ (probFlowHeat P₀ s₀ r) y₀ :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
      (-(LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradLogHeatConv P₀ s) (probFlowHeat P₀ s₀ s y₀) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) *
        LinearMap.det (fderiv ℝ (probFlowHeat P₀ s₀ s) y₀ :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) s := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : (E →L[ℝ] E) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ⟨(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap,
      Matrix.continuous_toEuclideanCLM_symm⟩
  have hdet_eq (T : E →L[ℝ] E) : (L T).det = LinearMap.det (T : E →ₗ[ℝ] E) := by
    rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ) (L T), ContinuousLinearMap.det]
    exact congrArg (fun S : E →L[ℝ] E ↦ LinearMap.det (S : E →ₗ[ℝ] E))
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply T)
  have htrace_eq (G : E →L[ℝ] E) : Matrix.trace (L G) = LinearMap.trace ℝ E (G : E →ₗ[ℝ] E) := by
    let bE := EuclideanSpace.basisFun (Fin d) ℝ
    rw [LinearMap.trace_eq_sum_inner (G : E →ₗ[ℝ] E) bE, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hGG : G (bE i) i = ∑ j, L G i j * bE i j := by
      conv_lhs => rw [← (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply G]
      exact Matrix.toEuclideanCLM_apply_apply (L G) (bE i) i
    rw [Matrix.diag_apply, ← bE.repr_apply_apply, EuclideanSpace.basisFun_repr]
    change L G i i = G (bE i) i; rw [hGG]; simp [bE, EuclideanSpace.basisFun_apply]
  let G := fderiv ℝ (gradLogHeatConv P₀ s) (probFlowHeat P₀ s₀ s y₀)
  let J := fderiv ℝ (probFlowHeat P₀ s₀ s) y₀
  have hunit : IsUnit (L J).det := by
    rw [hdet_eq]; exact isUnit_iff_ne_zero.mpr (det_fderiv_probFlowHeat_ne_zero P₀ hs₀ hs y₀)
  have hd := (Matrix.hasFDerivAt_det hunit).comp_hasDerivAt s
    (L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_fderiv_probFlowHeat P₀ hs₀ hs y₀))
  rw [show (Matrix.det ∘ ⇑L ∘ fun r ↦ fderiv ℝ (probFlowHeat P₀ s₀ r) y₀) = fun r ↦
    LinearMap.det (fderiv ℝ (probFlowHeat P₀ s₀ r) y₀ : E →ₗ[ℝ] E) from funext fun r ↦
      hdet_eq _] at hd
  refine hd.congr_deriv ?_
  change (L J).det * Matrix.trace ((L J)⁻¹ * L (-(G.comp J))) = _
  rw [show L (-(G.comp J)) = -(L G * L J) by
      rw [map_neg]; congr 1; exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.map_mul G J,
    mul_neg, Matrix.trace_neg, ← Matrix.mul_assoc, Matrix.trace_mul_comm ((L J)⁻¹ * L G),
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, one_mul, htrace_eq, hdet_eq]; ring

/-- Positivity of the spatial Jacobian determinant of `probFlowHeat` (`s₀, s > 0`). -/
theorem det_fderiv_probFlowHeat_pos {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    0 < LinearMap.det (fderiv ℝ (probFlowHeat P₀ s₀ s) y₀ :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hDs₀ : LinearMap.det (fderiv ℝ (probFlowHeat P₀ s₀ s₀) y₀ : E →ₗ[ℝ] E) = 1 := by
    simp [show probFlowHeat P₀ s₀ s₀ = id from funext (probFlowHeat_init P₀ s₀), fderiv_id]
  have hcont : ContinuousOn (fun r ↦ LinearMap.det (fderiv ℝ (probFlowHeat P₀ s₀ r) y₀ :
      E →ₗ[ℝ] E)) (Set.uIcc s₀ s) := fun r hr ↦ (hasDerivAt_det_fderiv_probFlowHeat P₀ hs₀
    (by rcases Set.mem_uIcc.mp hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)
    y₀).continuousAt.continuousWithinAt
  by_contra hle; push Not at hle
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hcont
    (Set.mem_uIcc.mpr (Or.inr ⟨hle, hDs₀ ▸ zero_le_one⟩))
  exact det_fderiv_probFlowHeat_ne_zero P₀ hs₀
    (by rcases Set.mem_uIcc.mp hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith) y₀ hr0

private lemma probFlow_rescaled_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) :
    (fun y ↦ (√(1 - τ))⁻¹ • probFlow P₀ τ₀ τ (√(1 - τ₀) • y)) =
      probFlowHeat P₀ (heatTime τ₀) (heatTime τ) := funext fun y ↦ by
  simp [probFlow_def, smul_smul, (Real.sqrt_pos.mpr (sub_pos.mpr hτ.2)).ne',
    (Real.sqrt_pos.mpr (sub_pos.mpr hτ₀.2)).ne']

private lemma fderiv_probFlow_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (probFlow P₀ τ₀ τ) x = (√(1 - τ) * (√(1 - τ₀))⁻¹) •
      fderiv ℝ (probFlowHeat P₀ (heatTime τ₀) (heatTime τ)) ((√(1 - τ₀))⁻¹ • x) := by
  have hcomp := (((contDiff_probFlowHeat P₀ (heatTime_pos hτ₀) (heatTime_pos hτ)).differentiable
    (by simp) ((√(1 - τ₀))⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (√(1 - τ₀))⁻¹)).const_smul √(1 - τ)
  rw [show probFlow P₀ τ₀ τ = √(1 - τ) •
      probFlowHeat P₀ (heatTime τ₀) (heatTime τ) ∘ HSMul.hSMul (√(1 - τ₀))⁻¹ from
    funext (probFlow_def P₀ τ₀ τ), hcomp.fderiv, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, smul_smul]

private lemma sqrt_mul_inv_pow {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (√a * (√b)⁻¹) ^ d = a ^ ((d : ℝ) / 2) / b ^ ((d : ℝ) / 2) := by
  rw [mul_pow, inv_pow, ← div_eq_mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
  congr 2 <;> ring

/-- Positivity of the spatial Jacobian determinant of `probFlow` (`τ₀, τ ∈ (0, 1)`). -/
theorem det_fderiv_probFlow_pos {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < LinearMap.det (fderiv ℝ (probFlow P₀ τ₀ τ) x :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [fderiv_probFlow_eq P₀ hτ₀ hτ x, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  exact mul_pos (pow_pos (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hτ.2))
    (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hτ₀.2)))) _)
    (det_fderiv_probFlowHeat_pos P₀ (heatTime_pos hτ₀) (heatTime_pos hτ) _)

private lemma fderiv_gradLogHeatConv_eq_tildeJ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradLogHeatConv P₀ (heatTime τ)) y =
      (1 - τ) ^ 2 • tildeJ P₀ τ (√(1 - τ) • y) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2; have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have heq : gradLogHeatConv P₀ (heatTime τ) =
      fun u ↦ √(1 - τ) • tildeScore P₀ τ (√(1 - τ) • u) := funext fun u ↦ by
    rw [tildeScore_eq_gradLogHeatConv P₀ hτ, smul_smul, mul_inv_cancel₀ hs1τ.ne', one_smul,
      smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul]
  have hcomp := (((contDiff_tildeScore P₀ hτ).differentiable (by simp)
    (√(1 - τ) • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul √(1 - τ))).const_smul √(1 - τ)
  change HasFDerivAt (fun u ↦ √(1 - τ) • tildeScore P₀ τ (√(1 - τ) • u)) _ y at hcomp
  rw [heq, hcomp.fderiv, tildeJ_def, tildeJacobian_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, smul_smul, smul_smul, Real.mul_self_sqrt h1τ.le, sq,
    mul_assoc, mul_inv_cancel₀ h1τ.ne', mul_one]

/-- Derivative of `log det (∂ (x_r^⋆ / √(1 - r)) / ∂ (x_{τ₀}^⋆ / √(1 - τ₀)))` along the
probability flow ODE (`eq:partial-derivative-x`). -/
theorem hasDerivAt_log_det_fderiv_rescaled_probFlow {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {τ₀ τ : ℝ}
    (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) (y₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ Real.log (LinearMap.det
      (fderiv ℝ (fun y ↦ (√(1 - r))⁻¹ • probFlow P₀ τ₀ r (√(1 - τ₀) • y)) y₀ :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))))
      (-(1 / 2) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (tildeJ P₀ τ (probFlow P₀ τ₀ τ (√(1 - τ₀) • y₀)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) τ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsτ₀ : 0 < √(1 - τ₀) := Real.sqrt_pos.mpr (sub_pos.mpr hτ₀.2)
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hdet_pos := det_fderiv_probFlowHeat_pos P₀ (heatTime_pos hτ₀) (heatTime_pos hτ) y₀
  have hd_heat := ((hasDerivAt_det_fderiv_probFlowHeat P₀ (heatTime_pos hτ₀) (heatTime_pos hτ)
    y₀).log hdet_pos.ne').scomp τ (hasDerivAt_heatTime hτ.2.ne)
  dsimp only [Function.comp_def] at hd_heat
  have hev : (fun r ↦ Real.log (LinearMap.det (fderiv ℝ (fun y ↦ (√(1 - r))⁻¹ •
        probFlow P₀ τ₀ r (√(1 - τ₀) • y)) y₀ : E →ₗ[ℝ] E))) =ᶠ[𝓝 τ]
      fun r ↦ Real.log (LinearMap.det (fderiv ℝ (probFlowHeat P₀ (heatTime τ₀) (heatTime r)) y₀ :
        E →ₗ[ℝ] E)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr ↦ by
      dsimp only; rw [probFlow_rescaled_eq P₀ hτ₀ hr]
  refine (hd_heat.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [fderiv_gradLogHeatConv_eq_tildeJ P₀ hτ,
    show √(1 - τ) • probFlowHeat P₀ (heatTime τ₀) (heatTime τ) y₀ =
      probFlow P₀ τ₀ τ (√(1 - τ₀) • y₀) by simp [probFlow_def, smul_smul, hsτ₀.ne'],
    ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul]
  field_simp [h1τ.ne', hdet_pos.ne']; ring

/-- Exact exponential integral formula for the rescaled Jacobian determinant
(`eq:partial-derivative-x`). -/
theorem det_fderiv_rescaled_probFlow_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (fderiv ℝ (fun y ↦ (√(1 - τ))⁻¹ • probFlow P₀ τ₀ τ (√(1 - τ₀) • y)) y₀ :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      Real.exp (∫ r in τ₀..τ, -(1 / 2) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (tildeJ P₀ r (probFlow P₀ τ₀ r (√(1 - τ₀) • y₀)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsτ₀ : 0 < √(1 - τ₀) := Real.sqrt_pos.mpr (sub_pos.mpr hτ₀.2)
  have huIcc : Set.uIcc τ₀ τ ⊆ Set.Ioo 0 1 := fun r hr ↦ by
    rcases Set.mem_uIcc.mp hr with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith [hτ₀.1, hτ.1], by linarith [hτ₀.2, hτ.2]⟩
  let bE := EuclideanSpace.basisFun (Fin d) ℝ
  have htr_cont : Continuous fun T : E →L[ℝ] E ↦ LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) := by
    rw [show (fun T : E →L[ℝ] E ↦ LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)) =
      fun T ↦ ∑ i : Fin d, ⟪bE i, T (bE i)⟫_ℝ from funext fun T ↦
        LinearMap.trace_eq_sum_inner (T : E →ₗ[ℝ] E) bE]; fun_prop
  have hint_cont : ContinuousOn (fun r ↦ -(1 / 2) * LinearMap.trace ℝ E
      (tildeJ P₀ r (probFlow P₀ τ₀ r (√(1 - τ₀) • y₀)) : E →ₗ[ℝ] E)) (Set.uIcc τ₀ τ) := by
    have ht_c : ContinuousOn heatTime (Set.Ioo 0 1) :=
      ContinuousOn.congr (f := fun r : ℝ ↦ r / (2 * (1 - r)))
        (continuousOn_id.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          fun r hr ↦ mul_ne_zero two_ne_zero (sub_ne_zero.mpr hr.2.ne')) fun r _ ↦ heatTime_def r
    have hflow_c : ContinuousOn (fun r ↦ probFlow P₀ τ₀ r (√(1 - τ₀) • y₀)) (Set.Ioo 0 1) :=
      ((by fun_prop : Continuous fun r ↦ √(1 - r)).continuousOn.smul
        ((continuousOn_probFlowHeat P₀).comp (continuousOn_const.prodMk (ht_c.prodMk
          (continuousOn_const (c := y₀)))) fun r hr ↦
            ⟨heatTime_pos hτ₀, heatTime_pos hr, Set.mem_univ _⟩)).congr fun r _ ↦ by
              simp [probFlow_def, smul_smul, hsτ₀.ne']
    have hinv_c : ContinuousOn (fun r : ℝ ↦ (√(1 - r))⁻¹) (Set.Ioo 0 1) :=
      (by fun_prop : Continuous fun r ↦ √(1 - r)).continuousOn.inv₀
        fun r hr ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne'
    have hfd_c : ContinuousOn (fun r ↦ fderiv ℝ (gradLogHeatConv P₀ (heatTime r))
        ((√(1 - r))⁻¹ • probFlow P₀ τ₀ r (√(1 - τ₀) • y₀))) (Set.Ioo 0 1) :=
      (((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn
          (continuousOn_iteratedFDeriv_gradLogHeatConv P₀ 1)).comp
        (ht_c.prodMk (hinv_c.smul hflow_c))
        fun r hr ↦ ⟨heatTime_pos hr, Set.mem_univ _⟩).congr fun r _ ↦
          ContinuousLinearMap.ext fun v ↦ by simp [E]
    have hrpow_c : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (-2 : ℝ)) (Set.Ioo 0 1) :=
      ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).rpow_const
        fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne'
    have htildeJ_c : ContinuousOn (fun r ↦ tildeJ P₀ r (probFlow P₀ τ₀ r (√(1 - τ₀) • y₀)))
        (Set.Ioo 0 1) := (hrpow_c.smul hfd_c).congr fun r hr ↦ by
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      change tildeJ P₀ r (probFlow P₀ τ₀ r (√(1 - τ₀) • y₀)) = (1 - r) ^ (-2 : ℝ) •
        fderiv ℝ (gradLogHeatConv P₀ (heatTime r))
          ((√(1 - r))⁻¹ • probFlow P₀ τ₀ r (√(1 - τ₀) • y₀))
      rw [fderiv_gradLogHeatConv_eq_tildeJ P₀ hr, smul_smul, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr h1r).ne', one_smul,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le, Real.rpow_natCast,
        inv_mul_cancel₀ (pow_pos h1r 2).ne', one_smul]
    exact continuousOn_const.mul (htr_cont.comp_continuousOn (htildeJ_c.mono huIcc))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hasDerivAt_log_det_fderiv_rescaled_probFlow P₀ hτ₀ (huIcc hr) y₀)
    hint_cont.intervalIntegrable
  have hD0 : LinearMap.det (fderiv ℝ (fun y ↦ (√(1 - τ₀))⁻¹ •
      probFlow P₀ τ₀ τ₀ (√(1 - τ₀) • y)) y₀ : E →ₗ[ℝ] E) = 1 := by
    rw [probFlow_rescaled_eq P₀ hτ₀ hτ₀, show probFlowHeat P₀ (heatTime τ₀) (heatTime τ₀) = id from
      funext (probFlowHeat_init P₀ _), fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
  have hDτ_pos : 0 < LinearMap.det (fderiv ℝ (fun y ↦ (√(1 - τ))⁻¹ •
      probFlow P₀ τ₀ τ (√(1 - τ₀) • y)) y₀ : E →ₗ[ℝ] E) := by
    rw [probFlow_rescaled_eq P₀ hτ₀ hτ]
    exact det_fderiv_probFlowHeat_pos P₀ (heatTime_pos hτ₀) (heatTime_pos hτ) y₀
  rw [hftc, hD0, Real.log_one, sub_zero, Real.exp_log hDτ_pos]

/-- Change-of-variables density identity along `probFlow`:
`p̃_τ(x_τ^⋆) |det ∂x_τ^⋆/∂x_{τ₀}^⋆| = p̃_{τ₀}(x_{τ₀}^⋆)`. -/
theorem tildeDensity_comp_probFlow_mul_abs_det {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    tildeDensity P₀ τ (probFlow P₀ τ₀ τ x) *
        |LinearMap.det (fderiv ℝ (probFlow P₀ τ₀ τ) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| =
      tildeDensity P₀ τ₀ x := by
  let E := EuclideanSpace ℝ (Fin d); let f := probFlow P₀ τ₀ τ
  let h₁ : E → ℝ := fun y ↦ tildeDensity P₀ τ (f y) * |LinearMap.det (fderiv ℝ f y : E →ₗ[ℝ] E)|
  let h₂ : E → ℝ := tildeDensity P₀ τ₀
  have hf_inj : Function.Injective f := fun y z h ↦ by
    simpa [f, probFlow_inv P₀ hτ₀ hτ] using congrArg (probFlow P₀ τ τ₀) h
  have hf_diff : ∀ s : Set E, ∀ y ∈ s, HasFDerivWithinAt f (fderiv ℝ f y) s y := fun s y _ ↦
    ((contDiff_probFlow P₀ hτ₀ hτ).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
  have heq_open : ∀ U : Set E, IsOpen U →
      ∫⁻ y in U, ENNReal.ofReal (h₁ y) = ∫⁻ y in U, ENNReal.ofReal (h₂ y) := fun U hU ↦ by
    have himg : MeasurableSet (f '' U) :=
      MeasureTheory.measurable_image_of_fderivWithin hU.measurableSet (hf_diff U) hf_inj.injOn
    have hmap := congrArg (fun μ : Measure E ↦ μ (f '' U)) (tildeLaw_map_probFlow P₀ hτ₀ hτ)
    rw [Measure.map_apply (contDiff_probFlow P₀ hτ₀ hτ).continuous.measurable himg,
      hf_inj.preimage_image U, tildeLaw_eq_withDensity P₀ hτ₀, tildeLaw_eq_withDensity P₀ hτ,
      withDensity_apply _ hU.measurableSet, withDensity_apply _ himg,
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU.measurableSet
        (hf_diff U) hf_inj.injOn] at hmap
    rw [hmap]; refine setLIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
    dsimp only [h₁]; rw [mul_comm, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  have hh₁_c : Continuous h₁ := ((contDiff_tildeDensity P₀ hτ).continuous.comp
    (contDiff_probFlow P₀ hτ₀ hτ).continuous).mul (continuous_abs.comp
      (ContinuousLinearMap.continuous_det.comp ((contDiff_probFlow P₀ hτ₀ hτ).continuous_fderiv
        (by simp))))
  have h_le : ∀ u v : E → ℝ, Continuous u → Continuous v → (∀ y, 0 ≤ u y) →
      (∀ U : Set E, IsOpen U → ∫⁻ y in U, ENNReal.ofReal (u y) = ∫⁻ y in U, ENNReal.ofReal (v y)) →
      (∀ U : Set E, IsOpen U → ∫⁻ y in U, ENNReal.ofReal (u y) ≠ ⊤) → v x ≤ u x :=
    fun u v hu hv hu_nn huv hfin_u ↦ by
      by_contra hlt; push Not at hlt; set ε := (v x - u x) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      let U := {y : E | ε < v y - u y} ∩ Metric.ball x 1
      have hU_open : IsOpen U := (isOpen_lt continuous_const (hv.sub hu)).inter Metric.isOpen_ball
      have hmono : ∫⁻ y in U, ENNReal.ofReal (u y) + ENNReal.ofReal ε ≤
          ∫⁻ y in U, ENNReal.ofReal (v y) := setLIntegral_mono_ae' hU_open.measurableSet
        (ae_of_all _ fun y (hy : y ∈ U) ↦ by
          rw [← ENNReal.ofReal_add (hu_nn y) hε.le]
          exact ENNReal.ofReal_le_ofReal (by linarith [show ε < v y - u y from hy.1]))
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, ← huv U hU_open] at hmono
      rcases mul_eq_zero.mp (le_zero_iff.mp ((ENNReal.add_le_add_iff_left (hfin_u U hU_open)).mp
          (hmono.trans_eq (add_zero _).symm))) with h0 | h0
      · exact (ENNReal.ofReal_pos.mpr hε).ne' h0
      · exact (hU_open.measure_pos volume ⟨x, by change ε < v x - u x; dsimp only [ε]; linarith,
          Metric.mem_ball_self one_pos⟩).ne' h0
  have hfin : ∀ U : Set E, ∫⁻ y in U, ENNReal.ofReal (h₂ y) ≠ ⊤ := fun U ↦ by
    have : IsProbabilityMeasure (tildeLaw P₀ τ₀) := instIsProbabilityMeasureTildeLaw P₀ τ₀
    have h1 : (∫⁻ y, ENNReal.ofReal (h₂ y)) = tildeLaw P₀ τ₀ Set.univ := by
      rw [tildeLaw_eq_withDensity P₀ hτ₀, withDensity_apply _ .univ, Measure.restrict_univ]
    exact ((setLIntegral_le_lintegral _ _).trans_eq h1 |>.trans_lt (measure_lt_top _ _)).ne
  exact le_antisymm
    (h_le h₂ h₁ (contDiff_tildeDensity P₀ hτ₀).continuous hh₁_c
      (fun _ ↦ (tildeDensity_pos P₀ hτ₀ _).le) (fun U hU ↦ (heq_open U hU).symm) fun U _ ↦ hfin U)
    (h_le h₁ h₂ hh₁_c (contDiff_tildeDensity P₀ hτ₀).continuous
      (fun _ ↦ mul_nonneg (tildeDensity_pos P₀ hτ _).le (abs_nonneg _)) heq_open
      fun U hU ↦ by rw [heq_open U hU]; exact hfin U)

/-- Time derivative of the log rescaled density along ODE trajectories
(`proof-lemma-score-derivative.tex` line 343–347). -/
theorem hasDerivAt_log_rescaledDensity_probFlow {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ Real.log ((1 - r) ^ ((d : ℝ) / 2) * tildeDensity P₀ r (probFlow P₀ τ₀ r x)))
      ((1 / 2) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (tildeJ P₀ τ (probFlow P₀ τ₀ τ x) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) τ := by
  let E := EuclideanSpace ℝ (Fin d); let y₀ := (√(1 - τ₀))⁻¹ • x
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2
  have hxy₀ : √(1 - τ₀) • y₀ = x := by simp [y₀, smul_smul, (Real.sqrt_pos.mpr h1τ₀).ne']
  let g : ℝ → E → E := fun r y ↦ (√(1 - r))⁻¹ • probFlow P₀ τ₀ r (√(1 - τ₀) • y)
  have hd_det : HasDerivAt (fun r ↦ Real.log ((1 - τ₀) ^ ((d : ℝ) / 2) * tildeDensity P₀ τ₀ x) -
      Real.log (LinearMap.det (fderiv ℝ (g r) y₀ : E →ₗ[ℝ] E)))
      ((1 / 2) * LinearMap.trace ℝ E (tildeJ P₀ τ (probFlow P₀ τ₀ τ x) : E →ₗ[ℝ] E)) τ :=
    (((hasDerivAt_log_det_fderiv_rescaled_probFlow P₀ hτ₀ hτ y₀).neg.const_add
      (Real.log ((1 - τ₀) ^ ((d : ℝ) / 2) * tildeDensity P₀ τ₀ x))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ by dsimp only [Pi.neg_apply, g]; ring)).congr_deriv
      (by rw [hxy₀]; ring)
  have hev : (fun r ↦ Real.log ((1 - τ₀) ^ ((d : ℝ) / 2) * tildeDensity P₀ τ₀ x) -
      Real.log (LinearMap.det (fderiv ℝ (g r) y₀ : E →ₗ[ℝ] E))) =ᶠ[𝓝 τ]
      fun r ↦ Real.log ((1 - r) ^ ((d : ℝ) / 2) * tildeDensity P₀ r (probFlow P₀ τ₀ r x)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr ↦ by
      dsimp only
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      have hdens := tildeDensity_comp_probFlow_mul_abs_det P₀ hτ₀ hr x
      rw [abs_of_pos (det_fderiv_probFlow_pos P₀ hτ₀ hr x), fderiv_probFlow_eq P₀ hτ₀ hr x,
        ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin,
        sqrt_mul_inv_pow h1r h1τ₀, ← probFlow_rescaled_eq P₀ hτ₀ hr] at hdens
      have hD_pos : 0 < LinearMap.det (fderiv ℝ (g r) y₀ : E →ₗ[ℝ] E) := by
        dsimp only [g]; rw [probFlow_rescaled_eq P₀ hτ₀ hr]
        exact det_fderiv_probFlowHeat_pos P₀ (heatTime_pos hτ₀) (heatTime_pos hr) y₀
      have hprod : ((1 - r) ^ ((d : ℝ) / 2) * tildeDensity P₀ r (probFlow P₀ τ₀ r x)) *
          LinearMap.det (fderiv ℝ (g r) y₀ : E →ₗ[ℝ] E) =
          (1 - τ₀) ^ ((d : ℝ) / 2) * tildeDensity P₀ τ₀ x := by
        dsimp only [g]; rw [show y₀ = (√(1 - τ₀))⁻¹ • x from rfl, ← hdens]
        field_simp [(Real.rpow_pos_of_pos h1τ₀ _).ne']; rfl
      rw [← hprod, Real.log_mul (mul_pos (Real.rpow_pos_of_pos h1r _)
        (tildeDensity_pos P₀ hr _)).ne' hD_pos.ne', add_sub_cancel_right]
  exact hd_det.congr_of_eventuallyEq hev.symm

/-- Log-density change along `probFlow` trajectories (`proof-lemma-score-derivative.tex`
lines 343–358): `log p̃_τ(x_τ^⋆) - log p̃_{τ₀}(x) = -(d/2) log((1-τ)/(1-τ₀)) + (1/2) ∫ tr(J̃)`. -/
theorem sub_log_tildeDensity_probFlow_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (tildeDensity P₀ τ (probFlow P₀ τ₀ τ x)) - Real.log (tildeDensity P₀ τ₀ x) =
      -(d : ℝ) / 2 * (Real.log (1 - τ) - Real.log (1 - τ₀)) +
        ∫ r in τ₀..τ, (1 / 2) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (tildeJ P₀ r (probFlow P₀ τ₀ r x) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d); let y₀ := (√(1 - τ₀))⁻¹ • x
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hxy₀ : √(1 - τ₀) • y₀ = x := by simp [y₀, smul_smul, (Real.sqrt_pos.mpr h1τ₀).ne']
  have hdens := tildeDensity_comp_probFlow_mul_abs_det P₀ hτ₀ hτ x
  rw [abs_of_pos (det_fderiv_probFlow_pos P₀ hτ₀ hτ x), fderiv_probFlow_eq P₀ hτ₀ hτ x,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin,
    ← probFlow_rescaled_eq P₀ hτ₀ hτ, det_fderiv_rescaled_probFlow_eq P₀ hτ₀ hτ y₀,
    sqrt_mul_inv_pow h1τ h1τ₀, ← mul_assoc] at hdens
  have hlog := congrArg Real.log hdens
  rw [Real.log_mul (mul_pos (tildeDensity_pos P₀ hτ _) (div_pos (Real.rpow_pos_of_pos h1τ _)
      (Real.rpow_pos_of_pos h1τ₀ _))).ne' (Real.exp_pos _).ne',
    Real.log_mul (tildeDensity_pos P₀ hτ _).ne' (div_pos (Real.rpow_pos_of_pos h1τ _)
      (Real.rpow_pos_of_pos h1τ₀ _)).ne',
    Real.log_div (Real.rpow_pos_of_pos h1τ _).ne' (Real.rpow_pos_of_pos h1τ₀ _).ne',
    Real.log_rpow h1τ, Real.log_rpow h1τ₀, Real.log_exp] at hlog
  have hint_neg : (∫ r in τ₀..τ, -(1 / 2) * LinearMap.trace ℝ E
      (tildeJ P₀ r (probFlow P₀ τ₀ r (√(1 - τ₀) • y₀)) : E →ₗ[ℝ] E)) =
      -(∫ r in τ₀..τ, (1 / 2) * LinearMap.trace ℝ E (tildeJ P₀ r (probFlow P₀ τ₀ r x) :
        E →ₗ[ℝ] E)) := by simp_rw [hxy₀, neg_mul, intervalIntegral.integral_neg]
  linarith [hlog, hint_neg]

end JacobianAndDensity

end

end Papers.arxiv_2410_23285
