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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.ProbabilityFlowInvariance
public import Papers.arxiv_2410_23285.ProbabilityFlowJacobian
public import Papers.arxiv_2410_23285.TailAndCondBounds

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2410_23285.ProbabilityFlowODE
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Conditional Log-Density Propagation and Jacobian Norm Bounds

Formalizes lower trace bounds for the score Jacobian, joint continuity of the density and
rescaled Jacobian along probability flow ODE trajectories, repaired log-density propagation
(`lem:x-tau-pdf-lb`) in general and schedule form, spatial ball perturbation of the density
locus, and Frobenius and operator norm bounds for `tildeJ` and `tildeJacobian` in
`arXiv:2410.23285v3`.

## Main declarations

* `trace_tildeJacobian_ge`, `trace_tildeJ_ge`
* `continuousOn_probFlow`, `continuousOn_tildeDensity_probFlow`, `continuousOn_tildeJ_probFlow`
* `neg_log_tildeDensity_probFlow_le_of_mem_uIcc`, `neg_log_tildeDensity_probFlow_schedule_le`
* `neg_log_tildeDensity_ball_le`
* `frobenius_tildeJ_le_of_neg_log_density`, `opNorm_tildeJ_le_of_neg_log_density`,
  `frobenius_tildeJacobian_le_of_neg_log_density`, `opNorm_tildeJacobian_le_of_neg_log_density`

## Formalization notes

See `Papers/arxiv-2410.23285/README.md` (`## Formalization Notes`) regarding the polynomial
noise-level lower bound `T ^ (-c) ≤ τ` required for `lem:bound_cond` and `lem:x-tau-pdf-lb`.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory Real

section TraceAndContinuity

/-- Trace lower bound for `tildeJacobian`: `-d / τ ≤ tr(J_t(x))` for `τ ∈ (0, 1)`. -/
theorem trace_tildeJacobian_ge {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    -(d : ℝ) / τ ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJacobian P₀ τ x) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm (i : Fin d) : -τ⁻¹ ≤ ⟪b i, tildeJacobian P₀ τ x (b i)⟫_ℝ := by
    have hpsd := tildeJacobian_add_inv_smul_psd P₀ hτ x (b i)
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right] at hpsd
    have hbb : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    rw [hbb, mul_one] at hpsd
    linarith
  calc -(d : ℝ) / τ = ∑ _i : Fin d, (-τ⁻¹) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ i : Fin d, ⟪b i, (tildeJacobian P₀ τ x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b i)⟫_ℝ :=
        Finset.sum_le_sum fun i _ ↦ hterm i

/-- Trace lower bound for the rescaled Jacobian `tildeJ`: `-d / (τ (1 - τ)) ≤ tr(J̃(x, τ))`
for `τ ∈ (0, 1)`. -/
theorem trace_tildeJ_ge {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    -(d : ℝ) / (τ * (1 - τ)) ≤ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [tildeJ_def, show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((1 - τ)⁻¹ • tildeJacobian P₀ τ x : _ →ₗ[ℝ] _) = (1 - τ)⁻¹ *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJacobian P₀ τ x) from map_smul _ _ _]
  exact (le_of_eq_of_le (by field_simp [hτ.1.ne', h1τ.ne'])
    (mul_le_mul_of_nonneg_left (trace_tildeJacobian_ge P₀ hτ x) (inv_nonneg.mpr h1τ.le)))

private lemma continuousOn_heatTime : ContinuousOn heatTime (Set.Ioo 0 1) :=
  ContinuousOn.congr (f := fun r : ℝ ↦ r / (2 * (1 - r)))
    (continuousOn_id.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun _ hr ↦ mul_ne_zero two_ne_zero (sub_ne_zero.mpr hr.2.ne')) fun r _ ↦ heatTime_def r

private lemma continuousOn_probFlowHeat_here {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ probFlowHeat P₀ (heatTime τ₀) (heatTime r)
      ((√(1 - τ₀))⁻¹ • x)) (Set.Ioo 0 1) :=
  (continuousOn_probFlowHeat P₀).comp (continuousOn_const.prodMk
    (continuousOn_heatTime.prodMk continuousOn_const))
    fun _ hr ↦ ⟨heatTime_pos hτ₀, heatTime_pos hr, Set.mem_univ _⟩

/-- Continuity of `r ↦ probFlow P₀ τ₀ r x` on `(0, 1)` for `τ₀ ∈ (0, 1)`. -/
theorem continuousOn_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ probFlow P₀ τ₀ r x) (Set.Ioo 0 1) :=
  ((by fun_prop : Continuous fun r : ℝ ↦ √(1 - r)).continuousOn.smul
    (continuousOn_probFlowHeat_here P₀ hτ₀ x)).congr fun r _ ↦ probFlow_def P₀ τ₀ r x

/-- Continuity of `r ↦ tildeDensity P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)` for `τ₀ ∈ (0, 1)`. -/
theorem continuousOn_tildeDensity_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ tildeDensity P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  have hconv : ContinuousOn (fun r ↦ heatConv P₀ (heatTime r)
      (probFlowHeat P₀ (heatTime τ₀) (heatTime r) ((√(1 - τ₀))⁻¹ • x))) (Set.Ioo 0 1) :=
    (continuousOn_heatConv P₀).comp
      (continuousOn_heatTime.prodMk (continuousOn_probFlowHeat_here P₀ hτ₀ x))
      fun r hr ↦ ⟨heatTime_pos hr, Set.mem_univ _⟩
  have hrpow : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (-(d : ℝ) / 2)) (Set.Ioo 0 1) :=
    ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).rpow_const
      fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne'
  refine (hrpow.mul hconv).congr fun r hr ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [tildeDensity_def, probFlow_def, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)).ne', one_smul]

private lemma fderiv_gradLogHeatConv_eq_tildeJ_here {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradLogHeatConv P₀ (heatTime τ)) y =
      (1 - τ) ^ 2 • tildeJ P₀ τ (√(1 - τ) • y) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have heq : gradLogHeatConv P₀ (heatTime τ) =
      fun u ↦ √(1 - τ) • tildeScore P₀ τ (√(1 - τ) • u) := funext fun u ↦ by
    rw [tildeScore_eq_gradLogHeatConv P₀ hτ, smul_smul, mul_inv_cancel₀ hs1τ.ne', one_smul,
      smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul]
  have hcomp := (((contDiff_tildeScore P₀ hτ).differentiable (by simp)
    (√(1 - τ) • y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul √(1 - τ))).const_smul
      √(1 - τ)
  change HasFDerivAt (fun u ↦ √(1 - τ) • tildeScore P₀ τ (√(1 - τ) • u)) _ y at hcomp
  rw [heq, hcomp.fderiv, tildeJ_def, tildeJacobian_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, smul_smul, smul_smul, Real.mul_self_sqrt h1τ.le, sq,
    mul_assoc, mul_inv_cancel₀ h1τ.ne', mul_one]

/-- Continuity of `r ↦ tildeJ P₀ r (probFlow P₀ τ₀ r x)` on `(0, 1)` for `τ₀ ∈ (0, 1)`. -/
theorem continuousOn_tildeJ_probFlow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ tildeJ P₀ r (probFlow P₀ τ₀ r x)) (Set.Ioo 0 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfd : ContinuousOn (fun r ↦ fderiv ℝ (gradLogHeatConv P₀ (heatTime r))
      (probFlowHeat P₀ (heatTime τ₀) (heatTime r) ((√(1 - τ₀))⁻¹ • x))) (Set.Ioo 0 1) :=
    (((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn
        (continuousOn_iteratedFDeriv_gradLogHeatConv P₀ 1)).comp
      (continuousOn_heatTime.prodMk (continuousOn_probFlowHeat_here P₀ hτ₀ x))
      fun r hr ↦ ⟨heatTime_pos hr, Set.mem_univ _⟩).congr
      fun r _ ↦ ContinuousLinearMap.ext fun v ↦ by simp [E]
  have hrpow : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (-2 : ℝ)) (Set.Ioo 0 1) :=
    ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).rpow_const
      fun r hr ↦ Or.inl (sub_pos.mpr hr.2).ne'
  refine (hrpow.smul hfd).congr fun r hr ↦ ?_
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  change tildeJ P₀ r (probFlow P₀ τ₀ r x) = (1 - r) ^ (-2 : ℝ) •
    fderiv ℝ (gradLogHeatConv P₀ (heatTime r))
      (probFlowHeat P₀ (heatTime τ₀) (heatTime r) ((√(1 - τ₀))⁻¹ • x))
  rw [fderiv_gradLogHeatConv_eq_tildeJ_here P₀ hr, probFlow_def, smul_smul,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_pos h1r 2).ne', one_smul]

end TraceAndContinuity

section DensityPropagation

private lemma log_ge_half_of_two_le {T : ℕ} (hT : 2 ≤ T) : (1 / 2 : ℝ) ≤ Real.log T := by
  have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]

private lemma mem_uIcc_props {T : ℕ} {c τ τ' : ℝ} (hT : 2 ≤ T) (hc : 0 ≤ c)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    (hdiff : |τ' - τ| ≤ (32 * (c + 20))⁻¹ * (τ * (1 - τ))) {r : ℝ} (hr : r ∈ Set.uIcc τ τ') :
    r ∈ Set.Ioo 0 1 ∧ (T : ℝ) ^ (-(c + 1)) ≤ r ∧
      (1 / 2) * (τ * (1 - τ)) ≤ r * (1 - r) ∧ |r - τ| ≤ |τ' - τ| := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hc0 : (32 * (c + 20))⁻¹ ≤ 1 / 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hrt : |r - τ| ≤ |τ' - τ| := by
    rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (τ' - τ), neg_le_abs (τ' - τ)]
  have hbd : |r - τ| ≤ (1 / 4) * (τ * (1 - τ)) :=
    hrt.trans (hdiff.trans (mul_le_mul_of_nonneg_right hc0 (mul_nonneg hτ.1.le h1τ.le)))
  have hτ0 : 0 < τ := hτ.1
  have hr_ge : (3 / 4) * τ ≤ r := by
    have h1 : -(r - τ) ≤ (1 / 4) * (τ * (1 - τ)) := (neg_le_abs _).trans hbd
    have h2 : (1 / 4) * (τ * (1 - τ)) ≤ (1 / 4) * τ := by nlinarith
    linarith
  have h1r_ge : (3 / 4) * (1 - τ) ≤ 1 - r := by
    have h1 : r - τ ≤ (1 / 4) * (τ * (1 - τ)) := (le_abs_self _).trans hbd
    have h2 : (1 / 4) * (τ * (1 - τ)) ≤ (1 / 4) * (1 - τ) := by nlinarith
    linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_inv : (T : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div, inv_le_inv₀ hT_pos zero_lt_two]; exact_mod_cast hT
  have hr_rpow : (T : ℝ) ^ (-(c + 1)) ≤ r := by
    rw [show -(c + 1) = -1 + -c by ring, Real.rpow_add hT_pos]
    calc (T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (-c) ≤ (1 / 2) * τ :=
          mul_le_mul hT_inv hτ_lb (by positivity) (by norm_num)
      _ ≤ (3 / 4) * τ := by linarith
      _ ≤ r := hr_ge
  refine ⟨⟨by linarith, by linarith⟩, hr_rpow, ?_, hrt⟩
  have hmul : (3 / 4) * τ * ((3 / 4) * (1 - τ)) ≤ r * (1 - r) :=
    mul_le_mul hr_ge h1r_ge (by linarith) (by linarith)
  nlinarith [mul_pos hτ0 h1τ]

/-- Repaired `lem:x-tau-pdf-lb`: log-density propagation along the probability flow ODE over
a small relative step `|τ' - τ| ≤ (32 (c + 20))⁻¹ τ (1 - τ)` assuming `T ^ (-c) ≤ τ`. -/
theorem neg_log_tildeDensity_probFlow_le_of_mem_uIcc {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ τ' : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ) (_hτ' : τ' ∈ Set.Ioo 0 1)
    (hdiff : |τ' - τ| ≤ (32 * (c + 20))⁻¹ * (τ * (1 - τ)))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) :
    ∀ r ∈ Set.uIcc τ τ',
      -Real.log (tildeDensity P₀ r (probFlow P₀ τ r x)) ≤ 2 * θ * d * Real.log T := by
  let E := EuclideanSpace ℝ (Fin d)
  have hτ0 : 0 < τ := hτ.1
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hlogT : 1 / 2 ≤ Real.log T := log_ge_half_of_two_le hT
  have hdlogT_pos : 0 < (d : ℝ) * Real.log T := by positivity
  have huIcc_sub : Set.uIcc τ τ' ⊆ Set.Ioo 0 1 :=
    fun r hr ↦ (mem_uIcc_props hT hc hτ hτ_lb hdiff hr).1
  let φ : ℝ → ℝ :=
    fun r ↦ -Real.log (tildeDensity P₀ r (probFlow P₀ τ r x)) / ((d : ℝ) * Real.log T)
  have hφ_cont : ContinuousOn φ (Set.uIcc τ τ') :=
    ((ContinuousOn.log ((continuousOn_tildeDensity_probFlow P₀ hτ x).mono huIcc_sub)
      fun r hr ↦ (tildeDensity_pos P₀ (huIcc_sub hr) _).ne').neg).div_const _
  obtain ⟨r_max, hr_max_mem, hr_max⟩ :=
    isCompact_uIcc.exists_isMaxOn ⟨τ, Set.left_mem_uIcc⟩ hφ_cont
  set θ' : ℝ := φ r_max
  by_cases hθ' : θ' ≤ 2 * θ
  · intro r hr
    have hle : φ r ≤ 2 * θ := (hr_max hr).trans hθ'
    calc -Real.log (tildeDensity P₀ r (probFlow P₀ τ r x)) = φ r * ((d : ℝ) * Real.log T) := by
          dsimp only [φ]; field_simp [hdlogT_pos.ne']
      _ ≤ (2 * θ) * ((d : ℝ) * Real.log T) := mul_le_mul_of_nonneg_right hle hdlogT_pos.le
      _ = 2 * θ * d * Real.log T := by ring
  · push Not at hθ'
    exfalso
    have hθ'_ge : 1 ≤ θ' := by linarith
    have hr_max_ioo : r_max ∈ Set.Ioo 0 1 := huIcc_sub hr_max_mem
    have hsub_eq := sub_log_tildeDensity_probFlow_eq P₀ hτ hr_max_ioo x
    have hφ_max_eq : -Real.log (tildeDensity P₀ r_max (probFlow P₀ τ r_max x)) =
        θ' * d * Real.log T := by
      dsimp only [θ', φ]; field_simp [hdlogT_pos.ne']
    have htr_cont : ContinuousOn (fun r ↦ (1 / 2 : ℝ) * LinearMap.trace ℝ E
        (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E)) (Set.uIcc τ τ') := by
      let bE := EuclideanSpace.basisFun (Fin d) ℝ
      have htr : Continuous fun T : E →L[ℝ] E ↦ LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) := by
        rw [show (fun T : E →L[ℝ] E ↦ LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)) =
          fun T ↦ ∑ i : Fin d, ⟪bE i, T (bE i)⟫_ℝ from funext fun T ↦
            LinearMap.trace_eq_sum_inner (T : E →ₗ[ℝ] E) bE]
        fun_prop
      exact continuousOn_const.mul
        (htr.comp_continuousOn ((continuousOn_tildeJ_probFlow P₀ hτ x).mono huIcc_sub))
    have hc₀_le : (32 * (c + 20))⁻¹ ≤ 1 / 640 := by
      rw [show (1 / 640 : ℝ) = (640 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
      linarith
    have h_uIcc_r_max : ∀ r ∈ Set.uIcc τ r_max, r ∈ Set.uIcc τ τ' := fun r hr ↦
      Set.uIcc_subset_uIcc Set.left_mem_uIcc hr_max_mem hr
    rcases le_or_gt τ r_max with hτr | hrτ
    · have hlog_le : Real.log (1 - r_max) - Real.log (1 - τ) ≤ 0 :=
        sub_nonpos.mpr (Real.log_le_log (sub_pos.mpr hr_max_ioo.2) (by linarith))
      have hint_le : -(∫ r in τ..r_max, (1 / 2 : ℝ) * LinearMap.trace ℝ E
          (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E)) ≤
          (r_max - τ) * ((d : ℝ) / (τ * (1 - τ))) := by
        rw [← intervalIntegral.integral_neg]
        have hf_int : IntervalIntegrable (fun r ↦ -((1 / 2 : ℝ) * LinearMap.trace ℝ E
            (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E))) volume τ r_max :=
          (htr_cont.mono (fun r hr ↦ h_uIcc_r_max r hr)).neg.intervalIntegrable
        refine (intervalIntegral.integral_mono_on hτr hf_int intervalIntegrable_const
          (g := fun _ ↦ (d : ℝ) / (τ * (1 - τ))) fun r hr ↦ ?_).trans_eq
          (by simp only [intervalIntegral.integral_const, smul_eq_mul])
        have hr_mem : r ∈ Set.uIcc τ τ' := h_uIcc_r_max r (Set.Icc_subset_uIcc hr)
        obtain ⟨hr_ioo, _, hr_prod, _⟩ := mem_uIcc_props hT hc hτ hτ_lb hdiff hr_mem
        have hge := trace_tildeJ_ge P₀ hr_ioo (probFlow P₀ τ r x)
        calc -((1 / 2 : ℝ) * LinearMap.trace ℝ E (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E))
            ≤ -((1 / 2 : ℝ) * (-(d : ℝ) / (r * (1 - r)))) := by linarith
          _ = (d : ℝ) / (2 * (r * (1 - r))) := by
              simp only [div_eq_mul_inv, mul_inv_rev]; ring
          _ ≤ (d : ℝ) / (τ * (1 - τ)) := div_le_div_of_nonneg_left (by positivity)
              (mul_pos hτ0 h1τ) (by linarith)
      have hdiff_max : r_max - τ ≤ (32 * (c + 20))⁻¹ * (τ * (1 - τ)) :=
        ((le_abs_self _).trans (mem_uIcc_props hT hc hτ hτ_lb hdiff hr_max_mem).2.2.2).trans hdiff
      have hterm2 : (r_max - τ) * ((d : ℝ) / (τ * (1 - τ))) ≤ (1 / 640 : ℝ) * d := by
        calc (r_max - τ) * ((d : ℝ) / (τ * (1 - τ)))
            ≤ ((32 * (c + 20))⁻¹ * (τ * (1 - τ))) * ((d : ℝ) / (τ * (1 - τ))) :=
              mul_le_mul_of_nonneg_right hdiff_max (by positivity)
          _ = (32 * (c + 20))⁻¹ * d := by field_simp [hτ0.ne', h1τ.ne']
          _ ≤ (1 / 640 : ℝ) * d := mul_le_mul_of_nonneg_right hc₀_le (by positivity)
      have hd_bound : (1 / 640 : ℝ) * d ≤ (1 / 320 : ℝ) * (θ' * d * Real.log T) := by
        have h1 : (d : ℝ) ≤ 2 * (θ' * d * Real.log T) := by nlinarith
        linarith
      have hcontra : θ' * d * Real.log T ≤
          θ * d * Real.log T + (1 / 320 : ℝ) * (θ' * d * Real.log T) := by
        have hmul_log : (d : ℝ) / 2 * (Real.log (1 - r_max) - Real.log (1 - τ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le
        linarith
      nlinarith [hcontra, mul_pos (by linarith : 0 < θ') hdlogT_pos]
    · have hlog_le : Real.log (1 - r_max) - Real.log (1 - τ) ≤ (τ - r_max) / (1 - τ) := by
        rw [← Real.log_div (sub_pos.mpr hr_max_ioo.2).ne' h1τ.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hr_max_ioo.2) h1τ)).trans_eq ?_
        field_simp [h1τ.ne']; ring
      have hdiff_max : τ - r_max ≤ (32 * (c + 20))⁻¹ * (τ * (1 - τ)) := by
        have h := (mem_uIcc_props hT hc hτ hτ_lb hdiff hr_max_mem).2.2.2.trans hdiff
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hrτ)] at h
      have hlog_term : (d : ℝ) / 2 * (Real.log (1 - r_max) - Real.log (1 - τ)) ≤
          (1 / 640 : ℝ) * (θ' * d * Real.log T) := by
        have hq : (τ - r_max) / (1 - τ) ≤ (1 / 640 : ℝ) := by
          calc (τ - r_max) / (1 - τ)
              ≤ ((32 * (c + 20))⁻¹ * (τ * (1 - τ))) / (1 - τ) :=
                div_le_div_of_nonneg_right hdiff_max h1τ.le
            _ = (32 * (c + 20))⁻¹ * τ := by field_simp [h1τ.ne']
            _ ≤ (1 / 640 : ℝ) * 1 := mul_le_mul hc₀_le hτ.2.le hτ0.le (by norm_num)
            _ = 1 / 640 := mul_one _
        have h1 : (d : ℝ) / 2 * (Real.log (1 - r_max) - Real.log (1 - τ)) ≤ (d : ℝ) / 1280 := by
          nlinarith [mul_le_mul_of_nonneg_left (hlog_le.trans hq)
            (by positivity : 0 ≤ (d : ℝ) / 2)]
        have h2 : (d : ℝ) ≤ 2 * (θ' * d * Real.log T) := by nlinarith
        linarith
      have hint_le : -(∫ r in τ..r_max, (1 / 2 : ℝ) * LinearMap.trace ℝ E
          (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E)) ≤
          (1 / 16 : ℝ) * (θ' * d * Real.log T) := by
        rw [← intervalIntegral.integral_symm]
        have hf_int : IntervalIntegrable (fun r ↦ (1 / 2 : ℝ) * LinearMap.trace ℝ E
            (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E)) volume r_max τ :=
          (htr_cont.mono (fun r hr ↦ h_uIcc_r_max r hr)).intervalIntegrable.symm
        have hmono := intervalIntegral.integral_mono_on hrτ.le hf_int intervalIntegrable_const
          (g := fun _ ↦ 2 * (c + 16) * θ' * d * Real.log T / (τ * (1 - τ))) fun r hr ↦ by
            have hr_mem : r ∈ Set.uIcc τ τ' := h_uIcc_r_max r (Set.Icc_subset_uIcc' hr)
            obtain ⟨hr_ioo, hr_rpow, hr_prod, _⟩ := mem_uIcc_props hT hc hτ hτ_lb hdiff hr_mem
            have hr_dens : -Real.log (tildeDensity P₀ r (probFlow P₀ τ r x)) ≤
                θ' * d * Real.log T := by
              have hle : φ r ≤ θ' := hr_max hr_mem
              calc -Real.log (tildeDensity P₀ r (probFlow P₀ τ r x)) =
                    φ r * ((d : ℝ) * Real.log T) := by
                      dsimp only [φ]; field_simp [hdlogT_pos.ne']
                _ ≤ θ' * ((d : ℝ) * Real.log T) := mul_le_mul_of_nonneg_right hle hdlogT_pos.le
                _ = θ' * d * Real.log T := by ring
            have hmom := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT
              (by linarith : 0 ≤ c + 1) hθ'_ge hr_ioo hr_rpow hr_dens 2
            simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.factorial_two,
              Nat.cast_ofNat] at hmom
            have htr := trace_tildeJ_le P₀ hr_ioo (probFlow P₀ τ r x)
            have hr0 : 0 < r := hr_ioo.1
            have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_ioo.2
            have htr_le : LinearMap.trace ℝ E (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E) ≤
                2 * (c + 16) * θ' * d * Real.log T / (r * (1 - r)) := by
              have hsub_le : -(d : ℝ) / (r * (1 - r)) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d))
                  (mul_pos hr0 h1r_pos).le
              calc LinearMap.trace ℝ E (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E)
                  ≤ 0 + (r ^ 2 * (1 - r))⁻¹ *
                      (((2 * (c + 1) + 6) + (1 + 2) * 8) * (θ' * d * r * Real.log T)) :=
                    htr.trans (add_le_add hsub_le
                      (mul_le_mul_of_nonneg_left hmom (by positivity)))
                _ = 2 * (c + 16) * θ' * d * Real.log T / (r * (1 - r)) := by
                    field_simp [hr0.ne', h1r_pos.ne']; ring
            calc (1 / 2 : ℝ) * LinearMap.trace ℝ E
                  (tildeJ P₀ r (probFlow P₀ τ r x) : E →ₗ[ℝ] E)
                ≤ (1 / 2 : ℝ) * (2 * (c + 16) * θ' * d * Real.log T / (r * (1 - r))) := by
                  gcongr
              _ = (c + 16) * θ' * d * Real.log T / (r * (1 - r)) := by ring
              _ ≤ (c + 16) * θ' * d * Real.log T / ((1 / 2) * (τ * (1 - τ))) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hr_prod
              _ = 2 * (c + 16) * θ' * d * Real.log T / (τ * (1 - τ)) := by
                  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
        refine hmono.trans ?_
        calc (τ - r_max) * (2 * (c + 16) * θ' * d * Real.log T / (τ * (1 - τ)))
            ≤ ((32 * (c + 20))⁻¹ * (τ * (1 - τ))) *
                (2 * (c + 16) * θ' * d * Real.log T / (τ * (1 - τ))) :=
              mul_le_mul_of_nonneg_right hdiff_max (by positivity)
          _ = ((c + 16) / (16 * (c + 20))) * (θ' * d * Real.log T) := by
              field_simp [hτ0.ne', h1τ.ne']; ring
          _ ≤ (1 / 16 : ℝ) * (θ' * d * Real.log T) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hcontra : θ' * d * Real.log T ≤
          θ * d * Real.log T + (1 / 640 + 1 / 16 : ℝ) * (θ' * d * Real.log T) := by
        linarith
      nlinarith [hcontra, mul_pos (by linarith : 0 < θ') hdlogT_pos]

/-- Schedule specialization of `neg_log_tildeDensity_probFlow_le_of_mem_uIcc`: for any
`r ∈ [τ_{t-1}, τ_t]` (`2 ≤ t ≤ T`), `-log p̃_r(x_r^⋆) ≤ 2 θ d log T` whenever
`-log p̃_{τ_t}(x) ≤ θ d log T` and `2 C₁ log T / T ≤ (32 (2 C₁ + 21))⁻¹`. -/
theorem neg_log_tildeDensity_probFlow_schedule_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ θ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep_sm : 2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹)
    (hθ : 1 ≤ θ) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ θ * d * Real.log T)
    {r : ℝ} (hr : r ∈ Set.Icc (tauPrev T C₀ C₁ t) (tau T C₀ C₁ t)) :
    -Real.log (tildeDensity P₀ r (probFlow P₀ (tau T C₀ C₁ t) r x)) ≤
      2 * θ * d * Real.log T := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_nonneg : 0 ≤ 2 * C₁ + 1 := by linarith
  have hStep_inv : (32 * (2 * C₁ + 21))⁻¹ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by linarith) (by norm_num)]
    linarith
  have hStep2 : 2 * (C₁ * Real.log T / T) ≤ 1 / 2 :=
    (le_of_eq (by ring)).trans (hStep_sm.trans hStep_inv)
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτ0 : 0 < tau T C₀ C₁ t := hτ.1
  have hτ_lb : (T : ℝ) ^ (-(2 * C₁ + 1)) ≤ tau T C₀ C₁ t := tau_rpow_lb hT hC₀ hC₁ hStep t
  have hτ'_pos : 0 < tauPrev T C₀ C₁ t := tauPrev_pos hT hC₀_pos hC₁ hStep ht₁
  have hτ'_lt : tauPrev T C₀ C₁ t < tau T C₀ C₁ t :=
    (tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep ht₁ ht₂).trans
      (tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂)
  have hτ' : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1 := ⟨hτ'_pos, hτ'_lt.trans hτ.2⟩
  have hdiff : |tauPrev T C₀ C₁ t - tau T C₀ C₁ t| ≤
      (32 * ((2 * C₁ + 1) + 20))⁻¹ * (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t)) := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hτ'_lt), tau_sub_tauPrev_eq]
    have h1a : (1 - alpha T C₀ C₁ t) / (1 - alphaBar T C₀ C₁ t) ≤ C₁ * Real.log T / T :=
      one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁
    have h1a_mul : 1 - alpha T C₀ C₁ t ≤ (C₁ * Real.log T / T) * tau T C₀ C₁ t := by
      rw [← tau_def] at h1a; exact (div_le_iff₀ hτ0).mp h1a
    have hbar_nn : 0 ≤ 1 - tau T C₀ C₁ t := sub_nonneg.mpr hτ.2.le
    have hStep_sm' : 2 * C₁ * Real.log T / T ≤ (32 * ((2 * C₁ + 1) + 20))⁻¹ := by
      simpa only [show 2 * C₁ + 1 + 20 = 2 * C₁ + 21 by ring] using hStep_sm
    calc 2 * alphaBar T C₀ C₁ t * (1 - alpha T C₀ C₁ t)
        = 2 * (1 - tau T C₀ C₁ t) * (1 - alpha T C₀ C₁ t) := by rw [tau_def, sub_sub_cancel]
      _ ≤ 2 * (1 - tau T C₀ C₁ t) * ((C₁ * Real.log T / T) * tau T C₀ C₁ t) :=
          mul_le_mul_of_nonneg_left h1a_mul (by positivity)
      _ = (2 * C₁ * Real.log T / T) * (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t)) := by ring
      _ ≤ (32 * ((2 * C₁ + 1) + 20))⁻¹ * (tau T C₀ C₁ t * (1 - tau T C₀ C₁ t)) :=
          mul_le_mul_of_nonneg_right hStep_sm' (mul_nonneg hτ0.le hbar_nn)
  exact neg_log_tildeDensity_probFlow_le_of_mem_uIcc P₀ hd hT hC₁_nonneg hθ hτ hτ_lb hτ' hdiff
    hx r (Set.Icc_subset_uIcc' hr)

end DensityPropagation

section SpatialPerturbation

/-- Spatial ball perturbation for `-log p̃_τ`: if `-log p̃_τ(y₀) ≤ θ d log T`, then every `y`
within the conditional-score ball `‖y - y₀‖ ≤ (2 (√(2 c + 6) + 2 √8))⁻¹ √(θ d τ log T / 2)`
satisfies `-log p̃_τ(y) ≤ 2 θ d log T`. -/
theorem neg_log_tildeDensity_ball_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {y₀ y : EuclideanSpace ℝ (Fin d)}
    (hy₀ : -Real.log (tildeDensity P₀ τ y₀) ≤ θ * d * Real.log T)
    (hy : ‖y - y₀‖ ≤ (2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * d * τ * Real.log T / 2)) :
    -Real.log (tildeDensity P₀ τ y) ≤ 2 * θ * d * Real.log T := by
  have hτ0 : 0 < τ := hτ.1
  have hlogT : 1 / 2 ≤ Real.log T := log_ge_half_of_two_le hT
  have hdlogT_pos : 0 < (d : ℝ) * Real.log T := by positivity
  let v := y - y₀
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ y₀ + s • v
  let φ : ℝ → ℝ := fun s ↦ -Real.log (tildeDensity P₀ τ (γ s)) / ((d : ℝ) * Real.log T)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hφ_cont : Continuous φ :=
    (((Continuous.log ((contDiff_tildeDensity P₀ hτ).continuous.comp hγ_cont)
      fun s ↦ (tildeDensity_pos P₀ hτ (γ s)).ne').neg).div_const _)
  obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hφ_cont.continuousOn
  set θ' : ℝ := φ s_max
  by_cases hθ' : θ' ≤ 2 * θ
  · have h1 : φ 1 ≤ 2 * θ := (hs_max (Set.right_mem_Icc.mpr zero_le_one)).trans hθ'
    have hγ1 : γ 1 = y := by simp [γ, v]
    calc -Real.log (tildeDensity P₀ τ y) = φ 1 * ((d : ℝ) * Real.log T) := by
          dsimp only [φ]; rw [hγ1]; field_simp [hdlogT_pos.ne']
      _ ≤ (2 * θ) * ((d : ℝ) * Real.log T) := mul_le_mul_of_nonneg_right h1 hdlogT_pos.le
      _ = 2 * θ * d * Real.log T := by ring
  · push Not at hθ'
    exfalso
    have hθ'_ge : 1 ≤ θ' := by linarith
    have hlog_sm : ContDiff ℝ ∞ (fun u ↦ Real.log (tildeDensity P₀ τ u)) :=
      contDiff_iff_contDiffAt.2 fun u ↦
        (Real.contDiffAt_log.2 (tildeDensity_pos P₀ hτ u).ne').comp u
          (contDiff_tildeDensity P₀ hτ).contDiffAt
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ -Real.log (tildeDensity P₀ τ (γ r)))
        (-⟪tildeScore P₀ τ (γ s), v⟫_ℝ) s := fun s ↦ by
      have hγ_d : HasDerivAt γ v s :=
        (((hasDerivAt_id s).smul_const v).const_add y₀).congr_deriv (one_smul ℝ v)
      have h1 := ((hlog_sm.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s hγ_d).neg
      refine h1.congr_deriv ?_
      rw [neg_inj, tildeScore_def]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
    have hint_cont : Continuous (fun s ↦ -⟪tildeScore P₀ τ (γ s), v⟫_ℝ) :=
      (((contDiff_tildeScore P₀ hτ).continuous.comp hγ_cont).inner continuous_const).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hint_cont.intervalIntegrable 0 s_max)
    have hKc_pos : 0 < √(2 * c + 6) + 2 * √8 := by positivity
    have hint_le : ∫ s in (0 : ℝ)..s_max, (-⟪tildeScore P₀ τ (γ s), v⟫_ℝ) ≤
        (1 / 4 : ℝ) * (θ' * d * Real.log T) := by
      refine (intervalIntegral.integral_mono_on hs_max_mem.1
        (hint_cont.intervalIntegrable 0 s_max) intervalIntegrable_const
        (g := fun _ ↦ (1 / 4 : ℝ) * (θ' * d * Real.log T))
        fun s hs ↦ ?_).trans ?_
      · have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs_max_mem.2⟩
        have hs_dens : -Real.log (tildeDensity P₀ τ (γ s)) ≤ θ' * d * Real.log T := by
          calc -Real.log (tildeDensity P₀ τ (γ s)) = φ s * ((d : ℝ) * Real.log T) := by
                dsimp only [φ]; field_simp [hdlogT_pos.ne']
            _ ≤ θ' * ((d : ℝ) * Real.log T) :=
                mul_le_mul_of_nonneg_right (hs_max hs_icc) hdlogT_pos.le
            _ = θ' * d * Real.log T := by ring
        have hsc := norm_tildeScore_le_of_neg_log_density P₀ hd hT hc hθ'_ge hτ hτ_lb hs_dens
        have hcs : -⟪tildeScore P₀ τ (γ s), v⟫_ℝ ≤ ‖tildeScore P₀ τ (γ s)‖ * ‖v‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hprod := mul_le_mul hsc hy (norm_nonneg _) (by positivity)
        have hsq_eq : √(θ' * d * Real.log T / τ) * √(θ * d * τ * Real.log T / 2) =
            √(θ' * (θ / 2)) * (d * Real.log T) := by
          rw [← Real.sqrt_mul (by positivity),
            show (θ' * d * Real.log T / τ) * (θ * d * τ * Real.log T / 2) =
              (θ' * (θ / 2)) * ((d : ℝ) * Real.log T) ^ 2 by field_simp [hτ0.ne'],
            Real.sqrt_mul (by positivity), Real.sqrt_sq hdlogT_pos.le]
        have hθ_rt : √(θ' * (θ / 2)) ≤ θ' / 2 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        calc -⟪tildeScore P₀ τ (γ s), v⟫_ℝ
            ≤ ((√(2 * c + 6) + 2 * √8) * √(θ' * d * Real.log T / τ)) *
                ((2 * (√(2 * c + 6) + 2 * √8))⁻¹ * √(θ * d * τ * Real.log T / 2)) :=
              hcs.trans hprod
          _ = (1 / 2 : ℝ) * (√(θ' * d * Real.log T / τ) * √(θ * d * τ * Real.log T / 2)) := by
              field_simp [hKc_pos.ne']
          _ = (1 / 2 : ℝ) * (√(θ' * (θ / 2)) * (d * Real.log T)) := by rw [hsq_eq]
          _ ≤ (1 / 2 : ℝ) * ((θ' / 2) * (d * Real.log T)) := by gcongr
          _ = (1 / 4 : ℝ) * (θ' * d * Real.log T) := by ring
      · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) hs_max_mem.2
    have hφ_max_eq : -Real.log (tildeDensity P₀ τ (γ s_max)) = θ' * d * Real.log T := by
      dsimp only [θ', φ]; field_simp [hdlogT_pos.ne']
    have hγ0 : γ 0 = y₀ := by simp [γ]
    rw [hγ0, hφ_max_eq] at hftc
    nlinarith [mul_pos (by linarith : 0 < θ') hdlogT_pos]

end SpatialPerturbation

section MatrixNormBounds

private lemma isHermitian_tildeJ_matrix {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)).IsHermitian := by
  let E := EuclideanSpace ℝ (Fin d)
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hsymm (u v : E) : ⟪u, tildeJ P₀ τ x v⟫_ℝ = ⟪tildeJ P₀ τ x u, v⟫_ℝ := by
    simp only [tildeJ_def, smul_apply, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real, isSymmetric_tildeJacobian P₀ hτ x u v]
  have hM_apply : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M = tildeJ P₀ τ x :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply _
  have hentry (i j : Fin d) : M i j = ⟪b i, tildeJ P₀ τ x (b j)⟫_ℝ := by
    rw [← hM_apply, Matrix.inner_toEuclideanCLM]
    simp [b, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
  rw [Matrix.IsHermitian]; ext i j
  change M.conjTranspose i j = M i j
  rw [Matrix.conjTranspose_apply, star_trivial, hentry j i, hentry i j, hsymm (b j) (b i),
    real_inner_comm]

private lemma trace_tildeJ_matrix_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)).trace =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let G := tildeJ P₀ τ x
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm G
  let bE := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner (G : E →ₗ[ℝ] E) bE, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hGG : G (bE i) i = ∑ j, M i j * bE i j := by
    conv_lhs => rw [← (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply G]
    exact Matrix.toEuclideanCLM_apply_apply M (bE i) i
  rw [Matrix.diag_apply, ← bE.repr_apply_apply, EuclideanSpace.basisFun_repr]
  change M i i = G (bE i) i; rw [hGG]; simp [bE, EuclideanSpace.basisFun_apply]

private lemma tildeJ_matrix_add_inv_posSemidef {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x) +
      (τ * (1 - τ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hM_herm := isHermitian_tildeJ_matrix P₀ hτ x
  have hA_herm : ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x) +
      (τ * (1 - τ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    hM_herm.add (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hclm : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x) +
        (τ * (1 - τ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (1 - τ)⁻¹ • (tildeJacobian P₀ τ x +
        τ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [map_add, map_smul, map_one, StarAlgEquiv.apply_symm_apply, tildeJ_def, smul_add,
      smul_smul, mul_inv_rev]
    rfl
  have hquad : star v ⬝ᵥ (((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x) +
      (τ * (1 - τ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v) =
      (1 - τ)⁻¹ * ⟪u, (tildeJacobian P₀ τ x +
        τ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u⟫_ℝ := by
    rw [star_trivial, ← Matrix.inner_toEuclideanCLM _ u u, hclm, smul_apply, inner_smul_right]
  rw [hquad]
  exact mul_nonneg (inv_nonneg.mpr h1τ.le) (tildeJacobian_add_inv_smul_psd P₀ hτ x u)

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm bound for `tildeJ P₀ τ x` under `-log p̃_τ(x) ≤ θ d log T` and
`(T : ℝ)^(-c) ≤ τ`. -/
theorem frobenius_tildeJ_le_of_neg_log_density {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) :
    ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)‖ ≤
      (2 * c + 32) * (θ * d * Real.log T) / (τ * (1 - τ)) := by
  have hτ0 : 0 < τ := hτ.1
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)
  let A : Matrix (Fin d) (Fin d) ℝ := M + (τ * (1 - τ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA_psd : A.PosSemidef := tildeJ_matrix_add_inv_posSemidef P₀ hτ x
  have hA_tr_sq : (A * A).trace ≤ A.trace ^ 2 := by
    rw [← sq, hA_psd.1.trace_pow_eq_sum_eigenvalues_pow 2,
      show A.trace = ∑ j, hA_psd.1.eigenvalues j by
        simpa using hA_psd.1.trace_pow_eq_sum_eigenvalues_pow 1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hA_psd.eigenvalues_nonneg j
  have hA_tr_nn : 0 ≤ A.trace := by
    rw [show A.trace = ∑ j, hA_psd.1.eigenvalues j by
      simpa using hA_psd.1.trace_pow_eq_sum_eigenvalues_pow 1]
    exact Finset.sum_nonneg fun j _ ↦ hA_psd.eigenvalues_nonneg j
  have hA_frob : ‖A‖ ≤ A.trace := by
    have hsq : ‖A‖ ^ 2 ≤ A.trace ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self A,
        show A.transpose = A from by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_psd.1.eq]
      exact hA_tr_sq
    exact (sq_le_sq₀ (norm_nonneg A) hA_tr_nn).mp hsq
  have hA_tr_le : A.trace ≤ (2 * c + 30) * (θ * d * Real.log T) / (τ * (1 - τ)) := by
    have htr_eq : A.trace = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) +
        (d : ℝ) / (τ * (1 - τ)) := by
      have hM_tr : M.trace = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) :=
        trace_tildeJ_matrix_eq P₀ τ x
      dsimp only [A]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, hM_tr]
      ring
    have hmom := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx 2
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.factorial_two,
      Nat.cast_ofNat] at hmom
    have htr := trace_tildeJ_le P₀ hτ x
    have hmul := mul_le_mul_of_nonneg_left hmom (inv_nonneg.mpr (mul_nonneg (sq_nonneg τ) h1τ.le))
    rw [htr_eq]
    calc LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) + (d : ℝ) / (τ * (1 - τ))
        ≤ (-(d : ℝ) / (τ * (1 - τ)) + (τ ^ 2 * (1 - τ))⁻¹ *
            (((2 * c + 6) + (1 + 2) * 8) * (θ * d * τ * Real.log T))) +
            (d : ℝ) / (τ * (1 - τ)) := by linarith
      _ = (2 * c + 30) * (θ * d * Real.log T) / (τ * (1 - τ)) := by
          field_simp [hτ0.ne', h1τ.ne']; ring
  have hI_frob : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = √d := by
    have hsq : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 = (d : ℝ) := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_one, one_mul,
        Matrix.trace_one, Fintype.card_fin]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hM_sub : M = A - (τ * (1 - τ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [A]; abel
  have hM_le : ‖M‖ ≤ ‖A‖ + (τ * (1 - τ))⁻¹ * √d := by
    rw [hM_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hτ0 h1τ).le), hI_frob]
  have hsqrt_d : √d ≤ 2 * (θ * d * Real.log T) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlogT : 1 / 2 ≤ Real.log T := log_ge_half_of_two_le hT
    have hs : √d ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    nlinarith [mul_le_mul hθ hd1 zero_le_one (by positivity)]
  calc ‖M‖ ≤ (2 * c + 30) * (θ * d * Real.log T) / (τ * (1 - τ)) +
        (τ * (1 - τ))⁻¹ * (2 * (θ * d * Real.log T)) :=
      hM_le.trans (add_le_add (hA_frob.trans hA_tr_le)
        (mul_le_mul_of_nonneg_left hsqrt_d (inv_nonneg.mpr (mul_pos hτ0 h1τ).le)))
    _ = (2 * c + 32) * (θ * d * Real.log T) / (τ * (1 - τ)) := by ring

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_toEuclideanCLM_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ =
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M :=
  Matrix.l2_opNorm_toEuclideanCLM M

/-- Operator norm bound for `tildeJ P₀ τ x` under `-log p̃_τ(x) ≤ θ d log T` and
`(T : ℝ)^(-c) ≤ τ`. -/
theorem opNorm_tildeJ_le_of_neg_log_density {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) :
    ‖tildeJ P₀ τ x‖ ≤ (2 * c + 32) * (θ * d * Real.log T) / (τ * (1 - τ)) := by
  let M := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)
  rw [← (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply (tildeJ P₀ τ x)]
  exact (opNorm_toEuclideanCLM_eq M).trans_le ((Matrix.l2_opNorm_le_frobeniusNorm M).trans
    (frobenius_tildeJ_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx))

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm bound for `tildeJacobian P₀ τ x` under `-log p̃_τ(x) ≤ θ d log T` and
`(T : ℝ)^(-c) ≤ τ`. -/
theorem frobenius_tildeJacobian_le_of_neg_log_density {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) :
    ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJacobian P₀ τ x)‖ ≤
      (2 * c + 32) * (θ * d * Real.log T) / τ := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hsmul : tildeJacobian P₀ τ x = (1 - τ) • tildeJ P₀ τ x := by
    rw [tildeJ_def, smul_smul, mul_inv_cancel₀ h1τ.ne', one_smul]
  rw [hsmul, map_smul, norm_smul, Real.norm_of_nonneg h1τ.le]
  calc (1 - τ) * ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (tildeJ P₀ τ x)‖
      ≤ (1 - τ) * ((2 * c + 32) * (θ * d * Real.log T) / (τ * (1 - τ))) :=
        mul_le_mul_of_nonneg_left
          (frobenius_tildeJ_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx) h1τ.le
    _ = (2 * c + 32) * (θ * d * Real.log T) / τ := by field_simp [h1τ.ne']

/-- Operator norm bound for `tildeJacobian P₀ τ x` under `-log p̃_τ(x) ≤ θ d log T` and
`(T : ℝ)^(-c) ≤ τ`. -/
theorem opNorm_tildeJacobian_le_of_neg_log_density {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) :
    ‖tildeJacobian P₀ τ x‖ ≤ (2 * c + 32) * (θ * d * Real.log T) / τ := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hsmul : tildeJacobian P₀ τ x = (1 - τ) • tildeJ P₀ τ x := by
    rw [tildeJ_def, smul_smul, mul_inv_cancel₀ h1τ.ne', one_smul]
  rw [hsmul, norm_smul, Real.norm_of_nonneg h1τ.le]
  calc (1 - τ) * ‖tildeJ P₀ τ x‖
      ≤ (1 - τ) * ((2 * c + 32) * (θ * d * Real.log T) / (τ * (1 - τ))) :=
        mul_le_mul_of_nonneg_left
          (opNorm_tildeJ_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx) h1τ.le
    _ = (2 * c + 32) * (θ * d * Real.log T) / τ := by field_simp [h1τ.ne']

end MatrixNormBounds

end

end Papers.arxiv_2410_23285
