module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v1), https://arxiv.org/abs/2405.18199v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Nonconvex and Nonsmooth Optimization Setting and Stationarity Conversions

This module formalizes the analytical setting, regularized stationarity measure, stationarity
conversion lemmas, and exponential-step Taylor expectation identity from Ahn and Cutkosky
(`arXiv:2405.18199v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18199.Assump`, `Assump.delta`, `Assump.delta_nonneg`,
  `Assump.sub_apply_le_delta`, `Assump.integrable_stoGrad`,
  `Assump.integrable_norm_sq_stoGrad`, `Assump.integral_norm_sq_stoGrad_le`: standing
  assumptions on the objective `F` and stochastic gradient oracle `stoGrad`, together with the
  suboptimality gap `Δ` and finite second-moment bound `G ^ 2 + σ ^ 2`.
* `measurable_gradient_of_differentiable`, `wellBehaved_of_continuous_grad`,
  `wellBehaved_of_hasLipschitzGrad`: measurability of gradients via difference quotients and
  verification of pathwise well-behavedness for continuously differentiable and `L`-smooth
  objectives.
* `admissibleMeasures`, `dirac_mem_admissibleMeasures`,
  `integrable_id_of_mem_admissibleMeasures`, `regStationNorm`, `IsRegStationary`,
  `upperSemicontinuous_regStationNorm`, `measurable_regStationNorm_of_continuous_grad`:
  the `(λ, ε)`-stationarity norm, its elementary properties, and semicontinuity/measurability.
* `norm_gradient_le_regStationNorm_add_of_hasLipschitzGrad`,
  `norm_gradient_le_two_mul_of_hasLipschitzGrad`,
  `norm_gradient_le_regStationNorm_of_hasLipschitzHessian`,
  `norm_gradient_le_two_mul_of_hasLipschitzHessian`: conversions from `(λ, ε)`-stationarity to
  first-order stationarity under Lipschitz gradients and Lipschitz Hessians.
* `gradient_mem_clarkeGradSet_of_differentiableAt`,
  `isApproxGoldsteinStationary_of_isRegStationary`: conversion from `(λ, ε)`-stationarity to
  `(δ, ε')`-approximate Goldstein stationarity for `G`-Lipschitz objectives.
* `integrable_sub_expMeasure`, `integrable_inner_gradient_expMeasure`,
  `integral_sub_expMeasure_eq_integral_inner_div`: the exponential-stepsize first-order identity
  `E[F(x + α z) - F(x)] = E[⟪∇ F(x + α z), z⟫] / λ`.

## Source correspondence

From `main_neurips.tex` (`arXiv:2405.18199v1`):

* Section 2, `\label{assump}`: `Assump`, `Assump.delta`, `Assump.integral_norm_sq_stoGrad_le`,
  `wellBehaved_of_continuous_grad`.
* Section 2, `\label{def:reg_station}`: `admissibleMeasures`, `regStationNorm`, `IsRegStationary`.
* Section 2, `\label{lem:convert}`: `norm_gradient_le_regStationNorm_add_of_hasLipschitzGrad`,
  `norm_gradient_le_two_mul_of_hasLipschitzGrad`,
  `norm_gradient_le_regStationNorm_of_hasLipschitzHessian`,
  `norm_gradient_le_two_mul_of_hasLipschitzHessian`.
* Section 2, `\label{lem:convert2}`: `isApproxGoldsteinStationary_of_isRegStationary`.
* Appendix A, `\label{lem:exp}`: `integrable_sub_expMeasure`,
  `integrable_inner_gradient_expMeasure`, `integral_sub_expMeasure_eq_integral_inner_div`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

local notation "TauCeti.HasLipschitzHessian" => PaperLib.Optimization.HasLipschitzHessian

/-! ### Gradient Measurability and Pathwise Well-Behavedness -/

/-- The gradient of any everywhere differentiable real-valued function on `EuclideanSpace ℝ (Fin d)`
is Borel measurable, proved as a pointwise limit of difference quotients along the standard
orthonormal basis. -/
theorem measurable_gradient_of_differentiable {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F) : Measurable (gradient F) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcoord : ∀ i : Fin d, Measurable (fun x ↦ ⟪gradient F x, b i⟫) := by
    intro i
    let q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
      ((n : ℝ) + 1) * (F (x + ((n : ℝ) + 1)⁻¹ • b i) - F x)
    have hq_meas : ∀ n : ℕ, Measurable (q n) := fun n ↦
      (Continuous.mul continuous_const
        ((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous)).measurable
    have hq_lim : ∀ x : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ q n x) atTop (𝓝 ⟪gradient F x, b i⟫) := by
      intro x
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • b i) (b i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
      have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • b i)) ⟪gradient F x, b i⟫ 0 := by
        have hg : HasFDerivAt F (innerSL ℝ (gradient F x)) (x + (0 : ℝ) • b i) := by
          simpa only [zero_smul, add_zero] using
            (hasGradientAt_iff_hasFDerivAt.1 (hF x).hasGradientAt).congr_fderiv (by ext v; simp)
        simpa only [Function.comp_def, innerSL_apply_apply] using hg.comp_hasDerivAt 0 hline
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • b i) - F x))
          (𝓝[≠] (0 : ℝ)) (𝓝 ⟪gradient F x, b i⟫) := by
        simpa [sub_zero, zero_smul, add_zero] using hcomp.tendsto_slope_zero
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · exact tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        · exact inv_ne_zero (by positivity)
      refine (hslope.comp hinv).congr' (Eventually.of_forall fun n ↦ ?_)
      simp [q, smul_eq_mul, inv_inv]
    exact measurable_of_tendsto_metrizable hq_meas (tendsto_pi_nhds.2 hq_lim)
  have heq : gradient F = fun x ↦ ∑ i : Fin d, ⟪gradient F x, b i⟫ • b i := by
    funext x
    have hsum := (b.sum_repr' (gradient F x)).symm
    refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [real_inner_comm]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)

/-- Every differentiable function with continuous gradient satisfies the line-integral fundamental
theorem of calculus `F y - F x = ∫ t in (0 : ℝ)..1, ⟪∇ F (x + t • (y - x)), y - x⟫`. -/
theorem wellBehaved_of_continuous_grad {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F) (hg : Continuous (gradient F))
    (x y : EuclideanSpace ℝ (Fin d)) :
    F y - F x = ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ t), y - x⟫ t := fun t _ ↦ by
    have hline : HasDerivAt γ (y - x) t := by
      simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    have hfg : HasFDerivAt F (innerSL ℝ (gradient F (γ t))) (γ t) :=
      (hasGradientAt_iff_hasFDerivAt.1 (hF (γ t)).hasGradientAt).congr_fderiv (by ext v; simp)
    simpa [γ, Function.comp_def, innerSL_apply_apply] using hfg.comp_hasDerivAt t hline
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient F (γ t), y - x⟫) volume 0 1 :=
    ((hg.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const).intervalIntegrable 0 1
  simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Every `L`-smooth function satisfies the line-integral fundamental theorem of calculus. -/
theorem wellBehaved_of_hasLipschitzGrad {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : TauCeti.HasLipschitzGrad L F (gradient F)) (x y : EuclideanSpace ℝ (Fin d)) :
    F y - F x = ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫ :=
  wellBehaved_of_continuous_grad (PaperLib.Optimization.HasLipschitzGrad.differentiable hL)
    hL.continuous_grad x y

/-! ### Standing Assumptions for Stochastic Nonconvex Nonsmooth Optimization -/

/-- Standing assumptions on `F : EuclideanSpace ℝ (Fin d) → ℝ` with initialization `x₀` and
stochastic gradient oracle `stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)`
under probability measure `ν`: differentiability, global lower boundedness, pathwise
well-behavedness, global gradient norm bound `G`, joint measurability of `stoGrad`, unbiasedness,
and bounded variance `σ ^ 2`. -/
structure Assump {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (ν : Measure 𝒵) (G σ : ℝ) : Prop where
  isProb : IsProbabilityMeasure ν
  differentiable : Differentiable ℝ F
  bddBelow : BddBelow (Set.range F)
  wellBehaved : ∀ x y, F y - F x = ∫ t in (0 : ℝ)..1, ⟪gradient F (x + t • (y - x)), y - x⟫
  gradNorm_nonneg : 0 ≤ G
  gradNorm_le : ∀ x, ‖gradient F x‖ ≤ G
  measurable_stoGrad : Measurable (Function.uncurry stoGrad)
  sigma_nonneg : 0 ≤ σ
  memLp_stoGrad_sub : ∀ x, MemLp (fun r ↦ stoGrad x r - gradient F x) 2 ν
  integral_stoGrad : ∀ x, ∫ r, stoGrad x r ∂ν = gradient F x
  integral_norm_sq_sub_le : ∀ x, ∫ r, ‖stoGrad x r - gradient F x‖ ^ 2 ∂ν ≤ σ ^ 2

namespace Assump

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
  {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
  {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
  {ν : Measure 𝒵} {G σ : ℝ}

/-- Initial suboptimality gap `Δ := F x₀ - inf_x F x`. -/
def delta (_hF : Assump F x₀ stoGrad ν G σ) : ℝ :=
  F x₀ - sInf (Set.range F)

/-- Definitional formula for `Assump.delta`. -/
theorem delta_def (hF : Assump F x₀ stoGrad ν G σ) :
    hF.delta = F x₀ - sInf (Set.range F) := rfl

/-- The suboptimality gap `hF.delta` is nonnegative. -/
theorem delta_nonneg (hF : Assump F x₀ stoGrad ν G σ) : 0 ≤ hF.delta :=
  sub_nonneg.2 (csInf_le hF.bddBelow (Set.mem_range_self x₀))

/-- Every function-value decrease from `x₀` is bounded by `hF.delta`. -/
theorem sub_apply_le_delta (hF : Assump F x₀ stoGrad ν G σ) (x : EuclideanSpace ℝ (Fin d)) :
    F x₀ - F x ≤ hF.delta :=
  sub_le_sub_left (csInf_le hF.bddBelow (Set.mem_range_self x)) (F x₀)

/-- At every query point `x`, the stochastic gradient `stoGrad x` is `ν`-integrable. -/
theorem integrable_stoGrad (hF : Assump F x₀ stoGrad ν G σ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (stoGrad x) ν := by
  have _ := hF.isProb
  have hsub : Integrable (fun r ↦ stoGrad x r - gradient F x) ν :=
    (hF.memLp_stoGrad_sub x).integrable one_le_two
  convert hsub.add (integrable_const (gradient F x)) using 1
  funext r
  simp

/-- At every query point `x`, the squared norm `r ↦ ‖stoGrad x r‖ ^ 2` is `ν`-integrable. -/
theorem integrable_norm_sq_stoGrad (hF : Assump F x₀ stoGrad ν G σ)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun r ↦ ‖stoGrad x r‖ ^ 2) ν := by
  have _ := hF.isProb
  have hmem : MemLp (stoGrad x) 2 ν := by
    convert (hF.memLp_stoGrad_sub x).add (memLp_const (gradient F x)) using 1
    funext r
    simp
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem

/-- Second-moment bound `E[‖stoGrad x r‖ ^ 2] ≤ G ^ 2 + σ ^ 2` for the stochastic gradient. -/
theorem integral_norm_sq_stoGrad_le (hF : Assump F x₀ stoGrad ν G σ)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ r, ‖stoGrad x r‖ ^ 2 ∂ν ≤ G ^ 2 + σ ^ 2 := by
  have _ := hF.isProb
  have hsub_int : Integrable (fun r ↦ stoGrad x r - gradient F x) ν :=
    (hF.memLp_stoGrad_sub x).integrable one_le_two
  have hsub_sq_int : Integrable (fun r ↦ ‖stoGrad x r - gradient F x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (hF.memLp_stoGrad_sub x).aestronglyMeasurable).1
      (hF.memLp_stoGrad_sub x)
  have hmean_zero : ∫ r, (stoGrad x r - gradient F x) ∂ν = 0 := by
    rw [integral_sub (hF.integrable_stoGrad x) (integrable_const _),
      hF.integral_stoGrad x, integral_const, probReal_univ, one_smul, sub_self]
  have hcross_eq : ∀ r, ⟪stoGrad x r - gradient F x, gradient F x⟫ =
      innerSL ℝ (gradient F x) (stoGrad x r - gradient F x) := fun r ↦ by
    rw [innerSL_apply_apply, real_inner_comm]
  have hcross_int : Integrable (fun r ↦ 2 * ⟪stoGrad x r - gradient F x, gradient F x⟫) ν := by
    simp_rw [hcross_eq]
    exact ((innerSL ℝ (gradient F x)).integrable_comp hsub_int).const_mul 2
  have hcross_zero : ∫ r, 2 * ⟪stoGrad x r - gradient F x, gradient F x⟫ ∂ν = 0 := by
    simp_rw [hcross_eq]
    rw [integral_const_mul, (innerSL ℝ (gradient F x)).integral_comp_comm hsub_int,
      hmean_zero, map_zero, mul_zero]
  have hexpand : (fun r ↦ ‖stoGrad x r‖ ^ 2) =
      fun r ↦ (‖stoGrad x r - gradient F x‖ ^ 2 +
        2 * ⟪stoGrad x r - gradient F x, gradient F x⟫) + ‖gradient F x‖ ^ 2 := by
    funext r
    simpa [sub_add_cancel] using norm_add_sq_real (stoGrad x r - gradient F x) (gradient F x)
  have h12_int : Integrable (fun r ↦ ‖stoGrad x r - gradient F x‖ ^ 2 +
      2 * ⟪stoGrad x r - gradient F x, gradient F x⟫) ν :=
    hsub_sq_int.add hcross_int
  rw [hexpand, integral_add h12_int (integrable_const _),
    integral_add hsub_sq_int hcross_int, hcross_zero, add_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  have hG2 : ‖gradient F x‖ ^ 2 ≤ G ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hF.gradNorm_le x) 2
  linarith [hF.integral_norm_sq_sub_le x]

end Assump

/-- Non-vacuity witness showing that `Assump` is jointly satisfiable on a nonconstant
objective with positive Lipschitz constant `G = 1` and positive noise parameter `σ = 1`. -/
theorem exists_nondegenerate_assump :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (stoGrad : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (ν : Measure Bool) (G σ : ℝ),
      0 < G ∧ 0 < σ ∧ (∃ x y, F x ≠ F y) ∧ Assump F x₀ stoGrad ν G σ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (x 0)
  let stoGrad : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun x b ↦ gradient F x + (if b then e else -e)
  let ν : Measure Bool := ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) +
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac false)
  have hproj : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e) x := by
    intro x
    convert (innerSL ℝ e).hasFDerivAt using 1
    funext y
    exact (EuclideanSpace.basisFun_inner (Fin 1) ℝ y 0).symm
  have hFdiff : Differentiable ℝ F := fun x ↦ (hproj x).cos.differentiableAt
  have hgrad_eq : ∀ x, gradient F x = (-Real.sin (x 0)) • e := fun x ↦ by
    have hd : HasFDerivAt F ((-Real.sin (x 0)) • innerSL ℝ e) x := (hproj x).cos
    have hg : HasGradientAt F ((-Real.sin (x 0)) • e) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hd.congr_fderiv ?_
      ext v
      simp
    exact hg.gradient
  have hgrad_cont : Continuous (gradient F) := by
    rw [show gradient F = fun x ↦ (-Real.sin (x 0)) • e from funext hgrad_eq]
    exact (Continuous.neg (Real.continuous_sin.comp
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)))).smul continuous_const
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  have hne : ∃ x y, F x ≠ F y := ⟨0, Real.pi • e, by
    have he0 : e 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
    simp only [F, PiLp.zero_apply, Real.cos_zero, PiLp.smul_apply, smul_eq_mul, he0, mul_one,
      Real.cos_pi]
    norm_num⟩
  have hmeas_sg : Measurable (Function.uncurry stoGrad) := by
    have hgrad_m : Measurable (gradient F) := hgrad_cont.measurable
    have hf1 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ gradient F p.1) :=
      hgrad_m.comp measurable_fst
    have hf2 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ if p.2 then e else -e) :=
      (measurable_of_finite (fun b : Bool ↦ if b then e else -e)).comp measurable_snd
    exact hf1.add hf2
  refine ⟨F, 0, stoGrad, ν, 1, 1, zero_lt_one, zero_lt_one, hne,
    ⟨hprob, hFdiff, ⟨-1, forall_mem_range.2 fun x ↦ Real.neg_one_le_cos _⟩,
      wellBehaved_of_continuous_grad hFdiff hgrad_cont, zero_le_one, ?_, hmeas_sg, zero_le_one,
      ?_, ?_, ?_⟩⟩
  · intro x
    rw [hgrad_eq x, norm_smul, Real.norm_eq_abs, abs_neg, he_norm, mul_one]
    exact Real.abs_sin_le_one _
  · intro x
    refine MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ ?_)
    cases b <;> simp [stoGrad, he_norm]
  · intro x
    have hf : Integrable (fun b ↦ if b then e else -e) ν := Integrable.of_finite
    have hif : ∫ b, (if b then e else -e) ∂ν = 0 := by
      have _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      have _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      have hint1 : Integrable (fun b ↦ if b then e else -e)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
      have hint2 : Integrable (fun b ↦ if b then e else -e)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [smul_neg]
    simp only [stoGrad]
    rw [integral_add (integrable_const _) hf, integral_const, probReal_univ, one_smul, hif,
      add_zero]
  · intro x
    have hsq : (fun r ↦ ‖stoGrad x r - gradient F x‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      funext r
      cases r <;> simp [stoGrad, he_norm]
    rw [hsq, integral_const, probReal_univ, smul_eq_mul, mul_one, one_pow]

/-! ### `(λ, ε)`-Stationarity Measure -/

/-- Set of probability measures on `EuclideanSpace ℝ (Fin d)` with mean `x`, finite second
moment around `x`, and `p`-integrable gradient field `gradient F`. -/
def admissibleMeasures {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  { p | IsProbabilityMeasure p ∧ Integrable (fun y ↦ ‖y - x‖ ^ 2) p ∧
    Integrable (gradient F) p ∧ ∫ y, y ∂p = x }

/-- Definitional unfolding of `admissibleMeasures`. -/
theorem admissibleMeasures_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleMeasures F x =
      { p | IsProbabilityMeasure p ∧ Integrable (fun y ↦ ‖y - x‖ ^ 2) p ∧
        Integrable (gradient F) p ∧ ∫ y, y ∂p = x } := rfl

/-- Membership characterization of `admissibleMeasures`. -/
@[simp, grind =]
theorem mem_admissibleMeasures_iff {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {p : Measure (EuclideanSpace ℝ (Fin d))} :
    p ∈ admissibleMeasures F x ↔
      IsProbabilityMeasure p ∧ Integrable (fun y ↦ ‖y - x‖ ^ 2) p ∧
        Integrable (gradient F) p ∧ ∫ y, y ∂p = x := Iff.rfl

/-- The Dirac mass `Measure.dirac x` belongs to `admissibleMeasures F x`. -/
theorem dirac_mem_admissibleMeasures {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure.dirac x ∈ admissibleMeasures F x :=
  ⟨inferInstance, integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top, integral_dirac id x⟩

/-- Any `p ∈ admissibleMeasures F x` integrates the identity map `y ↦ y`. -/
theorem integrable_id_of_mem_admissibleMeasures {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {p : Measure (EuclideanSpace ℝ (Fin d))}
    (hp : p ∈ admissibleMeasures F x) : Integrable id p := by
  have _ := hp.1
  have hmem_sub : MemLp (fun y ↦ y - x) 2 p :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_id.sub continuous_const).aestronglyMeasurable).2 hp.2.1
  have hint_sub : Integrable (fun y ↦ y - x) p := hmem_sub.integrable one_le_two
  convert hint_sub.add (integrable_const x) using 1
  funext y
  simp

/-- The `λ`-regularized stationarity norm of `F` at `x`:
`inf_{p ∈ admissibleMeasures F x} (‖∫ y, ∇ F y ∂p‖ + λ * ∫ y, ‖y - x‖ ^ 2 ∂p)`. -/
def regStationNorm {d : ℕ} (lam : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun p ↦ ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
    admissibleMeasures F x)

/-- Definitional formula for `regStationNorm`. -/
theorem regStationNorm_def {d : ℕ} (lam : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regStationNorm lam F x =
      sInf ((fun p ↦ ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
        admissibleMeasures F x) := rfl

/-- A point `x` is `(λ, ε)`-stationary for `F` when `regStationNorm lam F x ≤ eps`. -/
def IsRegStationary {d : ℕ} (lam eps : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  regStationNorm lam F x ≤ eps

/-- Definitional formula for `IsRegStationary`. -/
theorem isRegStationary_def {d : ℕ} (lam eps : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsRegStationary lam eps F x = (regStationNorm lam F x ≤ eps) := rfl

/-- Logical characterization of `IsRegStationary`. -/
@[simp, grind =]
theorem isRegStationary_iff {d : ℕ} {lam eps : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsRegStationary lam eps F x ↔ regStationNorm lam F x ≤ eps := Iff.rfl

private lemma regStationObj_nonneg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (p : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p :=
  add_nonneg (norm_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))

private lemma bddBelow_regStationImage {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow ((fun p ↦ ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
      admissibleMeasures F x) :=
  ⟨0, forall_mem_image.2 fun p _ ↦ regStationObj_nonneg hlam F x p⟩

/-- Nonnegativity of `regStationNorm lam F x` for `0 ≤ lam`. -/
theorem regStationNorm_nonneg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ regStationNorm lam F x := by
  rw [regStationNorm_def]
  exact Real.sInf_nonneg fun r ⟨p, _, hr⟩ ↦ hr ▸ regStationObj_nonneg hlam F x p

/-- Any admissible measure `p ∈ admissibleMeasures F x` upper-bounds `regStationNorm lam F x`
when `0 ≤ lam`. -/
theorem regStationNorm_le_of_mem {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : p ∈ admissibleMeasures F x) :
    regStationNorm lam F x ≤ ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p :=
  csInf_le (bddBelow_regStationImage hlam F x) (Set.mem_image_of_mem _ hp)

/-- For `0 ≤ lam`, `regStationNorm lam F x ≤ ‖gradient F x‖`. -/
theorem regStationNorm_le_norm_gradient {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regStationNorm lam F x ≤ ‖gradient F x‖ := by
  have hle := regStationNorm_le_of_mem hlam (dirac_mem_admissibleMeasures F x)
  simpa [integral_dirac] using hle

/-- Upper semicontinuity of `regStationNorm lam F` when `0 ≤ lam`, `gradient F` is continuous,
and `‖gradient F y‖ ≤ G` globally. -/
theorem upperSemicontinuous_regStationNorm {d : ℕ} {lam G : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous (gradient F))
    (hG : ∀ y, ‖gradient F y‖ ≤ G) :
    UpperSemicontinuous (regStationNorm lam F) := by
  intro x a hxa
  have hne : ((fun p ↦ ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
      admissibleMeasures F x).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (dirac_mem_admissibleMeasures F x)⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpa⟩ :=
    (csInf_lt_iff (bddBelow_regStationImage hlam F x) hne).1 hxa
  have _ := hp.1
  have hid : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y) p :=
    integrable_id_of_mem_admissibleMeasures hp
  let shift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x' y ↦ y + (x' - x)
  let q : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun x' ↦ p.map (shift x')
  have hq_adm : ∀ x', q x' ∈ admissibleMeasures F x' := by
    intro x'
    have hcont_s : Continuous (shift x') := continuous_id.add continuous_const
    have hmeas_s : AEMeasurable (shift x') p := hcont_s.measurable.aemeasurable
    have hprob_q : IsProbabilityMeasure (q x') := by
      dsimp only [q]
      exact (Measure.isProbabilityMeasure_map_iff hmeas_s).2 hp.1
    have hsq_q : Integrable (fun y ↦ ‖y - x'‖ ^ 2) (q x') := by
      refine (integrable_map_measure ?_ hmeas_s).2 ?_
      · exact ((continuous_norm.pow 2).comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
      · simpa [Function.comp_def, shift,
          show ∀ y, y + (x' - x) - x' = y - x from fun _ ↦ by abel] using hp.2.1
    have hgrad_q : Integrable (gradient F) (q x') :=
      Integrable.of_bound hg.aestronglyMeasurable G (Eventually.of_forall hG)
    have hmean_q : ∫ y, y ∂(q x') = x' := by
      dsimp only [q]
      have hmeas_y : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
          (p.map (shift x')) :=
        continuous_id.aestronglyMeasurable
      rw [integral_map hmeas_s hmeas_y]
      simp only [shift]
      rw [integral_add hid (integrable_const _), hp.2.2.2, integral_const, probReal_univ,
        one_smul, add_sub_cancel]
    exact ⟨hprob_q, hsq_q, hgrad_q, hmean_q⟩
  have hvar_eq : ∀ x', ∫ y, ‖y - x'‖ ^ 2 ∂(q x') = ∫ y, ‖y - x‖ ^ 2 ∂p := by
    intro x'
    have hmeas_s : AEMeasurable (shift x') p :=
      (continuous_id.add continuous_const).measurable.aemeasurable
    have hmeas_sq : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x'‖ ^ 2)
        (p.map (shift x')) :=
      ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    dsimp only [q]
    rw [integral_map hmeas_s hmeas_sq]
    simp only [shift, show ∀ y, y + (x' - x) - x' = y - x from fun _ ↦ by abel]
  have htend_grad : Tendsto (fun x' ↦ ∫ y, gradient F (shift x' y) ∂p) (𝓝 x)
      (𝓝 (∫ y, gradient F y ∂p)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun x' ↦ ?_)
      ⟨G, Eventually.of_forall fun x' ↦ Eventually.of_forall fun y ↦ hG _⟩
      (Eventually.of_forall fun y ↦ ?_)
    · exact (hg.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · have hcont_path : Continuous fun x' ↦ gradient F (shift x' y) := by
        dsimp only [shift]
        fun_prop
      simpa [shift] using hcont_path.tendsto x
  have htend_obj : Tendsto (fun x' ↦ ‖∫ y, gradient F y ∂(q x')‖ + lam * ∫ y, ‖y - x'‖ ^ 2 ∂(q x'))
      (𝓝 x) (𝓝 (‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p)) := by
    have heq : (fun x' ↦ ‖∫ y, gradient F y ∂(q x')‖ + lam * ∫ y, ‖y - x'‖ ^ 2 ∂(q x')) =
        fun x' ↦ ‖∫ y, gradient F (shift x' y) ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p := by
      funext x'
      have hmeas_s : AEMeasurable (shift x') p :=
        (continuous_id.add continuous_const).measurable.aemeasurable
      dsimp only [q]
      rw [integral_map hmeas_s hg.aestronglyMeasurable]
      dsimp only [q] at hvar_eq
      rw [hvar_eq x']
    rw [heq]
    exact (htend_grad.norm).add tendsto_const_nhds
  filter_upwards [htend_obj (Iio_mem_nhds hpa)] with x' hx'
  exact (regStationNorm_le_of_mem hlam (hq_adm x')).trans_lt hx'

/-- Measurability of `regStationNorm lam F` when `0 ≤ lam`, `gradient F` is continuous, and
`‖gradient F y‖ ≤ G` globally. -/
theorem measurable_regStationNorm_of_continuous_grad {d : ℕ} {lam G : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous (gradient F))
    (hG : ∀ y, ‖gradient F y‖ ≤ G) :
    Measurable (regStationNorm lam F) :=
  (upperSemicontinuous_regStationNorm hlam hg hG).measurable

/-! ### Stationarity Conversion Lemmas (`L`-Smooth and Second-Order Smooth) -/

/-- Under `L`-Lipschitz gradient, `‖∇ F x‖ ≤ regStationNorm (L ^ 2 / ε) F x + ε` for `ε > 0`. -/
theorem norm_gradient_le_regStationNorm_add_of_hasLipschitzGrad {d : ℕ} {L eps : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hL : TauCeti.HasLipschitzGrad L F (gradient F))
    (heps : 0 < eps) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F x‖ ≤ regStationNorm (L ^ 2 / eps) F x + eps := by
  rw [← sub_le_iff_le_add, regStationNorm_def]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (dirac_mem_admissibleMeasures F x)⟩ ?_
  rintro r ⟨p, hp, rfl⟩
  rw [sub_le_iff_le_add]
  have _ := hp.1
  have hgx_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ gradient F x) p :=
    integrable_const _
  have hdiff_int : Integrable (fun y ↦ gradient F x - gradient F y) p :=
    hgx_int.sub hp.2.2.1
  have hrhs_int : Integrable (fun y ↦ (L ^ 2 / eps) * ‖y - x‖ ^ 2 + eps) p :=
    (hp.2.1.const_mul (L ^ 2 / eps)).add (integrable_const eps)
  have hpt : ∀ y, ‖gradient F x - gradient F y‖ ≤ (L ^ 2 / eps) * ‖y - x‖ ^ 2 + eps := by
    intro y
    have h1 : ‖gradient F x - gradient F y‖ ≤ L * ‖y - x‖ := by
      simpa [norm_sub_rev] using hL.lipschitz x y
    have h2 : L * ‖y - x‖ ≤ (L ^ 2 / eps) * ‖y - x‖ ^ 2 + eps := by
      have hmul : 0 ≤ eps * ((L ^ 2 / eps) * ‖y - x‖ ^ 2 + eps - L * ‖y - x‖) := by
        have hdiv : eps * ((L ^ 2 / eps) * ‖y - x‖ ^ 2) = L ^ 2 * ‖y - x‖ ^ 2 := by
          field_simp [heps.ne']
        nlinarith [sq_nonneg (L * ‖y - x‖ - eps / 2), sq_nonneg eps]
      linarith [nonneg_of_mul_nonneg_right hmul heps]
    exact h1.trans h2
  have hmono : ∫ y, ‖gradient F x - gradient F y‖ ∂p ≤
      ∫ y, ((L ^ 2 / eps) * ‖y - x‖ ^ 2 + eps) ∂p :=
    integral_mono hdiff_int.norm hrhs_int hpt
  have hgrad_id : gradient F x =
      ∫ y, gradient F y ∂p + ∫ y, (gradient F x - gradient F y) ∂p := by
    rw [← integral_add hp.2.2.1 hdiff_int]
    have hfun : (fun y ↦ gradient F y + (gradient F x - gradient F y)) = fun _ ↦ gradient F x := by
      funext y
      abel
    rw [hfun, integral_const, probReal_univ, one_smul]
  calc ‖gradient F x‖
      = ‖∫ y, gradient F y ∂p + ∫ y, (gradient F x - gradient F y) ∂p‖ := by
          conv_lhs => rw [hgrad_id]
    _ ≤ ‖∫ y, gradient F y ∂p‖ + ‖∫ y, (gradient F x - gradient F y) ∂p‖ := norm_add_le _ _
    _ ≤ ‖∫ y, gradient F y ∂p‖ + ∫ y, ‖gradient F x - gradient F y‖ ∂p :=
        add_le_add le_rfl (norm_integral_le_integral_norm _)
    _ ≤ ‖∫ y, gradient F y ∂p‖ + ∫ y, ((L ^ 2 / eps) * ‖y - x‖ ^ 2 + eps) ∂p :=
        add_le_add le_rfl hmono
    _ = ‖∫ y, gradient F y ∂p‖ + (L ^ 2 / eps) * ∫ y, ‖y - x‖ ^ 2 ∂p + eps := by
        rw [integral_add (hp.2.1.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring

/-- For an `L`-smooth objective `F` and `ε > 0`, every `(L ^ 2 / ε, ε)`-stationary point `x`
satisfies `‖∇ F x‖ ≤ 2 * ε`. -/
theorem norm_gradient_le_two_mul_of_hasLipschitzGrad {d : ℕ} {L eps : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hL : TauCeti.HasLipschitzGrad L F (gradient F))
    (heps : 0 < eps) {x : EuclideanSpace ℝ (Fin d)}
    (hstat : IsRegStationary (L ^ 2 / eps) eps F x) :
    ‖gradient F x‖ ≤ 2 * eps := by
  have h1 := norm_gradient_le_regStationNorm_add_of_hasLipschitzGrad hL heps x
  have h2 : regStationNorm (L ^ 2 / eps) F x ≤ eps := isRegStationary_iff.1 hstat
  linarith

/-- Under `H`-Lipschitz Hessian, `‖∇ F x‖ ≤ regStationNorm (H / 2) F x`. -/
theorem norm_gradient_le_regStationNorm_of_hasLipschitzHessian {d : ℕ} {H : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hH : TauCeti.HasLipschitzHessian H F)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F x‖ ≤ regStationNorm (H / 2) F x := by
  rw [regStationNorm_def]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (dirac_mem_admissibleMeasures F x)⟩ ?_
  rintro r ⟨p, hp, rfl⟩
  have _ := hp.1
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := TauCeti.hessianOperator F x
  have hid : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y) p :=
    integrable_id_of_mem_admissibleMeasures hp
  have hsub_int : Integrable (fun y ↦ y - x) p := hid.sub (integrable_const x)
  have hsub_mean : ∫ y, (y - x) ∂p = 0 := by
    rw [integral_sub hid (integrable_const x), hp.2.2.2, integral_const, probReal_univ,
      one_smul, sub_self]
  have hT_int : Integrable (fun y ↦ T (y - x)) p := T.integrable_comp hsub_int
  have hT_mean : ∫ y, T (y - x) ∂p = 0 := by
    rw [T.integral_comp_comm hsub_int, hsub_mean, map_zero]
  have hrem_int : Integrable (fun y ↦ gradient F x + T (y - x) - gradient F y) p :=
    ((integrable_const _).add hT_int).sub hp.2.2.1
  have hgrad_id : gradient F x =
      ∫ y, gradient F y ∂p + ∫ y, (gradient F x + T (y - x) - gradient F y) ∂p := by
    rw [← integral_add hp.2.2.1 hrem_int]
    have hsimp : (fun y ↦ gradient F y + (gradient F x + T (y - x) - gradient F y)) =
        fun y ↦ gradient F x + T (y - x) := by funext y; abel
    rw [hsimp, integral_add (integrable_const _) hT_int, hT_mean, add_zero, integral_const,
      probReal_univ, one_smul]
  have hmono : ∫ y, ‖gradient F x + T (y - x) - gradient F y‖ ∂p ≤
      ∫ y, (H / 2) * ‖y - x‖ ^ 2 ∂p := by
    refine integral_mono hrem_int.norm (hp.2.1.const_mul (H / 2)) fun y ↦ ?_
    rw [show gradient F x + T (y - x) - gradient F y =
      -(gradient F y - gradient F x - T (y - x)) by abel, norm_neg]
    exact hH.norm_gradient_sub_sub_hessian_le x y
  calc ‖gradient F x‖
      = ‖∫ y, gradient F y ∂p + ∫ y, (gradient F x + T (y - x) - gradient F y) ∂p‖ := by
          conv_lhs => rw [hgrad_id]
    _ ≤ ‖∫ y, gradient F y ∂p‖ + ‖∫ y, (gradient F x + T (y - x) - gradient F y) ∂p‖ :=
        norm_add_le _ _
    _ ≤ ‖∫ y, gradient F y ∂p‖ + ∫ y, ‖gradient F x + T (y - x) - gradient F y‖ ∂p :=
        add_le_add le_rfl (norm_integral_le_integral_norm _)
    _ ≤ ‖∫ y, gradient F y ∂p‖ + ∫ y, (H / 2) * ‖y - x‖ ^ 2 ∂p :=
        add_le_add le_rfl hmono
    _ = ‖∫ y, gradient F y ∂p‖ + (H / 2) * ∫ y, ‖y - x‖ ^ 2 ∂p := by
        rw [integral_const_mul]

/-- For an `H`-second-order-smooth objective `F`, every `(H / 2, ε)`-stationary point `x`
satisfies `‖∇ F x‖ ≤ 2 * ε`. -/
theorem norm_gradient_le_two_mul_of_hasLipschitzHessian {d : ℕ} {H eps : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hH : TauCeti.HasLipschitzHessian H F)
    {x : EuclideanSpace ℝ (Fin d)} (hstat : IsRegStationary (H / 2) eps F x) :
    ‖gradient F x‖ ≤ 2 * eps := by
  have h1 := norm_gradient_le_regStationNorm_of_hasLipschitzHessian hH x
  have h2 : regStationNorm (H / 2) F x ≤ eps := isRegStationary_iff.1 hstat
  have hnn : 0 ≤ ‖gradient F x‖ := norm_nonneg _
  linarith

/-! ### Conversion to Approximate Goldstein Stationarity -/

/-- At any point of differentiability `y`, `gradient F y` belongs to the Clarke generalized
gradient set `NonsmoothOptimization.clarkeGradSet F y`. -/
theorem gradient_mem_clarkeGradSet_of_differentiableAt {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hFy : DifferentiableAt ℝ F y) :
    gradient F y ∈ NonsmoothOptimization.clarkeGradSet F y := by
  rw [NonsmoothOptimization.mem_clarkeGradSet_iff_forall_inner_le]
  intro dir
  let q : EuclideanSpace ℝ (Fin d) × ℝ → EReal :=
    fun p ↦ (((F (p.1 + p.2 • dir) - F p.1) / p.2 : ℝ) : EReal)
  have hmono : pure y ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 y ×ˢ 𝓝[>] (0 : ℝ) :=
    Filter.prod_mono (pure_le_nhds y) le_rfl
  have hslice_le : Filter.limsup (fun t : ℝ ↦ q (y, t)) (𝓝[>] (0 : ℝ)) ≤
      VariationalAnalysis.clarkeDirDeriv F y dir := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun b hb ↦ ?_
    have hb_prod : ∀ᶠ p : EuclideanSpace ℝ (Fin d) × ℝ in pure y ×ˢ 𝓝[>] (0 : ℝ), q p ≤ b :=
      hb.filter_mono hmono
    exact (tendsto_const_nhds.prodMk tendsto_id).eventually hb
  have hderiv : HasDerivAt (fun t : ℝ ↦ F (y + t • dir)) ⟪gradient F y, dir⟫ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • dir) dir 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add y
    have hfg : HasFDerivAt F (innerSL ℝ (gradient F y)) (y + (0 : ℝ) • dir) := by
      simpa only [zero_smul, add_zero] using
        (hasGradientAt_iff_hasFDerivAt.1 hFy.hasGradientAt).congr_fderiv (by ext v; simp)
    simpa only [Function.comp_def, innerSL_apply_apply] using hfg.comp_hasDerivAt 0 hline
  have htend_real : Tendsto (fun t : ℝ ↦ (F (y + t • dir) - F y) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient F y, dir⟫) := by
    have hs := hderiv.tendsto_slope_zero_right
    refine hs.congr (fun t ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have htend_ereal : Tendsto (fun t : ℝ ↦ q (y, t)) (𝓝[>] (0 : ℝ))
      (𝓝 (⟪gradient F y, dir⟫ : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp htend_real
  exact htend_ereal.limsup_eq.symm.trans_le hslice_le

/-- If `F` is differentiable and `G`-Lipschitz (`‖∇ F y‖ ≤ G`), then for any `λ, ε, δ > 0`,
every `(λ, ε)`-stationary point `x` is `(δ, (1 + 2 * G / (λ * δ ^ 2)) * ε)`-approximate
Goldstein stationary. -/
theorem isApproxGoldsteinStationary_of_isRegStationary {d : ℕ} {G lam eps delta : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F) (hG : ∀ y, ‖gradient F y‖ ≤ G)
    (hlam : 0 < lam) (heps : 0 < eps) (hdelta : 0 < delta) {x : EuclideanSpace ℝ (Fin d)}
    (hstat : IsRegStationary lam eps F x) :
    NonsmoothOptimization.IsApproxGoldsteinStationary F delta
      ((1 + 2 * G / (lam * delta ^ 2)) * eps) x := by
  classical
  have hG_nn : 0 ≤ G := (norm_nonneg (gradient F x)).trans (hG x)
  have hne : ((fun p ↦ ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
      admissibleMeasures F x).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (dirac_mem_admissibleMeasures F x)⟩
  have hmeas_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ if y ∈ Metric.closedBall x delta then y else x
  have hT_meas : Measurable T :=
    Measurable.ite measurableSet_closedBall (measurable_id : Measurable fun y ↦ y)
      measurable_const
  have hT_ball : ∀ y, T y ∈ Metric.closedBall x delta := fun y ↦ by
    dsimp only [T]
    split_ifs with hy
    · exact hy
    · exact Metric.mem_closedBall_self hdelta.le
  have hgold_closed : IsClosed (NonsmoothOptimization.goldsteinSubdiff F delta x) :=
    isClosed_closure
  have hgold_conv : Convex ℝ (NonsmoothOptimization.goldsteinSubdiff F delta x) :=
    (convex_convexHull ℝ _).closure
  have hchoose : ∀ n : ℕ, ∃ p ∈ admissibleMeasures F x,
      ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p < eps + eps / ((n : ℝ) + 1) := by
    intro n
    have hlt : regStationNorm lam F x < eps + eps / ((n : ℝ) + 1) := by
      have hpos : 0 < eps / ((n : ℝ) + 1) := by positivity
      linarith [isRegStationary_iff.1 hstat]
    obtain ⟨_, ⟨p, hp, rfl⟩, hplt⟩ :=
      (csInf_lt_iff (bddBelow_regStationImage hlam.le F x) hne).1 hlt
    exact ⟨p, hp, hplt⟩
  choose p_seq hp_adm hp_bd using hchoose
  let g_seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ ∫ y, gradient F (T y) ∂(p_seq n)
  have hg_mem : ∀ n, g_seq n ∈ NonsmoothOptimization.goldsteinSubdiff F delta x := by
    intro n
    have _ := (hp_adm n).1
    have hint_T : Integrable (fun y ↦ gradient F (T y)) (p_seq n) :=
      Integrable.of_bound (hmeas_grad.comp hT_meas).aestronglyMeasurable G
        (Eventually.of_forall fun y ↦ hG (T y))
    refine hgold_conv.integral_mem hgold_closed (Eventually.of_forall fun y ↦ ?_) hint_T
    exact NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff F delta x
      (NonsmoothOptimization.mem_clarkeGradBall_iff.2
        ⟨T y, hT_ball y, gradient_mem_clarkeGradSet_of_differentiableAt (hF (T y))⟩)
  have hg_norm_le : ∀ n, ‖g_seq n‖ ≤
      (1 + 2 * G / (lam * delta ^ 2)) * (eps + eps / ((n : ℝ) + 1)) := by
    intro n
    have _ := (hp_adm n).1
    have hint_T : Integrable (fun y ↦ gradient F (T y)) (p_seq n) :=
      Integrable.of_bound (hmeas_grad.comp hT_meas).aestronglyMeasurable G
        (Eventually.of_forall fun y ↦ hG (T y))
    have hdiff_int : Integrable (fun y ↦ gradient F (T y) - gradient F y) (p_seq n) :=
      hint_T.sub (hp_adm n).2.2.1
    have hpt : ∀ y, ‖gradient F (T y) - gradient F y‖ ≤ (2 * G / delta ^ 2) * ‖y - x‖ ^ 2 := by
      intro y
      dsimp only [T]
      split_ifs with hy
      · rw [sub_self, norm_zero]
        positivity
      · have hgt : delta < ‖y - x‖ := by
          rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
        have hsq_le : delta ^ 2 ≤ ‖y - x‖ ^ 2 :=
          pow_le_pow_left₀ hdelta.le hgt.le 2
        have hbd1 : ‖gradient F x - gradient F y‖ ≤ 2 * G := by
          calc ‖gradient F x - gradient F y‖ ≤ ‖gradient F x‖ + ‖gradient F y‖ := norm_sub_le _ _
            _ ≤ G + G := add_le_add (hG x) (hG y)
            _ = 2 * G := by ring
        have hbd2 : 2 * G ≤ (2 * G / delta ^ 2) * ‖y - x‖ ^ 2 := by
          have hd2 : (0 : ℝ) < delta ^ 2 := sq_pos_of_pos hdelta
          calc 2 * G = (2 * G / delta ^ 2) * delta ^ 2 := by field_simp [hd2.ne']
            _ ≤ (2 * G / delta ^ 2) * ‖y - x‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
        exact hbd1.trans hbd2
    have hdiff_bound : ‖g_seq n - ∫ y, gradient F y ∂(p_seq n)‖ ≤
        (2 * G / delta ^ 2) * ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n) := by
      calc ‖g_seq n - ∫ y, gradient F y ∂(p_seq n)‖
          = ‖∫ y, (gradient F (T y) - gradient F y) ∂(p_seq n)‖ := by
              rw [← integral_sub hint_T (hp_adm n).2.2.1]
        _ ≤ ∫ y, ‖gradient F (T y) - gradient F y‖ ∂(p_seq n) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, (2 * G / delta ^ 2) * ‖y - x‖ ^ 2 ∂(p_seq n) :=
            integral_mono hdiff_int.norm ((hp_adm n).2.1.const_mul _) hpt
        _ = (2 * G / delta ^ 2) * ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n) := integral_const_mul _ _
    have hvar_nn : 0 ≤ ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n) := integral_nonneg fun _ ↦ sq_nonneg _
    have hgrad_bd : ‖∫ y, gradient F y ∂(p_seq n)‖ ≤ eps + eps / ((n : ℝ) + 1) := by
      have hlam_var : 0 ≤ lam * ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n) := mul_nonneg hlam.le hvar_nn
      linarith [hp_bd n]
    have hvar_bd : lam * ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n) ≤ eps + eps / ((n : ℝ) + 1) := by
      linarith [hp_bd n, norm_nonneg (∫ y, gradient F y ∂(p_seq n))]
    have hterm2 : (2 * G / delta ^ 2) * ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n) ≤
        (2 * G / (lam * delta ^ 2)) * (eps + eps / ((n : ℝ) + 1)) := by
      have heq : (2 * G / delta ^ 2) * ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n) =
          (2 * G / (lam * delta ^ 2)) * (lam * ∫ y, ‖y - x‖ ^ 2 ∂(p_seq n)) := by
        field_simp [hlam.ne', hdelta.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hvar_bd (by positivity)
    calc ‖g_seq n‖
        = ‖∫ y, gradient F y ∂(p_seq n) + (g_seq n - ∫ y, gradient F y ∂(p_seq n))‖ := by
            simp
      _ ≤ ‖∫ y, gradient F y ∂(p_seq n)‖ + ‖g_seq n - ∫ y, gradient F y ∂(p_seq n)‖ :=
          norm_add_le _ _
      _ ≤ (eps + eps / ((n : ℝ) + 1)) +
            (2 * G / (lam * delta ^ 2)) * (eps + eps / ((n : ℝ) + 1)) :=
          add_le_add hgrad_bd (hdiff_bound.trans hterm2)
      _ = (1 + 2 * G / (lam * delta ^ 2)) * (eps + eps / ((n : ℝ) + 1)) := by ring
  have hg_ball : ∀ n, g_seq n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) G := by
    intro n
    have _ := (hp_adm n).1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hint_T : Integrable (fun y ↦ gradient F (T y)) (p_seq n) :=
      Integrable.of_bound (hmeas_grad.comp hT_meas).aestronglyMeasurable G
        (Eventually.of_forall fun y ↦ hG (T y))
    calc ‖g_seq n‖ ≤ ∫ y, ‖gradient F (T y)‖ ∂(p_seq n) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, G ∂(p_seq n) :=
          integral_mono hint_T.norm (integrable_const G) (fun y ↦ hG (T y))
      _ = G := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) G).tendsto_subseq hg_ball
  refine ⟨g, hgold_closed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hg_mem (φ k)), ?_⟩
  have hlim_rhs : Tendsto (fun k : ℕ ↦ (1 + 2 * G / (lam * delta ^ 2)) *
      (eps + eps / ((φ k : ℝ) + 1))) atTop (𝓝 ((1 + 2 * G / (lam * delta ^ 2)) * eps)) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hinv_eps : Tendsto (fun k : ℕ ↦ eps / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, one_div] using tendsto_const_nhds.mul hinv
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hinv_eps)
  exact le_of_tendsto_of_tendsto' hφ_lim.norm hlim_rhs (fun k ↦ hg_norm_le (φ k))

/-! ### Exponential-Stepsize Taylor Expectation Identity -/

private lemma measurable_inner_right {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (z : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun t : ℝ ↦ ⟪f t, z⟫) :=
  continuous_inner.measurable.comp (hf.prodMk measurable_const)

/-- Integrability of `α ↦ F (x + α • z) - F x` under `expMeasure lam` for `0 < lam`, when `F` is
well-behaved with globally `G`-bounded gradient. -/
theorem integrable_sub_expMeasure {d : ℕ} {lam G : ℝ} (hlam : 0 < lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ a, ‖gradient F a‖ ≤ G) (x z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun α ↦ F (x + α • z) - F x) (expMeasure lam) := by
  have hbd : ∀ α : ℝ, |F (x + α • z) - F x| ≤ (G * ‖z‖) * |α| := by
    intro α
    rw [hwb x (x + α • z), add_sub_cancel_left]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ ⟪gradient F (x + t • (α • z)), α • z⟫)
      (C := G * ‖α • z‖) (fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)))
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one, norm_smul, Real.norm_eq_abs] at hnorm
    exact hnorm.trans_eq (by ring)
  have hpow : Integrable (fun α : ℝ ↦ (G * ‖z‖) * |α|) (expMeasure lam) := by
    simpa using ((TauCeti.Probability.integrable_pow_expMeasure hlam 1).norm).const_mul (G * ‖z‖)
  refine hpow.mono' ?_ (Eventually.of_forall fun α ↦ ?_)
  · exact ((hF.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))).sub continuous_const).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using hbd α

/-- Integrability of `α ↦ ⟪gradient F (x + α • z), z⟫` under `expMeasure lam` for `0 < lam`,
when `F` is differentiable with globally `G`-bounded gradient. -/
theorem integrable_inner_gradient_expMeasure {d : ℕ} {lam G : ℝ} (hlam : 0 < lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (hG : ∀ a, ‖gradient F a‖ ≤ G) (x z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun α ↦ ⟪gradient F (x + α • z), z⟫) (expMeasure lam) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hmeas_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF
  have hmeas : AEStronglyMeasurable (fun α : ℝ ↦ ⟪gradient F (x + α • z), z⟫) (expMeasure lam) :=
    (measurable_inner_right
      (hmeas_grad.comp (measurable_const.add (measurable_id.smul_const z))) z).aestronglyMeasurable
  refine Integrable.of_bound hmeas (G * ‖z‖) (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _))

/-- Exponential-step linearization identity: for `λ > 0` and well-behaved `F` with globally
`G`-bounded gradient, `∫ α, (F (x + α • z) - F x) ∂(expMeasure λ) =
(∫ α, ⟪∇ F (x + α • z), z⟫ ∂(expMeasure λ)) / λ`. -/
theorem integral_sub_expMeasure_eq_integral_inner_div {d : ℕ} {lam G : ℝ} (hlam : 0 < lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ a, ‖gradient F a‖ ≤ G) (x z : EuclideanSpace ℝ (Fin d)) :
    ∫ α, (F (x + α • z) - F x) ∂(expMeasure lam) =
      (∫ α, ⟪gradient F (x + α • z), z⟫ ∂(expMeasure lam)) / lam := by
  have hmeas_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : ℝ → ℝ := fun u ↦ ⟪gradient F (x + u • z), z⟫
  have hg_meas : Measurable g :=
    measurable_inner_right (hmeas_grad.comp (measurable_const.add (measurable_id.smul_const z))) z
  have hg_bd : ∀ u, |g u| ≤ G * ‖z‖ := fun u ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _))
  let Φ : ℝ × ℝ → ℝ :=
    fun p ↦ if p.2 < p.1 then (lam * Real.exp (-(lam * p.1))) * g p.2 else 0
  have hΦ_meas : Measurable Φ := by
    have hlt_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hval_meas : Measurable fun p : ℝ × ℝ ↦ (lam * Real.exp (-(lam * p.1))) * g p.2 :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst).neg)).measurable.mul
        (hg_meas.comp measurable_snd)
    exact Measurable.ite hlt_meas hval_meas measurable_const
  have hslice_eq : ∀ α : ℝ,
      (fun u ↦ Φ (α, u)) = (Iio α).indicator (fun u ↦ (lam * Real.exp (-(lam * α))) * g u) := by
    intro α
    funext u
    by_cases hua : u < α
    · simp [Φ, hua]
    · simp [Φ, hua]
  have hslice_int : ∀ α : ℝ, Integrable (fun u ↦ Φ (α, u)) μ₀ := by
    intro α
    rw [hslice_eq α, integrable_indicator_iff measurableSet_Iio]
    have hfin : IsFiniteMeasure (μ₀.restrict (Iio α)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iio,
        Set.inter_comm (Iio α) (Ioi (0 : ℝ)), Set.Ioi_inter_Iio]
      exact measure_Ioo_lt_top
    refine Integrable.of_bound ((measurable_const.mul hg_meas).aestronglyMeasurable)
      (lam * Real.exp (-(lam * α)) * (G * ‖z‖)) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (hg_bd u) (mul_nonneg hlam.le (Real.exp_pos _).le)
  have hΦ_int : Integrable Φ (μ₀.prod μ₀) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hslice_int, ?_⟩
    have hpow_int : IntegrableOn (fun α : ℝ ↦ (lam * Real.exp (-(lam * α))) * (α * (G * ‖z‖)))
        (Ioi 0) := by
      have h1 := (TauCeti.Probability.integrable_pow_expMeasure hlam 1).mul_const (G * ‖z‖)
      have h2 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam
        (fun α : ℝ ↦ α ^ 1 * (G * ‖z‖))).1 h1
      simpa [smul_eq_mul, mul_assoc] using h2
    have hmeas_norm : AEStronglyMeasurable (fun α ↦ ∫ u, ‖Φ (α, u)‖ ∂μ₀) μ₀ :=
      (hΦ_meas.aestronglyMeasurable.norm.integral_prod_right')
    refine hpow_int.mono' hmeas_norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    have hα_pos : 0 < α := hα
    have hfin : IsFiniteMeasure (μ₀.restrict (Iio α)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iio,
        Set.inter_comm (Iio α) (Ioi (0 : ℝ)), Set.Ioi_inter_Iio]
      exact measure_Ioo_lt_top
    have hint_norm_ind : IntegrableOn (fun u ↦ ‖(lam * Real.exp (-(lam * α))) * g u‖)
        (Iio α) μ₀ := by
      refine Integrable.of_bound
        (((measurable_const.mul hg_meas).norm).aestronglyMeasurable)
        (lam * Real.exp (-(lam * α)) * (G * ‖z‖)) (Eventually.of_forall fun u ↦ ?_)
      rw [norm_norm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (hg_bd u) (mul_nonneg hlam.le (Real.exp_pos _).le)
    have hnorm_eq : (fun u ↦ ‖Φ (α, u)‖) =
        (Iio α).indicator (fun u ↦ ‖(lam * Real.exp (-(lam * α))) * g u‖) := by
      funext u
      rw [congr_fun (hslice_eq α) u, norm_indicator_eq_indicator_norm]
    have hint_le : ∫ u, ‖Φ (α, u)‖ ∂μ₀ ≤
        ∫ u in Iio α, (lam * Real.exp (-(lam * α))) * (G * ‖z‖) ∂μ₀ := by
      rw [hnorm_eq, integral_indicator measurableSet_Iio]
      refine setIntegral_mono_on hint_norm_ind (integrable_const _) measurableSet_Iio fun u _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (hg_bd u) (mul_nonneg hlam.le (Real.exp_pos _).le)
    have hmeas_Ioo : μ₀.real (Iio α) = α := by
      rw [measureReal_def, Measure.restrict_apply measurableSet_Iio,
        Set.inter_comm (Iio α) (Ioi (0 : ℝ)), Set.Ioi_inter_Iio, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hα_pos.le]
    have hnorm_nonneg : 0 ≤ ∫ u, ‖Φ (α, u)‖ ∂μ₀ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnorm_nonneg]
    calc ∫ u, ‖Φ (α, u)‖ ∂μ₀
        ≤ ∫ _u in Iio α, (lam * Real.exp (-(lam * α))) * (G * ‖z‖) ∂μ₀ := hint_le
      _ = α * ((lam * Real.exp (-(lam * α))) * (G * ‖z‖)) := by
          rw [setIntegral_const, hmeas_Ioo, smul_eq_mul]
      _ = (lam * Real.exp (-(lam * α))) * (α * (G * ‖z‖)) := by ring
  have hswap := MeasureTheory.integral_integral_swap (f := fun α u ↦ Φ (α, u)) hΦ_int
  have hLHS : ∫ α, (∫ u, Φ (α, u) ∂μ₀) ∂μ₀ =
      ∫ α, (F (x + α • z) - F x) ∂(expMeasure lam) := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
    refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
    have hα_pos : 0 < α := hα
    rw [hslice_eq α, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      Set.inter_comm (Iio α) (Ioi (0 : ℝ)), Set.Ioi_inter_Iio,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hα_pos.le]
    have hsub : α * ∫ t in (0 : ℝ)..1, g (t * α) = ∫ u in (0 : ℝ)..α, g u := by
      rw [intervalIntegral.integral_comp_mul_right g hα_pos.ne', zero_mul, one_mul,
        smul_eq_mul, mul_inv_cancel_left₀ hα_pos.ne']
    have hwb_eq : F (x + α • z) - F x = ∫ u in (0 : ℝ)..α, g u := by
      rw [hwb x (x + α • z), add_sub_cancel_left, ← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [g, smul_smul, real_inner_smul_right]
    rw [hwb_eq, smul_eq_mul]
  have htail : ∀ u : ℝ, 0 < u →
      ∫ α in Ioi u, lam * Real.exp (-(lam * α)) = Real.exp (-(lam * u)) := by
    intro u hu
    have h1 := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam
      (Set.indicator (Ioi u) (fun _ ↦ (1 : ℝ)))
    have hl : ∫ α, (Ioi u).indicator (fun _ ↦ (1 : ℝ)) α ∂(expMeasure lam) =
        Real.exp (-(lam * u)) := by
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        TauCeti.Probability.measureReal_Ioi_expMeasure hlam u, ite_eq_left hu.le]
    have hr : ∫ α in Ioi 0, (lam * Real.exp (-(lam * α))) •
        (Ioi u).indicator (fun _ ↦ (1 : ℝ)) α =
        ∫ α in Ioi u, lam * Real.exp (-(lam * α)) := by
      have hind : (fun α ↦ (lam * Real.exp (-(lam * α))) •
          (Ioi u).indicator (fun _ ↦ (1 : ℝ)) α) =
          (Ioi u).indicator (fun α ↦ lam * Real.exp (-(lam * α))) := by
        funext α
        by_cases hα : α ∈ Ioi u
        · simp [hα, smul_eq_mul]
        · simp [hα, smul_eq_mul]
      rw [hind, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hu.le)]
    linarith
  have hRHS : ∫ u, (∫ α, Φ (α, u) ∂μ₀) ∂μ₀ =
      (∫ α, ⟪gradient F (x + α • z), z⟫ ∂(expMeasure lam)) / lam := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
    have hcongr : ∫ u, (∫ α, Φ (α, u) ∂μ₀) ∂μ₀ =
        ∫ u in Ioi 0, Real.exp (-(lam * u)) * g u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have hind : (fun α ↦ Φ (α, u)) =
          (Ioi u).indicator (fun α ↦ (lam * Real.exp (-(lam * α))) * g u) := by
        funext α
        by_cases hua : u < α
        · simp [Φ, hua]
        · simp [Φ, hua]
      rw [hind, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hu_pos.le),
        integral_mul_const, htail u hu_pos]
    rw [hcongr]
    have hscale : ∫ u in Ioi 0, (lam * Real.exp (-(lam * u))) • g u =
        lam * ∫ u in Ioi 0, Real.exp (-(lam * u)) * g u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [smul_eq_mul, mul_assoc]
    rw [hscale, mul_div_cancel_left₀ _ hlam.ne']
  exact hLHS.symm.trans (hswap.trans hRHS)

end Papers.arxiv_2405_18199

end
