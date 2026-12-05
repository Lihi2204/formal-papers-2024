module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v1),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.Symmetric
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
public import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Beta MGF Bound and Sub-Gaussianity of Sphere and Binary-Cube Vectors

This module formalizes Section 3 (`\label{sec:typical-dist}`) of Yingru Li, *"Simple, unified
analysis of Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v1`):

1. **Beta variance, central-moment recurrence, and centered MGF** (`\label{lem:mgf-beta}`):
   * `betaMeasure_mean`, `betaMeasure_variance`, `variance_of_hasLaw_betaMeasure`;
   * `betaMeasure_centralMoment_recurrence`: Skorski's order-2 central-moment recurrence for all
     $\alpha, \beta > 0$ and $p \ge 2$, proved by integration by parts on $(0, 1)$;
   * `integral_exp_mul_sub_betaMeasure_le`: repaired centered MGF bound for $\alpha \ge \beta > 0$
     and $\lambda \ge 0$, proved via the integrating-factor cumulant ODE;
   * `hasSubgaussianMGF_sub_half_betaMeasure` and `hasSubgaussianMGF_centered_betaMeasure`:
     two-sided sub-Gaussian MGF bounds for symmetric $\mathrm{Beta}(\alpha, \alpha)$.
2. **Uniform distribution on the unit sphere $\mathbb{S}^{m-1}$** (`\label{ex:sphere}`):
   * `norm_coe_uniformSphere`, `integral_coe_uniformSphere`, `isSubgaussianVecK_uniformSphere`,
     `isSubgaussianVecK_of_hasLaw_uniformSphereMeasure` (covering both $m = 1$ via Rademacher
     reduction and $m \ge 2$ via symmetric Beta projections).
3. **Uniform distribution on the scaled cube $\frac{1}{\sqrt{m}}\{-1, 1\}^m$**
   (`\label{ex:unifcube}`):
   * `isSubgaussianVecK_binaryJLVec`, `integral_binaryJLVec`, `norm_binaryJLVec_of_neZero`.

## Source correspondence

* `sections/jl.tex`: `\label{lem:mgf-beta}` (lines 244–268),
  `\label{ex:sphere}` (lines 269–277), `\label{ex:unifcube}` (lines 280–292).

## Formalization notes

* `lem:mgf-beta` (`sections/jl.tex:244-249`) omits $\lambda \ge 0$ when $\alpha > \beta$, and its
  proof (`jl.tex:259-263`) asserts a sign property for central moments $m_p$ that fails at $p = 4$
  for $\mathrm{Beta}(5, 1)$. `integral_exp_mul_sub_betaMeasure_le` restores the valid
  $\lambda \ge 0$ condition and proves the sharp variance bound via the integrating-factor ODE.
-/

public section

namespace Papers.arxiv_2402_10232

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Interval

/-! ### 1. Beta Variance, Central-Moment Recurrence, and Centered MGF (`lem:mgf-beta`) -/

section BetaMGF

/-- The mean of `Beta(α, β)` for `α, β > 0` is `α / (α + β)`. -/
theorem betaMeasure_mean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂betaMeasure α β = α / (α + β) :=
  TauCeti.Probability.integral_id_betaMeasure hα hβ

/-- The variance of `Beta(α, β)` for `α, β > 0` is `α * β / ((α + β)^2 * (α + β + 1))`
(`lem:mgf-beta`). -/
theorem betaMeasure_variance {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) = α * β / ((α + β) ^ 2 * (α + β + 1)) :=
  TauCeti.Probability.variance_id_betaMeasure hα hβ

/-- Variance of any real random variable distributed as `Beta(α, β)` (`lem:mgf-beta`). -/
theorem variance_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hX : HasLaw X (betaMeasure α β) P) :
    variance X P = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  rw [hX.variance_eq, betaMeasure_variance hα hβ]

private lemma intervalIntegral_betaKernel_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (1 - x) ^ (β - 1)) * f x =
      beta α β * ∫ x, f x ∂betaMeasure α β := by
  have hb := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ f
  simp only [smul_eq_mul] at hb
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hb]
  have hβpos : beta α β ≠ 0 := (beta_pos hα hβ).ne'
  field_simp [hβpos]

private lemma betaKernel_integral_three_terms {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f₀ f₁ f₂ g : ℝ → ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hg : Continuous g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) (a b c : ℝ)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g
      ((x ^ (α - 1) * (1 - x) ^ (β - 1)) * (a * f₀ x + b * f₁ x - c * f₂ x)) x) :
    a * (∫ x, f₀ x ∂betaMeasure α β) + b * (∫ x, f₁ x ∂betaMeasure α β) -
      c * (∫ x, f₂ x ∂betaMeasure α β) = 0 := by
  let k : ℝ → ℝ := fun x ↦ x ^ (α - 1) * (1 - x) ^ (β - 1)
  have hk : IntervalIntegrable k volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα hβ (by simp) (by simp)
  have hterm : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable (fun x ↦ k x * f x) volume 0 1 :=
    fun hf ↦ hk.mul_continuousOn hf.continuousOn
  have hQ : Continuous (fun x ↦ a * f₀ x + b * f₁ x - c * f₂ x) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
    hg.continuousOn hderiv (hk.mul_continuousOn hQ.continuousOn)
  rw [hg1, hg0, sub_zero] at hftc
  have h12 : IntervalIntegrable (fun x ↦ a * (k x * f₀ x) + b * (k x * f₁ x)) volume 0 1 :=
    ((hterm hf₀).const_mul a).add ((hterm hf₁).const_mul b)
  have hsplit : (∫ x in (0 : ℝ)..1, k x * (a * f₀ x + b * f₁ x - c * f₂ x)) =
      a * (∫ x in (0 : ℝ)..1, k x * f₀ x) + b * (∫ x in (0 : ℝ)..1, k x * f₁ x) -
        c * (∫ x in (0 : ℝ)..1, k x * f₂ x) := by
    calc
      ∫ x in (0 : ℝ)..1, k x * (a * f₀ x + b * f₁ x - c * f₂ x)
          = ∫ x in (0 : ℝ)..1, (a * (k x * f₀ x) + b * (k x * f₁ x)) - c * (k x * f₂ x) :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = (∫ x in (0 : ℝ)..1, a * (k x * f₀ x) + b * (k x * f₁ x)) -
            ∫ x in (0 : ℝ)..1, c * (k x * f₂ x) :=
        intervalIntegral.integral_sub h12 ((hterm hf₂).const_mul c)
      _ = _ := by
        rw [intervalIntegral.integral_add ((hterm hf₀).const_mul a) ((hterm hf₁).const_mul b),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  rw [hsplit, intervalIntegral_betaKernel_mul hα hβ,
    intervalIntegral_betaKernel_mul hα hβ, intervalIntegral_betaKernel_mul hα hβ] at hftc
  have hlin : beta α β * (a * (∫ x, f₀ x ∂betaMeasure α β) +
      b * (∫ x, f₁ x ∂betaMeasure α β) - c * (∫ x, f₂ x ∂betaMeasure α β)) = 0 := by
    rw [← hftc]; ring
  exact (mul_eq_zero.mp hlin).resolve_left (beta_pos hα hβ).ne'

/-- **Skorski's order-2 central-moment recurrence** (`sections/jl.tex:255-257`): for all
`α, β > 0` and `p ≥ 2`, the `p`-th central moment of `Beta(α, β)` satisfies
`𝔼[(X - μ)^p] = ((p - 1)(β - α) / ((α + β)(α + β + p - 1))) 𝔼[(X - μ)^{p-1}] +`
`((p - 1)αβ / ((α + β)^2(α + β + p - 1))) 𝔼[(X - μ)^{p-2}]` where `μ = α / (α + β)`. -/
theorem betaMeasure_centralMoment_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p : ℕ} (hp : 2 ≤ p) :
    ∫ x, (x - α / (α + β)) ^ p ∂betaMeasure α β =
      ((p - 1 : ℝ) * (β - α) / ((α + β) * (α + β + p - 1))) *
          ∫ x, (x - α / (α + β)) ^ (p - 1) ∂betaMeasure α β +
        ((p - 1 : ℝ) * α * β / ((α + β) ^ 2 * (α + β + p - 1))) *
          ∫ x, (x - α / (α + β)) ^ (p - 2) ∂betaMeasure α β := by
  set μ : ℝ := α / (α + β)
  set c₀ : ℝ := (p - 1 : ℝ) * (α * β / (α + β) ^ 2)
  set c₁ : ℝ := (p - 1 : ℝ) * ((β - α) / (α + β))
  set c₂ : ℝ := α + β + p - 1
  let g : ℝ → ℝ := fun x ↦ (x - μ) ^ (p - 1) * (x ^ α * (1 - x) ^ β)
  have hg_cont : Continuous g :=
    ((continuous_id.sub continuous_const).pow _).mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).mul
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hβ.le))
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((x ^ (α - 1) * (1 - x) ^ (β - 1)) *
      (c₀ * (x - μ) ^ (p - 2) + c₁ * (x - μ) ^ (p - 1) - c₂ * (x - μ) ^ p)) x := by
    intro x hx
    have hsub : HasDerivAt (fun t : ℝ ↦ t - μ) 1 x := by
      simpa using (hasDerivAt_id x).sub_const μ
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - μ) ^ (p - 1))
        (((p - 1 : ℕ) : ℝ) * (x - μ) ^ (p - 1 - 1)) x :=
      (hsub.pow (p - 1)).congr_deriv (mul_one _)
    have hker := TauCeti.hasDerivAt_rpow_mul_one_sub_rpow α β (Or.inl hx.1.ne') (Or.inl hx.2.ne)
    refine (hpow.mul hker).congr_deriv ?_
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hxα : x ^ α = x ^ (α - 1) * x := by
      simpa [sub_add_cancel] using (Real.rpow_add_one hx.1.ne' (α - 1))
    have hxβ : (1 - x) ^ β = (1 - x) ^ (β - 1) * (1 - x) := by
      simpa [sub_add_cancel] using (Real.rpow_add_one h1x.ne' (β - 1))
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hp2 : p - 1 - 1 = p - 2 := by omega
    have hpow1 : (x - μ) ^ (p - 1) = (x - μ) ^ (p - 2) * (x - μ) := by
      rw [← pow_succ]; congr 1; omega
    have hpow0 : (x - μ) ^ p = (x - μ) ^ (p - 2) * (x - μ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    simp only [hp1, hp2, hpow1, hpow0, hxα, hxβ]
    dsimp only [μ, c₀, c₁, c₂]
    field_simp [(add_pos hα hβ).ne']
    ring
  have hzero := betaKernel_integral_three_terms hα hβ (by fun_prop) (by fun_prop) (by fun_prop)
    hg_cont (by simp [g, Real.zero_rpow hα.ne']) (by simp [g, Real.zero_rpow hβ.ne'])
    c₀ c₁ c₂ hg_deriv
  have hc2pos : 0 < c₂ := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp only [c₂]; linarith
  have hdiv : ∫ x, (x - μ) ^ p ∂betaMeasure α β =
      (c₁ * ∫ x, (x - μ) ^ (p - 1) ∂betaMeasure α β +
        c₀ * ∫ x, (x - μ) ^ (p - 2) ∂betaMeasure α β) / c₂ :=
    eq_div_of_mul_eq hc2pos.ne' (by linarith)
  rw [hdiv]; simp only [c₀, c₁, c₂]; field_simp [hc2pos.ne', (add_pos hα hβ).ne']

private noncomputable def betaExpMoment (α β : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, (x - α / (α + β)) ^ k * Real.exp (t * (x - α / (α + β))) ∂betaMeasure α β

private lemma abs_sub_mean_le_one {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Icc (0 : ℝ) 1) : |x - α / (α + β)| ≤ 1 := by
  have hμ0 : 0 ≤ α / (α + β) := by positivity
  have hμ1 : α / (α + β) ≤ 1 := (div_le_one (add_pos hα hβ)).mpr (by linarith)
  exact abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma integrable_pow_mul_exp_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ (x - α / (α + β)) ^ k * Real.exp (t * (x - α / (α + β))))
      (betaMeasure α β) := by
  let _ := isProbabilityMeasureBeta hα hβ
  refine Integrable.of_bound (by fun_prop) (Real.exp |t|) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
  have hxm : |x - α / (α + β)| ≤ 1 := abs_sub_mean_le_one hα hβ hx
  have hexp : Real.exp (t * (x - α / (α + β))) ≤ Real.exp |t| := Real.exp_le_exp.mpr <| by
    calc t * (x - α / (α + β)) ≤ |t * (x - α / (α + β))| := le_abs_self _
      _ = |t| * |x - α / (α + β)| := abs_mul _ _
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hxm (abs_nonneg _)
      _ = |t| := mul_one _
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  simpa only [one_mul] using mul_le_mul (pow_le_one₀ (abs_nonneg _) hxm)
    hexp (Real.exp_pos _).le zero_le_one

private lemma hasDerivAt_betaExpMoment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k : ℕ) (t₀ : ℝ) :
    HasDerivAt (betaExpMoment α β k) (betaExpMoment α β (k + 1) t₀) t₀ := by
  let _ := isProbabilityMeasureBeta hα hβ
  set μ : ℝ := α / (α + β)
  let F : ℝ → ℝ → ℝ := fun t x ↦ (x - μ) ^ k * Real.exp (t * (x - μ))
  let F' : ℝ → ℝ → ℝ := fun t x ↦ (x - μ) ^ (k + 1) * Real.exp (t * (x - μ))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ ↦ Real.exp (|t₀| + 1)) (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable)
    (integrable_pow_mul_exp_betaMeasure hα hβ k t₀)
    (by fun_prop : Continuous (F' t₀)).aestronglyMeasurable ?_ (integrable_const _) ?_
  · exact key.2
  · filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx t ht
    have hxm : |x - μ| ≤ 1 := abs_sub_mean_le_one hα hβ hx
    have ht1 : |t| ≤ |t₀| + 1 := by
      have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    have hexp : Real.exp (t * (x - μ)) ≤ Real.exp (|t₀| + 1) := Real.exp_le_exp.mpr <| by
      calc t * (x - μ) ≤ |t * (x - μ)| := le_abs_self _
        _ = |t| * |x - μ| := abs_mul _ _
        _ ≤ (|t₀| + 1) * 1 := mul_le_mul ht1 hxm (abs_nonneg _) (by positivity)
        _ = |t₀| + 1 := mul_one _
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ (abs_nonneg _) hxm)
      hexp (Real.exp_pos _).le zero_le_one
  · refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    refine (((hasDerivAt_id t).mul_const (x - μ)).exp.const_mul ((x - μ) ^ k)).congr_deriv ?_
    simp only [F', id_eq]; ring

private lemma betaExpMoment_zero_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    0 < betaExpMoment α β 0 t := by
  let _ := isProbabilityMeasureBeta hα hβ
  set μ : ℝ := α / (α + β)
  have hle : Real.exp (-|t|) ≤ betaExpMoment α β 0 t := by
    calc Real.exp (-|t|) = ∫ _ : ℝ, Real.exp (-|t|) ∂betaMeasure α β := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ betaExpMoment α β 0 t := by
        refine integral_mono_ae (integrable_const _) ?_ ?_
        · simpa [betaExpMoment] using integrable_pow_mul_exp_betaMeasure hα hβ 0 t
        · filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
          have hxm : |x - μ| ≤ 1 := abs_sub_mean_le_one hα hβ hx
          have habs : |t * (x - μ)| ≤ |t| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hxm
          simpa [betaExpMoment] using Real.exp_le_exp.mpr (abs_le.mp habs).1
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma betaExpMoment_ode {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    let μ := α / (α + β)
    t * (μ * (1 - μ) * betaExpMoment α β 0 t +
        (1 - 2 * μ) * betaExpMoment α β 1 t - betaExpMoment α β 2 t) =
      (α + β) * betaExpMoment α β 1 t := by
  set μ : ℝ := α / (α + β)
  let h : ℝ → ℝ := fun x ↦ Real.exp (t * (x - μ)) * (x ^ α * (1 - x) ^ β)
  have hh_cont : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).mul
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hβ.le))
  have hh_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h ((x ^ (α - 1) * (1 - x) ^ (β - 1)) *
      (t * (μ * (1 - μ)) * ((x - μ) ^ 0 * Real.exp (t * (x - μ))) +
        (t * (1 - 2 * μ) - (α + β)) * ((x - μ) ^ 1 * Real.exp (t * (x - μ))) -
        t * ((x - μ) ^ 2 * Real.exp (t * (x - μ))))) x := by
    intro x hx
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (t * (s - μ)))
        (Real.exp (t * (x - μ)) * t) x := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id x).sub_const μ).const_mul t).exp
    have hker := TauCeti.hasDerivAt_rpow_mul_one_sub_rpow α β (Or.inl hx.1.ne') (Or.inl hx.2.ne)
    refine (hexp.mul hker).congr_deriv ?_
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hxα : x ^ α = x ^ (α - 1) * x := by
      simpa [sub_add_cancel] using (Real.rpow_add_one hx.1.ne' (α - 1))
    have hxβ : (1 - x) ^ β = (1 - x) ^ (β - 1) * (1 - x) := by
      simpa [sub_add_cancel] using (Real.rpow_add_one h1x.ne' (β - 1))
    simp only [hxα, hxβ]
    dsimp only [μ]
    field_simp [(add_pos hα hβ).ne']
    ring
  have hzero := betaKernel_integral_three_terms hα hβ (by fun_prop) (by fun_prop) (by fun_prop)
    hh_cont (by simp [h, Real.zero_rpow hα.ne']) (by simp [h, Real.zero_rpow hβ.ne'])
    (t * (μ * (1 - μ))) (t * (1 - 2 * μ) - (α + β)) t hh_deriv
  dsimp only [betaExpMoment, μ] at hzero ⊢
  linarith

/-- **Repaired centered Beta MGF bound** (`lem:mgf-beta`, `sections/jl.tex:244-249`):
for `α ≥ β > 0` and `lam ≥ 0`,
`𝔼[exp (lam * (X - 𝔼[X]))] ≤ exp (lam^2 * Var(X) / 2)`. -/
theorem integral_exp_mul_sub_betaMeasure_le {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (lam * (x - α / (α + β))) ∂betaMeasure α β ≤
      Real.exp (lam ^ 2 * variance id (betaMeasure α β) / 2) := by
  have hα : 0 < α := lt_of_lt_of_le hβ hβα
  let _ := isProbabilityMeasureBeta hα hβ
  set μ : ℝ := α / (α + β)
  set v : ℝ := α * β / ((α + β) ^ 2 * (α + β + 1))
  set M : ℝ → ℝ := betaExpMoment α β 0
  set M₁ : ℝ → ℝ := betaExpMoment α β 1
  set M₂ : ℝ → ℝ := betaExpMoment α β 2
  set L : ℝ → ℝ := fun t ↦ M₁ t / M t
  set L' : ℝ → ℝ := fun t ↦ M₂ t / M t - (L t) ^ 2
  set K : ℝ → ℝ := fun t ↦ Real.log (M t)
  have hM_pos : ∀ t, 0 < M t := betaExpMoment_zero_pos hα hβ
  have hK_deriv : ∀ t, HasDerivAt K (L t) t := fun t ↦
    (hasDerivAt_betaExpMoment hα hβ 0 t).log (hM_pos t).ne'
  have hL_deriv : ∀ t, HasDerivAt L (L' t) t := fun t ↦ by
    refine ((hasDerivAt_betaExpMoment hα hβ 1 t).div
      (hasDerivAt_betaExpMoment hα hβ 0 t) (hM_pos t).ne').congr_deriv ?_
    dsimp only [M, M₁, M₂, L, L']; norm_num only; field_simp [(hM_pos t).ne']
  have hL'_nonneg : ∀ t, 0 ≤ L' t := fun t ↦ by
    have hnonneg : 0 ≤ ∫ x, ((x - μ) - L t) ^ 2 * Real.exp (t * (x - μ)) ∂betaMeasure α β :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hi : ∀ j : ℕ,
        Integrable (fun x : ℝ ↦ (x - μ) ^ j * Real.exp (t * (x - μ))) (betaMeasure α β) :=
      fun j ↦ integrable_pow_mul_exp_betaMeasure hα hβ j t
    have hexpand : ∫ x, ((x - μ) - L t) ^ 2 * Real.exp (t * (x - μ)) ∂betaMeasure α β =
        M₂ t - 2 * L t * M₁ t + (L t) ^ 2 * M t := by
      have hfn : (fun x : ℝ ↦ ((x - μ) - L t) ^ 2 * Real.exp (t * (x - μ))) =
          fun x ↦ ((x - μ) ^ 2 * Real.exp (t * (x - μ)) -
            2 * L t * ((x - μ) ^ 1 * Real.exp (t * (x - μ)))) +
            (L t) ^ 2 * ((x - μ) ^ 0 * Real.exp (t * (x - μ))) := by funext x; ring
      have hint_eq := integral_add ((hi 2).sub ((hi 1).const_mul (2 * L t)))
        ((hi 0).const_mul (L t ^ 2))
      simp only [Pi.sub_apply] at hint_eq
      rw [hfn, hint_eq, integral_sub (hi 2) ((hi 1).const_mul (2 * L t)),
        integral_const_mul, integral_const_mul]
      simp [M, M₁, M₂, betaExpMoment, μ]
    have hmul : 0 ≤ M t * L' t := by
      have hme : M t * L' t = M₂ t - 2 * L t * M₁ t + (L t) ^ 2 * M t := by
        simp only [L, L']; field_simp [(hM_pos t).ne']; ring
      linarith [hexpand ▸ hnonneg]
    exact nonneg_of_mul_nonneg_right hmul (hM_pos t)
  have hL0 : L 0 = 0 := by
    have hM10 : M₁ 0 = 0 := by
      have hid : Integrable (fun x : ℝ ↦ x) (betaMeasure α β) := by
        simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
      have hsub := integral_sub hid (integrable_const μ)
      simp only [integral_const, probReal_univ, one_smul,
        TauCeti.Probability.integral_id_betaMeasure hα hβ] at hsub
      simpa [M₁, betaExpMoment, μ] using hsub.trans (sub_self μ)
    simp [L, hM10]
  have hL_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t := fun t ht ↦ by
    have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun s ↦ (hL_deriv s).continuousAt
    have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ht
      hL_cont.continuousOn (fun x _ ↦ hL_deriv x) (fun x _ ↦ hL'_nonneg x)
    linarith [intervalIntegral.integral_nonneg (μ := volume) ht fun x _ ↦ hL'_nonneg x]
  have hdiff_ineq : ∀ t : ℝ, 0 ≤ t → t * L' t + (α + β) * L t ≤ t * (α + β + 1) * v := by
    intro t ht
    have hode := betaExpMoment_ode hα hβ t
    have hdiv : t * (μ * (1 - μ) + (1 - 2 * μ) * L t - (L' t + (L t) ^ 2)) = (α + β) * L t := by
      have hM_ne : M t ≠ 0 := (hM_pos t).ne'
      refine mul_left_cancel₀ hM_ne ?_
      calc M t * (t * (μ * (1 - μ) + (1 - 2 * μ) * L t - (L' t + (L t) ^ 2)))
            = t * (μ * (1 - μ) * M t + (1 - 2 * μ) * M₁ t - M₂ t) := by
              simp only [L, L']; field_simp [hM_ne]; ring
        _ = (α + β) * M₁ t := hode
        _ = M t * ((α + β) * L t) := by simp only [L]; field_simp [hM_ne]
    have h12μ : 1 - 2 * μ ≤ 0 := by
      rw [show 1 - 2 * μ = (β - α) / (α + β) by
        dsimp only [μ]; field_simp [(add_pos hα hβ).ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβα) (add_pos hα hβ).le
    have hμprod : μ * (1 - μ) = (α + β + 1) * v := by
      dsimp only [μ, v]; field_simp [(add_pos hα hβ).ne', (by positivity : α + β + 1 ≠ 0)]; ring
    have hneg1 : t * (1 - 2 * μ) * L t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht h12μ) (hL_nonneg t ht)
    have hneg2 : 0 ≤ t * (L t) ^ 2 := mul_nonneg ht (sq_nonneg _)
    have hcalc : t * L' t + (α + β) * L t =
        t * (α + β + 1) * v + t * (1 - 2 * μ) * L t - t * (L t) ^ 2 := by
      rw [mul_assoc t, ← hμprod]; linear_combination -hdiv
    linarith
  have hL_le : ∀ t : ℝ, 0 ≤ t → L t ≤ v * t := by
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp [hL0]
    set s : ℝ := α + β
    have hs : 0 < s := add_pos hα hβ
    let Ψ : ℝ → ℝ := fun t ↦ v * t ^ (s + 1) - t ^ s * L t
    have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun r ↦ (hL_deriv r).continuousAt
    have hΨ_cont : Continuous Ψ :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).sub
        ((continuous_id.rpow_const fun _ ↦ Or.inr hs.le).mul hL_cont)
    have hΨ_deriv : ∀ t ∈ Ioo (0 : ℝ) T,
        HasDerivAt Ψ (v * (s + 1) * t ^ s - (s * t ^ (s - 1) * L t + t ^ s * L' t)) t := by
      intro t ht
      have hd1 : HasDerivAt (fun r : ℝ ↦ v * r ^ (s + 1)) (v * ((s + 1) * t ^ s)) t := by
        simpa [add_sub_cancel_right] using
          (Real.hasDerivAt_rpow_const (p := s + 1) (Or.inl ht.1.ne')).const_mul v
      have hd2 : HasDerivAt (fun r : ℝ ↦ r ^ s * L r)
          (s * t ^ (s - 1) * L t + t ^ s * L' t) t :=
        ((Real.hasDerivAt_rpow_const (p := s) (Or.inl ht.1.ne')).mul (hL_deriv t)).congr_deriv
          (by ring)
      exact (hd1.sub hd2).congr_deriv (by ring)
    have hΨ'_nonneg : ∀ t ∈ Icc (0 : ℝ) T,
        0 ≤ v * (s + 1) * t ^ s - (s * t ^ (s - 1) * L t + t ^ s * L' t) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · by_cases hs1 : s - 1 = 0
        · simp [hs1, hL0, Real.zero_rpow (by linarith : s ≠ 0)]
        · simp [Real.zero_rpow hs1, Real.zero_rpow hs.ne']
      · have hts : t ^ s = t ^ (s - 1) * t := by
          simpa [sub_add_cancel] using (Real.rpow_add_one ht0.ne' (s - 1))
        rw [show v * (s + 1) * t ^ s - (s * t ^ (s - 1) * L t + t ^ s * L' t) =
            t ^ (s - 1) * (t * (s + 1) * v - (t * L' t + s * L t)) by rw [hts]; ring]
        exact mul_nonneg (Real.rpow_nonneg ht.1 _) (sub_nonneg.mpr (hdiff_ineq t ht.1))
    have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hT
      hΨ_cont.continuousOn hΨ_deriv fun t ht ↦ hΨ'_nonneg t (Ioo_subset_Icc_self ht)
    have hint_nonneg := intervalIntegral.integral_nonneg (μ := volume) hT hΨ'_nonneg
    have hΨ0 : Ψ 0 = 0 := by
      simp [Ψ, Real.zero_rpow (by linarith : s + 1 ≠ 0), Real.zero_rpow hs.ne']
    have hΨT : 0 ≤ Ψ T := by linarith
    have hmul : T ^ s * L T ≤ T ^ s * (v * T) := by
      dsimp only [Ψ] at hΨT; rw [Real.rpow_add_one hTpos.ne' s] at hΨT; linarith
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hTpos s)
  have hK0 : K 0 = 0 := by simp [K, M, betaExpMoment, probReal_univ]
  let Θ : ℝ → ℝ := fun t ↦ v * t ^ 2 / 2 - K t
  have hΘ_cont : Continuous Θ :=
    ((continuous_const.mul (continuous_id.pow 2)).div_const 2).sub
      (continuous_iff_continuousAt.mpr fun t ↦ (hK_deriv t).continuousAt)
  have hΘ_deriv : ∀ t ∈ Ioo (0 : ℝ) lam, HasDerivAt Θ (v * t - L t) t := fun t _ ↦
    (((((hasDerivAt_id t).pow 2).const_mul v).div_const 2).congr_deriv
      (by simp only [id_eq]; ring)).sub (hK_deriv t)
  have hΘ_ftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hlam
    hΘ_cont.continuousOn hΘ_deriv (fun t ht ↦ sub_nonneg.mpr (hL_le t ht.1.le))
  have hint_nonneg := intervalIntegral.integral_nonneg (μ := volume) hlam
    fun t ht ↦ sub_nonneg.mpr (hL_le t ht.1)
  have hΘ0 : Θ 0 = 0 := by simp [Θ, hK0]
  have hK_le : Real.log (M lam) ≤ lam ^ 2 * v / 2 := by
    have hΘlam : 0 ≤ Θ lam := by linarith
    dsimp only [Θ] at hΘlam; linarith
  have hexp_le : M lam ≤ Real.exp (lam ^ 2 * v / 2) :=
    (Real.exp_log (hM_pos lam)).symm ▸ Real.exp_le_exp.mpr hK_le
  simpa [M, betaExpMoment, μ, v, betaMeasure_variance hα hβ] using hexp_le

/-- **Two-sided sub-Gaussianity of symmetric Beta distributions** (`lem:mgf-beta`):
for all `α > 0`, `X - 1 / 2` under `Beta(α, α)` is sub-Gaussian with optimal variance proxy
`Var(X) = (4 * (2 * α + 1))⁻¹` (`HasSubgaussianMGF` over all `t : ℝ`). -/
theorem hasSubgaussianMGF_sub_half_betaMeasure {α : ℝ} (hα : 0 < α) :
    HasSubgaussianMGF (fun x : ℝ ↦ x - 1 / 2)
      ⟨(4 * (2 * α + 1))⁻¹, by positivity⟩ (betaMeasure α α) := by
  have hμ : α / (α + α) = 1 / 2 := by field_simp [hα.ne']; ring
  have hvar : variance id (betaMeasure α α) = (4 * (2 * α + 1))⁻¹ := by
    rw [betaMeasure_variance hα hα]
    field_simp [hα.ne', (by positivity : 2 * α + 1 ≠ 0)]; ring
  refine ⟨fun t ↦ by simpa [hμ] using integrable_pow_mul_exp_betaMeasure hα hα 0 t, fun t ↦ ?_⟩
  rw [mgf]
  by_cases ht : 0 ≤ t
  · have h := integral_exp_mul_sub_betaMeasure_le hα le_rfl ht
    rw [hμ, hvar] at h
    exact h.trans_eq (by rw [mul_comm (t ^ 2)]; rfl)
  · have h := integral_exp_mul_sub_betaMeasure_le hα le_rfl (by linarith : 0 ≤ -t)
    rw [hμ, hvar] at h
    have hrefl : ∫ x, Real.exp (t * (x - 1 / 2)) ∂betaMeasure α α =
        ∫ x, Real.exp ((-t) * (x - 1 / 2)) ∂betaMeasure α α := by
      conv_lhs => rw [← TauCeti.Probability.betaMeasure_map_one_sub α α]
      have hm : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
      rw [integral_map hm.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * (x - 1 / 2))).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [show t * (1 - x - 1 / 2) = (-t) * (x - 1 / 2) by ring]
    rw [hrefl]
    exact h.trans_eq (by rw [neg_sq, mul_comm (t ^ 2)]; rfl)

/-- **Centered symmetric Beta sub-Gaussianity** (`lem:mgf-beta`):
for `α > 0`, `-1 + 2 * x` under `Beta(α, α)` satisfies `HasSubgaussianMGF` with variance proxy
`(2 * α + 1)⁻¹ = 4 * Var(Beta(α, α))`. -/
theorem hasSubgaussianMGF_centered_betaMeasure {α : ℝ} (hα : 0 < α) :
    HasSubgaussianMGF (fun x : ℝ ↦ -1 + 2 * x)
      ⟨(2 * α + 1)⁻¹, by positivity⟩ (betaMeasure α α) := by
  have hscaled := (hasSubgaussianMGF_sub_half_betaMeasure hα).const_mul 2
  have hc : (⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩ * ⟨(4 * (2 * α + 1))⁻¹, by positivity⟩ : ℝ≥0) =
      ⟨(2 * α + 1)⁻¹, by positivity⟩ := by
    apply Subtype.ext; change (2 : ℝ) ^ 2 * (4 * (2 * α + 1))⁻¹ = (2 * α + 1)⁻¹; field_simp; ring
  rw [hc] at hscaled
  exact hscaled.congr (ae_of_all _ fun x ↦ by ring)

end BetaMGF

/-! ### 2. Uniform Distribution on the Unit Sphere (`ex:sphere`) -/

section UniformSphere

/-- Every point on the unit sphere in `EuclideanSpace ℝ (Fin m)` has unit norm (`ex:sphere`). -/
theorem norm_coe_uniformSphere (m : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ‖(u : EuclideanSpace ℝ (Fin m))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.2

/-- A uniform vector on the unit sphere in `EuclideanSpace ℝ (Fin m)` has mean zero
(`ex:sphere`). -/
theorem integral_coe_uniformSphere (m : ℕ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, (u : EuclideanSpace ℝ (Fin m))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) = 0 :=
  TauCeti.Probability.integral_coe_uniformSphereMeasure

/-- **Spherical JL column sub-Gaussianity** (`ex:sphere`, `sections/jl.tex:269-277`):
for any `m ≥ 1` (`[NeZero m]`), the uniform distribution on the unit sphere `S^{m-1}` in
`EuclideanSpace ℝ (Fin m)` is `(1 / √m)`-sub-Gaussian (`IsSubgaussianVecK`). Covers both `m = 1`
(Rademacher antipodal law) and `2 ≤ m` (symmetric `Beta((m-1)/2, (m-1)/2)` projections). -/
theorem isSubgaussianVecK_uniformSphere (m : ℕ) [NeZero m] :
    IsSubgaussianVecK
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ (u : EuclideanSpace ℝ (Fin m)))
      ⟨1 / Real.sqrt m, by positivity⟩
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) := by
  have hm0_nat : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : 1 ≤ m := hm0_nat
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm0_nat
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin (𝕜 := ℝ)] using hm0_nat :
      0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  refine (isSubgaussianVecK_iff_forall_sphere _ ⟨1 / Real.sqrt m, by positivity⟩ _).mpr
    fun v hv ↦ (isSubgaussianK_iff _ ⟨1 / Real.sqrt m, by positivity⟩ _).mpr ?_
  have hid : HasLaw id (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) := HasLaw.id
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hlaw := hid.inner_uniformSphereMeasure_eq_map_rademacher_of_finrank_eq_one hdim v
    have hradem : HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure :=
      ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure, fun t ↦ by
        simpa [TauCeti.Probability.mgf_id_rademacherMeasure] using Real.cosh_le_exp_half_sq t⟩
    have hmap : TauCeti.Probability.rademacherMeasure.map (fun y : ℝ ↦ ‖v‖ * y) =
        TauCeti.Probability.rademacherMeasure := by simp [hv]
    rw [hmap] at hlaw
    have hmgf : HasSubgaussianMGF
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          ⟪v, (u : EuclideanSpace ℝ (Fin 1))⟫_ℝ)
        1 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) :=
      (HasSubgaussianMGF.id_map_iff hlaw.aemeasurable).mp (by rwa [hlaw.map_eq])
    exact hmgf.mono (le_of_eq <| Subtype.ext <| by
      change (1 : ℝ) = (1 / Real.sqrt (1 : ℕ)) ^ 2; norm_num)
  · have hm2_le : 2 ≤ m := by omega
    have hdim2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      simpa [finrank_euclideanSpace_fin (𝕜 := ℝ)] using hm2_le
    have hlaw := hid.inner_uniformSphereMeasure hdim2 v
    have hfin : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) - 1) / 2 =
        ((m : ℝ) - 1) / 2 := by simp
    rw [hfin, hv] at hlaw; simp only [one_mul] at hlaw
    set α : ℝ := ((m : ℝ) - 1) / 2
    have hα : 0 < α := by
      have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2_le
      dsimp only [α]; linarith
    have hc : (⟨(2 * α + 1)⁻¹, by positivity⟩ : ℝ≥0) ≤
        (⟨1 / Real.sqrt m, by positivity⟩ : ℝ≥0) ^ 2 := by
      apply le_of_eq; apply Subtype.ext; change (2 * α + 1)⁻¹ = (1 / Real.sqrt m) ^ 2
      have h2α : 2 * α + 1 = m := by dsimp only [α]; ring
      rw [h2α, div_pow, one_pow, Real.sq_sqrt hm0.le, one_div]
    have hid_beta : HasSubgaussianMGF id ⟨(2 * α + 1)⁻¹, by positivity⟩
        ((betaMeasure α α).map (fun x : ℝ ↦ -1 + 2 * x)) :=
      (HasSubgaussianMGF.id_map_iff (by fun_prop)).mpr (hasSubgaussianMGF_centered_betaMeasure hα)
    rw [← hlaw.map_eq] at hid_beta
    exact ((HasSubgaussianMGF.id_map_iff hlaw.aemeasurable).mp hid_beta).mono hc

/-- Any random vector with law `uniformSphereMeasure (EuclideanSpace ℝ (Fin m))` (`[NeZero m]`)
is `(1 / √m)`-sub-Gaussian (`ex:sphere`). -/
theorem isSubgaussianVecK_of_hasLaw_uniformSphereMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} [NeZero m]
    {Z : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hZ : HasLaw Z (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) P) :
    IsSubgaussianVecK (fun ω ↦ (Z ω : EuclideanSpace ℝ (Fin m)))
      ⟨1 / Real.sqrt m, by positivity⟩ P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin (𝕜 := ℝ)] using hm0 :
      0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  refine (isSubgaussianVecK_iff_forall_sphere _ ⟨1 / Real.sqrt m, by positivity⟩ _).mpr
    fun v hv ↦ ?_
  have hsph := (isSubgaussianVecK_iff_forall_sphere _ ⟨1 / Real.sqrt m, by positivity⟩ _).mp
    (isSubgaussianVecK_uniformSphere m) v hv
  have hsph' : HasSubgaussianMGF
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        ⟪v, (u : EuclideanSpace ℝ (Fin m))⟫_ℝ) (⟨1 / Real.sqrt m, by positivity⟩ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) :=
    (isSubgaussianK_iff _ ⟨1 / Real.sqrt m, by positivity⟩ _).mp hsph
  rw [← hZ.map_eq] at hsph'
  exact (isSubgaussianK_iff _ ⟨1 / Real.sqrt m, by positivity⟩ _).mpr
    (hsph'.of_map (Y := Z) hZ.aemeasurable)

end UniformSphere

/-! ### 3. Uniform Distribution on the Scaled Binary Cube (`ex:unifcube`) -/

section BinaryCube

/-- **Binary-cube JL column sub-Gaussianity** (`ex:unifcube`, `sections/jl.tex:280-292`):
`binaryJLVec m` under `rademacherProductMeasure (Fin m)` is `(1 / √m)`-sub-Gaussian
(`IsSubgaussianVecK` with variance proxy `1 / m`). -/
theorem isSubgaussianVecK_binaryJLVec (m : ℕ) :
    IsSubgaussianVecK (binaryJLVec m) ⟨1 / Real.sqrt m, by positivity⟩
      (rademacherProductMeasure (Fin m)) := by
  have hscaled := (isSubgaussianVec_rademacherEuclideanVec (Fin m)).const_smul (1 / Real.sqrt m)
  have hc : (‖1 / Real.sqrt m‖₊ ^ 2 * 1 : ℝ≥0) = ⟨1 / Real.sqrt m, by positivity⟩ ^ 2 := by
    apply Subtype.ext; change ‖1 / Real.sqrt m‖ ^ 2 * 1 = (1 / Real.sqrt m) ^ 2
    rw [Real.norm_of_nonneg (by positivity), mul_one]
  rw [hc] at hscaled
  change IsSubgaussianVec (binaryJLVec m) (⟨1 / Real.sqrt m, by positivity⟩ ^ 2)
    (rademacherProductMeasure (Fin m))
  simpa [binaryJLVec_def] using hscaled

/-- Every coordinate of `binaryJLVec m` has mean zero, so `𝔼[binaryJLVec m] = 0`
(`ex:unifcube`). -/
theorem integral_binaryJLVec (m : ℕ) :
    ∫ ω, binaryJLVec m ω ∂rademacherProductMeasure (Fin m) = 0 := by
  let _ := instIsProbabilityMeasureRademacherProductMeasure (Fin m)
  ext k
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k).integral_comp_comm
    (Integrable.of_finite : Integrable (binaryJLVec m) (rademacherProductMeasure (Fin m)))
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hcoord : ∫ ω : Fin m → Bool, φ (ω k) ∂rademacherProductMeasure (Fin m) = ∫ b, φ b ∂μ₀ := by
    rw [rademacherProductMeasure_def]
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin m ↦ μ₀) k).map_eq]
    exact (integral_map (measurable_pi_apply k).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
  have hbern : ∫ b, φ b ∂μ₀ = 0 := by dsimp only [μ₀, φ]; rw [integral_bernoulliMeasure]; norm_num
  change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k)
    (∫ ω, binaryJLVec m ω ∂rademacherProductMeasure (Fin m)) = 0
  rw [← hproj]; change ∫ ω, binaryJLVec m ω k ∂rademacherProductMeasure (Fin m) = 0
  simp_rw [binaryJLVec_apply]; rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (hcoord.trans hbern)

/-- Every sample of `binaryJLVec m` for `[NeZero m]` has unit Euclidean norm (`ex:unifcube`). -/
theorem norm_binaryJLVec_of_neZero (m : ℕ) [NeZero m] (ω : Fin m → Bool) :
    ‖binaryJLVec m ω‖ = 1 :=
  norm_binaryJLVec (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) ω

end BinaryCube

end Papers.arxiv_2402_10232
