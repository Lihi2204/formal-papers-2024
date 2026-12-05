module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17460.Algorithm
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.SubGaussian

/-!
# Gaussian Wireless Channel Moments and Half-Normal Bounds (Appendices A & B.3)

This module proves the marginal laws, fourth-moment integrability, mean, variance, autocovariance,
half-normal first and third absolute moments, and the correlated half-normal product moment bound
for the Gaussian wireless channel model `ChannelModelAssumption` (`correlatedGaussianLaw`),
formalizing Appendix A and Appendix B.3 (`\label{bias-norm}`,
lines 450–455) of `arXiv:2401.17460v3`.

## Main results

* `Papers.arxiv_2401_17460.integral_abs_gaussianReal`: half-normal first moment
  $\mathbb{E}[|X|] = \sqrt{2/\pi}\,\sigma$ for $X \sim \mathcal{N}(0, \sigma^2)$.
* `Papers.arxiv_2401_17460.integral_abs_pow_three_gaussianReal`: half-normal third moment
  $\mathbb{E}[|X|^3] = 2\sqrt{2/\pi}\,\sigma^3$ for $X \sim \mathcal{N}(0, \sigma^2)$.
* `Papers.arxiv_2401_17460.ChannelModelAssumption.map_eq_gaussianReal`: every channel variable
  $h_{i,t}$ has marginal law $\mathcal{N}(0, \sigma_h^2)$.
* `Papers.arxiv_2401_17460.ChannelModelAssumption.hasSubgaussianMGF`: every channel variable
  $h_{i,t}$ has $\sigma_h^2$-subgaussian moment generating function.
* `Papers.arxiv_2401_17460.ChannelModelAssumption.memLp_four`,
  `Papers.arxiv_2401_17460.ChannelModelAssumption.integral_eq_zero`,
  `Papers.arxiv_2401_17460.ChannelModelAssumption.integral_sq_eq`,
  `Papers.arxiv_2401_17460.ChannelModelAssumption.integral_mul_eq`: $L^4$ integrability,
  zero mean, variance $\sigma_h^2$, and autocovariance $K_{hh}$.
* `Papers.arxiv_2401_17460.ChannelModelAssumption.integral_abs_eq`,
  `Papers.arxiv_2401_17460.ChannelModelAssumption.integral_abs_mul_sq_le`:
  $\mathbb{E}[|h_{i,2k+1}|] = \sqrt{2/\pi}\,\sigma_h$ and
  $\mathbb{E}[|h_{i,2k+1}| h_{i,2k}^2] \le (2\varrho + \sqrt{1 - \varrho^2})\sqrt{2/\pi}\,
  \sigma_h^3$ with $\varrho = K_{hh}/\sigma_h^2$ (Appendix B.3).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2401_17460

section GaussianMoments

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hsplit : ∫ x : ℝ, f x =
      (∫ x in Iic (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f x := by
    rw [← setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1 hx2)
      measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi,
      setIntegral_univ]
  have hleft : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
    rw [neg_zero] at hneg
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x
  rw [hsplit, hleft, two_mul]

private lemma tendsto_exp_neg_sq_div {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2))) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 / (2 * σ ^ 2)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
  have h2 : Tendsto (fun x : ℝ ↦ -(x ^ 2 / (2 * σ ^ 2))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h1
  refine (Real.tendsto_exp_atBot.comp h2).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [neg_div]

private lemma tendsto_sq_mul_exp_neg_sq_div {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 / (2 * σ ^ 2)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
  have h2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (nhds 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h3 := (h2.comp h1).const_mul (2 * σ ^ 2)
  rw [mul_zero] at h3
  refine h3.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [neg_div]
  have hσ2 : 2 * σ ^ 2 ≠ 0 := by positivity
  field_simp [hσ2]

private lemma nnreal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
  intro h0
  have h1 : σ ^ 2 = 0 := congrArg NNReal.toReal h0
  linarith [sq_pos_of_pos hσ]

/-- Second moment of a centered Gaussian: for $X \sim \mathcal{N}(0, \sigma^2)$,
$\mathbb{E}[X^2] = \sigma^2$. -/
theorem integral_sq_gaussianReal_zero (σ : ℝ) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = σ ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ ↦ x) aemeasurable_id] at hvar
  have hm : ∫ x : ℝ, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hv : (v : ℝ) = σ ^ 2 := rfl
  simpa [hm, hv] using hvar

/-- Every non-degenerate closed interval $[a, b]$ ($a < b$) has strictly positive probability under
a non-degenerate centered Gaussian $\mathcal{N}(0, \sigma^2)$ ($\sigma > 0$). -/
theorem gaussianReal_Icc_pos {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    0 < gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (Icc a b) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  change 0 < gaussianReal 0 v (Icc a b)
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Icc]
  rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 v)]
  have hsupp : Function.support (gaussianPDF 0 v) = univ :=
    Set.eq_univ_of_forall fun x ↦ (gaussianPDF_pos 0 hv x).ne'
  rw [hsupp, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- **Half-normal first moment**: for $X \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$,
$\mathbb{E}[|X|] = \sqrt{2 / \pi}\,\sigma$. -/
theorem integral_abs_gaussianReal {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, |x| ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = Real.sqrt (2 / Real.pi) * σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  change ∫ x : ℝ, |x| ∂gaussianReal 0 v = Real.sqrt (2 / Real.pi) * σ
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x • |x|) volume := by
    have hL1 : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) :=
      ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).norm
    rw [gaussianReal_of_var_ne_zero 0 hv,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v) (ae_of_all _ fun _ ↦
        gaussianPDF_lt_top)] at hL1
    refine hL1.congr (ae_of_all _ fun x ↦ ?_)
    simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), smul_eq_mul,
      mul_comm]
  have heven : ∀ x : ℝ, gaussianPDFReal 0 v (-x) • |-x| = gaussianPDFReal 0 v x • |x| := by
    intro x
    simp [gaussianPDFReal_def, abs_neg]
  rw [integral_even_eq_two_mul_Ioi hint heven]
  have hIoi : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x • |x| =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        ∫ x in Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [gaussianPDFReal_def]
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    simp only [hv_coe, sub_zero, smul_eq_mul, abs_of_pos hx]
    ring
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
        (x * Real.exp (-x ^ 2 / (2 * σ ^ 2))) x := by
    intro x _
    have hinner : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-x / σ ^ 2) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x := by
        simpa [neg_mul, one_mul] using (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
      convert hsq.div_const (2 * σ ^ 2) using 1
      field_simp [hσ.ne']
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (-x / σ ^ 2)) x := hinner.exp
    convert hexp.const_mul (-(σ ^ 2)) using 1
    field_simp [hσ.ne']
  have hlim : Tendsto (fun t : ℝ ↦ -(σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_sq_div hσ).const_mul (-(σ ^ 2))
  have hcalc : ∫ x in Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / (2 * σ ^ 2)) = σ ^ 2 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_nonneg _)) hlim
    simpa using hftc
  rw [hIoi, hcalc]
  have hsqrt_prod : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hsqrt_div : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [eq_div_iff h2pi_pos.ne', ← Real.sqrt_mul (by positivity)]
    have heq : 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 := by field_simp [Real.pi_pos.ne']
    rw [heq, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_prod, hsqrt_div]
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hσ.ne', h2pi_ne]

/-- **Half-normal third moment**: for $X \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$,
$\mathbb{E}[|X|^3] = 2 \sqrt{2 / \pi}\,\sigma^3$. -/
theorem integral_abs_pow_three_gaussianReal {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, |x| ^ 3 ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      2 * Real.sqrt (2 / Real.pi) * σ ^ 3 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  change ∫ x : ℝ, |x| ^ 3 ∂gaussianReal 0 v = 2 * Real.sqrt (2 / Real.pi) * σ ^ 3
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x • |x| ^ 3) volume := by
    have hL3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 v) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := v) 3).integrable_norm_rpow
        (by norm_num) (by norm_num)
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using h
    rw [gaussianReal_of_var_ne_zero 0 hv,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v) (ae_of_all _ fun _ ↦
        gaussianPDF_lt_top)] at hL3
    refine hL3.congr (ae_of_all _ fun x ↦ ?_)
    simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), smul_eq_mul,
      mul_comm]
  have heven : ∀ x : ℝ,
      gaussianPDFReal 0 v (-x) • |-x| ^ 3 = gaussianPDFReal 0 v x • |x| ^ 3 := by
    intro x
    simp [gaussianPDFReal_def, abs_neg]
  rw [integral_even_eq_two_mul_Ioi hint heven]
  have hIoi : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x • |x| ^ 3 =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        ∫ x in Ioi (0 : ℝ), x ^ 3 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [gaussianPDFReal_def]
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    simp only [hv_coe, sub_zero, smul_eq_mul, abs_of_pos hx]
    ring
  let g : ℝ → ℝ := fun t ↦ -(t ^ 2 + 2 * σ ^ 2) * σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt g (x ^ 3 * Real.exp (-x ^ 2 / (2 * σ ^ 2))) x := by
    intro x _
    have hpoly : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * σ ^ 2) * σ ^ 2)
        (-(2 * x) * σ ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * σ ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (2 * σ ^ 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * σ ^ 2)) (-(2 * x)) x := by
        simpa [neg_mul, one_mul] using h1.const_mul (-1 : ℝ)
      exact h2.mul_const (σ ^ 2)
    have hinner : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-x / σ ^ 2) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x := by
        simpa [neg_mul, one_mul] using (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
      convert hsq.div_const (2 * σ ^ 2) using 1
      field_simp [hσ.ne']
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (-x / σ ^ 2)) x := hinner.exp
    convert hpoly.mul hexp using 1
    field_simp [hσ.ne']
    ring
  have hlim : Tendsto g atTop (nhds 0) := by
    have h1 := (tendsto_sq_mul_exp_neg_sq_div hσ).const_mul (-(σ ^ 2))
    have h2 := (tendsto_exp_neg_sq_div hσ).const_mul (-(2 * σ ^ 4))
    have hsum := h1.add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun t ↦ ?_
    dsimp only [g]
    ring
  have hcalc : ∫ x in Ioi (0 : ℝ), x ^ 3 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) = 2 * σ ^ 4 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun x hx ↦ mul_nonneg (pow_nonneg (le_of_lt hx) 3) (Real.exp_nonneg _)) hlim
    dsimp only [g] at hftc
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, neg_zero,
      zero_div, Real.exp_zero, mul_one, zero_sub] at hftc
    linarith
  rw [hIoi, hcalc]
  have hsqrt_prod : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hsqrt_div : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [eq_div_iff h2pi_pos.ne', ← Real.sqrt_mul (by positivity)]
    have heq : 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 := by field_simp [Real.pi_pos.ne']
    rw [heq, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_prod, hsqrt_div]
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hσ.ne', h2pi_ne]

/-- The first marginal of `correlatedGaussianLaw σ_h K_hh` is $\mathcal{N}(0, \sigma_h^2)$. -/
theorem correlatedGaussianLaw_map_fst (σ_h K_hh : ℝ) :
    (correlatedGaussianLaw σ_h K_hh).map Prod.fst =
      gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩ := by
  let ρ : ℝ := K_hh / σ_h ^ 2
  let v : ℝ≥0 := ⟨σ_h ^ 2, sq_nonneg σ_h⟩
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) :=
    measurable_fst.prodMk
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  change (((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    fun p ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)).map Prod.fst = gaussianReal 0 v
  rw [Measure.map_map measurable_fst hφ]
  have hcomp : Prod.fst ∘ (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) =
      Prod.fst := rfl
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

/-- The second marginal of `correlatedGaussianLaw σ_h K_hh` is $\mathcal{N}(0, \sigma_h^2)$
whenever $0 < \sigma_h$ and $|K_{hh}| \le \sigma_h^2$. -/
theorem correlatedGaussianLaw_map_snd {σ_h K_hh : ℝ} (hσ : 0 < σ_h)
    (hK_le : |K_hh| ≤ σ_h ^ 2) :
    (correlatedGaussianLaw σ_h K_hh).map Prod.snd =
      gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩ := by
  set ρ : ℝ := K_hh / σ_h ^ 2
  let v : ℝ≥0 := ⟨σ_h ^ 2, sq_nonneg σ_h⟩
  have hρ_sq_le : ρ ^ 2 ≤ 1 := by
    have h1 : |ρ| ≤ 1 := by
      dsimp only [ρ]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hσ), div_le_one (sq_pos_of_pos hσ)]
      exact hK_le
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) :=
    measurable_fst.prodMk
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  change (((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    fun p ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)).map Prod.snd = gaussianReal 0 v
  rw [Measure.map_map measurable_snd hφ]
  have hfst_map : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Prod.fst = gaussianReal 0 v := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd_map : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Prod.snd = gaussianReal 0 v := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 v)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ⟨measurable_fst.aemeasurable, hfst_map⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 v)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ⟨measurable_snd.aemeasurable, hsnd_map⟩
  have hind_fs : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hfst_map, hsnd_map]
    simp
  have hind : IndepFun (fun p : ℝ × ℝ ↦ ρ * p.1)
      (fun p : ℝ × ℝ ↦ Real.sqrt (1 - ρ ^ 2) * p.2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    hind_fs.comp (measurable_const_mul ρ) (measurable_const_mul (Real.sqrt (1 - ρ ^ 2)))
  have hX : HasLaw (fun p : ℝ × ℝ ↦ ρ * p.1)
      (gaussianReal (ρ * 0) (⟨ρ ^ 2, sq_nonneg ρ⟩ * v))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    gaussianReal_const_mul hfst ρ
  have hZ : HasLaw (fun p : ℝ × ℝ ↦ Real.sqrt (1 - ρ ^ 2) * p.2)
      (gaussianReal (Real.sqrt (1 - ρ ^ 2) * 0)
        (⟨Real.sqrt (1 - ρ ^ 2) ^ 2, sq_nonneg _⟩ * v))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    gaussianReal_const_mul hsnd (Real.sqrt (1 - ρ ^ 2))
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind hX hZ
  change ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    (fun p : ℝ × ℝ ↦ ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) = gaussianReal 0 v
  rw [show (fun p : ℝ × ℝ ↦ ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) =
    (fun p : ℝ × ℝ ↦ ρ * p.1) + (fun p : ℝ × ℝ ↦ Real.sqrt (1 - ρ ^ 2) * p.2) from rfl, hsum]
  congr 1
  · ring
  · apply NNReal.eq
    change ρ ^ 2 * σ_h ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 * σ_h ^ 2 = σ_h ^ 2
    rw [Real.sq_sqrt (sub_nonneg.mpr hρ_sq_le)]
    ring

end GaussianMoments

section ChannelProperties

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {P : Measure Ω} {h : Fin N → ℕ → Ω → ℝ} {σ_h K_hh : ℝ}

/-- Every channel realization $h_{i,t}$ has marginal law $\mathcal{N}(0, \sigma_h^2)$. -/
theorem ChannelModelAssumption.map_eq_gaussianReal
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (t : ℕ) :
    Measure.map (h i t) P = gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩ := by
  have hσ : 0 < σ_h := hchan.1
  have hK_abs : |K_hh| ≤ σ_h ^ 2 := by
    rw [abs_of_pos hchan.2.1]
    exact hchan.2.2.1
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have heq : h i (2 * k) = Prod.fst ∘ (fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) := rfl
    rw [heq, ← Measure.map_map measurable_fst ((hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)),
      hchan.2.2.2.2.1 i k, correlatedGaussianLaw_map_fst]
  · have heq : h i (2 * k + 1) = Prod.snd ∘ (fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) := rfl
    rw [heq, ← Measure.map_map measurable_snd ((hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)),
      hchan.2.2.2.2.1 i k, correlatedGaussianLaw_map_snd hσ hK_abs]

/-- Every Gaussian channel coefficient $h_{i,t} \sim \mathcal{N}(0, \sigma_h^2)$ has
$\sigma_h^2$-subgaussian moment generating function. -/
theorem ChannelModelAssumption.hasSubgaussianMGF
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (t : ℕ) :
    HasSubgaussianMGF (h i t) ⟨σ_h ^ 2, sq_nonneg σ_h⟩ P :=
  HasLaw.hasSubgaussianMGF ⟨(hchan.2.2.2.1 i t).aemeasurable, hchan.map_eq_gaussianReal i t⟩

/-- Every Gaussian channel variable $h_{i,t}$ lies in $L^4(P)$. -/
theorem ChannelModelAssumption.memLp_four
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (t : ℕ) :
    MemLp (h i t) 4 P := by
  have hmem := memLp_map_measure_iff (μ := P) (p := 4) (f := h i t) (g := (id : ℝ → ℝ))
    aestronglyMeasurable_id (hchan.2.2.2.1 i t).aemeasurable
  rw [hchan.map_eq_gaussianReal i t] at hmem
  exact hmem.mp (memLp_id_gaussianReal 4)

/-- Zero mean $\mathbb{E}[h_{i,t}] = 0$ of each Gaussian channel coefficient. -/
theorem ChannelModelAssumption.integral_eq_zero
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (t : ℕ) :
    ∫ ω, h i t ω ∂P = 0 := by
  have hm := integral_map (μ := P) (φ := h i t) (f := (id : ℝ → ℝ))
    (hchan.2.2.2.1 i t).aemeasurable aestronglyMeasurable_id
  rw [hchan.map_eq_gaussianReal i t] at hm
  exact hm.symm.trans integral_id_gaussianReal

/-- Variance $\mathbb{E}[h_{i,t}^2] = \sigma_h^2$ of each Gaussian channel coefficient. -/
theorem ChannelModelAssumption.integral_sq_eq
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (t : ℕ) :
    ∫ ω, (h i t ω) ^ 2 ∂P = σ_h ^ 2 := by
  have hm := integral_map (μ := P) (φ := h i t) (f := fun x : ℝ ↦ x ^ 2)
    (hchan.2.2.2.1 i t).aemeasurable (continuous_pow 2).aestronglyMeasurable
  rw [hchan.map_eq_gaussianReal i t] at hm
  exact hm.symm.trans (integral_sq_gaussianReal_zero σ_h)

/-- Within-round autocovariance $\mathbb{E}[h_{i,2k+1} h_{i,2k}] = K_{hh}$. -/
theorem ChannelModelAssumption.integral_mul_eq
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (k : ℕ) :
    ∫ ω, h i (2 * k + 1) ω * h i (2 * k) ω ∂P = K_hh := by
  have hσ : 0 < σ_h := hchan.1
  set ρ : ℝ := K_hh / σ_h ^ 2
  let v : ℝ≥0 := ⟨σ_h ^ 2, sq_nonneg σ_h⟩
  have hpair_meas : Measurable (fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) :=
    (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) :=
    measurable_fst.prodMk
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  have hm1 := integral_map (μ := P) (φ := fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω))
    (f := fun q : ℝ × ℝ ↦ q.2 * q.1) hpair_meas.aemeasurable
    (continuous_snd.mul continuous_fst).aestronglyMeasurable
  have hm2 := integral_map (μ := (gaussianReal 0 v).prod (gaussianReal 0 v))
    (φ := fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))
    (f := fun q : ℝ × ℝ ↦ q.2 * q.1) hφ.aemeasurable
    (continuous_snd.mul continuous_fst).aestronglyMeasurable
  rw [hchan.2.2.2.2.1 i k, correlatedGaussianLaw_def] at hm1
  have hm : ∫ ω, h i (2 * k + 1) ω * h i (2 * k) ω ∂P =
      ∫ p : ℝ × ℝ, (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) * p.1
        ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    hm1.symm.trans hm2
  rw [hm]
  have h_id_L2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ ρ * p.1 ^ 2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    (h_id_L2.integrable_sq.comp_fst (gaussianReal 0 v)).const_mul ρ
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ Real.sqrt (1 - ρ ^ 2) * (p.2 * p.1))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
      (h_id_L2.integrable one_le_two).mul_prod (h_id_L2.integrable one_le_two)
    refine (hprod.const_mul (Real.sqrt (1 - ρ ^ 2))).congr (ae_of_all _ fun p ↦ ?_)
    ring
  have hsplit : (fun p : ℝ × ℝ ↦ (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) * p.1) =
      fun p : ℝ × ℝ ↦ ρ * p.1 ^ 2 + Real.sqrt (1 - ρ ^ 2) * (p.2 * p.1) := by
    ext p; ring
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have h1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) = σ_h ^ 2 := by
    rw [integral_prod (fun p : ℝ × ℝ ↦ p.1 ^ 2) (h_id_L2.integrable_sq.comp_fst (gaussianReal 0 v))]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_sq_gaussianReal_zero σ_h
  have h2 : ∫ p : ℝ × ℝ, p.2 * p.1 ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) = 0 := by
    have hcomm : (fun p : ℝ × ℝ ↦ p.2 * p.1) = fun p : ℝ × ℝ ↦ p.1 * p.2 := by
      ext p; ring
    rw [hcomm, integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
      integral_id_gaussianReal, mul_zero]
  rw [h1, h2, mul_zero, add_zero]
  dsimp only [ρ]
  field_simp [hσ.ne']

/-- Half-normal first moment of each channel coefficient:
$\mathbb{E}[|h_{i,t}|] = \sqrt{2 / \pi}\,\sigma_h$. -/
theorem ChannelModelAssumption.integral_abs_eq
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (t : ℕ) :
    ∫ ω, |h i t ω| ∂P = Real.sqrt (2 / Real.pi) * σ_h := by
  have hm := integral_map (μ := P) (φ := h i t) (f := abs)
    (hchan.2.2.2.1 i t).aemeasurable continuous_abs.aestronglyMeasurable
  rw [hchan.map_eq_gaussianReal i t] at hm
  exact hm.symm.trans (integral_abs_gaussianReal hchan.1)

/-- **Appendix B.3 (`\label{bias-norm}`, lines 450–455) correlated half-normal moment bound**:
for $(h_{i,2k}, h_{i,2k+1}) \sim \mathrm{correlatedGaussianLaw}\,\sigma_h\,K_{hh}$ with
$\varrho = K_{hh}/\sigma_h^2 \in (0, 1]$,
$\mathbb{E}[|h_{i,2k+1}|\,h_{i,2k}^2] \le
(2\varrho + \sqrt{1 - \varrho^2})\sqrt{2/\pi}\,\sigma_h^3$. -/
theorem ChannelModelAssumption.integral_abs_mul_sq_le
    (hchan : ChannelModelAssumption P h σ_h K_hh) (i : Fin N) (k : ℕ) :
    ∫ ω, |h i (2 * k + 1) ω| * (h i (2 * k) ω) ^ 2 ∂P ≤
      (2 * (K_hh / σ_h ^ 2) + Real.sqrt (1 - (K_hh / σ_h ^ 2) ^ 2)) *
        Real.sqrt (2 / Real.pi) * σ_h ^ 3 := by
  have hσ : 0 < σ_h := hchan.1
  have hK : 0 < K_hh := hchan.2.1
  set ρ : ℝ := K_hh / σ_h ^ 2
  have hρ_nn : 0 ≤ ρ := by positivity
  let v : ℝ≥0 := ⟨σ_h ^ 2, sq_nonneg σ_h⟩
  have hpair_meas : Measurable (fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) :=
    (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) :=
    measurable_fst.prodMk
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  have hf_cont : Continuous (fun q : ℝ × ℝ ↦ |q.2| * q.1 ^ 2) :=
    (continuous_abs.comp continuous_snd).mul (continuous_fst.pow 2)
  have hm1 := integral_map (μ := P) (φ := fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω))
    (f := fun q : ℝ × ℝ ↦ |q.2| * q.1 ^ 2) hpair_meas.aemeasurable
    hf_cont.aestronglyMeasurable
  have hm2 := integral_map (μ := (gaussianReal 0 v).prod (gaussianReal 0 v))
    (φ := fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))
    (f := fun q : ℝ × ℝ ↦ |q.2| * q.1 ^ 2) hφ.aemeasurable hf_cont.aestronglyMeasurable
  rw [hchan.2.2.2.2.1 i k, correlatedGaussianLaw_def] at hm1
  have hm : ∫ ω, |h i (2 * k + 1) ω| * (h i (2 * k) ω) ^ 2 ∂P =
      ∫ p : ℝ × ℝ, |ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| * p.1 ^ 2
        ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    hm1.symm.trans hm2
  rw [hm]
  have h_id_L2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have h_id_L3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 3).integrable_norm_rpow
      (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, Real.rpow_natCast] using h
  have h_abs_int : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).norm
  have hint_t1 : Integrable (fun p : ℝ × ℝ ↦ ρ * |p.1| ^ 3)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    (h_id_L3.comp_fst (gaussianReal 0 v)).const_mul ρ
  have hint_t2 : Integrable (fun p : ℝ × ℝ ↦ Real.sqrt (1 - ρ ^ 2) * (p.1 ^ 2 * |p.2|))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    (h_id_L2.integrable_sq.mul_prod h_abs_int).const_mul (Real.sqrt (1 - ρ ^ 2))
  have hpw : ∀ p : ℝ × ℝ,
      |ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| * p.1 ^ 2 ≤
        ρ * |p.1| ^ 3 + Real.sqrt (1 - ρ ^ 2) * (p.1 ^ 2 * |p.2|) := by
    intro p
    have htri : |ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| ≤
        ρ * |p.1| + Real.sqrt (1 - ρ ^ 2) * |p.2| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hρ_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_right htri (sq_nonneg p.1)
    have hcube : |p.1| * p.1 ^ 2 = |p.1| ^ 3 := by
      rw [← sq_abs p.1]; ring
    have hexp : (ρ * |p.1| + Real.sqrt (1 - ρ ^ 2) * |p.2|) * p.1 ^ 2 =
        ρ * |p.1| ^ 3 + Real.sqrt (1 - ρ ^ 2) * (p.1 ^ 2 * |p.2|) := by
      rw [add_mul, mul_assoc ρ, hcube]; ring
    exact hmul.trans_eq hexp
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦
      |ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| * p.1 ^ 2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    (hint_t1.add hint_t2).mono'
      ((hf_cont.comp (continuous_fst.prodMk
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        exact hpw p)
  calc
    ∫ p : ℝ × ℝ, |ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| * p.1 ^ 2
        ∂((gaussianReal 0 v).prod (gaussianReal 0 v))
      ≤ ∫ p : ℝ × ℝ, (ρ * |p.1| ^ 3 + Real.sqrt (1 - ρ ^ 2) * (p.1 ^ 2 * |p.2|))
          ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
        integral_mono hint_lhs (hint_t1.add hint_t2) hpw
    _ = ρ * (∫ p : ℝ × ℝ, |p.1| ^ 3 ∂((gaussianReal 0 v).prod (gaussianReal 0 v))) +
          Real.sqrt (1 - ρ ^ 2) *
            ∫ p : ℝ × ℝ, p.1 ^ 2 * |p.2| ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
        rw [integral_add hint_t1 hint_t2, integral_const_mul, integral_const_mul]
    _ = ρ * (2 * Real.sqrt (2 / Real.pi) * σ_h ^ 3) +
          Real.sqrt (1 - ρ ^ 2) * (σ_h ^ 2 * (Real.sqrt (2 / Real.pi) * σ_h)) := by
        have h1 : ∫ p : ℝ × ℝ, |p.1| ^ 3 ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
            2 * Real.sqrt (2 / Real.pi) * σ_h ^ 3 := by
          rw [integral_prod (fun p : ℝ × ℝ ↦ |p.1| ^ 3) (h_id_L3.comp_fst (gaussianReal 0 v))]
          simp only [integral_const, probReal_univ, one_smul]
          exact integral_abs_pow_three_gaussianReal hσ
        have h2 : ∫ p : ℝ × ℝ, p.1 ^ 2 * |p.2| ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
            σ_h ^ 2 * (Real.sqrt (2 / Real.pi) * σ_h) := by
          rw [integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun y : ℝ ↦ |y|),
            integral_sq_gaussianReal_zero σ_h, integral_abs_gaussianReal hσ]
        rw [h1, h2]
    _ = (2 * ρ + Real.sqrt (1 - ρ ^ 2)) * Real.sqrt (2 / Real.pi) * σ_h ^ 3 := by ring

end ChannelProperties

end Papers.arxiv_2401_17460
