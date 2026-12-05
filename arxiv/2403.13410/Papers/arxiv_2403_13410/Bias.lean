module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.ConvolutionAndMixing

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.MellinInversion

/-!
# Exact Expectation and Uniform Local Hölder Bias Bound

This module establishes the exact integral expectation representation of the Mellin deconvolution
density estimator $\widehat{f}_n(x)$ and the uniform minimax bias bound over the local Hölder
smoothness class $\mathcal{F}_{x,r}(A, s)$ (Section 3, Theorem 3.1, `\label{th:bias}`).

## Main declarations

- `Papers.«arxiv-2403.13410».expectation_mellinDeconvEstimator_eq`: exact expectation formula
  $\mathbb{E}[\widehat{f}_n(x)] = \int_{-1}^{1} e^{-bu} f_X(x e^{-bu}) K(u)\,du$.
- `Papers.«arxiv-2403.13410».bias_upper_bound`: uniform local Hölder bias rate
  $\sup_{f_X \in \mathcal{F}_{x,r}(A, s)} |\mathbb{E}[\widehat{f}_n(x)] - f_X(x)| \le C b^s$
  (`\label{th:bias}`).

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 3 (Theorem 3.1,
  `\label{th:bias}`).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open scoped Topology Interval

section BiasBound

private lemma integral_finset_sum_complex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ℕ) (F : ℕ → Ω → ℂ) (hF : ∀ j ∈ s, Integrable (F j) P) :
    (∫ ω, ∑ j ∈ s, F j ω ∂P) = ∑ j ∈ s, ∫ ω, F j ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hF' : ∀ j ∈ s, Integrable (F j) P :=
      fun j hj ↦ hF j (Finset.mem_insert.mpr (Or.inr hj))
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, F j ω) P := by
      convert Finset.sum_induction F (fun g ↦ Integrable g P)
        (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) (integrable_zero _ _ _) hF' using 1
      ext ω; simp
    simp only [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s)) hsum_int, ih hF']

/-- Exact expectation formula for the Mellin deconvolution estimator (Section 3, Theorem 3.1):
$\mathbb{E}[\widehat{f}_n(x)] = \int_{-1}^{1} e^{-bu} f_X(x e^{-bu}) K(u)\,du$. -/
theorem expectation_mellinDeconvEstimator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fX : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hfX_meas : Measurable fX) (hfX_nonneg : ∀ y : ℝ, 0 ≤ fX y)
    (hfX_int : (∫ y in Set.Ioi (0 : ℝ), fX y) = 1)
    {b : ℝ} (hb : 0 < b) {Y : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hY_meas : ∀ j < n, Measurable (Y j))
    (hY_law : ∀ j < n, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
        ENNReal.ofReal (multConv fX g y))
    {x : ℝ} (hx : 0 < x) :
    ∫ ω, realMellinDeconvEstimator K g b Y n x ω ∂P =
      ∫ u in (-1 : ℝ)..1, Real.exp (-b * u) * fX (x * Real.exp (-b * u)) * K u := by
  have hfX_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hfX_int
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hB1.hg_int_one
  have hg_ne : ∀ p : ℝ, mellinOne g p ≠ 0 := mellinOne_ne_zero_of_assumptionB1 hB1
  have hY_pos_ae : ∀ j < n, ∀ᵐ ω ∂P, 0 < Y j ω := by
    intro j hj
    have h0 : P {ω | Y j ω ≤ 0} = 0 := by
      change P (Y j ⁻¹' Set.Iic 0) = 0
      rw [← Measure.map_apply (hY_meas j hj) measurableSet_Iic, hY_law j hj,
        withDensity_apply _ measurableSet_Iic]
      have hres : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic 0) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic,
          show Set.Iic (0 : ℝ) ∩ Set.Ioi (0 : ℝ) = ∅ by ext y; simp, measure_empty]
      exact setLIntegral_measure_zero _ _ hres
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω using not_le.mp hω
  have hY_moment : ∀ j < n, ∀ p : ℝ,
      ∫ ω, (Y j ω : ℂ) ^ ((p : ℂ) * I) ∂P = mellinOne fX p * mellinOne g p := by
    intro j hj p
    have hconv_meas : Measurable fun y : ℝ ↦ ENNReal.ofReal (multConv fX g y) := by
      rw [multConv_def]
      exact Measurable.ennreal_ofReal ((Measurable.stronglyMeasurable
        (((hfX_meas.comp measurable_snd).mul
          (hB1.hg_meas.comp (measurable_fst.div measurable_snd))).mul
          measurable_snd.inv)).integral_prod_right'
          (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
    rw [← integral_map (hY_meas j hj).aemeasurable
        (by fun_prop : Measurable fun y : ℝ ↦ (y : ℂ) ^ ((p : ℂ) * I)).aestronglyMeasurable,
      hY_law j hj, integral_withDensity_eq_integral_toReal_smul hconv_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← mellinOne_multConv hfX_intOn hg_intOn p, mellinOne_eq_integral]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      rw [ENNReal.toReal_ofReal
        (multConv_nonneg (fun z _ ↦ hfX_nonneg z) (fun z _ ↦ hB1.hg_nonneg z) hy),
        Complex.real_smul, mul_comm]
  let W : ℝ → ℂ := fun p ↦
    (2 * Real.pi : ℂ)⁻¹ * (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
      (kernelFourier K (p * b) / mellinOne g p)
  have hW_bound : ∀ p : ℝ, ‖W p‖ ≤
      (2 * Real.pi * x * c)⁻¹ * ((1 + |p|) ^ κ * ‖kernelFourier K (p * b)‖) := by
    intro p; dsimp only [W]; rw [norm_mul, norm_mul, norm_div]
    have hx_norm : ‖(x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I)‖ = x⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [Real.rpow_neg_one]
    have hpi_norm : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hg_inv : ‖mellinOne g p‖⁻¹ ≤ c⁻¹ * (1 + |p|) ^ κ := by
      have := hB1.hc
      rw [inv_le_comm₀ (norm_pos_iff.mpr (hg_ne p)) (by positivity)]
      have h1 := hB1.hg_lower p; rw [Real.rpow_neg (by positivity), ← one_div] at h1
      calc (c⁻¹ * (1 + |p|) ^ κ)⁻¹ = c * (1 / (1 + |p|) ^ κ) := by
            rw [mul_inv, inv_inv, one_div]
        _ ≤ ‖mellinOne g p‖ := by simpa [one_div] using h1
    rw [hx_norm, hpi_norm, div_eq_mul_inv]
    calc (2 * Real.pi)⁻¹ * x⁻¹ * (‖kernelFourier K (p * b)‖ * ‖mellinOne g p‖⁻¹)
        ≤ (2 * Real.pi)⁻¹ * x⁻¹ * (‖kernelFourier K (p * b)‖ * (c⁻¹ * (1 + |p|) ^ κ)) := by gcongr
      _ = (2 * Real.pi * x * c)⁻¹ * ((1 + |p|) ^ κ * ‖kernelFourier K (p * b)‖) := by ring
  have hW_int : Integrable W volume := by
    have h1 := (integrable_rpow_one_add_mul_norm_kernelFourier hA).comp_mul_right' hb.ne'
    have h2 := (integrable_norm_kernelFourier_of_assumptionA hA).comp_mul_right' hb.ne'
    have h_dom : Integrable (fun p : ℝ ↦
        (2 * Real.pi * x * c)⁻¹ * ((1 + |p|) ^ κ * ‖kernelFourier K (p * b)‖)) volume := by
      have := hB1.hc
      refine ((h1.add h2).const_mul ((2 * Real.pi * x * c)⁻¹ * max 1 (b⁻¹) ^ κ)).mono'
        ((((continuous_const.add continuous_abs).rpow_const
          (fun p ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |p|).ne')).mul
          ((continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).comp
            (continuous_id.mul continuous_const)).norm).const_mul _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hpb : 1 + |p| ≤ max 1 (b⁻¹) * (1 + |p * b|) := by
        rw [abs_mul, abs_of_pos hb]
        have hmax1 : (1 : ℝ) ≤ max 1 b⁻¹ := le_max_left 1 b⁻¹
        have hp_nn : 0 ≤ |p| * b := mul_nonneg (abs_nonneg p) hb.le
        rcases le_or_gt 1 b with hb1 | hb1
        · have hle : |p| ≤ |p| * b := le_mul_of_one_le_right (abs_nonneg p) hb1
          calc 1 + |p| ≤ 1 + |p| * b := by linarith
            _ ≤ max 1 b⁻¹ * (1 + |p| * b) := le_mul_of_one_le_left (by positivity) hmax1
        · have hbinv : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr hb1.le
          have hmax2 : b⁻¹ ≤ max 1 b⁻¹ := le_max_right _ _
          have heq_p : b⁻¹ * (|p| * b) = |p| := by field_simp [hb.ne']
          nlinarith [abs_nonneg p]
      have hrpow : (1 + |p|) ^ κ ≤ max 1 (b⁻¹) ^ κ * (1 + |p * b|) ^ κ :=
        (Real.rpow_le_rpow (by positivity) hpb hA.hκ.le).trans_eq
          (Real.mul_rpow (by positivity) (by positivity))
      have hkn : 0 ≤ ‖kernelFourier K (p * b)‖ := norm_nonneg _
      have hcf : 0 ≤ (2 * Real.pi * x * c)⁻¹ * max 1 (b⁻¹) ^ κ := by positivity
      calc (2 * Real.pi * x * c)⁻¹ * ((1 + |p|) ^ κ * ‖kernelFourier K (p * b)‖)
          ≤ (2 * Real.pi * x * c)⁻¹ *
              ((max 1 (b⁻¹) ^ κ * (1 + |p * b|) ^ κ) * ‖kernelFourier K (p * b)‖) := by gcongr
        _ = (2 * Real.pi * x * c)⁻¹ * max 1 (b⁻¹) ^ κ *
              ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖) := by ring
        _ ≤ (2 * Real.pi * x * c)⁻¹ * max 1 (b⁻¹) ^ κ *
              ((1 + |p * b|) ^ κ * ‖kernelFourier K (p * b)‖ + ‖kernelFourier K (p * b)‖) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hkn) hcf
    have hW_meas : AEStronglyMeasurable W volume := by
      have h1' : Continuous fun p : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      have h2' : Continuous fun p : ℝ ↦ kernelFourier K (p * b) :=
        (continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).comp
          (continuous_id.mul continuous_const)
      exact ((continuous_const.mul h1').mul
        (h2'.div hB1.hg_diff.continuous hg_ne)).aestronglyMeasurable
    exact h_dom.mono' hW_meas (Filter.Eventually.of_forall hW_bound)
  let Z : Ω → ℝ → ℂ := fun ω p ↦
    W p * ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I))
  have hZ_int : Integrable (Function.uncurry Z) (P.prod volume) := by
    have h_sum_meas : Measurable fun z : Ω × ℝ ↦
        ∑ j ∈ Finset.range n, (Y j z.1 : ℂ) ^ ((z.2 : ℂ) * I) :=
      Finset.measurable_sum _ fun j hj ↦ by
        have hYj : Measurable (Y j) := hY_meas j (Finset.mem_range.mp hj)
        fun_prop
    have h_meas : AEStronglyMeasurable (Function.uncurry Z) (P.prod volume) :=
      hW_int.aestronglyMeasurable.comp_snd.mul
        (h_sum_meas.const_mul (n : ℂ)⁻¹).aestronglyMeasurable
    have h_fst_ae : ∀ᵐ z : Ω × ℝ ∂(P.prod volume), ∀ j < n, 0 < Y j z.1 := by
      have h_all : ∀ᵐ ω ∂P, ∀ j < n, 0 < Y j ω := by
        rw [ae_all_iff]
        intro j
        by_cases hj : j < n
        · exact (hY_pos_ae j hj).mono fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hj h)
      have hS : P {ω | ¬ ∀ j < n, 0 < Y j ω} = 0 := ae_iff.mp h_all
      rw [ae_iff, show {a : Ω × ℝ | ¬ ∀ j < n, 0 < Y j a.1} =
          {ω | ¬ ∀ j < n, 0 < Y j ω} ×ˢ Set.univ by ext; simp,
        Measure.prod_prod, hS, zero_mul]
    refine (hW_int.norm.comp_snd P).mono' h_meas ?_
    filter_upwards [h_fst_ae] with z hz
    dsimp only [Function.uncurry, Z]; rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ j ∈ Finset.range n, (Y j z.1 : ℂ) ^ ((z.2 : ℂ) * I)‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      calc ∑ j ∈ Finset.range n, ‖(Y j z.1 : ℂ) ^ ((z.2 : ℂ) * I)‖
          = ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (hz j (Finset.mem_range.mp hj))]; simp
        _ = (n : ℝ) := by simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (inv_mul_cancel₀ hn_pos.ne')
  have h_est_eq : ∀ ω : Ω, mellinDeconvEstimator K g b Y n x ω = ∫ p : ℝ, Z ω p := fun ω ↦ by
    rw [mellinDeconvEstimator_def, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only [Z, W]; ring)
  have h_swap : (∫ ω, mellinDeconvEstimator K g b Y n x ω ∂P) =
      ∫ p : ℝ, W p * (mellinOne fX p * mellinOne g p) := by
    simp_rw [h_est_eq]; rw [integral_integral_swap hZ_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Z]; rw [integral_const_mul, integral_const_mul]
    have hsum_int : (∫ ω, ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I) ∂P) =
        ∑ j ∈ Finset.range n, mellinOne fX p * mellinOne g p := by
      have hterm_int : ∀ j ∈ Finset.range n,
          Integrable (fun ω : Ω ↦ (Y j ω : ℂ) ^ ((p : ℂ) * I)) P := fun j hj ↦ by
        have hYj : Measurable (Y j) := hY_meas j (Finset.mem_range.mp hj)
        refine (integrable_const (1 : ℝ)).mono' ((Measurable.aemeasurable (by
          fun_prop : Measurable fun ω : Ω ↦
            (Y j ω : ℂ) ^ ((p : ℂ) * I))).aestronglyMeasurable) ?_
        filter_upwards [hY_pos_ae j (Finset.mem_range.mp hj)] with ω hω
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hω]; simp
      have hsum_eq : (∫ ω, ∑ j ∈ Finset.range n, (Y j ω : ℂ) ^ ((p : ℂ) * I) ∂P) =
          ∑ j ∈ Finset.range n, ∫ ω, (Y j ω : ℂ) ^ ((p : ℂ) * I) ∂P :=
        integral_finset_sum_complex P (Finset.range n)
          (fun j ω ↦ (Y j ω : ℂ) ^ ((p : ℂ) * I)) hterm_int
      rw [hsum_eq]
      exact Finset.sum_congr rfl fun j hj ↦ hY_moment j (Finset.mem_range.mp hj) p
    rw [hsum_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  let H : ℝ → ℝ := fun u ↦ Real.exp (-b * u) * fX (x * Real.exp (-b * u))
  have hH_int : Integrable H volume := by
    have hint_c : Integrable (fun u : ℝ ↦ Real.exp (-u) • (fX (Real.exp (-u)) : ℂ)) volume := by
      have h1 := (mellinConvergent_ofReal_iff_integrable_mellinLogPullback (σ := 1)).mp
        (mellinConvergent_ofReal_one hfX_intOn)
      exact h1.congr (Filter.Eventually.of_forall fun u ↦ by
        rw [mellinLogPullback_apply, neg_one_mul])
    have hbase : Integrable (fun u : ℝ ↦ Real.exp (-u) * fX (Real.exp (-u))) volume := by
      refine (Complex.reCLM.integrable_comp hint_c).congr (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
    have hcomp : Integrable (fun u : ℝ ↦ Real.exp (-u) * fX (x * Real.exp (-u))) volume := by
      refine ((hbase.comp_add_right (-Real.log x)).const_mul x⁻¹).congr
        (Filter.Eventually.of_forall fun u ↦ ?_)
      have hexp : Real.exp (-(u + -Real.log x)) = x * Real.exp (-u) := by
        rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hx, mul_comm]
      dsimp only [Function.comp_apply]; rw [hexp]; field_simp [hx.ne']
    simpa [H, mul_comm b] using hcomp.comp_mul_left' hb.ne'
  have h_mellin_H : ∀ p : ℝ,
      (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) * mellinOne fX p =
        (b : ℂ) * ∫ u : ℝ, Complex.exp (-I * ((p * b : ℝ) : ℂ) * (u : ℂ)) * (H u : ℂ) := by
    intro p; rw [mellinOne_eq_integral]
    let G : ℝ → ℂ := fun y ↦ (y : ℂ) ^ ((p : ℂ) * I) * (fX y : ℂ)
    have h_lhs : (∫ y in Set.Ioi (0 : ℝ), G y) =
        ∫ u : ℝ, Real.exp (-u) • G (Real.exp (-u)) := by
      calc (∫ y in Set.Ioi (0 : ℝ), G y)
          = ∫ y in Set.Ioi (0 : ℝ), y⁻¹ • (y • G y) :=
            setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
              rw [smul_smul, inv_mul_cancel₀ (Set.mem_Ioi.mp hy).ne', one_smul]
        _ = ∫ u : ℝ, Real.exp (-u) • G (Real.exp (-u)) :=
            integral_Ioi_inv_smul_eq_integral_exp_neg (fun y : ℝ ↦ y • G y)
    have h_scale : (∫ u : ℝ, Real.exp (-u) • G (Real.exp (-u))) =
        (b : ℂ) * ∫ u : ℝ, Real.exp (-(b * u - Real.log x)) •
          G (Real.exp (-(b * u - Real.log x))) := by
      have h := Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-u) • G (Real.exp (-u))) b
      rw [abs_inv, abs_of_pos hb, Complex.real_smul, Complex.ofReal_inv] at h
      have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      calc (∫ u : ℝ, Real.exp (-u) • G (Real.exp (-u)))
          = (b : ℂ) * ((b : ℂ)⁻¹ * ∫ u : ℝ, Real.exp (-u) • G (Real.exp (-u))) := by
            field_simp [hb_ne]
        _ = (b : ℂ) * ∫ u : ℝ, Real.exp (-(b * u)) • G (Real.exp (-(b * u))) := by rw [← h]
        _ = _ := by
            congr 1
            rw [← integral_sub_right_eq_self
              (fun u : ℝ ↦ Real.exp (-(b * u)) • G (Real.exp (-(b * u)))) (Real.log x / b)]
            congr 1 with u; rw [mul_sub, mul_div_cancel₀ _ hb.ne']
    rw [h_lhs, h_scale, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hexp_eq : Real.exp (-(b * u - Real.log x)) = x * Real.exp (-b * u) := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hx, neg_mul]
    dsimp only [G, H]; rw [hexp_eq]
    have hx_split : (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) =
        (x : ℂ)⁻¹ * Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le,
        show (Real.log x : ℂ) * (-(1 : ℂ) - (p : ℂ) * I) =
          -(Real.log x : ℂ) + (-I * (p : ℂ) * (Real.log x : ℂ)) by ring,
        Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx]
    have hy_pos : 0 < x * Real.exp (-b * u) := by positivity
    have hy_cpow : ((x * Real.exp (-b * u) : ℝ) : ℂ) ^ ((p : ℂ) * I) =
        Complex.exp (I * (p : ℂ) * (Real.log x : ℂ)) *
          Complex.exp (-I * ((p * b : ℝ) : ℂ) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
        ← Complex.ofReal_log hy_pos.le, Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp]
      push_cast
      rw [show ((Real.log x : ℂ) + -(b : ℂ) * (u : ℂ)) * ((p : ℂ) * I) =
        I * (p : ℂ) * (Real.log x : ℂ) + -I * ((p : ℂ) * (b : ℂ)) * (u : ℂ) by ring,
        Complex.exp_add]
    rw [hx_split, hy_cpow, Complex.real_smul]; push_cast
    have hexp_cancel : Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
        Complex.exp (I * (p : ℂ) * (Real.log x : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    calc (x : ℂ)⁻¹ * Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
          ((b : ℂ) * ((x : ℂ) * Complex.exp (-(b : ℂ) * (u : ℂ)) *
            ((Complex.exp (I * (p : ℂ) * (Real.log x : ℂ)) *
              Complex.exp (-I * ((p : ℂ) * (b : ℂ)) * (u : ℂ))) *
              (fX (x * Real.exp (-b * u)) : ℂ))))
        = ((x : ℂ)⁻¹ * (x : ℂ)) *
            (Complex.exp (-I * (p : ℂ) * (Real.log x : ℂ)) *
              Complex.exp (I * (p : ℂ) * (Real.log x : ℂ))) *
            ((b : ℂ) * (Complex.exp (-I * ((p : ℂ) * (b : ℂ)) * (u : ℂ)) *
              (Complex.exp (-(b : ℂ) * (u : ℂ)) * (fX (x * Real.exp (-b * u)) : ℂ)))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hx_ne, hexp_cancel, one_mul, one_mul]
  let J : ℝ × ℝ → ℂ := fun z ↦
    (2 * Real.pi : ℂ)⁻¹ * (b : ℂ) * kernelFourier K (z.1 * b) *
      Complex.exp (-I * ((z.1 * b : ℝ) : ℂ) * (z.2 : ℂ)) * (H z.2 : ℂ)
  have hJ_int : Integrable J (volume.prod volume) := by
    have h_dom : Integrable (fun z : ℝ × ℝ ↦
        (2 * Real.pi)⁻¹ * b * ‖kernelFourier K (z.1 * b)‖ * |H z.2|) (volume.prod volume) :=
      (((integrable_norm_kernelFourier_of_assumptionA hA).comp_mul_right' hb.ne').const_mul
        ((2 * Real.pi)⁻¹ * b)).mul_prod hH_int.abs
    have h_meas : AEStronglyMeasurable J (volume.prod volume) :=
      (((continuous_const.mul ((continuous_kernelFourier (integrable_kernel_of_assumptionA hA)).comp
        (continuous_fst.mul continuous_const))).mul (by fun_prop)).aestronglyMeasurable).mul
        (Complex.ofRealCLM.integrable_comp hH_int).aestronglyMeasurable.comp_snd
    refine h_dom.mono' h_meas (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [J]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      Complex.norm_real, Real.norm_of_nonneg hb.le, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs,
      show (-I * ((z.1 * b : ℝ) : ℂ) * (z.2 : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
  have h_fubini : (∫ p : ℝ, W p * (mellinOne fX p * mellinOne g p)) =
      ∫ u : ℝ, (H u : ℂ) * (K u : ℂ) := by
    have h1 : (∫ p : ℝ, W p * (mellinOne fX p * mellinOne g p)) =
        ∫ p : ℝ, ∫ u : ℝ, J (p, u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      have hc : W p * (mellinOne fX p * mellinOne g p) =
          ((2 * Real.pi : ℂ)⁻¹ * kernelFourier K (p * b)) *
            ((x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) * mellinOne fX p) := by
        dsimp only [W]
        calc ((2 * Real.pi : ℂ)⁻¹ * (x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) *
              (kernelFourier K (p * b) / mellinOne g p)) * (mellinOne fX p * mellinOne g p)
            = ((2 * Real.pi : ℂ)⁻¹ * kernelFourier K (p * b)) *
                ((x : ℂ) ^ (-(1 : ℂ) - (p : ℂ) * I) * mellinOne fX p) *
                (mellinOne g p / mellinOne g p) := by ring
          _ = _ := by rw [div_self (hg_ne p), mul_one]
      dsimp only
      rw [hc, h_mellin_H p, ← mul_assoc, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by dsimp only [J]; ring)
    rw [h1, integral_integral_swap hJ_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_integral_exp_neg_mul_kernelFourier hA] with u hu
    let G : ℝ → ℂ := fun q ↦ Complex.exp (-I * (q : ℂ) * (u : ℂ)) * kernelFourier K q
    have hscale : (∫ p : ℝ, G (p * b)) = (b : ℂ)⁻¹ * ∫ q : ℝ, G q := by
      have h := Measure.integral_comp_mul_right G b
      rwa [abs_inv, abs_of_pos hb, Complex.real_smul, Complex.ofReal_inv] at h
    have h_eq : (∫ p : ℝ, J (p, u)) =
        ((H u : ℂ) * (2 * Real.pi : ℂ)⁻¹ * (b : ℂ)) * ∫ p : ℝ, G (p * b) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only [J, G]; ring)
    have h_inner : (∫ p : ℝ, J (p, u)) =
        (H u : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ q : ℝ, G q) := by
      rw [h_eq, hscale]; have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      field_simp [hb_ne]
    rw [h_inner, hu]
  have h_re_est : (∫ ω, realMellinDeconvEstimator K g b Y n x ω ∂P) =
      (∫ ω, mellinDeconvEstimator K g b Y n x ω ∂P).re := by
    simp_rw [realMellinDeconvEstimator_def]
    exact integral_re (hZ_int.integral_prod_left.congr
      (Filter.Eventually.of_forall fun ω ↦ (h_est_eq ω).symm))
  have h_HK_eq : (fun u : ℝ ↦ (H u : ℂ) * (K u : ℂ)) = fun u : ℝ ↦ ((H u * K u : ℝ) : ℂ) := by
    ext u; push_cast; rfl
  rw [h_re_est, h_swap, h_fubini, h_HK_eq, integral_complex_ofReal, Complex.ofReal_re,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
  congr 1 with u
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [H, hu, hA.hK_supp, neg_mul]

private lemma exists_coeffs_iteratedDeriv_exp_mul (k : ℕ) :
    ∃ c : Fin (k + 1) → ℝ,
      ∀ {g : ℝ → ℝ} {a₁ a₂ x v : ℝ},
        ContDiffOn ℝ k g (Set.Ioo a₁ a₂) → 0 < x →
        x * Real.exp (-v) ∈ Set.Ioo a₁ a₂ →
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * g (x * Real.exp (-t))) v =
          ∑ j : Fin (k + 1),
            c j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * x ^ j.val *
              iteratedDeriv j.val g (x * Real.exp (-v)) := by
  induction k with
  | zero => exact ⟨fun _ ↦ 1, fun _ _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : Fin (k + 2) → ℝ := fun j ↦
      (if hj : j.val < k + 1 then -((j.val + 1 : ℕ) : ℝ) * c ⟨j.val, hj⟩ else 0) +
      (if hj0 : 0 < j.val then -c ⟨j.val - 1, by omega⟩ else 0)
    refine ⟨c', fun {g a₁ a₂ x v} hg hx hv ↦ ?_⟩
    have hU_open : IsOpen {t : ℝ | x * Real.exp (-t) ∈ Set.Ioo a₁ a₂} :=
      isOpen_Ioo.preimage (by fun_prop)
    have h_ev : (fun t : ℝ ↦
        iteratedDeriv k (fun s : ℝ ↦ Real.exp (-s) * g (x * Real.exp (-s))) t) =ᶠ[𝓝 v]
        fun t : ℝ ↦ ∑ j : Fin (k + 1),
          c j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) * x ^ j.val *
            iteratedDeriv j.val g (x * Real.exp (-t)) := by
      filter_upwards [hU_open.mem_nhds hv] with t ht
      exact hc (hg.of_le (Nat.cast_le.mpr (Nat.le_succ k))) hx ht
    rw [iteratedDeriv_succ, h_ev.deriv_eq]
    have hterm_deriv : ∀ j : Fin (k + 1),
        HasDerivAt (fun t : ℝ ↦
          c j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) * x ^ j.val *
            iteratedDeriv j.val g (x * Real.exp (-t)))
          ((-((j.val + 1 : ℕ) : ℝ) * c j) *
              Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * x ^ j.val *
              iteratedDeriv j.val g (x * Real.exp (-v)) +
            (-c j) * Real.exp (-((j.val + 2 : ℕ) : ℝ) * v) * x ^ (j.val + 1) *
              iteratedDeriv (j.val + 1) g (x * Real.exp (-v))) v := by
      intro j
      have hd_g : HasDerivAt (iteratedDeriv j.val g)
          (iteratedDeriv (j.val + 1) g (x * Real.exp (-v))) (x * Real.exp (-v)) := by
        rw [iteratedDeriv_succ]
        have hj_lt : ((j.val : ℕ) : WithTop ℕ∞) < (k + 1 : ℕ) := by exact_mod_cast j.2
        have hev : iteratedDerivWithin j.val g (Set.Ioo a₁ a₂) =ᶠ[𝓝 (x * Real.exp (-v))]
            iteratedDeriv j.val g :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv) fun w hw ↦
            iteratedDerivWithin_of_isOpen isOpen_Ioo hw
        exact (((hg.differentiableOn_iteratedDerivWithin hj_lt
          isOpen_Ioo.uniqueDiffOn).differentiableAt
          (isOpen_Ioo.mem_nhds hv)).hasDerivAt.congr_of_eventuallyEq hev.symm).congr_deriv
          hev.deriv_eq
      have hd_inner : HasDerivAt (fun t : ℝ ↦ x * Real.exp (-t)) (-x * Real.exp (-v)) v := by
        simpa [neg_mul] using ((hasDerivAt_neg v).exp).const_mul x
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-((j.val + 1 : ℕ) : ℝ) * t))
          (Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * (-((j.val + 1 : ℕ) : ℝ))) v := by
        simpa using ((hasDerivAt_id v).const_mul (-((j.val + 1 : ℕ) : ℝ))).exp
      refine (((hd_exp.const_mul (c j)).mul_const (x ^ j.val)).mul
        (hd_g.comp v hd_inner)).congr_deriv ?_
      have hexp_add : Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * Real.exp (-v) =
          Real.exp (-((j.val + 2 : ℕ) : ℝ) * v) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc c j * (Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * (-((j.val + 1 : ℕ) : ℝ))) *
              x ^ j.val * iteratedDeriv j.val g (x * Real.exp (-v)) +
            c j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * x ^ j.val *
              (iteratedDeriv (j.val + 1) g (x * Real.exp (-v)) * (-x * Real.exp (-v)))
          = (-((j.val + 1 : ℕ) : ℝ) * c j) * Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * x ^ j.val *
              iteratedDeriv j.val g (x * Real.exp (-v)) +
            (-c j) * (Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * Real.exp (-v)) *
              (x ^ j.val * x) * iteratedDeriv (j.val + 1) g (x * Real.exp (-v)) := by ring
        _ = _ := by rw [hexp_add, ← pow_succ]
    have hsum_eq : (fun t : ℝ ↦ ∑ j : Fin (k + 1),
        c j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) * x ^ j.val *
          iteratedDeriv j.val g (x * Real.exp (-t))) =
        ∑ j : Fin (k + 1), fun t : ℝ ↦
          c j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) * x ^ j.val *
            iteratedDeriv j.val g (x * Real.exp (-t)) := by ext t; simp
    rw [hsum_eq, (HasDerivAt.sum fun j _ ↦ hterm_deriv j).deriv, Finset.sum_add_distrib]
    dsimp only [c']
    have h1 : (∑ j : Fin (k + 1),
        (-((j.val + 1 : ℕ) : ℝ) * c j) * Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * x ^ j.val *
          iteratedDeriv j.val g (x * Real.exp (-v))) =
        ∑ j : Fin (k + 2),
          (if hj : j.val < k + 1 then -((j.val + 1 : ℕ) : ℝ) * c ⟨j.val, hj⟩ else 0) *
            Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * x ^ j.val *
              iteratedDeriv j.val g (x * Real.exp (-v)) := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.val_castSucc, j.isLt]
    have h2 : (∑ j : Fin (k + 1),
        (-c j) * Real.exp (-((j.val + 2 : ℕ) : ℝ) * v) * x ^ (j.val + 1) *
          iteratedDeriv (j.val + 1) g (x * Real.exp (-v))) =
        ∑ j : Fin (k + 2),
          (if hj0 : 0 < j.val then -c ⟨j.val - 1, by omega⟩ else 0) *
            Real.exp (-((j.val + 1 : ℕ) : ℝ) * v) * x ^ j.val *
              iteratedDeriv j.val g (x * Real.exp (-v)) := by
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_exp_neg_mul_sub_one_le {k : ℕ} {r t : ℝ}
    (hr : 1 ≤ r) (ht : Real.exp (-t) ≤ r) :
    |Real.exp (-((k + 1 : ℕ) : ℝ) * t) - 1| ≤ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) * |t| := by
  have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℝ ↦ Real.exp (-((k + 1 : ℕ) : ℝ) * z))
    (C := ((k + 1 : ℕ) : ℝ) * r ^ (k + 1))
    (fun z _ ↦ (by fun_prop : Differentiable ℝ fun w : ℝ ↦
      Real.exp (-((k + 1 : ℕ) : ℝ) * w)).differentiableAt)
    (fun z hz ↦ by
      have hder : deriv (fun w : ℝ ↦ Real.exp (-((k + 1 : ℕ) : ℝ) * w)) z =
          Real.exp (-((k + 1 : ℕ) : ℝ) * z) * (-((k + 1 : ℕ) : ℝ)) := by
        simpa using ((hasDerivAt_id z).const_mul (-((k + 1 : ℕ) : ℝ))).exp.deriv
      rw [hder, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
      have hz_neg : -z ≤ max (-0) (-t) := by
        rcases Set.mem_uIcc.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (by linarith)
      have hexp_z : Real.exp (-z) ≤ r :=
        (Real.exp_le_exp.mpr hz_neg).trans
          ((Monotone.map_max Real.exp_monotone).trans_le (max_le (by simp; linarith) ht))
      have hexp_kz : Real.exp (-((k + 1 : ℕ) : ℝ) * z) ≤ r ^ (k + 1) := by
        have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_z (k + 1)
        rw [← Real.exp_nat_mul] at hpow; convert hpow using 2; push_cast; ring
      exact mul_le_mul_of_nonneg_left hexp_kz (Nat.cast_nonneg _))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  simpa using hmvt

private lemma exists_localHolder_exp_lip_const {x r A s : ℝ} {l : ℕ}
    (hx : 0 < x) (hr : 1 < r) (hA_pos : 0 < A) (hs : 0 < s)
    (hsl_pos : 0 < s - (l : ℝ)) (hsl_le1 : s - (l : ℝ) ≤ 1) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ {fX : ℝ → ℝ},
        (∀ y : ℝ, 0 ≤ fX y) → (∫ y in Set.Ioi (0 : ℝ), fX y) = 1 →
        ContDiffOn ℝ l fX (Set.Icc (r⁻¹ * x) (r * x)) →
        (∀ k ∈ Finset.Icc 1 l, ∀ x₁ ∈ Set.Icc (r⁻¹ * x) (r * x),
          |iteratedDeriv k fX x₁| ≤ A) →
        (∀ x₁ ∈ Set.Icc (r⁻¹ * x) (r * x), ∀ x₂ ∈ Set.Icc (r⁻¹ * x) (r * x),
          |iteratedDeriv l fX x₁ - iteratedDeriv l fX x₂| ≤ A * |x₁ - x₂| ^ (s - (l : ℝ))) →
        ∀ t : ℝ, x * Real.exp (-t) ∈ Set.Ioo (r⁻¹ * x) (r * x) →
          |iteratedDeriv l (fun v : ℝ ↦ Real.exp (-v) * fX (x * Real.exp (-v))) t -
            iteratedDeriv l (fun v : ℝ ↦ Real.exp (-v) * fX (x * Real.exp (-v))) 0| ≤
            C_H * |t| ^ (s - (l : ℝ)) := by
  let I_r : Set ℝ := Set.Icc (r⁻¹ * x) (r * x)
  have hrinv_lt : r⁻¹ * x < r * x :=
    mul_lt_mul_of_pos_right (by linarith [inv_lt_one_of_one_lt₀ hr]) hx
  have hx_mem : x ∈ I_r :=
    ⟨mul_le_of_le_one_left hx.le (inv_le_one_of_one_le₀ hr.le), le_mul_of_one_le_left hx.le hr.le⟩
  obtain ⟨B₀, hB₀_pos, hB₀_1, hB₀_2⟩ : ∃ B₀ : ℝ, 0 < B₀ ∧
      A * (r * x) ^ s ≤ B₀ ∧ A * (r * x) ≤ B₀ :=
    ⟨A * max ((r * x) ^ s) (r * x) + 1, by positivity,
      by nlinarith [le_max_left ((r * x) ^ s) (r * x)],
      by nlinarith [le_max_right ((r * x) ^ s) (r * x)]⟩
  obtain ⟨M₀, hM₀_pos, hM₀_inv⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ (r * x - r⁻¹ * x)⁻¹ + B₀ ≤ M₀ := by
    have hlen : 0 < r * x - r⁻¹ * x := by linarith
    exact ⟨(r * x - r⁻¹ * x)⁻¹ + B₀ + 1, by positivity, by linarith⟩
  obtain ⟨c_l, hc_l⟩ := exists_coeffs_iteratedDeriv_exp_mul l
  obtain ⟨Q, hQ_pos, hQ_1, hQ_2, hQ_3⟩ : ∃ Q : ℝ, 0 < Q ∧
      (l + 1 : ℝ) * (M₀ + B₀ + A + 1) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))) ≤ Q ∧
      A * (x * r + 1) ^ (s - (l : ℝ)) ≤ Q ∧
      A * (x * r) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))) ≤ Q := by
    have hlog_nn : 0 ≤ (Real.log r + 1) ^ (1 - (s - (l : ℝ))) :=
      Real.rpow_nonneg (by linarith [Real.log_pos hr]) _
    have : 0 ≤ (l + 1 : ℝ) * (M₀ + B₀ + A + 1) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))) := by
      positivity
    have : 0 ≤ A * (x * r) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))) := by positivity
    refine ⟨max ((l + 1 : ℝ) * (M₀ + B₀ + A + 1) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))))
        (max (A * (x * r + 1) ^ (s - (l : ℝ)))
          (A * (x * r) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))))) + 1,
      by positivity, ?_, ?_, ?_⟩
    · linarith [le_max_left
        ((l + 1 : ℝ) * (M₀ + B₀ + A + 1) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))))
        (max (A * (x * r + 1) ^ (s - (l : ℝ)))
          (A * (x * r) * (Real.log r + 1) ^ (1 - (s - (l : ℝ)))))]
    · linarith [(le_max_left (A * (x * r + 1) ^ (s - (l : ℝ)))
        (A * (x * r) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))))).trans
        (le_max_right
          ((l + 1 : ℝ) * (M₀ + B₀ + A + 1) * (Real.log r + 1) ^ (1 - (s - (l : ℝ)))) _)]
    · linarith [(le_max_right (A * (x * r + 1) ^ (s - (l : ℝ)))
        (A * (x * r) * (Real.log r + 1) ^ (1 - (s - (l : ℝ))))).trans
        (le_max_right
          ((l + 1 : ℝ) * (M₀ + B₀ + A + 1) * (Real.log r + 1) ^ (1 - (s - (l : ℝ)))) _)]
  let C_H : ℝ := 2 * (∑ j : Fin (l + 1), |c_l j| + 1) *
    (∑ j : Fin (l + 1), r ^ (j.val + 1) * x ^ j.val + 1) * Q + 1
  have hCH_pos : 0 < C_H := by
    have : 0 ≤ ∑ j : Fin (l + 1), |c_l j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have : 0 ≤ ∑ j : Fin (l + 1), r ^ (j.val + 1) * x ^ j.val :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp only [C_H]; positivity
  refine ⟨C_H, hCH_pos, fun {fX} hfX_nn hfX_int hfX_smooth hfX_der hfX_hol t ht ↦ ?_⟩
  have h_fX_diff : ∀ y ∈ I_r, |fX y - fX x| ≤ B₀ := by
    intro y hy
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · have hyx : |y - x| ≤ r * x := by
        rw [abs_le]; have : 0 < r⁻¹ * x := by positivity
        exact ⟨by linarith [hy.1, hx_mem.2], by linarith [hy.2, hx_mem.1]⟩
      have hh := hfX_hol y hy x hx_mem
      subst hl0; simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hyx hs.le) hA_pos.le).trans hB₀_1)
    · have hmvt_ioo : ∀ z ∈ Set.Ioo (r⁻¹ * x) (r * x), |fX z - fX x| ≤ B₀ := by
        intro z hz
        have hzx : |z - x| ≤ r * x := by
          rw [abs_le]; have : 0 < r⁻¹ * x := by positivity
          exact ⟨by linarith [hz.1, hx_mem.2], by linarith [hz.2, hx_mem.1]⟩
        have hx_ioo : x ∈ Set.Ioo (r⁻¹ * x) (r * x) :=
          ⟨mul_lt_of_lt_one_left hx (inv_lt_one_of_one_lt₀ hr), lt_mul_of_one_lt_left hx hr⟩
        have hmvt := (convex_Ioo (r⁻¹ * x) (r * x)).norm_image_sub_le_of_norm_deriv_le
          (fun w hw ↦ ((hfX_smooth.mono Set.Ioo_subset_Icc_self).differentiableOn
            (Nat.cast_ne_zero.mpr hlpos.ne')).differentiableAt (isOpen_Ioo.mem_nhds hw))
          (fun w hw ↦ by
            rw [Real.norm_eq_abs, ← iteratedDeriv_one]
            exact hfX_der 1 (Finset.mem_Icc.mpr ⟨le_rfl, hlpos⟩) w (Set.Ioo_subset_Icc_self hw))
          hx_ioo hz
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        exact hmvt.trans ((mul_le_mul_of_nonneg_left hzx hA_pos.le).trans hB₀_2)
      have hy_cl : y ∈ closure (Set.Ioo (r⁻¹ * x) (r * x)) := by
        rw [closure_Ioo hrinv_lt.ne]; exact hy
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy_cl
      have hcont_diff : ContinuousWithinAt (fun z : ℝ ↦ |fX z - fX x|) I_r y :=
        ((hfX_smooth.continuousOn y hy).sub continuousWithinAt_const).norm
      exact le_of_tendsto'
        (hcont_diff.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ hu_lim (Filter.Eventually.of_forall fun k ↦ Set.Ioo_subset_Icc_self (hu_mem k))))
        fun k ↦ hmvt_ioo (u k) (hu_mem k)
  have h_fX_bdd : ∀ y ∈ I_r, |fX y| ≤ M₀ + B₀ := by
    have hfX_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hfX_int
    have hsub_Ioi : I_r ⊆ Set.Ioi (0 : ℝ) := fun y hy ↦ lt_of_lt_of_le (by positivity) hy.1
    have hint_Ir : (∫ y in I_r, fX y) ≤ 1 :=
      hfX_int ▸ setIntegral_mono_set hfX_intOn
        (Filter.Eventually.of_forall hfX_nn) (Filter.Eventually.of_forall hsub_Ioi)
    have h_meas_Ir : (∫ y in I_r, (fX x - B₀)) ≤ ∫ y in I_r, fX y :=
      setIntegral_mono_on (integrableOn_const (hs := by simp [I_r]))
        (hfX_intOn.mono_set hsub_Ioi) measurableSet_Icc
        fun y hy ↦ by linarith [(abs_le.mp (h_fX_diff y hy)).1]
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h_meas_Ir
    have hlen_pos : 0 < r * x - r⁻¹ * x := by linarith
    have hdiv : fX x - B₀ ≤ (r * x - r⁻¹ * x)⁻¹ :=
      le_of_mul_le_mul_left (by rw [mul_inv_cancel₀ hlen_pos.ne']; exact h_meas_Ir.trans hint_Ir)
        hlen_pos
    intro y hy
    linarith [h_fX_diff y hy, abs_of_nonneg (hfX_nn x), abs_sub_abs_le_abs_sub (fX y) (fX x)]
  have hx0_mem : x * Real.exp (-0) ∈ Set.Ioo (r⁻¹ * x) (r * x) := by
    simpa using (⟨mul_lt_of_lt_one_left hx (inv_lt_one_of_one_lt₀ hr),
      lt_mul_of_one_lt_left hx hr⟩ : x ∈ Set.Ioo (r⁻¹ * x) (r * x))
  have hfX_open : ContDiffOn ℝ l fX (Set.Ioo (r⁻¹ * x) (r * x)) :=
    hfX_smooth.mono Set.Ioo_subset_Icc_self
  rw [hc_l hfX_open hx ht, hc_l hfX_open hx hx0_mem, ← Finset.sum_sub_distrib]
  have h_single : ∀ j : Fin (l + 1),
      |c_l j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) * x ^ j.val *
          iteratedDeriv j.val fX (x * Real.exp (-t)) -
        c_l j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * 0) * x ^ j.val *
          iteratedDeriv j.val fX (x * Real.exp (-0))| ≤
      2 * (|c_l j| * (r ^ (j.val + 1) * x ^ j.val) * Q) * |t| ^ (s - (l : ℝ)) := by
    intro j
    have ht_mem : x * Real.exp (-t) ∈ I_r := Set.Ioo_subset_Icc_self ht
    have hexp_t_le : Real.exp (-t) ≤ r := by nlinarith [ht_mem.2]
    have h_exp_diff : |Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) - 1| ≤
        (l + 1 : ℝ) * r ^ (j.val + 1) * |t| := by
      have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (l + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp j.2)
      exact (abs_exp_neg_mul_sub_one_le (k := j.val) hr.le hexp_t_le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le (by positivity))
          (abs_nonneg t))
    have h_Dt_bdd : |iteratedDeriv j.val fX (x * Real.exp (-t))| ≤ M₀ + B₀ + A + 1 := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · rw [hj0, iteratedDeriv_zero]; linarith [h_fX_bdd (x * Real.exp (-t)) ht_mem]
      · have h1 := hfX_der j.val (Finset.mem_Icc.mpr ⟨hjpos, Nat.lt_succ_iff.mp j.2⟩)
          (x * Real.exp (-t)) ht_mem
        linarith
    have h_x_diff : |x * Real.exp (-t) - x| ≤ x * r * |t| := by
      have h0 := abs_exp_neg_mul_sub_one_le (k := 0) hr.le hexp_t_le
      simp only [Nat.zero_add, Nat.cast_one, pow_one, neg_one_mul, one_mul] at h0
      calc |x * Real.exp (-t) - x| = x * |Real.exp (-t) - 1| := by
            rw [show x * Real.exp (-t) - x = x * (Real.exp (-t) - 1) by ring, abs_mul,
              abs_of_pos hx]
        _ ≤ x * (r * |t|) := mul_le_mul_of_nonneg_left h0 hx.le
        _ = x * r * |t| := by ring
    have h_t_pow : |t| ≤ (Real.log r + 1) ^ (1 - (s - (l : ℝ))) * |t| ^ (s - (l : ℝ)) := by
      have ht_le : |t| ≤ Real.log r + 1 := by
        have ht1 : -Real.log r < -t := by
          have := Real.log_lt_log (by positivity) (by nlinarith [ht.1] : r⁻¹ < Real.exp (-t))
          rwa [Real.log_inv, Real.log_exp] at this
        have ht2 : -t < Real.log r := by
          have := Real.log_lt_log (Real.exp_pos _) (by nlinarith [ht.2] : Real.exp (-t) < r)
          rwa [Real.log_exp] at this
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | htpos
      · rw [← ht0, Real.zero_rpow hsl_pos.ne', mul_zero]
      · conv_lhs => rw [show |t| = |t| ^ (1 - (s - (l : ℝ))) * |t| ^ (s - (l : ℝ)) by
          rw [← Real.rpow_add htpos]; simp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg t) ht_le (by linarith))
          (Real.rpow_nonneg (abs_nonneg t) _)
    have h_D_diff : |iteratedDeriv j.val fX (x * Real.exp (-t)) -
        iteratedDeriv j.val fX (x * Real.exp (-0))| ≤ Q * |t| ^ (s - (l : ℝ)) := by
      by_cases hjl : j.val = l
      · have hh := hfX_hol (x * Real.exp (-t)) ht_mem x hx_mem
        have hh' : |iteratedDeriv j.val fX (x * Real.exp (-t)) -
            iteratedDeriv j.val fX (x * Real.exp (-0))| ≤
            A * |x * Real.exp (-t) - x| ^ (s - (l : ℝ)) := by
          simp only [neg_zero, Real.exp_zero, mul_one]; rw [hjl]; exact hh
        have hrpow_x : |x * Real.exp (-t) - x| ^ (s - (l : ℝ)) ≤
            (x * r + 1) ^ (s - (l : ℝ)) * |t| ^ (s - (l : ℝ)) :=
          (Real.rpow_le_rpow (abs_nonneg _) (by nlinarith [abs_nonneg t]) hsl_pos.le).trans_eq
            (Real.mul_rpow (by positivity) (abs_nonneg t))
        have h1 : A * |x * Real.exp (-t) - x| ^ (s - (l : ℝ)) ≤
            (A * (x * r + 1) ^ (s - (l : ℝ))) * |t| ^ (s - (l : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow_x hA_pos.le
        exact hh'.trans (h1.trans (mul_le_mul_of_nonneg_right hQ_2
          (Real.rpow_nonneg (abs_nonneg t) _)))
      · have hj_lt : j.val < l := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjl
        have hmvt := (convex_Ioo (r⁻¹ * x) (r * x)).norm_image_sub_le_of_norm_deriv_le
          (fun z hz ↦ ((hfX_open.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj_lt)
            isOpen_Ioo.uniqueDiffOn).differentiableAt
            (isOpen_Ioo.mem_nhds hz)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun w hw ↦
              (iteratedDerivWithin_of_isOpen isOpen_Ioo hw).symm))
          (fun z hz ↦ by
            rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
            exact hfX_der (j.val + 1) (Finset.mem_Icc.mpr ⟨by omega, hj_lt⟩) z
              (Set.Ioo_subset_Icc_self hz)) hx0_mem ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        simp only [neg_zero, Real.exp_zero, mul_one] at hmvt ⊢
        calc |iteratedDeriv j.val fX (x * Real.exp (-t)) - iteratedDeriv j.val fX x|
            ≤ A * |x * Real.exp (-t) - x| := hmvt
          _ ≤ (A * (x * r)) * |t| := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_x_diff hA_pos.le
          _ ≤ (A * (x * r)) *
                ((Real.log r + 1) ^ (1 - (s - (l : ℝ))) * |t| ^ (s - (l : ℝ))) :=
              mul_le_mul_of_nonneg_left h_t_pow (by positivity)
          _ = (A * (x * r) * (Real.log r + 1) ^ (1 - (s - (l : ℝ)))) * |t| ^ (s - (l : ℝ)) := by
              ring
          _ ≤ Q * |t| ^ (s - (l : ℝ)) :=
              mul_le_mul_of_nonneg_right hQ_3 (Real.rpow_nonneg (abs_nonneg t) _)
    have h_alg :
        c_l j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) * x ^ j.val *
            iteratedDeriv j.val fX (x * Real.exp (-t)) -
          c_l j * Real.exp (-((j.val + 1 : ℕ) : ℝ) * 0) * x ^ j.val *
            iteratedDeriv j.val fX (x * Real.exp (-0)) =
        c_l j * x ^ j.val *
          ((Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) - 1) *
              iteratedDeriv j.val fX (x * Real.exp (-t)) +
            (iteratedDeriv j.val fX (x * Real.exp (-t)) -
              iteratedDeriv j.val fX (x * Real.exp (-0)))) := by
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]; ring
    rw [h_alg, abs_mul, abs_mul, abs_of_pos (pow_pos hx _)]
    have h_t1 : |Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) - 1| *
        |iteratedDeriv j.val fX (x * Real.exp (-t))| ≤
          r ^ (j.val + 1) * Q * |t| ^ (s - (l : ℝ)) := by
      calc |Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) - 1| *
              |iteratedDeriv j.val fX (x * Real.exp (-t))|
          ≤ ((l + 1 : ℝ) * r ^ (j.val + 1) * |t|) * (M₀ + B₀ + A + 1) :=
            mul_le_mul h_exp_diff h_Dt_bdd (abs_nonneg _) (by positivity)
        _ ≤ ((l + 1 : ℝ) * r ^ (j.val + 1) *
              ((Real.log r + 1) ^ (1 - (s - (l : ℝ))) * |t| ^ (s - (l : ℝ)))) *
              (M₀ + B₀ + A + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_t_pow (by positivity)) (by positivity)
        _ = r ^ (j.val + 1) * ((l + 1 : ℝ) * (M₀ + B₀ + A + 1) *
              (Real.log r + 1) ^ (1 - (s - (l : ℝ)))) * |t| ^ (s - (l : ℝ)) := by ring
        _ ≤ r ^ (j.val + 1) * Q * |t| ^ (s - (l : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_1 (by positivity))
              (Real.rpow_nonneg (abs_nonneg t) _)
    have h_t2 : |iteratedDeriv j.val fX (x * Real.exp (-t)) -
        iteratedDeriv j.val fX (x * Real.exp (-0))| ≤
        r ^ (j.val + 1) * Q * |t| ^ (s - (l : ℝ)) :=
      h_D_diff.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hQ_pos.le (one_le_pow₀ hr.le)) (Real.rpow_nonneg (abs_nonneg t) _))
    calc |c_l j| * x ^ j.val *
          |(Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) - 1) *
              iteratedDeriv j.val fX (x * Real.exp (-t)) +
            (iteratedDeriv j.val fX (x * Real.exp (-t)) -
              iteratedDeriv j.val fX (x * Real.exp (-0)))|
        ≤ |c_l j| * x ^ j.val *
            (|Real.exp (-((j.val + 1 : ℕ) : ℝ) * t) - 1| *
                |iteratedDeriv j.val fX (x * Real.exp (-t))| +
              |iteratedDeriv j.val fX (x * Real.exp (-t)) -
                iteratedDeriv j.val fX (x * Real.exp (-0))|) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul])) (by positivity)
      _ ≤ |c_l j| * x ^ j.val * (2 * (r ^ (j.val + 1) * Q * |t| ^ (s - (l : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (|c_l j| * (r ^ (j.val + 1) * x ^ j.val) * Q) * |t| ^ (s - (l : ℝ)) := by ring
  have hprod_sum : (∑ j : Fin (l + 1), |c_l j| * (r ^ (j.val + 1) * x ^ j.val)) ≤
      (∑ j : Fin (l + 1), |c_l j| + 1) *
        (∑ j : Fin (l + 1), r ^ (j.val + 1) * x ^ j.val + 1) := by
    have h1 : (∑ j : Fin (l + 1), |c_l j| * (r ^ (j.val + 1) * x ^ j.val)) ≤
        (∑ j : Fin (l + 1), |c_l j|) * (∑ j : Fin (l + 1), r ^ (j.val + 1) * x ^ j.val) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
        (f := fun j : Fin (l + 1) ↦ |c_l i| * (r ^ (j.val + 1) * x ^ j.val))
        (fun j _ ↦ mul_nonneg (abs_nonneg (c_l i)) (by positivity)) (Finset.mem_univ i)
    have : 0 ≤ ∑ j : Fin (l + 1), |c_l j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have : 0 ≤ ∑ j : Fin (l + 1), r ^ (j.val + 1) * x ^ j.val :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  calc |∑ j : Fin (l + 1), _|
      ≤ ∑ j : Fin (l + 1), 2 * (|c_l j| * (r ^ (j.val + 1) * x ^ j.val) * Q) *
          |t| ^ (s - (l : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h_single j)
    _ = (2 * (∑ j : Fin (l + 1), |c_l j| * (r ^ (j.val + 1) * x ^ j.val)) * Q) *
          |t| ^ (s - (l : ℝ)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C_H * |t| ^ (s - (l : ℝ)) := by
        have hle : 2 * (∑ j : Fin (l + 1), |c_l j| * (r ^ (j.val + 1) * x ^ j.val)) * Q ≤ C_H := by
          dsimp only [C_H]; nlinarith
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg t) _)

private lemma setIntegral_finset_sum_Ioc {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IntegrableOn (F i) (Set.Ioc (-1 : ℝ) 1) volume) :
    (∫ u in Set.Ioc (-1 : ℝ) 1, ∑ i ∈ s, F i u) =
      ∑ i ∈ s, ∫ u in Set.Ioc (-1 : ℝ) 1, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hF' : ∀ i ∈ s, IntegrableOn (F i) (Set.Ioc (-1 : ℝ) 1) volume :=
      fun i hi ↦ hF i (Finset.mem_insert.mpr (Or.inr hi))
    have hsum : IntegrableOn (fun u ↦ ∑ i ∈ s, F i u) (Set.Ioc (-1 : ℝ) 1) volume := by
      convert Finset.sum_induction F (fun g ↦ IntegrableOn g (Set.Ioc (-1 : ℝ) 1) volume)
        (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) integrableOn_zero hF' using 1
      ext u; simp
    simp only [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s)) hsum, ih hF']

/-- Uniform minimax bias rate over the local Hölder density class $\mathcal{F}_{x,r}(A, s)$
(Theorem 3.1, `\label{th:bias}`): for $m \ge \lfloor s \rfloor + 1$ and $b \in (0, \ln r]$,
$\sup_{f_X \in \mathcal{F}_{x,r}(A, s)} |\mathbb{E}[\widehat{f}_n(x)] - f_X(x)| \le C b^s$. -/
theorem bias_upper_bound {K g : ℝ → ℝ} {m : ℕ} {κ c C D : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    {x r A s : ℝ} (hx : 0 < x) (hr : 1 < r) (hA_pos : 0 < A) (hs : 0 < s)
    (hm_ord : strictFloor s + 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_bias : ℝ, 0 < C_bias ∧
      ∀ b : ℝ, 0 < b → b ≤ Real.log r →
        sSup {e : ℝ | ∃ (fX : ℝ → ℝ) (Y : ℕ → Ω → ℝ),
          fX ∈ localHolderDensityClass x r A s ∧
          (∀ j < n, Measurable (Y j)) ∧
          (∀ j < n, P.map (Y j) =
            (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
              ENNReal.ofReal (multConv fX g y)) ∧
          e = |∫ ω, realMellinDeconvEstimator K g b Y n x ω ∂P - fX x|} ≤ C_bias * b ^ s := by
  let l : ℕ := strictFloor s
  have hceil_pos : 1 ≤ Nat.ceil s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
  have hl_succ : l + 1 = Nat.ceil s := by
    dsimp only [l]; rw [strictFloor_def]; exact Nat.sub_add_cancel hceil_pos
  have hl_lt : (l : ℝ) < s := by
    have h1 : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one hs.le
    rw [← hl_succ, Nat.cast_add, Nat.cast_one] at h1; linarith
  have hs_le : s ≤ (l : ℝ) + 1 := by
    have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    rwa [← hl_succ, Nat.cast_add, Nat.cast_one] at h1
  have hsl_pos : 0 < s - (l : ℝ) := sub_pos.mpr hl_lt
  obtain ⟨C_H, hCH_pos, h_lip⟩ :=
    exists_localHolder_exp_lip_const (l := l) hx hr hA_pos hs hsl_pos (by linarith)
  let K_L1 : ℝ := ∫ u in (-1 : ℝ)..1, |K u|
  have hK_L1_nn : 0 ≤ K_L1 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _
  let C_bias : ℝ := (C_H / (l.factorial : ℝ)) * (K_L1 + 1) + 1
  have hC_bias_pos : 0 < C_bias := by
    have : 0 < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    dsimp only [C_bias]; positivity
  refine ⟨C_bias, hC_bias_pos, fun b hb hbr ↦
    Real.sSup_le ?_ (mul_nonneg hC_bias_pos.le (Real.rpow_nonneg hb.le s))⟩
  rintro e ⟨fX, Y, hfX_cls, hY_meas, hY_law, rfl⟩
  obtain ⟨hfX_meas, hfX_nn, hfX_int, hfX_smooth, hfX_der, hfX_hol⟩ :=
    mem_localHolderDensityClass_iff.mp hfX_cls
  have h_l_hol := h_lip hfX_nn hfX_int hfX_smooth hfX_der hfX_hol
  rw [expectation_mellinDeconvEstimator_eq hA hB1 hfX_meas hfX_nn hfX_int hb hn hY_meas hY_law hx]
  let H : ℝ → ℝ := fun v ↦ Real.exp (-v) * fX (x * Real.exp (-v))
  have hx0_mem : x * Real.exp (-0) ∈ Set.Ioo (r⁻¹ * x) (r * x) := by
    simpa using (⟨mul_lt_of_lt_one_left hx (inv_lt_one_of_one_lt₀ hr),
      lt_mul_of_one_lt_left hx hr⟩ : x ∈ Set.Ioo (r⁻¹ * x) (r * x))
  have h_map_Ioo : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      x * Real.exp (-(b * u)) ∈ Set.Ioo (r⁻¹ * x) (r * x) := by
    intro u hu
    have he1 : r⁻¹ < Real.exp (-(b * u)) :=
      (by rw [Real.exp_neg, Real.exp_log (by positivity)] : r⁻¹ = Real.exp (-Real.log r)) ▸
        Real.exp_lt_exp.mpr (by nlinarith [hu.1, hu.2])
    have he2 : Real.exp (-(b * u)) < r :=
      (Real.exp_lt_exp.mpr (by nlinarith [hu.1, hu.2])).trans_eq (Real.exp_log (by positivity))
    exact ⟨by nlinarith, by nlinarith⟩
  have h_rem_bound : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      |H (b * u) - ∑ k ∈ Finset.range (l + 1),
        (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k| ≤
      (C_H / (l.factorial : ℝ)) * b ^ s := by
    intro u hu
    have hbu_abs : |b * u| ≤ b := by
      rw [abs_mul, abs_of_pos hb]
      exact mul_le_of_le_one_right hb.le (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · simp only [hl0, Nat.zero_add, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
      have hh0 := h_l_hol (b * u) (h_map_Ioo u hu)
      simp only [hl0, iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hh0
      exact hh0.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hbu_abs hs.le) hCH_pos.le)
    · let v : ℝ := b * u
      have hv_mem : x * Real.exp (-v) ∈ Set.Ioo (r⁻¹ * x) (r * x) := h_map_Ioo u hu
      have hU_open : IsOpen {t : ℝ | x * Real.exp (-t) ∈ Set.Ioo (r⁻¹ * x) (r * x)} :=
        isOpen_Ioo.preimage (by fun_prop)
      have hH_smooth :
          ContDiffOn ℝ l H {t : ℝ | x * Real.exp (-t) ∈ Set.Ioo (r⁻¹ * x) (r * x)} :=
        (Real.contDiff_exp.comp contDiff_neg).contDiffOn.mul
          ((hfX_smooth.mono Set.Ioo_subset_Icc_self).comp
            (contDiffOn_const.mul (Real.contDiff_exp.comp contDiff_neg).contDiffOn)
            (fun _ ht ↦ ht))
      have h_sub_uIcc : Set.uIcc (0 : ℝ) v ⊆
          {t : ℝ | x * Real.exp (-t) ∈ Set.Ioo (r⁻¹ * x) (r * x)} := by
        intro t ht
        rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩
        · have := Real.exp_le_exp.mpr (by linarith : -v ≤ -t)
          have := Real.exp_le_exp.mpr (by linarith : -t ≤ -0)
          exact ⟨lt_of_lt_of_le hv_mem.1 (by nlinarith), lt_of_le_of_lt (by nlinarith) hx0_mem.2⟩
        · have := Real.exp_le_exp.mpr (by linarith : -0 ≤ -t)
          have := Real.exp_le_exp.mpr (by linarith : -t ≤ -v)
          exact ⟨lt_of_lt_of_le hx0_mem.1 (by nlinarith), lt_of_le_of_lt (by nlinarith) hv_mem.2⟩
      have h_tay := taylor_integral_remainder (f := H) (x := v) (x₀ := 0) (n := l - 1)
        (by rw [← Nat.sub_add_cancel hlpos] at hH_smooth; exact hH_smooth.mono h_sub_uIcc)
      have h_tay_eval : taylorWithinEval H (l - 1) (Set.uIcc (0 : ℝ) v) 0 v =
          ∑ k ∈ Finset.range l, (iteratedDeriv k H 0 / (k.factorial : ℝ)) * v ^ k := by
        rcases eq_or_ne v 0 with hv0 | hv0
        · rw [hv0, taylorWithinEval_self, ← Nat.sub_add_cancel hlpos, Finset.sum_range_succ']
          simp
        · rw [taylor_within_apply, Nat.sub_add_cancel hlpos]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < l := Finset.mem_range.mp hk
          have hk_smooth : ContDiffAt ℝ k H 0 :=
            (hH_smooth.of_le (by exact_mod_cast hk_lt.le)).contDiffAt (hU_open.mem_nhds hx0_mem)
          have h_dw : iteratedDerivWithin k H (Set.uIcc (0 : ℝ) v) 0 = iteratedDeriv k H 0 :=
            iteratedDerivWithin_eq_iteratedDeriv
              (uniqueDiffOn_Icc (min_lt_max.mpr hv0.symm)) hk_smooth Set.left_mem_uIcc
          rw [h_dw, sub_zero, smul_eq_mul]; ring
      have h_int_mon : (∫ t in (0 : ℝ)..v, (v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) =
          v ^ l / (l.factorial : ℝ) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ -(v - t) ^ l / (l.factorial : ℝ))
          (f' := fun t : ℝ ↦ (v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) (a := 0) (b := v)
          (fun t _ ↦ by
            have hm := monomial_has_deriv_aux t v (l - 1)
            rw [Nat.sub_add_cancel hlpos] at hm
            refine (hm.neg.div_const (l.factorial : ℝ)).congr_deriv ?_
            have hfac : (l.factorial : ℝ) = (l : ℝ) * ((l - 1).factorial : ℝ) := by
              have h1 : l.factorial = l * (l - 1).factorial := by
                cases hl_eq : l with
                | zero => omega
                | succ m => rw [Nat.factorial_succ, Nat.add_sub_cancel]
              exact_mod_cast h1
            have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlpos.ne'
            have hfac_ne : ((l - 1).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hl_cast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
              have : l - 1 + 1 = l := Nat.sub_add_cancel hlpos
              exact_mod_cast this
            rw [hfac, hl_cast]; field_simp [hl_ne, hfac_ne])
          ((by fun_prop : Continuous fun t : ℝ ↦
            (v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)).intervalIntegrable 0 v)
        simp only [sub_self, zero_pow hlpos.ne', neg_zero, zero_div, sub_zero,
          zero_sub, neg_div, neg_neg] at hftc
        exact hftc
      have h_rem_eq : H v - ∑ k ∈ Finset.range (l + 1),
          (iteratedDeriv k H 0 / (k.factorial : ℝ)) * v ^ k =
          ∫ t in (0 : ℝ)..v, ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
            (iteratedDeriv l H t - iteratedDeriv l H 0) := by
        have h_mon2 : (∫ t in (0 : ℝ)..v, ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
            iteratedDeriv l H 0) = (iteratedDeriv l H 0 / (l.factorial : ℝ)) * v ^ l := by
          rw [intervalIntegral.integral_mul_const, h_int_mon]; ring
        rw [Finset.sum_range_succ, ← h_tay_eval, ← h_mon2, ← sub_sub, h_tay]
        rcases eq_or_ne v 0 with hv0 | hv0
        · simp [hv0]
        · have hud : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) v) :=
            uniqueDiffOn_Icc (min_lt_max.mpr hv0.symm)
          have h_dw : ∀ t ∈ Set.uIcc (0 : ℝ) v,
              iteratedDerivWithin (l - 1 + 1) H (Set.uIcc (0 : ℝ) v) t =
                iteratedDeriv l H t := by
            intro t ht
            rw [Nat.sub_add_cancel hlpos, iteratedDerivWithin_eq_iteratedDeriv hud
              (hH_smooth.contDiffAt (hU_open.mem_nhds (h_sub_uIcc ht))) ht]
          rw [← intervalIntegral.integral_sub]
          · exact intervalIntegral.integral_congr fun t ht ↦ by
              rw [h_dw t ht, smul_eq_mul]; ring
          · have h_cont_l : ContinuousOn (iteratedDeriv l H)
                {t : ℝ | x * Real.exp (-t) ∈ Set.Ioo (r⁻¹ * x) (r * x)} :=
              (hH_smooth.continuousOn_iteratedDerivWithin le_rfl hU_open.uniqueDiffOn).congr
                fun t ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm
            have h_cont_rhs : IntervalIntegrable
                (fun t : ℝ ↦ ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
                  iteratedDeriv l H t)
                volume 0 v :=
              (((continuous_const.sub continuous_id).pow (l - 1) |>.div_const _).continuousOn.mul
                (h_cont_l.mono h_sub_uIcc)).intervalIntegrable
            exact h_cont_rhs.congr fun t ht ↦ by
              rw [h_dw t (Set.uIoc_subset_uIcc ht), smul_eq_mul]
          · exact (by fun_prop : Continuous fun t : ℝ ↦
              ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
                iteratedDeriv l H 0).intervalIntegrable 0 v
      rw [h_rem_eq]
      have h_pt : ∀ t ∈ Set.uIcc (0 : ℝ) v,
          |((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
            (iteratedDeriv l H t - iteratedDeriv l H 0)| ≤
          (|v - t| ^ (l - 1) / ((l - 1).factorial : ℝ)) * (C_H * |v| ^ (s - (l : ℝ))) := by
        intro t ht
        rw [abs_mul, abs_div, abs_pow,
          abs_of_nonneg (by positivity : 0 ≤ ((l - 1).factorial : ℝ))]
        have ht_le_v : |t| ≤ |v| := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
        exact mul_le_mul_of_nonneg_left
          ((h_l_hol t (h_sub_uIcc ht)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg t) ht_le_v hsl_pos.le) hCH_pos.le)) (by positivity)
      have h_dom : |∫ t in (0 : ℝ)..v, ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
          (iteratedDeriv l H t - iteratedDeriv l H 0)| ≤
          (C_H / (l.factorial : ℝ)) * |v| ^ s := by
        have h_nrm := intervalIntegral.norm_integral_le_abs_integral_norm
          (μ := volume)
          (f := fun t : ℝ ↦ ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
            (iteratedDeriv l H t - iteratedDeriv l H 0)) (a := 0) (b := v)
        simp only [Real.norm_eq_abs] at h_nrm
        refine h_nrm.trans ?_
        have h_cont_l : ContinuousOn (iteratedDeriv l H)
            {t : ℝ | x * Real.exp (-t) ∈ Set.Ioo (r⁻¹ * x) (r * x)} :=
          (hH_smooth.continuousOn_iteratedDerivWithin le_rfl hU_open.uniqueDiffOn).congr
            fun t ht ↦ (iteratedDerivWithin_of_isOpen hU_open ht).symm
        have h_int_abs_l : IntervalIntegrable
            (fun t : ℝ ↦ |((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
              (iteratedDeriv l H t - iteratedDeriv l H 0)|) volume 0 v :=
          (ContinuousOn.mul
            (((continuous_const.sub continuous_id).pow (l - 1) |>.div_const _).continuousOn)
            ((h_cont_l.mono h_sub_uIcc).sub continuousOn_const)).norm.intervalIntegrable
        by_cases h0v : 0 ≤ v
        · have heq : Set.EqOn (fun t : ℝ ↦ (|v - t| ^ (l - 1) / ((l - 1).factorial : ℝ)) *
              (C_H * |v| ^ (s - (l : ℝ))))
              (fun t : ℝ ↦ ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ)) *
              (C_H * |v| ^ (s - (l : ℝ)))) (Set.uIcc 0 v) := fun t ht ↦ by
            rw [Set.uIcc_of_le h0v] at ht; dsimp only
            rw [abs_of_nonneg (by linarith [ht.2])]
          rw [abs_of_nonneg (intervalIntegral.integral_nonneg h0v fun t _ ↦ by positivity)]
          refine (intervalIntegral.integral_mono_on h0v h_int_abs_l
            ((by fun_prop : Continuous fun t : ℝ ↦
              (|v - t| ^ (l - 1) / ((l - 1).factorial : ℝ)) *
                (C_H * |v| ^ (s - (l : ℝ)))).intervalIntegrable 0 v)
            fun t ht ↦ h_pt t (Set.uIcc_of_le h0v ▸ ht)).trans_eq ?_
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_mul_const,
            h_int_mon, abs_of_nonneg h0v]
          rcases eq_or_lt_of_le h0v with hv0 | hvpos
          · rw [← hv0]; simp [hlpos.ne', hs.ne']
          · have hsp : v ^ l * v ^ (s - (l : ℝ)) = v ^ s := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hvpos]; ring_nf
            calc v ^ l / (l.factorial : ℝ) * (C_H * v ^ (s - (l : ℝ)))
                = (C_H / (l.factorial : ℝ)) * (v ^ l * v ^ (s - (l : ℝ))) := by ring
              _ = (C_H / (l.factorial : ℝ)) * v ^ s := by rw [hsp]
        · push Not at h0v
          have heq : Set.EqOn (fun t : ℝ ↦ (|v - t| ^ (l - 1) / ((l - 1).factorial : ℝ)) *
              (C_H * |v| ^ (s - (l : ℝ))))
              (fun t : ℝ ↦
                ((-1 : ℝ) ^ (l - 1) * ((v - t) ^ (l - 1) / ((l - 1).factorial : ℝ))) *
                  (C_H * |v| ^ (s - (l : ℝ)))) (Set.uIcc v 0) := fun t ht ↦ by
            rw [Set.uIcc_of_le h0v.le] at ht; dsimp only
            rw [abs_of_nonpos (by linarith [ht.1]),
              show -(v - t) = (-1 : ℝ) * (v - t) by ring, mul_pow]; ring
          rw [intervalIntegral.integral_symm v 0, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg h0v.le fun t _ ↦ by positivity)]
          refine (intervalIntegral.integral_mono_on h0v.le h_int_abs_l.symm
            ((by fun_prop : Continuous fun t : ℝ ↦
              (|v - t| ^ (l - 1) / ((l - 1).factorial : ℝ)) *
                (C_H * |v| ^ (s - (l : ℝ)))).intervalIntegrable v 0)
            fun t ht ↦ h_pt t (Set.uIcc_of_ge h0v.le ▸ ht)).trans_eq ?_
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_symm 0 v, h_int_mon]
          have hsign : (-1 : ℝ) ^ (l - 1) * -(v ^ l / (l.factorial : ℝ)) =
              |v| ^ l / (l.factorial : ℝ) := by
            have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hlpos
            calc (-1 : ℝ) ^ (l - 1) * -(v ^ l / (l.factorial : ℝ))
                = ((-1 : ℝ) * (-1 : ℝ) ^ (l - 1) * v ^ l) / (l.factorial : ℝ) := by ring
              _ = ((-1 : ℝ) ^ l * v ^ l) / (l.factorial : ℝ) := by rw [← pow_succ', hl1]
              _ = ((-v) ^ l) / (l.factorial : ℝ) := by rw [← mul_pow]; ring_nf
              _ = |v| ^ l / (l.factorial : ℝ) := by rw [← abs_of_neg h0v]
          have hsp : |v| ^ l * |v| ^ (s - (l : ℝ)) = |v| ^ s := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (abs_pos.mpr h0v.ne)]; ring_nf
          rw [hsign]
          calc |v| ^ l / (l.factorial : ℝ) * (C_H * |v| ^ (s - (l : ℝ)))
              = (C_H / (l.factorial : ℝ)) * (|v| ^ l * |v| ^ (s - (l : ℝ))) := by ring
            _ = (C_H / (l.factorial : ℝ)) * |v| ^ s := by rw [hsp]
      exact h_dom.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg v) hbu_abs hs.le) (by positivity))
  have h_poly_int : (∫ u in (-1 : ℝ)..1,
      (∑ k ∈ Finset.range (l + 1),
        (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k) * K u) = fX x := by
    have h_dist : (fun u : ℝ ↦ (∑ k ∈ Finset.range (l + 1),
        (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k) * K u) =
        fun u : ℝ ↦ ∑ k ∈ Finset.range (l + 1),
          ((iteratedDeriv k H 0 / (k.factorial : ℝ)) * b ^ k) * (u ^ k * K u) := by
      ext u; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
    rw [h_dist, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_finset_sum_Ioc _ _ fun k _ ↦
        ((((integrable_kernel_of_assumptionA hA).integrableOn.mul_continuousOn
          (continuous_pow k).continuousOn isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self).congr_fun (fun u _ ↦ by ring) measurableSet_Ioc).const_mul _]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · simp [H, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hA.hK_int_one]
    · intro k hk
      have hk_mem : k + 1 ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        hA.hK_moments (k + 1) hk_mem, mul_zero]
  have hH_cont : ContinuousOn (fun u : ℝ ↦ H (b * u)) (Set.uIcc (-1) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      ((hfX_smooth.continuousOn).comp (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn)
        fun u hu ↦ ?_)
    have he1 : r⁻¹ ≤ Real.exp (-(b * u)) :=
      (by rw [Real.exp_neg, Real.exp_log (by positivity)] : r⁻¹ = Real.exp (-Real.log r)) ▸
        Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
    have he2 : Real.exp (-(b * u)) ≤ r :=
      (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])).trans_eq (Real.exp_log (by positivity))
    exact ⟨by nlinarith, by nlinarith⟩
  have hP_cont : Continuous fun u : ℝ ↦ ∑ k ∈ Finset.range (l + 1),
      (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k := by fun_prop
  have h_diff_int : (∫ u in (-1 : ℝ)..1, H (b * u) * K u) - fX x =
      ∫ u in (-1 : ℝ)..1,
        (H (b * u) - ∑ k ∈ Finset.range (l + 1),
          (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k) * K u := by
    rw [← h_poly_int, ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun u _ ↦ by ring
    · have h_eq : (fun u ↦ H (b * u) * K u) = fun u ↦ K u * H (b * u) := by ext u; ring
      rw [h_eq]; exact ((integrable_kernel_of_assumptionA hA).intervalIntegrable).mul_continuousOn
        hH_cont
    · have h_eq : (fun u ↦ (∑ k ∈ Finset.range (l + 1),
          (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k) * K u) =
          fun u ↦ K u * ∑ k ∈ Finset.range (l + 1),
            (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k := by ext u; ring
      rw [h_eq]
      exact ((integrable_kernel_of_assumptionA hA).intervalIntegrable).mul_continuousOn
        hP_cont.continuousOn
  have h_neg_b : (∫ u in (-1 : ℝ)..1, Real.exp (-b * u) * fX (x * Real.exp (-b * u)) * K u) =
      ∫ u in (-1 : ℝ)..1, H (b * u) * K u :=
    intervalIntegral.integral_congr fun u _ ↦ by simp [H, neg_mul]
  rw [h_neg_b, h_diff_int]
  have h_ae_Ioc : ∀ᵐ u ∂volume, u ∈ Set.Ioc (-1 : ℝ) 1 →
      |(H (b * u) - ∑ k ∈ Finset.range (l + 1),
        (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k) * K u| ≤
      ((C_H / (l.factorial : ℝ)) * b ^ s) * |K u| := by
    have hne : ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
    filter_upwards [hne] with u hne_u hu
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h_rem_bound u
      ⟨lt_of_le_of_ne (le_of_lt hu.1) (fun h ↦ hne_u (Or.inl h.symm)),
        lt_of_le_of_ne hu.2 (fun h ↦ hne_u (Or.inr h))⟩) (abs_nonneg _)
  calc |∫ u in (-1 : ℝ)..1,
        (H (b * u) - ∑ k ∈ Finset.range (l + 1),
          (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k) * K u|
      ≤ ∫ u in (-1 : ℝ)..1,
          |(H (b * u) - ∑ k ∈ Finset.range (l + 1),
            (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k) * K u| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)
    _ ≤ ∫ u in (-1 : ℝ)..1, ((C_H / (l.factorial : ℝ)) * b ^ s) * |K u| := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        refine setIntegral_mono_ae_restrict ?_ ?_
          ((ae_restrict_iff' measurableSet_Ioc).mpr h_ae_Ioc)
        · have h_diff_cont : ContinuousOn (fun u : ℝ ↦
              |H (b * u) - ∑ k ∈ Finset.range (l + 1),
                (iteratedDeriv k H 0 / (k.factorial : ℝ)) * (b * u) ^ k|)
              (Set.Icc (-1) 1) := by
            rw [← Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            exact (hH_cont.sub hP_cont.continuousOn).norm
          exact (((integrable_kernel_of_assumptionA hA).norm.integrableOn.mul_continuousOn
            h_diff_cont isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun
            (fun u _ ↦ by dsimp only; rw [abs_mul, Real.norm_eq_abs]; ring) measurableSet_Ioc
        · exact (integrable_kernel_of_assumptionA hA).integrableOn.abs.const_mul _
    _ = ((C_H / (l.factorial : ℝ)) * K_L1) * b ^ s := by
        rw [intervalIntegral.integral_const_mul]; dsimp only [K_L1]; ring
    _ ≤ C_bias * b ^ s := by
        have hC_le : (C_H / (l.factorial : ℝ)) * K_L1 ≤ C_bias := by
          dsimp only [C_bias]; nlinarith [show 0 ≤ C_H / (l.factorial : ℝ) by positivity]
        exact mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hb.le s)

end BiasBound

end Papers.arxiv_2403_13410
