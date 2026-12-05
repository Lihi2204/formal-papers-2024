module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.FourierSlices2D
public import Papers.arxiv_2403_09584.OscillatoryIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_09584.OscillatoryZeroBounds

/-!
# 2D Iterated and Improper Fourier Transforms (`\label{normal1}`, `\label{quasinormal1}`)

Formalization of Lemmas `normal1` (`\label{normal1}`) and `quasinormal1` (`\label{quasinormal1}`)
from Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`),
proved under standard Lean axioms:

* Bochner integrability of the iterated slice transforms `fourierSliceX2 f k₁ · * oscKernel k₂ ·`
  and `fourierSliceY2 f · k₂ * oscKernel k₁ ·`,
* Equality `fourier2D_X f k₁ k₂ = fourier2D_Y f k₁ k₂`, and
* Joint convergence of symmetric rectangle integrals `∫_{-m}^m ∫_{-n}^n f(x, y) e^{-i k_1 x}
  e^{-i k_2 y}\,dx\,dy` via uniform tail integration by parts and the Moore–Osgood theorem.

## Main declarations

* `Papers.«arxiv-2403.09584».fourier2D_eq_of_isNormal2D`: Lemma `normal1`.
* `Papers.«arxiv-2403.09584».fourier2D_eq_of_isQuasiNormal2D`,
  `Papers.«arxiv-2403.09584».fourier2D_eq_of_isQuasiSplitNormal2D`: Lemma `quasinormal1`.

## Source correspondence

* `\label{normal1}`: `fourier2D_eq_of_isNormal2D`.
* `\label{quasinormal1}`: `fourier2D_eq_of_isQuasiNormal2D`, `fourier2D_eq_of_isQuasiSplitNormal2D`.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Reusable Integrability and Fubini Helpers -/

/-- Full-line integrability of `(x ^ 2 + c ^ 2)⁻¹` for `c > 0`. -/
lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + c ^ 2)⁻¹) := by
  let a : ℝ := min 1 (c ^ 2)
  have ha : 0 < a := lt_min zero_lt_one (sq_pos_of_pos hc)
  have hcont : Continuous (fun x : ℝ ↦ (x ^ 2 + c ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
  refine (Integrable.const_mul integrable_inv_one_add_sq a⁻¹).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hden : a * (1 + x ^ 2) ≤ x ^ 2 + c ^ 2 := by
    linarith [min_le_right 1 (c ^ 2), mul_le_of_le_one_left (sq_nonneg x) (min_le_left 1 (c ^ 2))]
  rw [Real.norm_of_nonneg (by positivity)]
  exact (inv_anti₀ (by positivity) hden).trans_eq (mul_inv a (1 + x ^ 2))

/-- Upper-tail integrability of `(x ^ 2)⁻¹` on `(n, ∞)` for `n > 0`. -/
lemma integrableOn_Ioi_inv_sq {n : ℝ} (hn : 0 < n) :
    IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Ioi n) := by
  have hderiv : ∀ x ∈ Ici n, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x := fun x hx ↦ by
    have hd := (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le hn hx))).neg
    rwa [show -(-(x ^ 2)⁻¹) = (x ^ 2)⁻¹ from neg_neg _] at hd
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ by positivity)
    (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg)

/-- Lower-tail integrability of `(x ^ 2)⁻¹` on `(-∞, -n]` for `n > 0`. -/
lemma integrableOn_Iic_inv_sq {n : ℝ} (hn : 0 < n) :
    IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Iic (-n)) := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iic (-n) = Ici n := by ext x; simp
  have hfun : (fun x : ℝ ↦ (x ^ 2)⁻¹) ∘ (Neg.neg : ℝ → ℝ) = fun x : ℝ ↦ (x ^ 2)⁻¹ :=
    funext fun x ↦ by simp
  have h1 : IntegrableOn ((fun x : ℝ ↦ (x ^ 2)⁻¹) ∘ (Neg.neg : ℝ → ℝ))
      ((Neg.neg : ℝ → ℝ) ⁻¹' Iic (-n)) := by
    rw [hpre, hfun]; exact (integrableOn_Ioi_inv_sq hn).congr_set_ae Ioi_ae_eq_Ici.symm
  exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h1

/-- Swap order of finite interval integrals for a jointly continuous complex integrand. -/
lemma intervalIntegral_swap_of_continuous {g : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) (a b c d : ℝ) :
    ∫ y in a..b, ∫ x in c..d, g x y = ∫ x in c..d, ∫ y in a..b, g x y := by
  have aux : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      ∫ y in a..b, ∫ x in c..d, g x y = ∫ x in c..d, ∫ y in a..b, g x y :=
    fun a b c d hab hcd ↦ by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
      simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
      refine MeasureTheory.integral_integral_swap ?_
      rw [Measure.prod_restrict]
      exact ((hg.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact aux a b c d hab hcd
  · simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg]
    rw [aux a b d c hab hdc]
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
    rw [aux b a c d hba hcd]
  · rw [intervalIntegral.integral_symm b a]
    simp_rw [intervalIntegral.integral_symm d c, intervalIntegral.integral_neg,
      intervalIntegral.integral_symm b a]
    rw [aux b a d c hba hdc]; simp

private lemma continuous_intervalIntegral_vec2 {f : Euclid2 → ℝ}
    (hf : Continuous f) (k₁ a b : ℝ) :
    Continuous (fun y : ℝ ↦ ∫ x in a..b, (f (vec2 x y) : ℂ) * oscKernel k₁ x) := by
  have aux : ∀ u v : ℝ, u ≤ v →
      Continuous (fun y : ℝ ↦ ∫ x in u..v, (f (vec2 x y) : ℂ) * oscKernel k₁ x) := by
    intro u v huv; simp_rw [intervalIntegral.integral_of_le huv]
    rw [continuous_iff_continuousAt]; intro y₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc u v ×ˢ Icc (y₀ - 1) (y₀ + 1))).exists_bound_of_continuousOn
      ((Complex.continuous_ofReal.comp (hf.comp continuous_vec2_prod)).mul
        ((continuous_oscKernel k₁).comp continuous_fst)).continuousOn
    exact (continuousOn_of_dominated (bound := fun _ : ℝ ↦ max M 0)
      (fun y _ ↦ (((Complex.continuous_ofReal.comp (hf.comp (contDiff_vec2_left y).continuous)).mul
        (continuous_oscKernel k₁)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable)
      (fun y hy ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (hM (x, y) ⟨Ioc_subset_Icc_self hx, hy⟩).trans (le_max_left M 0))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun x ↦ ((Complex.continuous_ofReal.comp
        (hf.comp (continuous_vec2_prod.comp (continuous_const.prodMk continuous_id)))).mul
        continuous_const).continuousOn)).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  rcases le_total a b with hab | hba
  · exact aux a b hab
  · simp_rw [intervalIntegral.integral_symm b a]; exact (aux b a hba).neg

private lemma continuous_setIntegral_tail {h : Euclid2 → ℝ} (hh_cont : Continuous h)
    (hh_md : IsModerateDecrease2D ∅ h) (s : Set ℝ) (k₁ : ℝ) :
    Continuous (fun y : ℝ ↦ ∫ x in s, ((h (vec2 x y) : ℝ) : ℂ) * oscKernel k₁ x) := by
  rw [continuous_iff_continuousAt]; intro y₀
  obtain ⟨M, _, hM⟩ := slice_bound_of_moderate2D hh_cont hh_md (|y₀| + 1)
  exact (continuousOn_of_dominated (bound := fun x ↦ M * (1 + x ^ 2)⁻¹)
    (fun y _ ↦ ((Complex.continuous_ofReal.comp
      (hh_cont.comp (contDiff_vec2_left y).continuous)).mul
      (continuous_oscKernel k₁)).aestronglyMeasurable)
    (fun y hy ↦ Filter.Eventually.of_forall fun x ↦ by
      simpa [norm_oscKernel, Real.norm_eq_abs] using hM y hy x)
    (Integrable.const_mul integrable_inv_one_add_sq M).integrableOn
    (Filter.Eventually.of_forall fun x ↦ ((Complex.continuous_ofReal.comp
      (hh_cont.comp (continuous_vec2_prod.comp (continuous_const.prodMk continuous_id)))).mul
      continuous_const).continuousOn)).continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le y₀]) (by linarith [le_abs_self y₀]))

private lemma tendsto_iterated_y_of_decay {f : Euclid2 → ℝ} {k₁ k₂ n : ℝ}
    (hk₂ : k₂ ≠ 0) (hf_smooth : ContDiff ℝ ∞ f) (hf_vmd : IsVeryModerateDecrease2D ∅ f)
    (hfy_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e21)) :
    Tendsto (fun m : ℝ ↦ ∫ y in (-m)..m,
        (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)
      atTop (𝓝 (∫ x in (-n)..n, fourierSliceY2 f x k₂ * oscKernel k₁ x)) := by
  have hg_cont : Continuous (Function.uncurry fun x y : ℝ ↦
      (f (vec2 x y) : ℂ) * oscKernel k₁ x * oscKernel k₂ y) :=
    ((Complex.continuous_ofReal.comp (hf_smooth.continuous.comp continuous_vec2_prod)).mul
      ((continuous_oscKernel k₁).comp continuous_fst)).mul
      ((continuous_oscKernel k₂).comp continuous_snd)
  have hswap : ∀ m : ℝ,
      ∫ y in (-m)..m, (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y =
      ∫ x in (-n)..n, (∫ y in (-m)..m, (f (vec2 x y) : ℂ) * oscKernel k₂ y) * oscKernel k₁ x :=
    fun m ↦ by
      rw [intervalIntegral.integral_congr fun y _ ↦ (intervalIntegral.integral_mul_const _ _).symm,
        intervalIntegral_swap_of_continuous hg_cont (-m) m (-n) n]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
  simp_rw [hswap]
  have aux : ∀ u v : ℝ, u ≤ v → Tendsto (fun m : ℝ ↦ ∫ x in Ioc u v,
      (∫ y in (-m)..m, (f (vec2 x y) : ℂ) * oscKernel k₂ y) * oscKernel k₁ x)
      atTop (𝓝 (∫ x in Ioc u v, fourierSliceY2 f x k₂ * oscKernel k₁ x)) := by
    intro u v _
    have ⟨Cf, _, hvf⟩ := hf_vmd
    have hW : ∀ p, swap2 p ∈ (∅ : Set Euclid2) ↔ p ∈ (∅ : Set Euclid2) := fun _ ↦ Iff.rfl
    have hf_sm : ContDiffOn ℝ ∞ f ∅ᶜ := by rw [compl_empty]; exact hf_smooth.contDiffOn
    have hswap_cont : Continuous (fun p ↦ fderiv ℝ (f ∘ swap2) p e20) :=
      (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp
        ((hf_smooth.comp swap2.toContinuousLinearEquiv.contDiff).continuous_fderiv (by simp))
    obtain ⟨M, hM0, hM⟩ := slice_bound_of_moderate2D hswap_cont
      (isModerateDecrease2D_comp_swap2_e20 isClosed_empty hf_sm hW hfy_md) (max |u| |v|)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 / |k₂|) * (2 * Cf + M * Real.pi)) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (Filter.Eventually.of_forall fun x ↦ ?_)
    · refine Filter.Eventually.of_forall fun m ↦ ?_
      have hcomp : ∀ x : ℝ, (∫ y in (-m)..m, (f (vec2 x y) : ℂ) * oscKernel k₂ y) =
          ∫ y in (-m)..m, ((f ∘ swap2) (vec2 y x) : ℂ) * oscKernel k₂ y :=
        fun x ↦ intervalIntegral.integral_congr fun y _ ↦ by simp [swap2_vec2]
      have hcf : Continuous (fun x ↦
          (∫ y in (-m)..m, (f (vec2 x y) : ℂ) * oscKernel k₂ y) * oscKernel k₁ x) := by
        simp_rw [hcomp]
        exact (continuous_intervalIntegral_vec2
          (hf_smooth.continuous.comp swap2.continuous) k₂ (-m) m).mul (continuous_oscKernel k₁)
      exact (hcf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with m hm
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_mem : x ∈ Icc (-max |u| |v|) (max |u| |v|) :=
        abs_le.mp (abs_le.mpr ⟨by linarith [hx.1, neg_abs_le u, le_max_left |u| |v|],
          by linarith [hx.2, le_abs_self v, le_max_right |u| |v|]⟩)
      have hfy_cont : Continuous (sliceX2 (fun p ↦ fderiv ℝ f p e21) x) :=
        ((ContinuousLinearMap.apply ℝ ℝ e21).continuous.comp
          (hf_smooth.continuous_fderiv (by simp))).comp (contDiff_vec2_right x).continuous
      have hibp := integral_oscKernel_ibp (g := fun y ↦ f (vec2 x y))
        (g' := fun y ↦ fderiv ℝ f (vec2 x y) e21) hk₂ (by linarith : -m ≤ m)
        (fun y _ ↦ (hf_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
          (hasDerivAt_vec2_right x y)) hfy_cont.continuousOn
      have hb_pos : |f (vec2 x m)| ≤ Cf :=
        (hvf (vec2 x m) (by simp) ((by linarith : 1 < m).trans_le
          ((le_abs_self m).trans (abs_snd_le_norm_vec2 x m)))).trans
          (div_le_self (by positivity) ((by linarith : 1 < m).trans_le
            ((le_abs_self m).trans (abs_snd_le_norm_vec2 x m))).le)
      have hb_neg : |f (vec2 x (-m))| ≤ Cf := by
        have hm1 : 1 < ‖vec2 x (-m)‖ := by
          have : 1 < |-m| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
          exact this.trans_le (abs_snd_le_norm_vec2 x (-m))
        exact (hvf (vec2 x (-m)) (by simp) hm1).trans (div_le_self (by positivity) hm1.le)
      have hdy : ‖∫ y in (-m)..m, ((fderiv ℝ f (vec2 x y) e21 : ℝ) : ℂ) * oscKernel k₂ y‖ ≤
          M * Real.pi := by
        have hle_y : ∀ y : ℝ,
            ‖((fderiv ℝ f (vec2 x y) e21 : ℝ) : ℂ) * oscKernel k₂ y‖ ≤ M * (1 + y ^ 2)⁻¹ :=
          fun y ↦ by
            have hfx := hM x hx_mem y
            rw [@fderiv_comp_swap2_e20 f ∅ isClosed_empty hf_sm (vec2 y x) (by simp), swap2_vec2]
              at hfx
            simpa [norm_oscKernel, Real.norm_eq_abs] using hfx
        calc ‖∫ y in (-m)..m, ((fderiv ℝ f (vec2 x y) e21 : ℝ) : ℂ) * oscKernel k₂ y‖
            ≤ ∫ y in (-m)..m, ‖((fderiv ℝ f (vec2 x y) e21 : ℝ) : ℂ) * oscKernel k₂ y‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ y in (-m)..m, M * (1 + y ^ 2)⁻¹ := intervalIntegral.integral_mono_on (by linarith)
              (((Complex.continuous_ofReal.comp hfy_cont).mul
                (continuous_oscKernel k₂)).intervalIntegrable (-m) m).norm
              (Integrable.const_mul integrable_inv_one_add_sq M).intervalIntegrable
              (fun y _ ↦ hle_y y)
          _ = ∫ y in Ioc (-m) m, M * (1 + y ^ 2)⁻¹ := intervalIntegral.integral_of_le (by linarith)
          _ ≤ ∫ y : ℝ, M * (1 + y ^ 2)⁻¹ := setIntegral_le_integral
              (Integrable.const_mul integrable_inv_one_add_sq M)
              (Filter.Eventually.of_forall fun y ↦ by positivity)
          _ = M * ∫ y : ℝ, (y ^ 2 + 1 ^ 2)⁻¹ := by
              rw [integral_const_mul]; exact congrArg (M * ·) (integral_congr_ae
                (Filter.Eventually.of_forall fun y ↦ by ring))
          _ ≤ M * (Real.pi / 1) :=
              mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le zero_lt_one) hM0.le
          _ = M * Real.pi := by simp
      rw [norm_mul, norm_oscKernel, mul_one, hibp]
      have hk2_nn : 0 ≤ 1 / |k₂| := by positivity
      have hbd1 : ‖(Complex.I / (k₂ : ℂ)) * ((f (vec2 x m) : ℂ) * oscKernel k₂ m -
          (f (vec2 x (-m)) : ℂ) * oscKernel k₂ (-m))‖ ≤ (1 / |k₂|) * (2 * Cf) := by
        rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (by simpa [norm_oscKernel] using (add_le_add hb_pos hb_neg).trans_eq (by ring))) hk2_nn
      have hbd2 : ‖(Complex.I / (k₂ : ℂ)) * ∫ y in (-m)..m,
          ((fderiv ℝ f (vec2 x y) e21 : ℝ) : ℂ) * oscKernel k₂ y‖ ≤
          (1 / |k₂|) * (M * Real.pi) := by
        rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hdy hk2_nn
      exact ((norm_sub_le _ _).trans (add_le_add hbd1 hbd2)).trans_eq (by ring)
    · exact (tendsto_fourierSliceY2_of_decay hk₂ hf_smooth hf_vmd hfy_md).2.mul_const _
  rcases le_total (-n) n with hn | hn
  · simp_rw [intervalIntegral.integral_of_le hn]; exact aux (-n) n hn
  · simp_rw [intervalIntegral.integral_symm n (-n), intervalIntegral.integral_of_le hn]
    exact (aux n (-n) hn).neg

private lemma fourier2D_eq_of_unif_tail {f : Euclid2 → ℝ} {k₁ k₂ : ℝ}
    (hk₂ : k₂ ≠ 0) (hf_sm : ContDiff ℝ ∞ f) (hf_vmd : IsVeryModerateDecrease2D ∅ f)
    (hfx_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e20))
    (hfy_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e21))
    (hmdX : IsModerateDecrease1DC (fourierSliceX2 f k₁))
    (hmdY : IsModerateDecrease1DC (fun x ↦ fourierSliceY2 f x k₂))
    (hunif : ∀ ε > 0, ∃ N ≥ (0 : ℝ), ∀ n ≥ N, ∀ m ≥ (0 : ℝ),
      ‖(∫ y in (-m)..m, (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) -
        (∫ y in (-m)..m, fourierSliceX2 f k₁ y * oscKernel k₂ y)‖ < ε) :
    Integrable (fun y ↦ fourierSliceX2 f k₁ y * oscKernel k₂ y) ∧
    Integrable (fun x ↦ fourierSliceY2 f x k₂ * oscKernel k₁ x) ∧
    fourier2D_X f k₁ k₂ = fourier2D_Y f k₁ k₂ ∧
    Tendsto (fun p : ℝ × ℝ ↦ ∫ y in (-p.1)..p.1,
      (∫ x in (-p.2)..p.2, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)
      (atTop ×ˢ atTop) (𝓝 (fourier2D_X f k₁ k₂)) := by
  have hintX := integrable_mul_oscKernel_of_continuous_isModerateDecrease1DC
    (continuous_fourierSliceX2_of_decay hf_sm hfx_md) hmdX k₂
  have hintY := integrable_mul_oscKernel_of_continuous_isModerateDecrease1DC
    (continuous_fourierSliceY2_of_decay hf_sm hfy_md) hmdY k₁
  let s : ℝ → ℝ → ℂ := fun n m ↦
    ∫ y in (-m)..m, (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y
  let a : ℝ → ℂ := fun m ↦ ∫ y in (-m)..m, fourierSliceX2 f k₁ y * oscKernel k₂ y
  have hunif_all : ∀ ε > 0, ∃ N : ℝ, ∀ n ≥ N, ∀ m : ℝ, ‖s n m - a m‖ < ε := by
    intro ε hε; obtain ⟨N, _, hN⟩ := hunif ε hε; refine ⟨N, fun n hn m ↦ ?_⟩
    rcases le_total 0 m with hm | hm
    · exact hN n hn m hm
    · have hs_neg : s n m = -s n (-m) := by
        simp only [s]; rw [intervalIntegral.integral_symm m (-m), neg_neg]
      have ha_neg : a m = -a (-m) := by
        simp only [a]; rw [intervalIntegral.integral_symm m (-m), neg_neg]
      rw [hs_neg, ha_neg, show -s n (-m) - -a (-m) = -(s n (-m) - a (-m)) by ring, norm_neg]
      exact hN n hn (-m) (neg_nonneg.mpr hm)
  obtain ⟨hb_to_X, hs_to_X⟩ := tendsto_prod_of_tendsto_uniformly hunif_all
    (fun _ ↦ tendsto_iterated_y_of_decay hk₂ hf_sm hf_vmd hfy_md)
    (intervalIntegral_tendsto_integral hintX tendsto_neg_atTop_atBot tendsto_id)
  exact ⟨hintX, hintY, tendsto_nhds_unique hb_to_X
    (intervalIntegral_tendsto_integral hintY tendsto_neg_atTop_atBot tendsto_id),
    hs_to_X.comp (tendsto_snd.prodMk tendsto_fst)⟩

private lemma fourier2D_tail_norm_le {f : Euclid2 → ℝ} {k₁ k₂ n m : ℝ}
    (hk₁ : k₁ ≠ 0) (hf_sm : ContDiff ℝ ∞ f) (hf_vmd : IsVeryModerateDecrease2D ∅ f)
    (hfx_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e20)) (hm : 0 ≤ m) :
    ‖(∫ y in (-m)..m, (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) -
      (∫ y in (-m)..m, fourierSliceX2 f k₁ y * oscKernel k₂ y)‖ ≤
      (1 / |k₁|) * ‖∫ y in (-m)..m, (f (vec2 n y) : ℂ) * oscKernel k₂ y‖ +
      (1 / |k₁|) * ‖∫ y in (-m)..m, (f (vec2 (-n) y) : ℂ) * oscKernel k₂ y‖ +
      (1 / |k₁|) * (∫ y in (-m)..m,
        ‖∫ x in Ioi n, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖) +
      (1 / |k₁|) * (∫ y in (-m)..m,
        ‖∫ x in Iic (-n), ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖) := by
  have hfx_cont : Continuous (fun p ↦ fderiv ℝ f p e20) :=
    (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp (hf_sm.continuous_fderiv (by simp))
  have hpt_eq : ∀ y : ℝ,
      (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) - fourierSliceX2 f k₁ y =
        (Complex.I / (k₁ : ℂ)) * oscKernel k₁ n * (f (vec2 n y) : ℂ) -
        (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-n) * (f (vec2 (-n) y) : ℂ) +
        (Complex.I / (k₁ : ℂ)) * (∫ x in Ioi n,
          ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) +
        (Complex.I / (k₁ : ℂ)) * (∫ x in Iic (-n),
          ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) := fun y ↦ by
    let g : ℝ → ℝ := sliceY2 f y; let g' : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ f p e20) y
    have hg : ∀ x : ℝ, HasDerivAt g (g' x) x :=
      fun x ↦ hasDerivAt_sliceY2 isClosed_empty hf_sm.contDiffOn (by simp)
    have hg'_cont : Continuous g' := hfx_cont.comp (contDiff_vec2_left y).continuous
    have hg'_int : Integrable g' := integrable_sliceY2_of_moderate hfx_cont hfx_md y
    obtain ⟨htop, hbot⟩ := tendsto_sliceY2_zero_of_vmd hf_vmd y
    have hc : Continuous (fun x ↦ (g x : ℂ) * oscKernel k₁ x) :=
      (Complex.continuous_ofReal.comp
        (hf_sm.continuous.comp (contDiff_vec2_left y).continuous)).mul
        (continuous_oscKernel k₁)
    have hmid : Tendsto (fun _ : ℝ ↦ ∫ x in (-n)..n, (g x : ℂ) * oscKernel k₁ x) atTop
        (𝓝 (∫ x in (-n)..n, (g x : ℂ) * oscKernel k₁ x)) := tendsto_const_nhds
    have hR := (((tendsto_integral_oscKernel_ibp_Iic hk₁ (n := n) (fun x _ ↦ hg x)
        hg'_cont.continuousOn hg'_int.integrableOn hbot).add hmid).add
      (tendsto_integral_oscKernel_ibp_Ioi hk₁ (n := n) (fun x _ ↦ hg x)
        hg'_cont.continuousOn hg'_int.integrableOn htop)).congr'
      (by filter_upwards [eventually_ge_atTop n] with r _
          rw [intervalIntegral.integral_add_adjacent_intervals
              (hc.intervalIntegrable (-r) (-n)) (hc.intervalIntegrable (-n) n),
            intervalIntegral.integral_add_adjacent_intervals
              (hc.intervalIntegrable (-r) n) (hc.intervalIntegrable n r)])
    have heq_f :=
      tendsto_nhds_unique (tendsto_fourierSliceX2_of_decay hk₁ hf_sm hf_vmd hfx_md).2 hR
    dsimp only [g, g', sliceY2_def] at heq_f; rw [heq_f]; ring
  have hci1 : Continuous (fun y ↦
      (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) :=
    (continuous_intervalIntegral_vec2 hf_sm.continuous k₁ (-n) n).mul (continuous_oscKernel k₂)
  have hci2 : Continuous (fun y ↦ fourierSliceX2 f k₁ y * oscKernel k₂ y) :=
    (continuous_fourierSliceX2_of_decay (k₁ := k₁) hf_sm hfx_md).mul (continuous_oscKernel k₂)
  have hci_p : Continuous (fun y ↦ (f (vec2 n y) : ℂ) * oscKernel k₂ y) :=
    (Complex.continuous_ofReal.comp (hf_sm.continuous.comp (contDiff_vec2_right n).continuous)).mul
      (continuous_oscKernel k₂)
  have hci_m : Continuous (fun y ↦ (f (vec2 (-n) y) : ℂ) * oscKernel k₂ y) :=
    (Complex.continuous_ofReal.comp (hf_sm.continuous.comp
      (contDiff_vec2_right (-n)).continuous)).mul (continuous_oscKernel k₂)
  have hci_ioi : Continuous (fun y ↦
      (∫ x in Ioi n, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) :=
    (continuous_setIntegral_tail hfx_cont hfx_md (Ioi n) k₁).mul (continuous_oscKernel k₂)
  have hci_iic : Continuous (fun y ↦
      (∫ x in Iic (-n), ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) :=
    (continuous_setIntegral_tail hfx_cont hfx_md (Iic (-n)) k₁).mul (continuous_oscKernel k₂)
  have hdiff : (∫ y in (-m)..m,
        (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) -
      (∫ y in (-m)..m, fourierSliceX2 f k₁ y * oscKernel k₂ y) =
      (Complex.I / (k₁ : ℂ)) * oscKernel k₁ n *
        (∫ y in (-m)..m, (f (vec2 n y) : ℂ) * oscKernel k₂ y) -
      (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-n) *
        (∫ y in (-m)..m, (f (vec2 (-n) y) : ℂ) * oscKernel k₂ y) +
      (Complex.I / (k₁ : ℂ)) * (∫ y in (-m)..m, (∫ x in Ioi n,
          ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) +
      (Complex.I / (k₁ : ℂ)) * (∫ y in (-m)..m, (∫ x in Iic (-n),
          ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) := by
    rw [← intervalIntegral.integral_sub (hci1.intervalIntegrable (-m) m)
      (hci2.intervalIntegrable (-m) m)]
    have hfun : (fun y : ℝ ↦
        (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y -
          fourierSliceX2 f k₁ y * oscKernel k₂ y) =
        fun y : ℝ ↦
          (((Complex.I / (k₁ : ℂ)) * oscKernel k₁ n * ((f (vec2 n y) : ℂ) * oscKernel k₂ y) -
          (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-n) * ((f (vec2 (-n) y) : ℂ) * oscKernel k₂ y)) +
          (Complex.I / (k₁ : ℂ)) * ((∫ x in Ioi n,
            ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)) +
          (Complex.I / (k₁ : ℂ)) * ((∫ x in Iic (-n),
            ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) := by
      ext y; have hy := congr_arg (· * oscKernel k₂ y) (hpt_eq y)
      calc _ = ((∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) -
            fourierSliceX2 f k₁ y) * oscKernel k₂ y := by ring
        _ = _ := by rw [hy]; ring
    let c_p : ℂ := (Complex.I / (k₁ : ℂ)) * oscKernel k₁ n
    let c_m : ℂ := (Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-n)
    let c_i : ℂ := Complex.I / (k₁ : ℂ)
    have hc12 : Continuous (fun y ↦
        c_p * ((f (vec2 n y) : ℂ) * oscKernel k₂ y) -
        c_m * ((f (vec2 (-n) y) : ℂ) * oscKernel k₂ y)) :=
      (hci_p.const_mul c_p).sub (hci_m.const_mul c_m)
    have hc123 : Continuous (fun y ↦
        (c_p * ((f (vec2 n y) : ℂ) * oscKernel k₂ y) -
          c_m * ((f (vec2 (-n) y) : ℂ) * oscKernel k₂ y)) +
        c_i * ((∫ x in Ioi n,
          ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)) :=
      hc12.add (hci_ioi.const_mul c_i)
    rw [hfun,
      intervalIntegral.integral_add (hc123.intervalIntegrable (-m) m)
        ((hci_iic.const_mul c_i).intervalIntegrable (-m) m),
      intervalIntegral.integral_add (hc12.intervalIntegrable (-m) m)
        ((hci_ioi.const_mul c_i).intervalIntegrable (-m) m),
      intervalIntegral.integral_sub ((hci_p.const_mul c_p).intervalIntegrable (-m) m)
        ((hci_m.const_mul c_m).intervalIntegrable (-m) m),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hdiff]
  have hn_c : ‖(Complex.I / (k₁ : ℂ)) * oscKernel k₁ n‖ = 1 / |k₁| := by
    simp [Complex.norm_I, Complex.norm_real, norm_oscKernel]
  have hmn_c : ‖(Complex.I / (k₁ : ℂ)) * oscKernel k₁ (-n)‖ = 1 / |k₁| := by
    simp [Complex.norm_I, Complex.norm_real, norm_oscKernel]
  have hk1_c : ‖Complex.I / (k₁ : ℂ)‖ = 1 / |k₁| := by simp [Complex.norm_I, Complex.norm_real]
  have hioi_le : ‖∫ y in (-m)..m, (∫ x in Ioi n,
        ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y‖ ≤
      ∫ y in (-m)..m, ‖∫ x in Ioi n, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
      (intervalIntegral.integral_congr fun y _ ↦ by simp [norm_oscKernel])
  have hiic_le : ‖∫ y in (-m)..m, (∫ x in Iic (-n),
        ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y‖ ≤
      ∫ y in (-m)..m, ‖∫ x in Iic (-n), ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
      (intervalIntegral.integral_congr fun y _ ↦ by simp [norm_oscKernel])
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans ?_
  simp only [norm_mul, hn_c, hmn_c, hk1_c]
  have hk1 : 0 ≤ 1 / |k₁| := by positivity
  exact add_le_add (add_le_add (add_le_add le_rfl le_rfl)
    (mul_le_mul_of_nonneg_left hioi_le hk1)) (mul_le_mul_of_nonneg_left hiic_le hk1)

private lemma intervalIntegral_indicator_inv_sq_bound {R₀ c A₂ n m : ℝ}
    (hR₀ : 0 < R₀) (hc : 0 ≤ c) (hA₂ : 0 ≤ A₂) (hn : 0 < n) (hm : 0 ≤ m) :
    ∫ y in (-m)..m, ((Icc (-R₀) R₀).indicator (fun _ ↦ c) y + A₂ * (y ^ 2 + n ^ 2)⁻¹) ≤
      (2 * R₀) * c + A₂ * (Real.pi / n) := by
  have hG1 : Integrable ((Icc (-R₀) R₀).indicator (fun _ ↦ c)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hG2 : Integrable (fun y : ℝ ↦ A₂ * (y ^ 2 + n ^ 2)⁻¹) :=
    (integrable_inv_sq_add_sq hn).const_mul A₂
  have h1 : ∫ y : ℝ, (Icc (-R₀) R₀).indicator (fun _ ↦ c) y = (2 * R₀) * c := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
      max_eq_left (by linarith)]; ring
  have h2 : ∫ y : ℝ, A₂ * (y ^ 2 + n ^ 2)⁻¹ ≤ A₂ * (Real.pi / n) := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hn) hA₂
  calc ∫ y in (-m)..m, ((Icc (-R₀) R₀).indicator (fun _ ↦ c) y + A₂ * (y ^ 2 + n ^ 2)⁻¹)
      = ∫ y in Ioc (-m) m, _ := intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ y : ℝ, ((Icc (-R₀) R₀).indicator (fun _ ↦ c) y + A₂ * (y ^ 2 + n ^ 2)⁻¹) :=
        setIntegral_le_integral (hG1.add hG2) (Filter.Eventually.of_forall fun y ↦ add_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ hc) y) (mul_nonneg hA₂ (by positivity)))
    _ = (∫ y : ℝ, (Icc (-R₀) R₀).indicator (fun _ ↦ c) y) +
        (∫ y : ℝ, A₂ * (y ^ 2 + n ^ 2)⁻¹) := integral_add hG1 hG2
    _ ≤ (2 * R₀) * c + A₂ * (Real.pi / n) := add_le_add h1.le h2

private lemma integrableOn_sliceY2_fderiv_tails {g : Euclid2 → ℝ} {W : Set Euclid2}
    {R_W n y : ℝ} (hW_sub : W ⊆ Metric.closedBall 0 R_W) (hWc : IsClosed W)
    (hg_sm : ContDiffOn ℝ ∞ g Wᶜ)
    (hbx_md : IsModerateDecrease2D W (fun p ↦ fderiv ℝ g p e20)) (hn : max 1 R_W < n) :
    IntegrableOn (fun x ↦ fderiv ℝ g (vec2 x y) e20) (Ioi n) ∧
    IntegrableOn (fun x ↦ fderiv ℝ g (vec2 x y) e20) (Iic (-n)) := by
  obtain ⟨Cg, hCg, hbg⟩ := hbx_md
  have hn1 : 1 < n := (le_max_left 1 R_W).trans_lt hn
  have hn0 : 0 < n := zero_lt_one.trans hn1
  have hnRW : R_W < n := (le_max_right 1 R_W).trans_lt hn
  have hg_fx : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ g p e20) Wᶜ :=
    (hg_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hcompl : ∀ x : ℝ, n ≤ |x| → vec2 x y ∈ Wᶜ := fun x hx hxW ↦ by
    have h1 : ‖vec2 x y‖ ≤ R_W := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hxW
    linarith [hx.trans (abs_fst_le_norm_vec2 x y)]
  refine ⟨?_, ?_⟩
  · have hcont_ioi : ContinuousOn (fun x ↦ fderiv ℝ g (vec2 x y) e20) (Ioi n) :=
      (hg_fx.comp (contDiff_vec2_left y).contDiffOn
        (s := Ici n) (fun x (hx : n ≤ x) ↦ hcompl x (hx.trans (le_abs_self x)))).continuousOn.mono
        Ioi_subset_Ici_self
    refine (Integrable.const_mul (integrableOn_Ioi_inv_sq hn0) Cg).mono'
      (hcont_ioi.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hax : n ≤ |x| := hx.le.trans (le_abs_self x)
    have hx_pos : 0 < x := hn0.trans hx
    rw [Real.norm_eq_abs]
    exact (hbg (vec2 x y) (hcompl x hax)
      (hn1.trans_le (hax.trans (abs_fst_le_norm_vec2 x y)))).trans
      ((div_le_div_of_nonneg_left hCg.le (sq_pos_of_pos hx_pos)
        (by rw [norm_vec2_sq]; linarith [sq_nonneg y])).trans_eq (div_eq_mul_inv _ _))
  · have hcont_iic : ContinuousOn (fun x ↦ fderiv ℝ g (vec2 x y) e20) (Iic (-n)) :=
      (hg_fx.comp (contDiff_vec2_left y).contDiffOn (s := Iic (-n))
        (fun x (hx : x ≤ -n) ↦ hcompl x (by linarith [neg_le_abs x]))).continuousOn
    refine (Integrable.const_mul (integrableOn_Iic_inv_sq hn0) Cg).mono'
      (hcont_iic.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hax : n ≤ |x| := by linarith [neg_le_abs x, mem_Iic.mp hx]
    have hx_neg : x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr hn0)
    rw [Real.norm_eq_abs]
    exact (hbg (vec2 x y) (hcompl x hax)
      (hn1.trans_le (hax.trans (abs_fst_le_norm_vec2 x y)))).trans
      ((div_le_div_of_nonneg_left hCg.le (sq_pos_of_neg hx_neg)
        (by rw [norm_vec2_sq]; linarith [sq_nonneg y])).trans_eq (div_eq_mul_inv _ _))

/-! ### 2. Lemmas `normal1` and `quasinormal1` -/

private lemma fourier2D_tail_lt_eps {f : Euclid2 → ℝ} {k₁ k₂ n m ε D₁ D₂ K : ℝ}
    (hk₁ : k₁ ≠ 0) (hf_all : ContDiff ℝ ∞ f)
    (hf_vmd : IsVeryModerateDecrease2D ∅ f)
    (hfx_md : IsModerateDecrease2D ∅ (fun p ↦ fderiv ℝ f p e20))
    (hn0 : 0 < n) (hm : 0 ≤ m) (hε : 0 < ε)
    (h1 : ‖∫ y in (-m)..m, (f (vec2 n y) : ℂ) * oscKernel k₂ y‖ ≤ D₁ / n)
    (h2 : ‖∫ y in (-m)..m, (f (vec2 (-n) y) : ℂ) * oscKernel k₂ y‖ ≤ D₁ / n)
    (h3 : ∫ y in (-m)..m,
      ‖∫ x in Ioi n, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤ D₂ / n)
    (h4 : ∫ y in (-m)..m,
      ‖∫ x in Iic (-n), ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤ D₂ / n)
    (hK : (1 / |k₁|) * (D₁ / n) + (1 / |k₁|) * (D₁ / n) +
      (1 / |k₁|) * (D₂ / n) + (1 / |k₁|) * (D₂ / n) = K / n)
    (hn_gt : K / ε < n) :
    ‖(∫ y in (-m)..m, (∫ x in (-n)..n, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y) -
      (∫ y in (-m)..m, fourierSliceX2 f k₁ y * oscKernel k₂ y)‖ < ε := by
  have hk1 : 0 ≤ 1 / |k₁| := by positivity
  have hbd_sum := (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 hk1) (mul_le_mul_of_nonneg_left h2 hk1))
    (mul_le_mul_of_nonneg_left h3 hk1)) (mul_le_mul_of_nonneg_left h4 hk1)).trans_eq hK
  exact (fourier2D_tail_norm_le hk₁ hf_all hf_vmd hfx_md hm).trans hbd_sum
    |>.trans_lt ((div_lt_iff₀ hn0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hn_gt))

/-- Lemma `\label{normal1}`: for `IsNormal2D ∅ f` and `k₁ ≠ 0`, `k₂ ≠ 0`, both iterated integrals
converge absolutely (`Integrable`), agree (`fourier2D_X f k₁ k₂ = fourier2D_Y f k₁ k₂`), and equal
the joint limit over symmetric rectangles `[-p.2, p.2] × [-p.1, p.1]`. -/
theorem fourier2D_eq_of_isNormal2D {f : Euclid2 → ℝ} {k₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hf : IsNormal2D ∅ f) :
    Integrable (fun y ↦ fourierSliceX2 f k₁ y * oscKernel k₂ y) ∧
    Integrable (fun x ↦ fourierSliceY2 f x k₂ * oscKernel k₁ x) ∧
    fourier2D_X f k₁ k₂ = fourier2D_Y f k₁ k₂ ∧
    Tendsto (fun p : ℝ × ℝ ↦ ∫ y in (-p.1)..p.1,
      (∫ x in (-p.2)..p.2, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)
      (atTop ×ˢ atTop) (𝓝 (fourier2D_X f k₁ k₂)) := by
  have hmdX := isModerateDecrease1DC_fourierSliceX2_of_isNormal2D hk₁ hf
  have hmdY := isModerateDecrease1DC_fourierSliceY2_of_isNormal2D hk₂ hf
  rcases hf with ⟨_, _, hf_sm, _, _, hf_vmd, hfx_md, hfy_md, ⟨val, hzX, hzY⟩⟩
  have hf_all : ContDiff ℝ ∞ f := contDiff_of_contDiffOn_empty hf_sm
  have hfx_cont : Continuous (fun p ↦ fderiv ℝ f p e20) :=
    (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp (hf_all.continuous_fderiv (by simp))
  obtain ⟨Cf, hCf, hvf⟩ := hf_vmd; obtain ⟨Cx, hCx, hbx⟩ := hfx_md
  refine fourier2D_eq_of_unif_tail hk₂ hf_all ⟨Cf, hCf, hvf⟩ ⟨Cx, hCx, hbx⟩ hfy_md hmdX hmdY
    (fun ε hε ↦ ?_)
  let K : ℝ := (2 / |k₁|) * (((val + val + 1 : ℕ) : ℝ) * (4 * Real.pi * Cf / |k₂|)) +
    (2 / |k₁|) * (((val + val + 1 : ℕ) : ℝ) * (4 * Real.pi * Cx / |k₁|)) * Real.pi
  refine ⟨max 2 (K / ε + 1), by positivity, fun n hn m hm ↦ ?_⟩
  have hn1 : 1 < n := by linarith [(le_max_left 2 (K / ε + 1)).trans hn]
  have hn0 : 0 < n := by linarith
  have hbd : ∀ x : ℝ, n ≤ |x| → ‖∫ y in (-m)..m, (f (vec2 x y) : ℂ) * oscKernel k₂ y‖ ≤
      ((val + val + 1 : ℕ) : ℝ) * (4 * Real.pi * (Cf / n) / |k₂|) := fun x hx ↦
    norm_intervalIntegral_oscKernel_le_of_ncard_zeros (g := sliceX2 f x) (M := Cf / n)
      hk₂ (by linarith) (by positivity)
      ((hf_all.comp (contDiff_vec2_right x)).contDiffOn.of_le (by simp))
      (fun y _ ↦ (hvf (vec2 x y) (by simp)
        (hn1.trans_le (hx.trans (abs_fst_le_norm_vec2 x y)))).trans
        (div_le_div_of_nonneg_left hCf.le hn0 (hx.trans (abs_fst_le_norm_vec2 x y))))
      ((hzX x 0 (by norm_num)).1.subset fun y hy ↦ by simpa [sliceSetX2_def] using hy.2)
      ((Set.ncard_le_ncard (fun y hy ↦ by simpa [sliceSetX2_def] using hy.2)
        (hzX x 0 (by norm_num)).1).trans (hzX x 0 (by norm_num)).2)
      ((hzX x 1 (by norm_num)).1.subset fun y hy ↦ by
        simpa [sliceSetX2_def, iteratedDeriv_one] using hy.2)
      ((Set.ncard_le_ncard (fun y hy ↦ by simpa [sliceSetX2_def, iteratedDeriv_one] using hy.2)
        (hzX x 1 (by norm_num)).1).trans (hzX x 1 (by norm_num)).2)
  let A : ℝ := ((val + val + 1 : ℕ) : ℝ) * (4 * Real.pi * Cx / |k₁|)
  have htail_Ioi : ∀ y : ℝ,
      ‖∫ x in Ioi n, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
        A * (y ^ 2 + n ^ 2)⁻¹ := fun y ↦ by
    let g : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ f p e20) y
    have hosc := norm_setIntegral_Ioi_oscKernel_le_of_ncard_zeros (g := g)
      (M := Cx / (y ^ 2 + n ^ 2)) hk₁ (by positivity)
      ((((hf_all.fderiv_right (by simp : (2 : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).comp
        ((contDiff_vec2_left y).of_le (by simp))).contDiffOn)
      (integrable_sliceY2_of_moderate hfx_cont ⟨Cx, hCx, hbx⟩ y).integrableOn
      (fun x (hx : n ≤ x) ↦ (hbx (vec2 x y) (by simp) (hn1.trans_le
        (hx.trans ((le_abs_self x).trans (abs_fst_le_norm_vec2 x y))))).trans
        (div_le_div_of_nonneg_left hCx.le (by positivity) (by rw [norm_vec2_sq]; nlinarith)))
      ((hzY y 1 (by norm_num)).1.subset fun x hx ↦ by
        simpa [g, sliceY2_def, sliceSetY2_def,
          iteratedDeriv_one_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2)
      ((Set.ncard_le_ncard (fun x hx ↦ by
        simpa [g, sliceY2_def, sliceSetY2_def,
          iteratedDeriv_one_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2) (hzY y 1 (by norm_num)).1).trans (hzY y 1 (by norm_num)).2)
      ((hzY y 2 (by norm_num)).1.subset fun x hx ↦ by
        simpa [g, sliceSetY2_def, iteratedDeriv_two_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2)
      ((Set.ncard_le_ncard (fun x hx ↦ by
        simpa [g, sliceSetY2_def, iteratedDeriv_two_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2) (hzY y 2 (by norm_num)).1).trans (hzY y 2 (by norm_num)).2)
    exact hosc.trans_eq (by dsimp [A]; ring)
  have htail_Iic : ∀ y : ℝ,
      ‖∫ x in Iic (-n), ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
        A * (y ^ 2 + n ^ 2)⁻¹ := fun y ↦ by
    let g : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ f p e20) y
    have hosc := norm_setIntegral_Iic_oscKernel_le_of_ncard_zeros (g := g)
      (M := Cx / (y ^ 2 + n ^ 2)) hk₁ (by positivity)
      ((((hf_all.fderiv_right (by simp : (2 : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).comp
        ((contDiff_vec2_left y).of_le (by simp))).contDiffOn)
      (integrable_sliceY2_of_moderate hfx_cont ⟨Cx, hCx, hbx⟩ y).integrableOn
      (fun x (hx : x ≤ -n) ↦ (hbx (vec2 x y) (by simp) (hn1.trans_le
        ((by linarith [neg_le_abs x] : n ≤ |x|).trans (abs_fst_le_norm_vec2 x y)))).trans
        (div_le_div_of_nonneg_left hCx.le (by positivity) (by rw [norm_vec2_sq]; nlinarith)))
      ((hzY y 1 (by norm_num)).1.subset fun x hx ↦ by
        simpa [g, sliceY2_def, sliceSetY2_def,
          iteratedDeriv_one_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2)
      ((Set.ncard_le_ncard (fun x hx ↦ by
        simpa [g, sliceY2_def, sliceSetY2_def,
          iteratedDeriv_one_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2) (hzY y 1 (by norm_num)).1).trans (hzY y 1 (by norm_num)).2)
      ((hzY y 2 (by norm_num)).1.subset fun x hx ↦ by
        simpa [g, sliceSetY2_def, iteratedDeriv_two_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2)
      ((Set.ncard_le_ncard (fun x hx ↦ by
        simpa [g, sliceSetY2_def, iteratedDeriv_two_sliceY2_eq isClosed_empty hf_sm (by simp)]
          using hx.2) (hzY y 2 (by norm_num)).1).trans (hzY y 2 (by norm_num)).2)
    exact hosc.trans_eq (by dsimp [A]; ring)
  have hint_tail : ∀ {s : Set ℝ},
      (∀ y, ‖∫ x in s, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
        A * (y ^ 2 + n ^ 2)⁻¹) →
      ∫ y in (-m)..m, ‖∫ x in s, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
        (A * Real.pi) / n := fun {s} hφ ↦ by
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((continuous_setIntegral_tail hfx_cont ⟨Cx, hCx, hbx⟩ s k₁).norm.intervalIntegrable (-m) m)
      ((integrable_inv_sq_add_sq hn0).const_mul A).intervalIntegrable (fun y _ ↦ hφ y)
    have hle : ∫ y in (-m)..m, A * (y ^ 2 + n ^ 2)⁻¹ ≤ A * (Real.pi / n) := by
      simpa using intervalIntegral_indicator_inv_sq_bound (R₀ := 1) (c := 0) (A₂ := A)
        one_pos le_rfl (by positivity) hn0 hm
    exact (hmono.trans hle).trans_eq (mul_div_assoc _ _ _).symm
  exact fourier2D_tail_lt_eps (D₁ := ((val + val + 1 : ℕ) : ℝ) * (4 * Real.pi * Cf / |k₂|))
    (D₂ := A * Real.pi) hk₁ hf_all ⟨Cf, hCf, hvf⟩ ⟨Cx, hCx, hbx⟩ hn0 hm hε
    ((hbd n (by simp [abs_of_pos hn0])).trans_eq (by ring))
    ((hbd (-n) (by simp [abs_neg, abs_of_pos hn0])).trans_eq (by ring))
    (hint_tail htail_Ioi) (hint_tail htail_Iic) (by dsimp [K, A]; ring)
    ((lt_add_one (K / ε)).trans_le ((le_max_right 2 (K / ε + 1)).trans hn))

private lemma quasinormal_tail_bounds {g : Euclid2 → ℝ} {W : Set Euclid2} {R_W k₁ k₂ : ℝ}
    (hW_sub : W ⊆ Metric.closedBall 0 R_W)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hg : IsQuasiNormal2D W g) :
    ∃ R_th > max 1 R_W, ∃ R₀ > 0, ∃ D_b > 0, ∃ C_x > 0, ∃ A₂ > 0,
      (∀ x : ℝ, R_th < |x| → ∀ m ≥ (0 : ℝ),
        ‖∫ y in (-m)..m, (g (vec2 x y) : ℂ) * oscKernel k₂ y‖ ≤ D_b / |x|) ∧
      (∀ n : ℝ, max 1 R_W < n → ∀ y : ℝ,
        ‖∫ x in Ioi n, ((fderiv ℝ g (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
          (Icc (-R₀) R₀).indicator (fun _ ↦ C_x / n) y + A₂ * (y ^ 2 + n ^ 2)⁻¹) ∧
      (∀ n : ℝ, max 1 R_W < n → ∀ y : ℝ,
        ‖∫ x in Iic (-n), ((fderiv ℝ g (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
          (Icc (-R₀) R₀).indicator (fun _ ↦ C_x / n) y + A₂ * (y ^ 2 + n ^ 2)⁻¹) := by
  rcases hg with ⟨hWc, _, hg_sm, _, _, ⟨Cf, hCf, hvf⟩, ⟨Cx, hCx, hbx⟩, _,
    ⟨R₀, hR₀, B, hB, hzX, hzY⟩⟩
  let R_th : ℝ := max (max 1 R_W) R₀ + 1
  let D_b : ℝ := (((4 + 1 : ℕ) : ℝ) * (4 * Real.pi / |k₂|) + 8 * B) * Cf
  let A₂ : ℝ := (((4 + 1 : ℕ) : ℝ) * (4 * Real.pi / |k₁|) + 8 * B) * Cx
  refine ⟨R_th, by dsimp [R_th]; linarith [le_max_left (max 1 R_W) R₀],
    R₀, hR₀, D_b, by positivity, Cx, hCx, A₂, by positivity, ?_, ?_, ?_⟩
  · intro x hx m hm
    have hx1RW : max 1 R_W < |x| := by dsimp [R_th] at hx; linarith [le_max_left (max 1 R_W) R₀]
    have hx1 : 1 < |x| := (le_max_left 1 R_W).trans_lt hx1RW
    have hxRW : R_W < |x| := (le_max_right 1 R_W).trans_lt hx1RW
    have hxR₀ : R₀ < |x| := by dsimp [R_th] at hx; linarith [le_max_right (max 1 R_W) R₀]
    have hcompl : ∀ y : ℝ, vec2 x y ∈ Wᶜ := fun y hyW ↦ by
      have h1 : ‖vec2 x y‖ ≤ R_W := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hyW
      linarith [abs_fst_le_norm_vec2 x y]
    obtain ⟨nu, u, v, hnS, huv, hlen, hcov⟩ :=
      inBoundedIntervals_four_of_pair (hzX x hxR₀ 0 (by norm_num)) (hzX x hxR₀ 1 (by norm_num))
    exact (norm_intervalIntegral_oscKernel_le_of_inBoundedIntervals
      (g := sliceX2 g x) (M := Cf / |x|)
      (L := 8 * B) hk₂ (by linarith) (by positivity) (by positivity)
      ((hg_sm.comp (contDiff_vec2_right x).contDiffOn (fun y _ ↦ hcompl y)).of_le (by simp))
      (fun y _ ↦ (hvf (vec2 x y) (hcompl y) (hx1.trans_le (abs_fst_le_norm_vec2 x y))).trans
        (div_le_div_of_nonneg_left hCf.le (zero_lt_one.trans hx1) (abs_fst_le_norm_vec2 x y)))
      ⟨nu, u, v, hnS, huv, hlen, fun y hy ↦ hy.elim
        (fun h ↦ hcov (Or.inl ⟨hcompl y, by simpa [sliceX2_def] using h.2⟩))
        (fun h ↦ hcov (Or.inr ⟨hcompl y, by simpa [iteratedDeriv_one] using h.2⟩))⟩).trans_eq
      (by dsimp [D_b]; ring)
  · intro n hn y
    have hn1 : 1 < n := (le_max_left 1 R_W).trans_lt hn
    have hn0 : 0 < n := zero_lt_one.trans hn1
    have hnRW : R_W < n := (le_max_right 1 R_W).trans_lt hn
    have hcompl : ∀ x ∈ Ici n, vec2 x y ∈ Wᶜ := fun x hx hxW ↦ by
      have h1 : ‖vec2 x y‖ ≤ R_W := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hxW
      linarith [hnRW, h1, mem_Ici.mp hx, (le_abs_self x).trans (abs_fst_le_norm_vec2 x y)]
    let φ : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ g p e20) y
    have hg_fx : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ g p e20) Wᶜ :=
      (hg_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hint := (integrableOn_sliceY2_fderiv_tails hW_sub hWc hg_sm ⟨Cx, hCx, hbx⟩ hn (y := y)).1
    by_cases hyR : |y| ≤ R₀
    · have hdom : ‖∫ x in Ioi n, ((φ x : ℝ) : ℂ) * oscKernel k₁ x‖ ≤ Cx / n :=
        (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          (integrableOn_ofReal_mul_oscKernel hint k₁).norm
          ((integrableOn_Ioi_inv_sq hn0).const_mul Cx) measurableSet_Ioi fun x hx ↦ by
            have hx_pos : 0 < x := hn0.trans hx
            simpa [norm_oscKernel, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using
              (hbx (vec2 x y) (hcompl x hx.le) (hn1.trans_le (hx.le.trans
                ((le_abs_self x).trans (abs_fst_le_norm_vec2 x y))))).trans
                (div_le_div_of_nonneg_left hCx.le (sq_pos_of_pos hx_pos)
                  (by rw [norm_vec2_sq]; linarith [sq_nonneg y]))).trans
          ((integral_const_mul Cx _).le.trans ((mul_le_mul_of_nonneg_left
            (integral_Ioi_inv_sq_le hn0) hCx.le).trans_eq (by ring))))
      have hind := Set.indicator_of_mem (s := Icc (-R₀) R₀) (abs_le.mp hyR) (fun _ ↦ Cx / n)
      dsimp only [φ, sliceY2_def] at hdom; linarith [show 0 ≤ A₂ * (y ^ 2 + n ^ 2)⁻¹ by positivity]
    · push Not at hyR
      obtain ⟨nu, u, v, hnS, huv, hlen, hcov⟩ :=
        inBoundedIntervals_four_of_pair (hzY y hyR 1 (by norm_num)) (hzY y hyR 2 (by norm_num))
      have hle_a2 : ‖∫ x in Ioi n, ((φ x : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
          A₂ * (y ^ 2 + n ^ 2)⁻¹ :=
        (norm_setIntegral_Ioi_oscKernel_le_of_inBoundedIntervals (g := φ)
          (M := Cx / (y ^ 2 + n ^ 2)) (L := 8 * B) hk₁ (by positivity) (by positivity)
          ((hg_fx.comp (contDiff_vec2_left y).contDiffOn hcompl).of_le (by simp)) hint
          (fun x hx ↦ (hbx (vec2 x y) (hcompl x hx) (hn1.trans_le ((mem_Ici.mp hx).trans
            ((le_abs_self x).trans (abs_fst_le_norm_vec2 x y))))).trans
            (div_le_div_of_nonneg_left hCx.le (by positivity)
              (by rw [norm_vec2_sq]; nlinarith [mem_Ici.mp hx])))
          ⟨nu, u, v, hnS, huv, hlen, fun x hx ↦ hx.elim
            (fun h ↦ hcov (Or.inl ⟨hcompl x h.1.le, by
              simpa [φ, sliceY2_def, iteratedDeriv_one_sliceY2_eq hWc hg_sm (hcompl x h.1.le)]
                using h.2⟩))
            (fun h ↦ hcov (Or.inr ⟨hcompl x h.1.le, by
              simpa [φ, iteratedDeriv_two_sliceY2_eq hWc hg_sm (hcompl x h.1.le)]
                using h.2⟩))⟩).trans_eq
          (by dsimp [A₂]; ring)
      dsimp only [φ, sliceY2_def] at hle_a2
      linarith [Set.indicator_apply_nonneg (s := Icc (-R₀) R₀) (f := fun _ ↦ Cx / n) (a := y)
        (fun _ ↦ by positivity)]
  · intro n hn y
    have hn1 : 1 < n := (le_max_left 1 R_W).trans_lt hn
    have hn0 : 0 < n := zero_lt_one.trans hn1
    have hnRW : R_W < n := (le_max_right 1 R_W).trans_lt hn
    have hcompl : ∀ x ∈ Iic (-n), vec2 x y ∈ Wᶜ := fun x hx hxW ↦ by
      have h1 : ‖vec2 x y‖ ≤ R_W := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hxW
      linarith [hnRW, h1, (by linarith [neg_le_abs x, mem_Iic.mp hx] : n ≤ |x|).trans
        (abs_fst_le_norm_vec2 x y)]
    let φ : ℝ → ℝ := sliceY2 (fun p ↦ fderiv ℝ g p e20) y
    have hg_fx : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ g p e20) Wᶜ :=
      (hg_sm.fderiv_of_isOpen hWc.isOpen_compl (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hint := (integrableOn_sliceY2_fderiv_tails hW_sub hWc hg_sm ⟨Cx, hCx, hbx⟩ hn (y := y)).2
    by_cases hyR : |y| ≤ R₀
    · have hdom : ‖∫ x in Iic (-n), ((φ x : ℝ) : ℂ) * oscKernel k₁ x‖ ≤ Cx / n :=
        (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          (integrableOn_ofReal_mul_oscKernel hint k₁).norm
          ((integrableOn_Iic_inv_sq hn0).const_mul Cx) measurableSet_Iic fun x hx ↦ by
            have hx_neg : x < 0 := lt_of_le_of_lt hx (neg_lt_zero.mpr hn0)
            simpa [norm_oscKernel, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using
              (hbx (vec2 x y) (hcompl x hx) (hn1.trans_le
                ((by linarith [neg_le_abs x, mem_Iic.mp hx] : n ≤ |x|).trans
                  (abs_fst_le_norm_vec2 x y)))).trans
                (div_le_div_of_nonneg_left hCx.le (sq_pos_of_neg hx_neg)
                  (by rw [norm_vec2_sq]; linarith [sq_nonneg y]))).trans
          ((integral_const_mul Cx _).le.trans ((mul_le_mul_of_nonneg_left
            (integral_Iic_inv_sq_le hn0) hCx.le).trans_eq (by ring))))
      have hind := Set.indicator_of_mem (s := Icc (-R₀) R₀) (abs_le.mp hyR) (fun _ ↦ Cx / n)
      dsimp only [φ, sliceY2_def] at hdom; linarith [show 0 ≤ A₂ * (y ^ 2 + n ^ 2)⁻¹ by positivity]
    · push Not at hyR
      obtain ⟨nu, u, v, hnS, huv, hlen, hcov⟩ :=
        inBoundedIntervals_four_of_pair (hzY y hyR 1 (by norm_num)) (hzY y hyR 2 (by norm_num))
      have hle_a2 : ‖∫ x in Iic (-n), ((φ x : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
          A₂ * (y ^ 2 + n ^ 2)⁻¹ :=
        (norm_setIntegral_Iic_oscKernel_le_of_inBoundedIntervals (g := φ)
          (M := Cx / (y ^ 2 + n ^ 2)) (L := 8 * B) hk₁ (by positivity) (by positivity)
          ((hg_fx.comp (contDiff_vec2_left y).contDiffOn hcompl).of_le (by simp)) hint
          (fun x hx ↦ (hbx (vec2 x y) (hcompl x hx) (hn1.trans_le
            ((by linarith [neg_le_abs x, mem_Iic.mp hx] : n ≤ |x|).trans
              (abs_fst_le_norm_vec2 x y)))).trans
            (div_le_div_of_nonneg_left hCx.le (by positivity)
              (by rw [norm_vec2_sq]; nlinarith [mem_Iic.mp hx])))
          ⟨nu, u, v, hnS, huv, hlen, fun x hx ↦ hx.elim
            (fun h ↦ hcov (Or.inl ⟨hcompl x h.1.le, by
              simpa [φ, sliceY2_def, iteratedDeriv_one_sliceY2_eq hWc hg_sm (hcompl x h.1.le)]
                using h.2⟩))
            (fun h ↦ hcov (Or.inr ⟨hcompl x h.1.le, by
              simpa [φ, iteratedDeriv_two_sliceY2_eq hWc hg_sm (hcompl x h.1.le)]
                using h.2⟩))⟩).trans_eq
          (by dsimp [A₂]; ring)
      dsimp only [φ, sliceY2_def] at hle_a2
      linarith [Set.indicator_apply_nonneg (s := Icc (-R₀) R₀) (f := fun _ ↦ Cx / n) (a := y)
        (fun _ ↦ by positivity)]

/-- Lemma `\label{quasinormal1}` (quasi-normal case): for `IsQuasiNormal2D ∅ f` and `k₁ ≠ 0`,
`k₂ ≠ 0`, both iterated integrals converge absolutely (`Integrable`), agree, and equal the joint
limit over symmetric rectangles. -/
theorem fourier2D_eq_of_isQuasiNormal2D {f : Euclid2 → ℝ} {k₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hf : IsQuasiNormal2D ∅ f) :
    Integrable (fun y ↦ fourierSliceX2 f k₁ y * oscKernel k₂ y) ∧
    Integrable (fun x ↦ fourierSliceY2 f x k₂ * oscKernel k₁ x) ∧
    fourier2D_X f k₁ k₂ = fourier2D_Y f k₁ k₂ ∧
    Tendsto (fun p : ℝ × ℝ ↦ ∫ y in (-p.1)..p.1,
      (∫ x in (-p.2)..p.2, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)
      (atTop ×ˢ atTop) (𝓝 (fourier2D_X f k₁ k₂)) := by
  have hmdX := isModerateDecrease1DC_fourierSliceX2_of_isQuasiNormal2D hk₁ hf
  have hmdY := isModerateDecrease1DC_fourierSliceY2_of_isQuasiNormal2D hk₂ hf
  obtain ⟨R_th, hR_th, R₀, hR₀, D_b, _, Cx, hCx, A₂, hA₂, hbd_b, hbd_ioi, hbd_iic⟩ :=
    quasinormal_tail_bounds (empty_subset _) hk₁ hk₂ hf
  rcases hf with ⟨_, _, hf_sm, _, _, hf_vmd, hfx_md, hfy_md, _⟩
  have hf_all : ContDiff ℝ ∞ f := contDiff_of_contDiffOn_empty hf_sm
  have hfx_cont : Continuous (fun p ↦ fderiv ℝ f p e20) :=
    (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp (hf_all.continuous_fderiv (by simp))
  refine fourier2D_eq_of_unif_tail hk₂ hf_all hf_vmd hfx_md hfy_md hmdX hmdY (fun ε hε ↦ ?_)
  let K : ℝ := (2 / |k₁|) * D_b + (2 / |k₁|) * ((2 * R₀) * Cx + A₂ * Real.pi)
  refine ⟨max (R_th + 1) (K / ε + 1), by positivity, fun n hn m hm ↦ ?_⟩
  have hn_th : R_th < n := by linarith [(le_max_left (R_th + 1) (K / ε + 1)).trans hn]
  have hn1 : max 1 (0 : ℝ) < n := hR_th.trans hn_th
  have hn0 : 0 < n := zero_lt_one.trans ((le_max_left 1 (0 : ℝ)).trans_lt hn1)
  have h1 := hbd_b n (by simpa [abs_of_pos hn0] using hn_th) m hm
  have h2 := hbd_b (-n) (by simpa [abs_neg, abs_of_pos hn0] using hn_th) m hm
  rw [abs_of_pos hn0] at h1; rw [abs_neg, abs_of_pos hn0] at h2
  have h3 := (intervalIntegral.integral_mono_on (by linarith)
    ((continuous_setIntegral_tail hfx_cont hfx_md (Ioi n) k₁).norm.intervalIntegrable (-m) m)
    (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).add ((integrable_inv_sq_add_sq hn0).const_mul A₂)).intervalIntegrable
    (fun y _ ↦ hbd_ioi n hn1 y)).trans
    (intervalIntegral_indicator_inv_sq_bound hR₀ (by positivity) hA₂.le hn0 hm)
  have h4 := (intervalIntegral.integral_mono_on (by linarith)
    ((continuous_setIntegral_tail hfx_cont hfx_md (Iic (-n)) k₁).norm.intervalIntegrable (-m) m)
    (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).add ((integrable_inv_sq_add_sq hn0).const_mul A₂)).intervalIntegrable
    (fun y _ ↦ hbd_iic n hn1 y)).trans
    (intervalIntegral_indicator_inv_sq_bound hR₀ (by positivity) hA₂.le hn0 hm)
  exact fourier2D_tail_lt_eps (D₁ := D_b) (D₂ := (2 * R₀) * Cx + A₂ * Real.pi)
    hk₁ hf_all hf_vmd hfx_md hn0 hm hε h1 h2
    (h3.trans_eq (by ring)) (h4.trans_eq (by ring)) (by dsimp [K]; ring)
    ((lt_add_one (K / ε)).trans_le ((le_max_right (R_th + 1) (K / ε + 1)).trans hn))

/-- Lemma `\label{quasinormal1}` (quasi-split normal case): for `IsQuasiSplitNormal2D ∅ f` and
`k₁ ≠ 0`, `k₂ ≠ 0`, both iterated integrals converge absolutely (`Integrable`), agree, and equal
the joint limit over symmetric rectangles. -/
theorem fourier2D_eq_of_isQuasiSplitNormal2D {f : Euclid2 → ℝ} {k₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hf : IsQuasiSplitNormal2D ∅ f) :
    Integrable (fun y ↦ fourierSliceX2 f k₁ y * oscKernel k₂ y) ∧
    Integrable (fun x ↦ fourierSliceY2 f x k₂ * oscKernel k₁ x) ∧
    fourier2D_X f k₁ k₂ = fourier2D_Y f k₁ k₂ ∧
    Tendsto (fun p : ℝ × ℝ ↦ ∫ y in (-p.1)..p.1,
      (∫ x in (-p.2)..p.2, (f (vec2 x y) : ℂ) * oscKernel k₁ x) * oscKernel k₂ y)
      (atTop ×ˢ atTop) (𝓝 (fourier2D_X f k₁ k₂)) := by
  have hmdX := isModerateDecrease1DC_fourierSliceX2_of_isQuasiSplitNormal2D hk₁ hf
  have hmdY := isModerateDecrease1DC_fourierSliceY2_of_isQuasiSplitNormal2D hk₂ hf
  rcases hf with ⟨_, _, hf_sm, _, _, hf_vmd, hfx_md, hfy_md, ⟨R₀, hR₀, f₁, f₂, hf₁, hf₂, hsplit⟩⟩
  have hf_all : ContDiff ℝ ∞ f := contDiff_of_contDiffOn_empty hf_sm
  have hfx_cont : Continuous (fun p ↦ fderiv ℝ f p e20) :=
    (ContinuousLinearMap.apply ℝ ℝ e20).continuous.comp (hf_all.continuous_fderiv (by simp))
  obtain ⟨R₁, hR₁, R₁', hR₁', Db₁, _, Cx₁, hCx₁, A₁, hA₁, hbd1_b, hbd1_ioi, hbd1_iic⟩ :=
    quasinormal_tail_bounds Subset.rfl hk₁ hk₂ hf₁
  obtain ⟨R₂, hR₂, R₂', hR₂', Db₂, _, Cx₂, hCx₂, A₂, hA₂, hbd2_b, hbd2_ioi, hbd2_iic⟩ :=
    quasinormal_tail_bounds Subset.rfl hk₁ hk₂ hf₂
  refine fourier2D_eq_of_unif_tail hk₂ hf_all hf_vmd hfx_md hfy_md hmdX hmdY (fun ε hε ↦ ?_)
  let K : ℝ := (2 / |k₁|) * (Db₁ + Db₂) +
    (2 / |k₁|) * ((2 * R₁') * Cx₁ + A₁ * Real.pi + ((2 * R₂') * Cx₂ + A₂ * Real.pi))
  refine ⟨max (max R₁ R₂ + 1) (K / ε + 1), by positivity, fun n hn m hm ↦ ?_⟩
  have hn_R1 : R₁ < n := by
    linarith [le_max_left R₁ R₂, (le_max_left (max R₁ R₂ + 1) (K / ε + 1)).trans hn]
  have hn_R2 : R₂ < n := by
    linarith [le_max_right R₁ R₂, (le_max_left (max R₁ R₂ + 1) (K / ε + 1)).trans hn]
  have hn_1R0 : max 1 R₀ < n := hR₁.trans hn_R1
  have hn0 : 0 < n := zero_lt_one.trans ((le_max_left 1 R₀).trans_lt hn_1R0)
  have hn_R0 : R₀ < n := (le_max_right 1 R₀).trans_lt hn_1R0
  have hsplit_bd : ∀ x : ℝ, R₀ < |x| →
      ∫ y in (-m)..m, (f (vec2 x y) : ℂ) * oscKernel k₂ y =
        (∫ y in (-m)..m, (f₁ (vec2 x y) : ℂ) * oscKernel k₂ y) +
        (∫ y in (-m)..m, (f₂ (vec2 x y) : ℂ) * oscKernel k₂ y) := fun x hx ↦ by
    have hcompl : MapsTo (fun y ↦ vec2 x y) (Icc (-m) m) (Metric.closedBall (0 : Euclid2) R₀)ᶜ :=
      fun y _ ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx.trans_le (abs_fst_le_norm_vec2 x y)
    have hc : ∀ g : Euclid2 → ℝ, ContDiffOn ℝ ∞ g (Metric.closedBall 0 R₀)ᶜ →
        IntervalIntegrable (fun y ↦ (g (vec2 x y) : ℂ) * oscKernel k₂ y) volume (-m) m :=
      fun g hg ↦ ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le (by linarith)]
        exact (Complex.continuous_ofReal.comp_continuousOn
          (hg.continuousOn.comp (contDiff_vec2_right x).continuous.continuousOn hcompl)).mul
          (continuous_oscKernel k₂).continuousOn)
    simp_rw [fun y ↦ show (f (vec2 x y) : ℂ) * oscKernel k₂ y =
        (f₁ (vec2 x y) : ℂ) * oscKernel k₂ y + (f₂ (vec2 x y) : ℂ) * oscKernel k₂ y by
      rw [hsplit (vec2 x y) (hx.trans_le (abs_fst_le_norm_vec2 x y)), Complex.ofReal_add]; ring]
    exact intervalIntegral.integral_add (hc f₁ hf₁.2.2.1) (hc f₂ hf₂.2.2.1)
  have hbd_n : ‖∫ y in (-m)..m, (f (vec2 n y) : ℂ) * oscKernel k₂ y‖ ≤ (Db₁ + Db₂) / n := by
    rw [hsplit_bd n (by simpa [abs_of_pos hn0] using hn_R0)]
    have h1 := hbd1_b n (by simpa [abs_of_pos hn0] using hn_R1) m hm
    have h2 := hbd2_b n (by simpa [abs_of_pos hn0] using hn_R2) m hm
    rw [abs_of_pos hn0] at h1 h2
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hbd_mn : ‖∫ y in (-m)..m, (f (vec2 (-n) y) : ℂ) * oscKernel k₂ y‖ ≤ (Db₁ + Db₂) / n := by
    rw [hsplit_bd (-n) (by simpa [abs_neg, abs_of_pos hn0] using hn_R0)]
    have h1 := hbd1_b (-n) (by simpa [abs_neg, abs_of_pos hn0] using hn_R1) m hm
    have h2 := hbd2_b (-n) (by simpa [abs_neg, abs_of_pos hn0] using hn_R2) m hm
    rw [abs_neg, abs_of_pos hn0] at h1 h2
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hint_split : ∀ (s : Set ℝ) (hs_m : MeasurableSet s) (hsub : ∀ x ∈ s, R₀ < |x|)
      (hbd₁ : ∀ y, ‖∫ x in s, ((fderiv ℝ f₁ (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
        (Icc (-R₁') R₁').indicator (fun _ ↦ Cx₁ / n) y + A₁ * (y ^ 2 + n ^ 2)⁻¹)
      (hbd₂ : ∀ y, ‖∫ x in s, ((fderiv ℝ f₂ (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
        (Icc (-R₂') R₂').indicator (fun _ ↦ Cx₂ / n) y + A₂ * (y ^ 2 + n ^ 2)⁻¹)
      (hint₁ : ∀ y, IntegrableOn (fun x ↦ fderiv ℝ f₁ (vec2 x y) e20) s)
      (hint₂ : ∀ y, IntegrableOn (fun x ↦ fderiv ℝ f₂ (vec2 x y) e20) s),
      ∫ y in (-m)..m, ‖∫ x in s, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤
        (2 * R₁') * (Cx₁ / n) + A₁ * (Real.pi / n) +
          ((2 * R₂') * (Cx₂ / n) + A₂ * (Real.pi / n)) := by
    intro s hs_m hsub hbd₁ hbd₂ hint₁ hint₂
    let U₁ : ℝ → ℝ := fun y ↦
      (Icc (-R₁') R₁').indicator (fun _ ↦ Cx₁ / n) y + A₁ * (y ^ 2 + n ^ 2)⁻¹
    let U₂ : ℝ → ℝ := fun y ↦
      (Icc (-R₂') R₂').indicator (fun _ ↦ Cx₂ / n) y + A₂ * (y ^ 2 + n ^ 2)⁻¹
    have hU1 : Integrable U₁ :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).add ((integrable_inv_sq_add_sq hn0).const_mul A₁)
    have hU2 : Integrable U₂ :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).add ((integrable_inv_sq_add_sq hn0).const_mul A₂)
    have hpt : ∀ y : ℝ,
        ‖∫ x in s, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x‖ ≤ U₁ y + U₂ y :=
      fun y ↦ by
        have heq : ∫ x in s, ((fderiv ℝ f (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x =
            (∫ x in s, ((fderiv ℝ f₁ (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) +
            (∫ x in s, ((fderiv ℝ f₂ (vec2 x y) e20 : ℝ) : ℂ) * oscKernel k₁ x) := by
          rw [← integral_add (integrableOn_ofReal_mul_oscKernel (hint₁ y) k₁)
            (integrableOn_ofReal_mul_oscKernel (hint₂ y) k₁)]
          refine setIntegral_congr_fun hs_m fun x hx ↦ ?_
          rw [fderiv_e20_split_of_ball hf₁.2.2.1 hf₂.2.2.1 hsplit
            ((hsub x hx).trans_le (abs_fst_le_norm_vec2 x y)), Complex.ofReal_add]; ring
        rw [heq]; exact (norm_add_le _ _).trans (add_le_add (hbd₁ y) (hbd₂ y))
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((continuous_setIntegral_tail hfx_cont hfx_md s k₁).norm.intervalIntegrable (-m) m)
      (hU1.add hU2).intervalIntegrable (fun y _ ↦ hpt y)
    simp_rw [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add hU1.intervalIntegrable hU2.intervalIntegrable] at hmono
    exact hmono.trans (add_le_add
      (intervalIntegral_indicator_inv_sq_bound hR₁' (by positivity) hA₁.le hn0 hm)
      (intervalIntegral_indicator_inv_sq_bound hR₂' (by positivity) hA₂.le hn0 hm))
  have hioi_y := hint_split (Ioi n) measurableSet_Ioi
    (fun x hx ↦ by simpa [abs_of_pos (hn0.trans hx)] using hn_R0.trans hx)
    (hbd1_ioi n hn_1R0) (hbd2_ioi n hn_1R0)
    (fun y ↦ (integrableOn_sliceY2_fderiv_tails Subset.rfl Metric.isClosed_closedBall
      hf₁.2.2.1 hf₁.2.2.2.2.2.2.1 hn_1R0 (y := y)).1)
    (fun y ↦ (integrableOn_sliceY2_fderiv_tails Subset.rfl Metric.isClosed_closedBall
      hf₂.2.2.1 hf₂.2.2.2.2.2.2.1 hn_1R0 (y := y)).1)
  have hiic_y := hint_split (Iic (-n)) measurableSet_Iic
    (fun x hx ↦ hn_R0.trans_le (by linarith [neg_le_abs x, mem_Iic.mp hx]))
    (hbd1_iic n hn_1R0) (hbd2_iic n hn_1R0)
    (fun y ↦ (integrableOn_sliceY2_fderiv_tails Subset.rfl Metric.isClosed_closedBall
      hf₁.2.2.1 hf₁.2.2.2.2.2.2.1 hn_1R0 (y := y)).2)
    (fun y ↦ (integrableOn_sliceY2_fderiv_tails Subset.rfl Metric.isClosed_closedBall
      hf₂.2.2.1 hf₂.2.2.2.2.2.2.1 hn_1R0 (y := y)).2)
  exact fourier2D_tail_lt_eps (D₁ := Db₁ + Db₂)
    (D₂ := (2 * R₁') * Cx₁ + A₁ * Real.pi + ((2 * R₂') * Cx₂ + A₂ * Real.pi))
    hk₁ hf_all hf_vmd hfx_md hn0 hm hε hbd_n hbd_mn
    (hioi_y.trans_eq (by ring)) (hiic_y.trans_eq (by ring)) (by dsimp [K]; ring)
    ((lt_add_one (K / ε)).trans_le ((le_max_right (max R₁ R₂ + 1) (K / ε + 1)).trans hn))

end Papers.arxiv_2403_09584
