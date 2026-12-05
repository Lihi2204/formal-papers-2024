module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2411_00014.Definitions

import PaperLib.Analysis.Calculus.IteratedDifferentiable
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# $L^1(0, T)$ Fractional Semigroup, Inversion, and Volterra–Gronwall Uniqueness

Semigroup, fractional-integral inversion, and Volterra–Gronwall uniqueness theorems on $(0, T]$ for
unified Riemann–Liouville and Caputo fractional integro-differential equations of order
$n - 1 < a \le n$ ($n \ge 1$), supporting Dharmendra Kumar Singh,
*On Generalized Free Electron Laser Equation* (`arXiv:2411.00014`).

## Main declarations

- `Papers.«arxiv-2411.00014».riemannLiouvilleIntegral_semigroup_of_integrableOn`: $L^1(0, T)$
  semigroup law $I_{0+}^\alpha I_{0+}^\beta f = I_{0+}^{\alpha + \beta} f$ on $(0, T]$ for
  integrable functions continuous on $(0, T]$.
- `Papers.«arxiv-2411.00014».eq_zero_of_rlDeriv_eq_conv`: Volterra–Gronwall uniqueness theorem on
  $(0, T]$ for homogeneous Riemann–Liouville integro-differential equations with weakly singular
  kernels $\|K(t)\| \le C t^{\beta - 1}$ ($\beta > 0$).
- `Papers.«arxiv-2411.00014».eq_zero_of_caputoDeriv_eq_conv`: Volterra–Gronwall uniqueness theorem
  on $(0, T]$ for homogeneous Caputo integro-differential equations with weakly singular kernels
  $\|K(t)\| \le C t^{\beta - 1}$ ($\beta > 0$).

## Source correspondence

- Section 2 (uniqueness claims in Theorems 2.1 and 2.2, `Sintu_1980_=+.tex`): rigorous $L^1(0, T)$
  Volterra–Gronwall uniqueness on $(0, T]$ for the homogeneous Riemann–Liouville and Caputo
  integro-differential equations.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2411_00014
/-! ### $L^1(0, T)$ Fractional Semigroup, Inversion, and Volterra–Gronwall Uniqueness -/

private lemma integrableOn_sub_rpow_mul_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] {γ T μ : ℝ} {f : ℝ → E}
    (hγ : -1 < γ) (hμ : μ ∈ Ioc 0 T)
    (hf_int : IntegrableOn f (Ioo 0 T)) (hf_cont : ContinuousOn f (Ioc 0 T)) :
    IntegrableOn (fun s : ℝ ↦ (μ - s) ^ γ * ‖f s‖) (Ioo 0 μ) := by
  have hμ0 : 0 < μ := hμ.1
  have hfμ : IntegrableOn f (Ioo 0 μ) := hf_int.mono_set (Ioo_subset_Ioo_right hμ.2)
  have hsub_cc : Icc (μ / 2) μ ⊆ Ioc 0 T := fun s hs ↦
    ⟨lt_of_lt_of_le (half_pos hμ0) hs.1, hs.2.trans hμ.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont.mono hsub_cc)
  have hM0 : 0 ≤ M := (norm_nonneg (f μ)).trans (hM μ ⟨by linarith, le_rfl⟩)
  let C₁ : ℝ := max ((μ / 2) ^ γ) (μ ^ γ)
  have hC₁ : 0 ≤ C₁ := (Real.rpow_pos_of_pos hμ0 _).le.trans (le_max_right _ _)
  have h1 : IntegrableOn (fun s : ℝ ↦ C₁ * ‖f s‖) (Ioo 0 μ) := hfμ.norm.const_mul C₁
  have h2 : IntegrableOn (fun s : ℝ ↦ M * (μ - s) ^ γ) (Ioo 0 μ) := by
    rw [show (fun s : ℝ ↦ M * (μ - s) ^ γ) = fun s ↦ M • (μ - s) ^ γ from rfl]
    have hpow : IntegrableOn (fun s : ℝ ↦ (μ - s) ^ γ) (Ioo 0 μ) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ0.le]
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := μ) hγ).comp_sub_left μ |>.symm
    exact hpow.const_mul M
  refine (h1.add h2).mono' ?_ ?_
  · exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 μ) ↦
      Or.inl (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo |>.mul
        hfμ.norm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      (norm_nonneg _)), Pi.add_apply]
    rcases le_total s (μ / 2) with hs_lo | hs_hi
    · have hrpow_le : (μ - s) ^ γ ≤ C₁ := (le_total 0 γ).elim
        (fun hp ↦ (Real.rpow_le_rpow (sub_pos.mpr hs.2).le (by linarith [hs.1]) hp).trans
          (le_max_right _ _))
        (fun hp ↦ (Real.rpow_le_rpow_of_nonpos (half_pos hμ0) (by linarith) hp).trans
          (le_max_left _ _))
      have ht1 : (μ - s) ^ γ * ‖f s‖ ≤ C₁ * ‖f s‖ :=
        mul_le_mul_of_nonneg_right hrpow_le (norm_nonneg _)
      have ht2 : 0 ≤ M * (μ - s) ^ γ := mul_nonneg hM0 (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      linarith
    · have ht2 : (μ - s) ^ γ * ‖f s‖ ≤ M * (μ - s) ^ γ := by
        calc (μ - s) ^ γ * ‖f s‖
            ≤ (μ - s) ^ γ * M := mul_le_mul_of_nonneg_left (hM s ⟨hs_hi, hs.2.le⟩)
              (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          _ = M * (μ - s) ^ γ := by ring
      have ht1 : 0 ≤ C₁ * ‖f s‖ := mul_nonneg hC₁ (norm_nonneg _)
      linarith

private lemma riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T : ℝ} {f : ℝ → E} (hα : 0 < α) (hf_int : IntegrableOn f (Ioo 0 T))
    (hf_cont : ContinuousOn f (Ioc 0 T)) {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 f μ := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hdom := (integrableOn_sub_rpow_mul_of_continuousOn (by linarith : -1 < α - 1)
    hμ hf_int hf_cont).div_const (Real.Gamma α)
  refine hdom.mono' ?_ ?_
  · have hker : ContinuousOn (fun s : ℝ ↦ (μ - s) ^ (α - 1) / Real.Gamma α) (Ioo 0 μ) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 μ) ↦
        Or.inl (sub_pos.mpr hs.2).ne').div_const _
    exact (hker.smul (hf_cont.mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hμ.2⟩)).aestronglyMeasurable
      measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul,
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG.le)]
    exact le_of_eq (by ring)

private lemma riemannLiouvilleIntegral_integrable_prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {α T : ℝ} {f : ℝ → E} (hα : 0 < α) (hf : IntegrableOn f (Ioo 0 T)) :
    IntegrableOn (MeasureTheory.riemannLiouvilleIntegral α 0 f) (Ioo 0 T) ∧
      ∀ᵐ μ ∂volume.restrict (Ioo 0 T), MeasureTheory.RiemannLiouvilleIntegrable α 0 f μ := by
  let m : Measure ℝ := volume.restrict (Ioo 0 T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let f₀ : ℝ → E := hf.aestronglyMeasurable.mk f
  have hf₀_ae : f =ᵐ[m] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let K : ℝ × ℝ → E := S.indicator fun p ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • f₀ p.2
  have hK_meas : Measurable K :=
    ((((measurable_fst.sub measurable_snd).pow_const (α - 1)).div_const _).smul
      (hf.aestronglyMeasurable.measurable_mk.comp measurable_snd)).indicator hS
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hK_int : Integrable K (m.prod m) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpow : IntegrableOn (fun μ : ℝ ↦ (μ - s) ^ (α - 1)) (Ioo s T) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le]
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
          (a := 0) (b := T - s) (by linarith)).comp_sub_right s
      have hint : Integrable ((Ioo s T).indicator fun μ : ℝ ↦
          ((μ - s) ^ (α - 1) / Real.Gamma α) • f₀ s) m := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
        exact (hpow.div_const (Real.Gamma α)).smul_const (f₀ s)
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
      by_cases hsμ : s < μ
      · simp [K, S, hsμ, indicator_of_mem (show μ ∈ Ioo s T from ⟨hsμ, hμ.2⟩)]
      · simp [K, S, hsμ]
    · have hdom : IntegrableOn (fun s : ℝ ↦ (T ^ α / Real.Gamma (α + 1)) * ‖f₀ s‖) (Ioo 0 T) :=
        (IntegrableOn.congr_fun_ae hf hf₀_ae).norm.const_mul _
      have hm_swap : AEStronglyMeasurable (fun s : ℝ ↦ ∫ μ : ℝ, ‖K (μ, s)‖ ∂m) m :=
        (hK_meas.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
      refine hdom.mono' hm_swap ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : ∫ μ : ℝ, ‖K (μ, s)‖ ∂m =
          (‖f₀ s‖ / Real.Gamma α) * ∫ μ in Ioo s T, (μ - s) ^ (α - 1) := by
        have h1 : ∫ μ : ℝ, ‖K (μ, s)‖ ∂m = ∫ μ : ℝ, (Ioo s T).indicator
            (fun μ ↦ (‖f₀ s‖ / Real.Gamma α) * (μ - s) ^ (α - 1)) μ ∂m := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
          by_cases hsμ : s < μ
          · simp only [K, S, indicator_of_mem (show μ ∈ Ioo s T from ⟨hsμ, hμ.2⟩),
              indicator_of_mem (show (μ, s) ∈ S from hsμ), norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hsμ) _), abs_of_pos hG]; ring
          · simp [K, S, hsμ]
        rw [h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_const_mul]
      have hval : ∫ μ in Ioo s T, (μ - s) ^ (α - 1) = (T - s) ^ α / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
          intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (α - 1)) s, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
      rw [heq, hval, Real.Gamma_add_one hα.ne']
      have hle : (T - s) ^ α ≤ T ^ α :=
        Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) hα.le
      calc ‖f₀ s‖ / Real.Gamma α * ((T - s) ^ α / α)
          = ((T - s) ^ α / (α * Real.Gamma α)) * ‖f₀ s‖ := by ring
        _ ≤ (T ^ α / (α * Real.Gamma α)) * ‖f₀ s‖ := by gcongr
  refine ⟨?_, ?_⟩
  · refine hK_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
    have hsub : Ioo 0 μ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hμ.2.le
    have h1 : ∫ s : ℝ, K (μ, s) ∂m = ∫ s : ℝ, (Ioo 0 μ).indicator
        (fun s ↦ ((μ - s) ^ (α - 1) / Real.Gamma α) • f₀ s) s ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hsμ : s < μ
      · simp [K, S, hsμ, indicator_of_mem (show s ∈ Ioo 0 μ from ⟨hs.1, hsμ⟩)]
      · simp [K, S, hsμ]
    rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf₀_ae] with s hs; rw [hs]
  · have hslice := ((integrable_prod_iff hK_meas.aestronglyMeasurable).mp hK_int).1
    filter_upwards [hslice, ae_restrict_mem measurableSet_Ioo] with μ hμ_int hμ
    have hsub : Ioo 0 μ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hμ.2.le
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    refine IntegrableOn.congr_fun_ae (IntegrableOn.mono_set hμ_int hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hf₀_ae] with s hs hfs
    simp [K, S, hs.2, ← hfs]

private lemma integral_sub_rpow_mul_sub_rpow_Ioo {α β s μ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsμ : s < μ) :
    ∫ t in Ioo s μ, ((μ - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β) =
      (μ - s) ^ (α + β - 1) / Real.Gamma (α + β) := by
  have hGβ : (Real.Gamma β) ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hpull : ∫ t in Ioo s μ,
        ((μ - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β) =
      (Real.Gamma β)⁻¹ *
        MeasureTheory.riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (β - 1)) μ := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [smul_eq_mul]; ring
  rw [hpull, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα (by linarith) hsμ,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
    show α + (β - 1) = α + β - 1 by ring]
  field_simp [hGβ]

private lemma riemannLiouvilleIntegral_semigroup_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {α β μ : ℝ} {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (_hμ : 0 < μ)
    (hf : IntegrableOn f (Ioo 0 μ))
    (hdom : IntegrableOn (fun s : ℝ ↦ (μ - s) ^ (α + β - 1) * ‖f s‖) (Ioo 0 μ)) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0
        (MeasureTheory.riemannLiouvilleIntegral β 0 f) μ ∧
      MeasureTheory.riemannLiouvilleIntegral α 0
          (MeasureTheory.riemannLiouvilleIntegral β 0 f) μ =
        MeasureTheory.riemannLiouvilleIntegral (α + β) 0 f μ := by
  let m : Measure ℝ := volume.restrict (Ioo 0 μ)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let f₀ : ℝ → E := hf.aestronglyMeasurable.mk f
  have hf₀_ae : f =ᵐ[m] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  let K : ℝ × ℝ → E := S.indicator fun p ↦
    (((μ - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (β - 1) / Real.Gamma β)) • f₀ p.2
  have hK_meas : Measurable K :=
    (((((measurable_const.sub measurable_fst).pow_const (α - 1)).div_const _).mul
      (((measurable_fst.sub measurable_snd).pow_const (β - 1)).div_const _)).smul
      (hf.aestronglyMeasurable.measurable_mk.comp measurable_snd)).indicator hS
  have hK_int : Integrable K (m.prod m) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hbeta_int : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ (α - 1) * (t - s) ^ (β - 1))
          (Ioo s μ) := by
        have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := s) (q := μ) (α := β - 1) (β := α - 1) (by linarith) (by linarith)
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp (hb.congr fun t ht ↦ ?_)
        rw [uIoc_of_le hs.2.le] at ht
        rw [abs_of_pos (sub_pos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
      have hint : Integrable ((Ioo s μ).indicator fun t : ℝ ↦
          (((μ - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)) • f₀ s) m := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
        have hrew : (fun t : ℝ ↦ (((μ - t) ^ (α - 1) / Real.Gamma α) *
              ((t - s) ^ (β - 1) / Real.Gamma β)) • f₀ s) =
            fun t : ℝ ↦ ((Real.Gamma α * Real.Gamma β)⁻¹ *
              ((μ - t) ^ (α - 1) * (t - s) ^ (β - 1))) • f₀ s := by ext t; ring_nf
        rw [hrew]; exact (hbeta_int.const_mul _).smul_const (f₀ s)
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · simp [K, S, hst, indicator_of_mem (show t ∈ Ioo s μ from ⟨hst, ht.2⟩)]
      · simp [K, S, hst]
    · have hdom' : IntegrableOn
          (fun s : ℝ ↦ ((μ - s) ^ (α + β - 1) / Real.Gamma (α + β)) * ‖f₀ s‖) (Ioo 0 μ) := by
        have hrew : (fun s : ℝ ↦ ((μ - s) ^ (α + β - 1) / Real.Gamma (α + β)) * ‖f s‖) =
            fun s : ℝ ↦ (Real.Gamma (α + β))⁻¹ * ((μ - s) ^ (α + β - 1) * ‖f s‖) := by
          ext s; ring
        have hd := hdom.const_mul (Real.Gamma (α + β))⁻¹
        rw [← hrew] at hd
        refine hd.congr ?_
        filter_upwards [hf₀_ae] with s hs; rw [hs]
      have hm_swap : AEStronglyMeasurable (fun s : ℝ ↦ ∫ t : ℝ, ‖K (t, s)‖ ∂m) m :=
        (hK_meas.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
      refine hdom'.mono' hm_swap ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : ∫ t : ℝ, ‖K (t, s)‖ ∂m = ‖f₀ s‖ * ∫ t in Ioo s μ,
          ((μ - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β) := by
        have h2 : ∫ t : ℝ, ‖K (t, s)‖ ∂m = ∫ t : ℝ, (Ioo s μ).indicator (fun t ↦ ‖f₀ s‖ *
            (((μ - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β))) t ∂m := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          by_cases hst : s < t
          · simp only [K, S, indicator_of_mem (show t ∈ Ioo s μ from ⟨hst, ht.2⟩),
              indicator_of_mem (show (t, s) ∈ S from hst), norm_smul, Real.norm_eq_abs, abs_mul,
              abs_div, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _),
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hst) _), abs_of_pos hGα, abs_of_pos hGβ]
            ring
          · simp [K, S, hst]
        rw [h2, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_const_mul]
      rw [h1, integral_sub_rpow_mul_sub_rpow_Ioo hα hβ hs.2, mul_comm]
  have hslice_left : ∀ t ∈ Ioo 0 μ, ∫ s : ℝ, K (t, s) ∂m =
      ((μ - t) ^ (α - 1) / Real.Gamma α) • MeasureTheory.riemannLiouvilleIntegral β 0 f t := by
    intro t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 μ := Ioo_subset_Ioo_right ht.2.le
    have h1 : ∫ s : ℝ, K (t, s) ∂m = ∫ s : ℝ, (Ioo 0 t).indicator
        (fun s ↦ ((μ - t) ^ (α - 1) / Real.Gamma α) •
          (((t - s) ^ (β - 1) / Real.Gamma β) • f₀ s)) s ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hst : s < t
      · simp [K, S, hst, indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, hst⟩), smul_smul]
      · simp [K, S, hst]
    rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_smul, MeasureTheory.riemannLiouvilleIntegral_def]
    congr 1; refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf₀_ae] with s hs; rw [hs]
  have hrl_int : MeasureTheory.RiemannLiouvilleIntegrable α 0
      (MeasureTheory.riemannLiouvilleIntegral β 0 f) μ := by
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    exact IntegrableOn.congr_fun hK_int.integral_prod_left hslice_left measurableSet_Ioo
  have hlhs : MeasureTheory.riemannLiouvilleIntegral α 0
      (MeasureTheory.riemannLiouvilleIntegral β 0 f) μ = ∫ t : ℝ, ∫ s : ℝ, K (t, s) ∂m ∂m := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (hslice_left t ht).symm
  have hrhs : ∫ s : ℝ, ∫ t : ℝ, K (t, s) ∂m ∂m =
      MeasureTheory.riemannLiouvilleIntegral (α + β) 0 f μ := by
    have h1 : ∫ s : ℝ, ∫ t : ℝ, K (t, s) ∂m ∂m =
        ∫ s in Ioo 0 μ, ((μ - s) ^ (α + β - 1) / Real.Gamma (α + β)) • f₀ s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hslice : ∫ t : ℝ, K (t, s) ∂m = ∫ t : ℝ, (Ioo s μ).indicator
          (fun t ↦ (((μ - t) ^ (α - 1) / Real.Gamma α) *
            ((t - s) ^ (β - 1) / Real.Gamma β)) • f₀ s) t ∂m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hst : s < t
        · simp [K, S, hst, indicator_of_mem (show t ∈ Ioo s μ from ⟨hst, ht.2⟩)]
        · simp [K, S, hst]
      rw [hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_smul_const,
        integral_sub_rpow_mul_sub_rpow_Ioo hα hβ hs.2]
    rw [h1, MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [show ∀ᵐ s ∂volume.restrict (Ioo 0 μ), f s = f₀ s from hf₀_ae] with s hs
    rw [hs]
  exact ⟨hrl_int, by rw [hlhs, integral_integral_swap (f := fun t s ↦ K (t, s)) hK_int, hrhs]⟩

private lemma riemannLiouvilleIntegral_semigroup_of_one_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {α β T : ℝ} {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α + β)
    (hf : IntegrableOn f (Ioo 0 T)) {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0
        (MeasureTheory.riemannLiouvilleIntegral β 0 f) μ ∧
      MeasureTheory.riemannLiouvilleIntegral α 0
          (MeasureTheory.riemannLiouvilleIntegral β 0 f) μ =
        MeasureTheory.riemannLiouvilleIntegral (α + β) 0 f μ := by
  have hfμ : IntegrableOn f (Ioo 0 μ) := hf.mono_set (Ioo_subset_Ioo_right hμ.2)
  have hdom : IntegrableOn (fun s : ℝ ↦ (μ - s) ^ (α + β - 1) * ‖f s‖) (Ioo 0 μ) := by
    refine (hfμ.norm.const_mul (μ ^ (α + β - 1))).mono' ?_ ?_
    · exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 μ) ↦
        Or.inl (sub_pos.mpr hs.2).ne').aestronglyMeasurable measurableSet_Ioo |>.mul
          hfμ.norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le)
        (by linarith [hs.1]) (sub_nonneg.mpr hαβ)) (norm_nonneg _)
  exact riemannLiouvilleIntegral_semigroup_of_bound hα hβ hμ.1 hfμ hdom

/-- $L^1(0, T)$ Riemann–Liouville semigroup theorem at every point of $(0, T]$ when the function
is integrable on $(0, T)$ and continuous on $(0, T]$. -/
theorem riemannLiouvilleIntegral_semigroup_of_integrableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {α β T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf_int : IntegrableOn f (Ioo 0 T))
    (hf_cont : ContinuousOn f (Ioc 0 T)) {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (MeasureTheory.riemannLiouvilleIntegral β 0 f) μ =
      MeasureTheory.riemannLiouvilleIntegral (α + β) 0 f μ :=
  (riemannLiouvilleIntegral_semigroup_of_bound hα hβ hμ.1
    (hf_int.mono_set (Ioo_subset_Ioo_right hμ.2))
    (integrableOn_sub_rpow_mul_of_continuousOn (by linarith) hμ hf_int hf_cont)).2

private lemma ae_eq_zero_of_forall_integral_Ioo_eq_zero {T : ℝ} {v : ℝ → ℂ} (hT : 0 < T)
    (hv : IntegrableOn v (Ioo 0 T)) (hint : ∀ μ ∈ Ioo 0 T, ∫ t in Ioo 0 μ, v t = 0) :
    v =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hfull : ∫ t in Ioo 0 T, v t = 0 := by
    let b : ℕ → ℝ := fun k ↦ T - T / ((k : ℝ) + 2)
    have hb_mem : ∀ k : ℕ, b k ∈ Ioo 0 T := fun k ↦ by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : T / ((k : ℝ) + 2) < T := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact ⟨sub_pos.mpr hdiv, sub_lt_self T (div_pos hT (by positivity))⟩
    have hunion : Ioo 0 T = ⋃ k : ℕ, Ioo 0 (b k) := by
      ext t; simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨ht0, htT⟩ ↦ ?_, fun ⟨k, ht0, htb⟩ ↦ ⟨ht0, lt_trans htb (hb_mem k).2⟩⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (T / (T - t))
      have hpos : 0 < T - t := sub_pos.mpr htT
      have h1 : T / ((k : ℝ) + 2) < T - t := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : T < (k : ℝ) * (T - t) := (div_lt_iff₀ hpos).mp hk; nlinarith
      exact ⟨k, ht0, by dsimp only [b]; linarith⟩
    have htend : Tendsto (fun k : ℕ ↦ ∫ t in Ioo 0 (b k), v t) atTop (𝓝 (∫ t in Ioo 0 T, v t)) := by
      rw [hunion]
      refine tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioo)
        (fun k l hkl ↦ Ioo_subset_Ioo_right (by
          dsimp only [b]
          have hkl' : (k : ℝ) + 2 ≤ (l : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hkl 2
          exact sub_le_sub_left (div_le_div_of_nonneg_left hT.le (by positivity) hkl') T))
        (by rwa [← hunion])
    have hconst : (fun k : ℕ ↦ ∫ t in Ioo 0 (b k), v t) = fun _ ↦ 0 :=
      funext fun k ↦ hint (b k) (hb_mem k)
    rw [hconst, tendsto_const_nhds_iff] at htend; exact htend.symm
  have hpi : IsPiSystem (Set.range (Iic : ℝ → Set ℝ)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨min a b, by ext x; simp [le_min_iff]⟩
  have hgen : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range (Iic : ℝ → Set ℝ)) :=
    borel_eq_generateFrom_Iic ℝ
  refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hv fun s hs _ ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs =>
    rcases hs with ⟨b, rfl⟩
    rw [Measure.restrict_restrict measurableSet_Iic]
    rcases le_or_gt b 0 with hb0 | hb0
    · have hemp : Iic b ∩ Ioo 0 T = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro hxb hx0 _; linarith
      rw [hemp, setIntegral_empty]
    · rcases lt_or_ge b T with hbT | hbT
      · have hinter : Iic b ∩ Ioo 0 T = Ioc 0 b := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
          exact ⟨fun ⟨hxb, hx0, _⟩ ↦ ⟨hx0, hxb⟩,
            fun ⟨hx0, hxb⟩ ↦ ⟨hxb, hx0, lt_of_le_of_lt hxb hbT⟩⟩
        rw [hinter, integral_Ioc_eq_integral_Ioo]
        exact hint b ⟨hb0, hbT⟩
      · have hinter : Iic b ∩ Ioo 0 T = Ioo 0 T := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.2], h⟩⟩
        rw [hinter]; exact hfull
  | compl s hs ih =>
    have hfin_univ : (volume.restrict (Ioo 0 T)) Set.univ < (∞ : ℝ≥0∞) := by
      simp [Real.volume_Ioo]
    have hs_fin : (volume.restrict (Ioo 0 T)) s < (∞ : ℝ≥0∞) :=
      (measure_mono (Set.subset_univ s)).trans_lt hfin_univ
    have hadd := integral_add_compl hs hv
    rw [ih hs_fin, zero_add] at hadd
    exact hadd.trans hfull
  | iUnion f hdisj hf ih =>
    have hfin_univ : (volume.restrict (Ioo 0 T)) Set.univ < (∞ : ℝ≥0∞) := by
      simp [Real.volume_Ioo]
    have ih' : ∀ i, ∫ x in f i, v x ∂volume.restrict (Ioo 0 T) = 0 := fun i ↦
      ih i ((measure_mono (Set.subset_univ _)).trans_lt hfin_univ)
    rw [integral_iUnion hf hdisj hv.integrableOn]; simp [ih']

private lemma continuousOn_primitive_Ioo {T : ℝ} {w : ℝ → ℂ} (hw : IntegrableOn w (Ioo 0 T)) :
    ContinuousOn (fun μ ↦ ∫ t in Ioo 0 μ, w t) (Ioo 0 T) := fun μ hμ ↦ by
  have heq : (fun y ↦ ∫ t in Ioo 0 y, w t) =ᶠ[𝓝[Ioo 0 T] μ]
      fun y ↦ (∫ t in Ioo 0 (μ / 2), w t) + ∫ t in (μ / 2)..y, (Ioo 0 T).indicator w t := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (half_lt_self hμ.1) hμ.2)] with y hy
    have hunion : Ioo 0 y = Ioo 0 (μ / 2) ∪ Ico (μ / 2) y :=
      (Ioo_union_Ico_eq_Ioo (half_pos hμ.1) hy.1.le).symm
    have hdisj : Disjoint (Ioo 0 (μ / 2)) (Ico (μ / 2) y) :=
      disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht2.1 ht1.2
    have hint_y : IntegrableOn w (Ioo 0 y) := hw.mono_set (Ioo_subset_Ioo_right hy.2.le)
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
      (hint_y.mono_set (Ioo_subset_Ioo_right hy.1.le))
      (hint_y.mono_set (Ico_subset_Ioo_left (half_pos hμ.1))), integral_Ico_eq_integral_Ioo]
    congr 1
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t (ht : t ∈ Ioo (μ / 2) y) ↦
      (indicator_of_mem (show t ∈ Ioo 0 T from
        ⟨lt_trans (half_pos hμ.1) ht.1, ht.2.trans_le hy.2.le⟩) w).symm
  have hcont_int : ContinuousWithinAt
      (fun y ↦ (∫ t in Ioo 0 (μ / 2), w t) + ∫ t in (μ / 2)..y, (Ioo 0 T).indicator w t)
      (Ioo 0 T) μ := by
    refine ContinuousAt.continuousWithinAt (continuousAt_const.add ?_)
    have hint_ind : Integrable ((Ioo 0 T).indicator w) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hw
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hint_ind.intervalIntegrable)
      (μ / 2)).continuousAt
  exact hcont_int.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hμ)

private lemma eq_zero_on_Ioo_of_ae_zero {E : Type*} [NormedAddCommGroup E] {T : ℝ} {w : ℝ → E}
    (hw_cont : ContinuousOn w (Ioo 0 T)) (hw_ae : w =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    ∀ μ ∈ Ioo 0 T, w μ = 0 := fun μ hμ ↦ by
  by_contra hne
  have hmem : {t | w t ≠ 0} ∩ Ioo 0 T ∈ 𝓝 μ :=
    (hw_cont.continuousAt (isOpen_Ioo.mem_nhds hμ)).eventually_ne hne |>.and
      (isOpen_Ioo.mem_nhds hμ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hopen : IsOpen (Metric.ball μ ε ∩ Ioo 0 T) := Metric.isOpen_ball.inter isOpen_Ioo
  have hpos_vol : 0 < volume (Metric.ball μ ε ∩ Ioo 0 T) :=
    hopen.measure_pos (μ := volume) ⟨μ, Metric.mem_ball_self hε, hμ⟩
  have hnull : volume (Metric.ball μ ε ∩ Ioo 0 T) = 0 := by
    refine measure_mono_null (fun t (ht : t ∈ Metric.ball μ ε ∩ Ioo 0 T) ↦ ?_)
      ((ae_restrict_iff' measurableSet_Ioo).mp hw_ae)
    simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply, not_forall]
    exact ⟨ht.2, (hball ht.1).1⟩
  exact hpos_vol.ne' hnull

private lemma ae_eq_zero_of_riemannLiouvilleIntegral_nat_eq_zero :
    ∀ (k : ℕ), 1 ≤ k → ∀ {T : ℝ} {v : ℝ → ℂ}, 0 < T → IntegrableOn v (Ioo 0 T) →
      (∀ μ ∈ Ioo 0 T, MeasureTheory.riemannLiouvilleIntegral (k : ℝ) 0 v μ = 0) →
      v =ᵐ[volume.restrict (Ioo 0 T)] 0
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, T, v, hT, hv, hzero =>
    ae_eq_zero_of_forall_integral_Ioo_eq_zero hT hv fun μ hμ ↦ by
      simpa [Nat.cast_one, MeasureTheory.riemannLiouvilleIntegral_one] using hzero μ hμ
  | k + 2, _, T, v, hT, hv, hzero => by
    let w : ℝ → ℂ := MeasureTheory.riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) 0 v
    have hw_int : IntegrableOn w (Ioo 0 T) :=
      (riemannLiouvilleIntegral_integrable_prod (by positivity) hv).1
    have hsplit : ∀ μ ∈ Ioo 0 T, MeasureTheory.riemannLiouvilleIntegral 1 0 w μ = 0 :=
      fun μ hμ ↦ by
        have hsem := (riemannLiouvilleIntegral_semigroup_of_one_le
          (α := 1) (β := ((k + 1 : ℕ) : ℝ)) one_pos (by positivity) (by
            have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; push_cast; linarith)
          hv (Ioo_subset_Ioc_self hμ)).2
        rw [show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring] at hsem
        exact hsem.trans (hzero μ hμ)
    have hw_ae : w =ᵐ[volume.restrict (Ioo 0 T)] 0 :=
      ae_eq_zero_of_forall_integral_Ioo_eq_zero hT hw_int fun μ hμ ↦ by
        simpa [MeasureTheory.riemannLiouvilleIntegral_one] using hsplit μ hμ
    have hw_cont : ContinuousOn w (Ioo 0 T) := by
      by_cases hk0 : k = 0
      · subst hk0
        exact (continuousOn_primitive_Ioo hv).congr fun μ hμ ↦ by
          simp [w, MeasureTheory.riemannLiouvilleIntegral_one]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        refine (continuousOn_primitive_Ioo
          (riemannLiouvilleIntegral_integrable_prod hk_pos hv).1).congr fun μ hμ ↦ ?_
        have hsem := (riemannLiouvilleIntegral_semigroup_of_one_le
          (α := 1) (β := (k : ℝ)) one_pos hk_pos (by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
            linarith) hv (Ioo_subset_Ioc_self hμ)).2
        rw [show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hsem
        simpa [w, MeasureTheory.riemannLiouvilleIntegral_one] using hsem.symm
    exact ae_eq_zero_of_riemannLiouvilleIntegral_nat_eq_zero (k + 1) (by omega) hT hv
      (eq_zero_on_Ioo_of_ae_zero hw_cont hw_ae)

private lemma integrableOn_conv_and_bound {T β C : ℝ} {K u : ℝ → ℂ} (hT : 0 < T) (hβ : 0 < β)
    (hC : 0 ≤ C) (hK_meas : AEStronglyMeasurable K (volume.restrict (Ioo 0 T)))
    (hK_le : ∀ t ∈ Ioo 0 T, ‖K t‖ ≤ C * t ^ (β - 1))
    (hu_int : IntegrableOn u (Ioo 0 T)) (hu_cont : ContinuousOn u (Ioc 0 T)) :
    IntegrableOn (fun μ ↦ ∫ t in (0 : ℝ)..μ, K t * u (μ - t)) (Ioo 0 T) ∧
      ∀ μ ∈ Ioo 0 T, ‖∫ t in (0 : ℝ)..μ, K t * u (μ - t)‖ ≤
        (C * Real.Gamma β) *
          MeasureTheory.riemannLiouvilleIntegral β 0 (fun s ↦ ‖u s‖) μ := by
  let m : Measure ℝ := volume.restrict (Ioo 0 T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K₀ : ℝ → ℂ := hK_meas.mk K
  let u₀ : ℝ → ℂ := hu_int.aestronglyMeasurable.mk u
  have hK₀_ae : K =ᵐ[m] K₀ := hK_meas.ae_eq_mk
  have hu₀_ae : u =ᵐ[m] u₀ := hu_int.aestronglyMeasurable.ae_eq_mk
  let M : ℝ × ℝ → ℂ := S.indicator fun p ↦ K₀ p.2 * u₀ (p.1 - p.2)
  have hM_meas : Measurable M :=
    ((hK_meas.measurable_mk.comp measurable_snd).mul
      (hu_int.aestronglyMeasurable.measurable_mk.comp
        (measurable_fst.sub measurable_snd))).indicator hS
  have hK_le' : ∀ᵐ t ∂m, ‖K₀ t‖ ≤ C * t ^ (β - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hK₀_ae] with t ht hkt
    rw [← hkt]; exact hK_le t ht
  have hM_int : Integrable M (m.prod m) := by
    rw [integrable_prod_iff' hM_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hu_shift : IntegrableOn (fun μ ↦ u₀ (μ - s)) (Ioo s T) := by
        have h1 : IntervalIntegrable u₀ volume 0 (T - s) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hs.1, hs.2])).mpr
            ((hu_int.congr_fun_ae hu₀_ae).mono_set (Ioo_subset_Ioo_right (by linarith [hs.1])))
        have h2 : IntervalIntegrable (fun μ ↦ u₀ (μ - s)) volume s T := by
          simpa [sub_self, add_sub_cancel_right] using h1.comp_sub_right s
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp h2
      have hint : Integrable ((Ioo s T).indicator fun μ ↦ K₀ s * u₀ (μ - s)) m := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
        exact hu_shift.const_mul (K₀ s)
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
      by_cases hsμ : s < μ
      · simp [M, S, hsμ, indicator_of_mem (show μ ∈ Ioo s T from ⟨hsμ, hμ.2⟩)]
      · simp [M, S, hsμ]
    · have hpow_int : IntegrableOn (fun s : ℝ ↦ (C * ∫ r in Ioo 0 T, ‖u₀ r‖) * s ^ (β - 1))
          (Ioo 0 T) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
      have hm_swap : AEStronglyMeasurable (fun s : ℝ ↦ ∫ μ : ℝ, ‖M (μ, s)‖ ∂m) m :=
        (hM_meas.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
      refine hpow_int.mono' hm_swap ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hK_le'] with s hs hks
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : ∫ μ : ℝ, ‖M (μ, s)‖ ∂m = ∫ μ : ℝ, (Ioo s T).indicator
          (fun μ ↦ ‖K₀ s‖ * ‖u₀ (μ - s)‖) μ ∂m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
        by_cases hsμ : s < μ
        · simp [M, S, hsμ, indicator_of_mem (show μ ∈ Ioo s T from ⟨hsμ, hμ.2⟩)]
        · simp [M, S, hsμ]
      rw [h1, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le), integral_const_mul]
      have hshift_eq : ∫ μ in Ioo s T, ‖u₀ (μ - s)‖ = ∫ r in Ioo 0 (T - s), ‖u₀ r‖ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hs.2.le,
          ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2.le),
          intervalIntegral.integral_comp_sub_right (fun r ↦ ‖u₀ r‖) s, sub_self]
      have hle_T : ∫ r in Ioo 0 (T - s), ‖u₀ r‖ ≤ ∫ r in Ioo 0 T, ‖u₀ r‖ :=
        setIntegral_mono_set (hu_int.congr_fun_ae hu₀_ae).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_right (sub_le_self T hs.1.le) hx)
      calc ‖K₀ s‖ * ∫ μ in Ioo s T, ‖u₀ (μ - s)‖
          ≤ (C * s ^ (β - 1)) * ∫ r in Ioo 0 T, ‖u₀ r‖ := by
            rw [hshift_eq]; exact mul_le_mul hks hle_T (integral_nonneg fun _ ↦ norm_nonneg _)
              (mul_nonneg hC (Real.rpow_nonneg hs.1.le _))
        _ = C * (∫ r in Ioo 0 T, ‖u₀ r‖) * s ^ (β - 1) := by ring
  have hint_conv : IntegrableOn (fun μ ↦ ∫ t in (0 : ℝ)..μ, K t * u (μ - t)) (Ioo 0 T) := by
    refine hM_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
    have hsub : Ioo 0 μ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hμ.2.le
    have h1 : ∫ s : ℝ, M (μ, s) ∂m =
        ∫ s : ℝ, (Ioo 0 μ).indicator (fun s ↦ K₀ s * u₀ (μ - s)) s ∂m := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hsμ : s < μ
      · simp [M, S, hsμ, indicator_of_mem (show s ∈ Ioo 0 μ from ⟨hs.1, hsμ⟩)]
      · simp [M, S, hsμ]
    rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hK_ae_μ := ae_restrict_of_ae_restrict_of_subset hsub hK₀_ae
    have hu_shift_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 μ), u (μ - s) = u₀ (μ - s) := by
      have hu_sub : ∀ᵐ x ∂volume.restrict (Ioo 0 μ), u x = u₀ x :=
        ae_restrict_of_ae_restrict_of_subset hsub hu₀_ae
      rw [ae_restrict_iff' measurableSet_Ioo] at hu_sub ⊢
      filter_upwards [(Measure.measurePreserving_sub_left volume μ).quasiMeasurePreserving.ae
        hu_sub] with s hs hs_mem
      exact hs ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
    filter_upwards [hK_ae_μ, hu_shift_ae] with s hks hus; rw [hks, hus]
  have hbound : ∀ μ ∈ Ioo 0 T, ‖∫ t in (0 : ℝ)..μ, K t * u (μ - t)‖ ≤
      (C * Real.Gamma β) *
        MeasureTheory.riemannLiouvilleIntegral β 0 (fun s ↦ ‖u s‖) μ := fun μ hμ ↦ by
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hdom_s : IntegrableOn (fun s : ℝ ↦ (C * (μ - s) ^ (β - 1)) * ‖u s‖) (Ioo 0 μ) := by
      have h1 := (integrableOn_sub_rpow_mul_of_continuousOn (by linarith : -1 < β - 1)
        (Ioo_subset_Ioc_self hμ) hu_int hu_cont).const_mul C
      exact MeasureTheory.IntegrableOn.congr_fun h1 (fun s _ ↦ by ring) measurableSet_Ioo
    have hdom_t : IntegrableOn (fun t : ℝ ↦ (C * t ^ (β - 1)) * ‖u (μ - t)‖) (Ioo 0 μ) := by
      have hi :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mpr hdom_s).comp_sub_left μ
      have hi' : IntervalIntegrable (fun t : ℝ ↦ (C * t ^ (β - 1)) * ‖u (μ - t)‖) volume 0 μ := by
        simpa [sub_self, sub_sub_cancel] using hi.symm
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp hi'
    have hK_meas_μ : AEStronglyMeasurable (fun t : ℝ ↦ K t * u (μ - t))
        (volume.restrict (Ioo 0 μ)) :=
      (hK_meas.mono_set (Ioo_subset_Ioo_right hμ.2.le)).mul
        ((hu_cont.comp (continuousOn_const.sub continuousOn_id) fun t (ht : t ∈ Ioo 0 μ) ↦
          ⟨sub_pos.mpr ht.2, (sub_le_self μ ht.1.le).trans hμ.2.le⟩).aestronglyMeasurable
          measurableSet_Ioo)
    rw [intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo]
    calc ‖∫ t in Ioo 0 μ, K t * u (μ - t)‖
        ≤ ∫ t in Ioo 0 μ, ‖K t * u (μ - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo 0 μ, (C * t ^ (β - 1)) * ‖u (μ - t)‖ := by
          refine setIntegral_mono_on ?_ hdom_t measurableSet_Ioo fun t ht ↦ ?_
          · refine hdom_t.mono' hK_meas_μ.norm ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [norm_norm, norm_mul]
            exact mul_le_mul_of_nonneg_right (hK_le t ⟨ht.1, ht.2.trans hμ.2⟩) (norm_nonneg _)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hK_le t ⟨ht.1, ht.2.trans hμ.2⟩) (norm_nonneg _)
      _ = ∫ s in Ioo 0 μ, (C * (μ - s) ^ (β - 1)) * ‖u s‖ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hμ.1.le, ← intervalIntegral.integral_of_le hμ.1.le]
          simpa [sub_self, sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
            (fun s ↦ (C * (μ - s) ^ (β - 1)) * ‖u s‖) μ (a := 0) (b := μ))
      _ = (C * Real.Gamma β) * MeasureTheory.riemannLiouvilleIntegral β 0 (fun s ↦ ‖u s‖) μ := by
          rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [smul_eq_mul]; field_simp [hGβ.ne']
  exact ⟨hint_conv, hbound⟩

private lemma integral_Ioo_eq_of_hasDerivAt_tendsto_zero {T μ : ℝ} {φ ψ : ℝ → ℂ}
    (hμ : μ ∈ Ioo 0 T) (hψ_int : IntegrableOn ψ (Ioo 0 T))
    (hφ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt φ (ψ t) t)
    (hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ∫ t in Ioo 0 μ, ψ t = φ μ := by
  have hψ_μ : IntegrableOn ψ (Ioo 0 μ) := hψ_int.mono_set (Ioo_subset_Ioo_right hμ.2.le)
  have hftc : ∀ ε ∈ Ioo 0 μ, ∫ t in Ioo ε μ, ψ t = φ μ - φ ε := fun ε hε ↦ by
    have hcc : Icc ε μ ⊆ Ioo 0 T := fun t ht ↦ ⟨hε.1.trans_le ht.1, ht.2.trans_lt hμ.2⟩
    have hcont : ContinuousOn φ (Icc ε μ) := fun t ht ↦
      (hφ_deriv t (hcc ht)).continuousAt.continuousWithinAt
    have hint_ε : IntervalIntegrable ψ volume ε μ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.2.le).mpr
        (hψ_μ.mono_set (Ioo_subset_Ioo_left hε.1.le))
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hcont
      (fun t ht ↦ hφ_deriv t (hcc ⟨ht.1.le, ht.2.le⟩)) hint_ε
    rwa [intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo] at hi
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ φ μ - φ ε) (𝓝[>] 0) (𝓝 (φ μ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hφ_lim
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo ε μ, ψ t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioo 0 μ, ψ t)) := by
    have heq : (fun ε : ℝ ↦ ∫ t in Ioo ε μ, ψ t) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ t in Ioo 0 μ, (Ioo ε μ).indicator ψ t := by
      filter_upwards [Ioo_mem_nhdsGT hμ.1] with ε hε
      rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hε.1.le)]
    refine Tendsto.congr' heq.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖ψ t‖) ?_ ?_ hψ_μ.norm ?_
    · filter_upwards [Ioo_mem_nhdsGT hμ.1] with ε _
      exact (hψ_μ.aestronglyMeasurable).indicator measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsGT hμ.1] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      by_cases ht : t ∈ Ioo ε μ <;> simp [ht]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hev : ∀ᶠ ε in 𝓝[>] 0, (Ioo ε μ).indicator ψ t = ψ t := by
        filter_upwards [(Ioo_mem_nhdsGT ht.1 : Ioo 0 t ∈ 𝓝[>] 0)] with ε hε
        exact indicator_of_mem (show t ∈ Ioo ε μ from ⟨hε.2, ht.2⟩) ψ
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hμ.1] with ε hε; exact (hftc ε hε).symm))

private lemma riemannLiouvilleIntegral_nat_iteratedDeriv_eq {n : ℕ} {T : ℝ}
    {F g : ℝ → ℂ} (hn : 1 ≤ n) (hF_cd : ContDiffOn ℝ n F (Ioo 0 T))
    (hg_int : IntegrableOn g (Ioo 0 T)) (hg_eq : ∀ μ ∈ Ioo 0 T, iteratedDeriv n F μ = g μ)
    (hF_lim : ∀ j < n, Tendsto (iteratedDeriv j F) (𝓝[>] 0) (𝓝 0)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ μ ∈ Ioo 0 T,
      MeasureTheory.riemannLiouvilleIntegral (k : ℝ) 0 g μ = iteratedDeriv (n - k) F μ := by
  have hderiv_step : ∀ j < n, ∀ t ∈ Ioo 0 T,
      HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F t) t := fun j hj t ht ↦ by
    have hcd : ContDiffAt ℝ n F t := hF_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hd := ((hcd.iteratedDifferentiableAt).differentiableAt_iteratedDeriv hj).hasDerivAt
    simpa only [iteratedDeriv_succ] using hd
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    intro μ hμ
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with rfl | hk_pos
    · simp only [zero_add, Nat.cast_one, MeasureTheory.riemannLiouvilleIntegral_one]
      exact integral_Ioo_eq_of_hasDerivAt_tendsto_zero hμ hg_int (fun t ht ↦ by
        have h := hderiv_step (n - 1) (by omega) t ht
        rwa [Nat.sub_add_cancel hn, hg_eq t ht] at h) (hF_lim (n - 1) (by omega))
    · have hk1' : 1 ≤ k := hk_pos
      have hkn' : k ≤ n := Nat.le_of_succ_le hkn
      let w : ℝ → ℂ := MeasureTheory.riemannLiouvilleIntegral (k : ℝ) 0 g
      have hw_int : IntegrableOn w (Ioo 0 T) :=
        (riemannLiouvilleIntegral_integrable_prod (by exact_mod_cast hk1') hg_int).1
      have hsem : MeasureTheory.riemannLiouvilleIntegral ((k + 1 : ℕ) : ℝ) 0 g μ =
          ∫ t in Ioo 0 μ, w t := by
        have h1 := (riemannLiouvilleIntegral_semigroup_of_one_le
          (α := 1) (β := (k : ℝ)) one_pos (by exact_mod_cast hk1') (by
            have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1'
            linarith [hk1r])
          hg_int (Ioo_subset_Ioc_self hμ)).2
        rw [show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at h1
        simpa only [w, MeasureTheory.riemannLiouvilleIntegral_one] using h1.symm
      rw [hsem]
      refine integral_Ioo_eq_of_hasDerivAt_tendsto_zero hμ hw_int (fun t ht ↦ ?_)
        (hF_lim (n - (k + 1)) (by omega))
      have h := hderiv_step (n - (k + 1)) (by omega) t ht
      rw [show n - (k + 1) + 1 = n - k by omega, ← ih hk1' hkn' t ht] at h
      exact h

private lemma eq_zero_of_ae_eq_riemannLiouvilleIntegral_conv {a T β C : ℝ} {K u : ℝ → ℂ}
    (ha : 0 < a) (hT : 0 < T) (hβ : 0 < β) (hC : 0 ≤ C)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Ioo 0 T)))
    (hK_le : ∀ t ∈ Ioo 0 T, ‖K t‖ ≤ C * t ^ (β - 1))
    (hu_int : IntegrableOn u (Ioo 0 T)) (hu_cont : ContinuousOn u (Ioc 0 T))
    (hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)]
      MeasureTheory.riemannLiouvilleIntegral a 0
        (fun μ ↦ ∫ t in (0 : ℝ)..μ, K t * u (μ - t))) :
    ∀ μ ∈ Ioc 0 T, u μ = 0 := by
  let g : ℝ → ℂ := fun μ ↦ ∫ t in (0 : ℝ)..μ, K t * u (μ - t)
  obtain ⟨hg_int, hg_bound⟩ :=
    integrableOn_conv_and_bound hT hβ hC hK_meas hK_le hu_int hu_cont
  have hg_rl : ∀ᵐ μ ∂volume.restrict (Ioo 0 T), MeasureTheory.RiemannLiouvilleIntegrable a 0 g μ :=
    (riemannLiouvilleIntegral_integrable_prod ha hg_int).2
  have hu_norm_int : IntegrableOn (fun s ↦ ‖u s‖) (Ioo 0 T) := hu_int.norm
  have hu_norm_cont : ContinuousOn (fun s ↦ ‖u s‖) (Ioc 0 T) := hu_cont.norm
  let v : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral β 0 (fun s ↦ ‖u s‖)
  obtain ⟨_, hv_rl⟩ := riemannLiouvilleIntegral_integrable_prod ha
    (riemannLiouvilleIntegral_integrable_prod hβ hu_norm_int).1
  have hu_ico_int : IntegrableOn (fun s ↦ ‖u s‖) (Ico 0 T) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]; exact hu_norm_int
  have hae_step : ∀ᵐ μ ∂volume.restrict (Ico 0 T),
      ‖u μ‖ ≤ (0 : ℝ → ℝ) μ + (C * Real.Gamma β / Real.Gamma (a + β)) *
        ∫ s in (0 : ℝ)..μ, (μ - s) ^ ((a + β) - 1) * ‖u s‖ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    filter_upwards [hu_ae, hg_rl, hv_rl, ae_restrict_mem measurableSet_Ioo]
      with μ hμ_eq hμ_g hμ_v hμ
    have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hGaβ : 0 < Real.Gamma (a + β) := Real.Gamma_pos_of_pos (add_pos ha hβ)
    have hnorm_le : ‖MeasureTheory.riemannLiouvilleIntegral a 0 g μ‖ ≤
        MeasureTheory.riemannLiouvilleIntegral a 0 (fun τ ↦ ‖g τ‖) μ := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg
        (sub_nonneg.mpr hτ.2.le) _) hGa.le), smul_eq_mul]
    have hg_norm_rl : IntegrableOn (fun τ ↦ ((μ - τ) ^ (a - 1) / Real.Gamma a) • ‖g τ‖)
        (Ioo 0 μ) := by
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hμ_g
      refine IntegrableOn.congr_fun hμ_g.norm (fun τ hτ ↦ ?_) measurableSet_Ioo
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg
        (sub_nonneg.mpr hτ.2.le) _) hGa.le), smul_eq_mul]
    have hv_mul_rl : IntegrableOn
        (fun τ ↦ ((μ - τ) ^ (a - 1) / Real.Gamma a) • ((C * Real.Gamma β) * v τ))
        (Ioo 0 μ) := by
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hμ_v
      refine MeasureTheory.IntegrableOn.congr_fun (hμ_v.const_mul (C * Real.Gamma β))
        (fun τ _ ↦ ?_) measurableSet_Ioo
      rw [smul_eq_mul, smul_eq_mul]; ring
    have hmono : MeasureTheory.riemannLiouvilleIntegral a 0 (fun τ ↦ ‖g τ‖) μ ≤
        MeasureTheory.riemannLiouvilleIntegral a 0 (fun τ ↦ (C * Real.Gamma β) * v τ) μ := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
      refine setIntegral_mono_on hg_norm_rl hv_mul_rl measurableSet_Ioo fun τ hτ ↦ ?_
      have hpos : 0 ≤ (μ - τ) ^ (a - 1) / Real.Gamma a :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hGa.le
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hg_bound τ ⟨hτ.1, hτ.2.trans hμ.2⟩) hpos
    have hsem := riemannLiouvilleIntegral_semigroup_of_integrableOn ha hβ hu_norm_int hu_norm_cont
      (Ioo_subset_Ioc_self hμ)
    have hrew : MeasureTheory.riemannLiouvilleIntegral a 0 (fun τ ↦ (C * Real.Gamma β) * v τ) μ =
        (C * Real.Gamma β / Real.Gamma (a + β)) *
          ∫ s in (0 : ℝ)..μ, (μ - s) ^ ((a + β) - 1) * ‖u s‖ := by
      have hsm : (fun τ ↦ (C * Real.Gamma β) * v τ) = (C * Real.Gamma β) • v :=
        funext fun τ ↦ (smul_eq_mul _ _).symm
      rw [hsm, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul, hsem,
        MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul,
        intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul]; field_simp [hGaβ.ne']
    rw [hμ_eq]
    calc ‖MeasureTheory.riemannLiouvilleIntegral a 0 g μ‖
        ≤ MeasureTheory.riemannLiouvilleIntegral a 0 (fun τ ↦ ‖g τ‖) μ := hnorm_le
      _ ≤ MeasureTheory.riemannLiouvilleIntegral a 0 (fun τ ↦ (C * Real.Gamma β) * v τ) μ := hmono
      _ = (0 : ℝ → ℝ) μ + (C * Real.Gamma β / Real.Gamma (a + β)) *
            ∫ s in (0 : ℝ)..μ, (μ - s) ^ ((a + β) - 1) * ‖u s‖ := by
          rw [hrew, Pi.zero_apply, zero_add]
  have hgron := MeasureTheory.ae_fractional_gronwall_Ico (add_pos ha hβ)
    (locallyIntegrableOn_const (0 : ℝ)) hu_ico_int.locallyIntegrableOn
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (fun _ _ ↦ by positivity) monotoneOn_const hae_step
  have hae_zero : u =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
    filter_upwards [hgron] with μ hμ
    have hμ0 : ‖u μ‖ ≤ 0 := by
      simpa [intervalIntegral.integral_zero] using hμ
    exact norm_eq_zero.mp (le_antisymm hμ0 (norm_nonneg _))
  have hIoo := eq_zero_on_Ioo_of_ae_zero (hu_cont.mono Ioo_subset_Ioc_self) hae_zero
  intro μ hμ
  rcases hμ.2.eq_or_lt with hμT_eq | hμT
  · rw [hμT_eq]
    have hT_mem : T ∈ closure (Ioo 0 T) := by
      rw [closure_Ioo (ne_of_lt hT)]; exact ⟨le_of_lt hT, le_rfl⟩
    have hlim : Tendsto u (𝓝[Ioo 0 T] T) (𝓝 (u T)) :=
      (hu_cont T ⟨hT, le_rfl⟩).mono_left (nhdsWithin_mono T Ioo_subset_Ioc_self)
    have hzero_lim : Tendsto u (𝓝[Ioo 0 T] T) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht; exact (hIoo t ht).symm)
    have : NeBot (𝓝[Ioo 0 T] T) := mem_closure_iff_nhdsWithin_neBot.mp hT_mem
    exact tendsto_nhds_unique hlim hzero_lim
  · exact hIoo μ ⟨hμ.1, hμT⟩

/-- General Volterra–Gronwall uniqueness theorem for Riemann–Liouville fractional
integro-differential equations on $(0, T]$ of order $n - 1 < a \le n$ ($n \ge 1$). -/
theorem eq_zero_of_rlDeriv_eq_conv {n : ℕ} {a T β C : ℝ} {K u : ℝ → ℂ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ))
    (hT : 0 < T) (hβ : 0 < β) (hC : 0 ≤ C)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Ioo 0 T)))
    (hK_le : ∀ t ∈ Ioo 0 T, ‖K t‖ ≤ C * t ^ (β - 1))
    (hu_int : IntegrableOn u (Ioo 0 T)) (hu_cont : ContinuousOn u (Ioc 0 T))
    (hF_cd : ContDiffOn ℝ n
      (if a = (n : ℝ) then u else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u)
      (Ioo 0 T))
    (hu_init : ∀ r ∈ Icc 1 n, Tendsto (rlInitTrace n r a u) (𝓝[>] 0) (𝓝 0))
    (hu_eq : ∀ μ ∈ Ioo 0 T, rlDeriv n a u μ = ∫ t in (0 : ℝ)..μ, K t * u (μ - t)) :
    ∀ μ ∈ Ioc 0 T, u μ = 0 := by
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hn1]
  let g : ℝ → ℂ := fun μ ↦ ∫ t in (0 : ℝ)..μ, K t * u (μ - t)
  obtain ⟨hg_int, _⟩ := integrableOn_conv_and_bound hT hβ hC hK_meas hK_le hu_int hu_cont
  let F : ℝ → ℂ :=
    if a = (n : ℝ) then u else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u
  have hF_eq : ∀ μ ∈ Ioo 0 T, iteratedDeriv n F μ = g μ := fun μ hμ ↦ by
    have heq := hu_eq μ hμ
    by_cases ha_eq : a = (n : ℝ)
    · simp only [F, ite_eq_left ha_eq]; rwa [ha_eq, rlDeriv_of_eq] at heq
    · simp only [F, ite_eq_right ha_eq]
      rwa [rlDeriv_of_ne ha_eq, MeasureTheory.riemannLiouvilleDerivOrder_def] at heq
  have hF_lim : ∀ j < n, Tendsto (iteratedDeriv j F) (𝓝[>] 0) (𝓝 0) := fun j hj ↦ by
    have hinit := hu_init (n - j) ⟨by omega, by omega⟩
    have hsub : n - (n - j) = j := Nat.sub_sub_self (le_of_lt hj)
    have hfn : rlInitTrace n (n - j) a u = iteratedDeriv j F := by
      ext y
      by_cases ha_eq : a = (n : ℝ)
      · subst ha_eq; simp [F, rlInitTrace_of_eq, hsub]
      · simp [F, ite_eq_right ha_eq, rlInitTrace_of_ne ha_eq, hsub]
    rwa [hfn] at hinit
  have hFn := riemannLiouvilleIntegral_nat_iteratedDeriv_eq hn hF_cd hg_int hF_eq hF_lim n hn le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at hFn
  have hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)] MeasureTheory.riemannLiouvilleIntegral a 0 g := by
    rcases hhi.eq_or_lt with ha_eq | hlt
    · subst ha_eq
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun μ hμ ↦ ?_)
      have hFn' := hFn μ hμ
      rw [ite_eq_left rfl] at hFn'
      exact hFn'.symm
    · have hF_rl : ∀ μ ∈ Ioo 0 T,
          F μ = MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u μ :=
        fun _ _ ↦ by simp only [F, ite_eq_right hlt.ne]
      let Ig : ℝ → ℂ := MeasureTheory.riemannLiouvilleIntegral a 0 g
      let v : ℝ → ℂ := u - Ig
      have hv_int : IntegrableOn v (Ioo 0 T) :=
        hu_int.sub (riemannLiouvilleIntegral_integrable_prod ha hg_int).1
      have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr hlt
      have hv_na : ∀ μ ∈ Ioo 0 T,
          MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 v μ = 0 := fun μ hμ ↦ by
        have hu_rl : MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 u μ :=
          riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn hna_pos hu_int hu_cont
            (Ioo_subset_Ioc_self hμ)
        obtain ⟨hIg_rl, hsem_g⟩ := riemannLiouvilleIntegral_semigroup_of_one_le
          (α := (n : ℝ) - a) (β := a) hna_pos ha
          (by rw [sub_add_cancel]; exact_mod_cast hn) hg_int (Ioo_subset_Ioc_self hμ)
        rw [MeasureTheory.riemannLiouvilleIntegral_sub hu_rl hIg_rl]
        rw [show (n : ℝ) - a + a = (n : ℝ) by ring] at hsem_g
        rw [← hF_rl μ hμ, hsem_g, hFn μ hμ, sub_self]
      have hn_v : ∀ μ ∈ Ioo 0 T,
          MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 v μ = 0 := fun μ hμ ↦ by
        have hsem_v := (riemannLiouvilleIntegral_semigroup_of_one_le
          (α := a) (β := (n : ℝ) - a) ha hna_pos
          (by rw [add_sub_cancel]; exact_mod_cast hn) hv_int (Ioo_subset_Ioc_self hμ)).2
        rw [show a + ((n : ℝ) - a) = (n : ℝ) by ring] at hsem_v
        have h0 : MeasureTheory.riemannLiouvilleIntegral a 0 (fun _ : ℝ ↦ (0 : ℂ)) μ = 0 :=
          MeasureTheory.riemannLiouvilleIntegral_zero a 0 μ
        rw [← hsem_v, MeasureTheory.riemannLiouvilleIntegral_congr (fun τ (hτ : τ ∈ Ioo 0 μ) ↦
          hv_na τ ⟨hτ.1, hτ.2.trans hμ.2⟩), h0]
      have hv_ae := ae_eq_zero_of_riemannLiouvilleIntegral_nat_eq_zero n hn hT hv_int hn_v
      filter_upwards [hv_ae] with μ hμ; exact sub_eq_zero.mp hμ
  exact eq_zero_of_ae_eq_riemannLiouvilleIntegral_conv ha hT hβ hC hK_meas hK_le hu_int hu_cont
    hu_ae

/-- General Volterra–Gronwall uniqueness theorem for Caputo fractional integro-differential
equations on $(0, T]$ of order $n - 1 < a \le n$ ($n \ge 1$). -/
theorem eq_zero_of_caputoDeriv_eq_conv {n : ℕ} {a T β C : ℝ} {K u : ℝ → ℂ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a) (hhi : a ≤ (n : ℝ))
    (hT : 0 < T) (hβ : 0 < β) (hC : 0 ≤ C)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Ioo 0 T)))
    (hK_le : ∀ t ∈ Ioo 0 T, ‖K t‖ ≤ C * t ^ (β - 1))
    (hu_int : IntegrableOn u (Ioo 0 T)) (hu_cont : ContinuousOn u (Ioc 0 T))
    (hu_cd : ContDiffOn ℝ n u (Ioo 0 T))
    (hu_nd : IntegrableOn (iteratedDeriv n u) (Ioo 0 T))
    (hu_init : ∀ r ∈ Finset.range n, Tendsto (iteratedDeriv r u) (𝓝[>] 0) (𝓝 0))
    (hu_eq : ∀ μ ∈ Ioo 0 T, caputoDeriv n a u μ = ∫ t in (0 : ℝ)..μ, K t * u (μ - t)) :
    ∀ μ ∈ Ioc 0 T, u μ = 0 := by
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hn1]
  let g : ℝ → ℂ := fun μ ↦ ∫ t in (0 : ℝ)..μ, K t * u (μ - t)
  have hFn := riemannLiouvilleIntegral_nat_iteratedDeriv_eq hn hu_cd hu_nd
    (fun _ _ ↦ rfl) (fun j hj ↦ hu_init j (Finset.mem_range.mpr hj)) n hn le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at hFn
  have hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)] MeasureTheory.riemannLiouvilleIntegral a 0 g := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun μ hμ ↦ ?_)
    rcases hhi.eq_or_lt with rfl | hlt
    · have hcongr : MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g μ =
          MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 (iteratedDeriv n u) μ :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦ by
          have h := hu_eq τ ⟨hτ.1, hτ.2.trans hμ.2⟩; rw [caputoDeriv_of_eq] at h; exact h.symm
      rw [hcongr, hFn μ hμ]
    · have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr hlt
      have hcongr : MeasureTheory.riemannLiouvilleIntegral a 0 g μ =
          MeasureTheory.riemannLiouvilleIntegral a 0
            (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (iteratedDeriv n u)) μ :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦ by
          have h := hu_eq τ ⟨hτ.1, hτ.2.trans hμ.2⟩
          rw [caputoDeriv_of_lt hlt, MeasureTheory.caputoDerivOrder_def] at h; exact h.symm
      have hsem := (riemannLiouvilleIntegral_semigroup_of_one_le
        (α := a) (β := (n : ℝ) - a) ha hna_pos
        (by rw [add_sub_cancel]; exact_mod_cast hn) hu_nd (Ioo_subset_Ioc_self hμ)).2
      rw [show a + ((n : ℝ) - a) = (n : ℝ) by ring] at hsem
      rw [hcongr, hsem, hFn μ hμ]
  exact eq_zero_of_ae_eq_riemannLiouvilleIntegral_conv ha hT hβ hC hK_meas hK_le hu_int hu_cont
    hu_ae

end Papers.arxiv_2411_00014
