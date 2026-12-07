module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofeng Lin, Yanqi Qiu, Kai Wang, "Number
   rigid determinantal point processes induced by generalized Cantor sets", arXiv:2407.14168v1,
   https://arxiv.org/abs/2407.14168. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.Determinantal.Basic
public import PaperLib.Probability.PointProcess.DeterminantalExistence
public import Papers.arxiv_2407_14168.SoshnikovPointConfig
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Determinantal Point Process Existence for Fourier Projection and Mercer Contraction Kernels

This module completes the proof of `IsDeterminantalPointProcess` for
`Papers.arxiv_2407_14168.soshnikovPointConfigLaw` (via multilinear polarization and π-system
measure extension) and establishes the Mercer contraction property and existence of determinantal
point processes for translation-invariant Fourier projection kernels `fourierIndicatorKernel A` of
finite-volume Borel sets `A ⊆ ℝ` (Macchi–Soshnikov–Shirai–Takahashi).

## Main declarations

- `Papers.arxiv_2407_14168.isMercerContractionKernel_fourierIndicatorKernel`: every finite-volume
  Borel set `A ⊆ ℝ` induces a Mercer Hermitian positive-semidefinite contraction kernel
  `fourierIndicatorKernel A` with respect to Lebesgue measure `volume`.
- `Papers.arxiv_2407_14168.isDeterminantalPointProcess_soshnikovPointConfigLaw`: proof that
  `soshnikovPointConfigLaw hK` satisfies `ProbabilityTheory.IsDeterminantalPointProcess μ K` for
  any Mercer contraction kernel `K` on a proper metric Borel space.
- `Papers.arxiv_2407_14168.fourierIndicatorDPP`,
  `Papers.arxiv_2407_14168.isProbabilityMeasure_fourierIndicatorDPP`,
  `Papers.arxiv_2407_14168.isDeterminantalPointProcess_fourierIndicatorDPP`: canonical
  determinantal point process on `PointConfig ℝ` for `fourierIndicatorKernel A`.
-/

public section

namespace Papers.arxiv_2407_14168

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal FourierTransform NNReal ProbabilityTheory Topology

/-! ### Mercer contraction property for `fourierIndicatorKernel A` -/

section FourierMercer

private lemma integrable_of_isBounded_support_complex {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hf_supp : IsBounded (Function.support f)) :
    Integrable f volume := by
  obtain ⟨C, hC⟩ := hf_bdd
  obtain ⟨R, hR⟩ := hf_supp.subset_closedBall (0 : ℝ)
  let B : Set ℝ := Metric.closedBall (0 : ℝ) R
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B < ∞ := (isCompact_closedBall (0 : ℝ) R).measure_lt_top
  have hdom : Integrable (fun x : ℝ ↦ B.indicator (fun _ : ℝ ↦ max C 0) x) volume :=
    (integrableOn_const hB_fin.ne).integrable_indicator hBm
  refine Integrable.mono' hdom hf_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact (hC x).trans (le_max_left C 0)
  · have hx0 : f x = 0 := by
      by_contra hne
      exact hx (hR (Function.mem_support.mpr hne))
    simp [indicator_of_notMem hx, hx0]

private lemma memLp_two_of_isBounded_support_complex {f : ℝ → ℂ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hf_supp : IsBounded (Function.support f)) :
    MemLp f 2 volume := by
  obtain ⟨C, hC⟩ := hf_bdd
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  obtain ⟨R, hR⟩ := hf_supp.subset_closedBall (0 : ℝ)
  let B : Set ℝ := Metric.closedBall (0 : ℝ) R
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B < ∞ := (isCompact_closedBall (0 : ℝ) R).measure_lt_top
  rw [memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable]
  have hdom : Integrable (fun x : ℝ ↦ B.indicator (fun _ : ℝ ↦ C₀ ^ 2) x) volume :=
    (integrableOn_const hB_fin.ne).integrable_indicator hBm
  refine Integrable.mono' hdom (hf_meas.aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC x).trans (le_max_left C 0)) 2
  · have hx0 : f x = 0 := by
      by_contra hne
      exact hx (hR (Function.mem_support.mpr hne))
    simp [indicator_of_notMem hx, hx0]

/-- Every finite-volume Borel set `A ⊆ ℝ` induces a Mercer Hermitian positive-semidefinite
contraction kernel `fourierIndicatorKernel A` with respect to Lebesgue measure `volume`. -/
theorem isMercerContractionKernel_fourierIndicatorKernel {A : Set ℝ}
    (hA : MeasurableSet A) (hA_fin : volume A < ∞) :
    IsMercerContractionKernel (volume : Measure ℝ) (fourierIndicatorKernel A) := by
  have hK_cont : Continuous (Function.uncurry (fourierIndicatorKernel A)) :=
    continuous_fourierIndicatorKernel hA hA_fin
  refine isMercerContractionKernel_iff.mpr
    ⟨hK_cont.measurable, hK_cont.continuousOn, ?_, ?_⟩
  · intro x _ y _
    exact isHermitianKernel_fourierIndicatorKernel hA hA_fin y x
  · intro f hf_meas ⟨C, hC⟩ hf_supp
    let C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right C 0
    have hf_le : ∀ x, ‖f x‖ ≤ C₀ := fun x ↦ (hC x).trans (le_max_left C 0)
    have hf_int : Integrable f volume :=
      integrable_of_isBounded_support_complex hf_meas ⟨C, hC⟩ hf_supp
    have hf_L2 : MemLp f 2 volume :=
      memLp_two_of_isBounded_support_complex hf_meas ⟨C, hC⟩ hf_supp
    obtain ⟨R, hR⟩ := hf_supp.subset_closedBall (0 : ℝ)
    let B : Set ℝ := Metric.closedBall (0 : ℝ) R
    have hBm : MeasurableSet B := measurableSet_closedBall
    have hB_fin : volume B < ∞ := (isCompact_closedBall (0 : ℝ) R).measure_lt_top
    let G : ℝ × (ℝ × ℝ) → ℂ := fun p ↦
      (A.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.1) *
        (starRingEnd ℂ (f p.2.1 * (Real.fourierChar (p.1 * p.2.1) : ℂ)) *
          (f p.2.2 * (Real.fourierChar (p.1 * p.2.2) : ℂ)))
    have hG_meas : Measurable G := by
      have hm_ind : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ A.indicator (fun _ : ℝ ↦ (1 : ℂ)) p.1) :=
        (measurable_const.indicator hA).comp measurable_fst
      have hm_fc1 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ (Real.fourierChar (p.1 * p.2.1) : ℂ)) :=
        Continuous.measurable (by fun_prop)
      have hm_fc2 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ (Real.fourierChar (p.1 * p.2.2) : ℂ)) :=
        Continuous.measurable (by fun_prop)
      have hm_f1 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ f p.2.1) :=
        hf_meas.comp (measurable_fst.comp measurable_snd)
      have hm_f2 : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ f p.2.2) :=
        hf_meas.comp (measurable_snd.comp measurable_snd)
      exact hm_ind.mul ((continuous_star.measurable.comp (hm_f1.mul hm_fc1)).mul
        (hm_f2.mul hm_fc2))
    have hG_int : Integrable G (volume.prod (volume.prod volume)) := by
      have hA_int : Integrable (fun ξ : ℝ ↦ A.indicator (fun _ : ℝ ↦ (1 : ℝ)) ξ) volume :=
        (integrableOn_const hA_fin.ne).integrable_indicator hA
      have hB_int : Integrable (fun x : ℝ ↦ B.indicator (fun _ : ℝ ↦ C₀) x) volume :=
        (integrableOn_const hB_fin.ne).integrable_indicator hBm
      have hBB_int : Integrable (fun q : ℝ × ℝ ↦
          B.indicator (fun _ : ℝ ↦ C₀) q.1 * B.indicator (fun _ : ℝ ↦ C₀) q.2)
          (volume.prod volume) := hB_int.mul_prod hB_int
      have hdom_int : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
          A.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1 *
            (B.indicator (fun _ : ℝ ↦ C₀) p.2.1 * B.indicator (fun _ : ℝ ↦ C₀) p.2.2))
          (volume.prod (volume.prod volume)) := hA_int.mul_prod hBB_int
      refine Integrable.mono' hdom_int hG_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rcases p with ⟨ξ, x, y⟩
      have hfB (z : ℝ) : ‖f z‖ ≤ B.indicator (fun _ : ℝ ↦ C₀) z := by
        by_cases hz : z ∈ B
        · rw [indicator_of_mem hz]; exact hf_le z
        · have hz0 : f z = 0 := by
            by_contra hne
            exact hz (hR (Function.mem_support.mpr hne))
          simp [indicator_of_notMem hz, hz0]
      have hA_norm : ‖A.indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ‖ =
          A.indicator (fun _ : ℝ ↦ (1 : ℝ)) ξ := by
        by_cases hξ : ξ ∈ A <;> simp [hξ]
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul, Circle.norm_coe,
        Circle.norm_coe, mul_one, mul_one, hA_norm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfB x) (hfB y) (norm_nonneg _) (indicator_nonneg (fun _ _ ↦ hC₀) _))
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hG_eq_kernel (ξ x y : ℝ) :
        G (ξ, (x, y)) =
          starRingEnd ℂ (f x) * f y *
            ((Real.fourierChar (-(ξ * (x - y))) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ) := by
      dsimp only [G]
      rw [map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
      have hch : (Real.fourierChar (-(ξ * x)) : ℂ) * (Real.fourierChar (ξ * y) : ℂ) =
          (Real.fourierChar (-(ξ * (x - y))) : ℂ) := by
        rw [← Circle.coe_mul (Real.fourierChar _) (Real.fourierChar _), ← AddChar.map_add_eq_mul]
        congr 2
        ring
      calc
        A.indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ *
            (starRingEnd ℂ (f x) * (Real.fourierChar (-(ξ * x)) : ℂ) *
              (f y * (Real.fourierChar (ξ * y) : ℂ)))
          = starRingEnd ℂ (f x) * f y *
              (((Real.fourierChar (-(ξ * x)) : ℂ) * (Real.fourierChar (ξ * y) : ℂ)) *
                A.indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ) := by ring
        _ = _ := by rw [hch]
    have h_inner_ξ (x y : ℝ) :
        (∫ ξ : ℝ, G (ξ, (x, y)) ∂volume) =
          starRingEnd ℂ (f x) * fourierIndicatorKernel A x y * f y := by
      simp_rw [hG_eq_kernel, integral_const_mul]
      rw [fourierIndicatorKernel_def, Real.fourier_real_eq]
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    have h_way1 :
        ∫ p : ℝ × (ℝ × ℝ), G p ∂(volume.prod (volume.prod volume)) =
          ∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * fourierIndicatorKernel A x y * f y ∂volume
            ∂volume := by
      rw [integral_prod_symm _ hG_int]
      simp_rw [h_inner_ξ]
      have hprod_int : Integrable (fun q : ℝ × ℝ ↦
          starRingEnd ℂ (f q.1) * fourierIndicatorKernel A q.1 q.2 * f q.2)
          (volume.prod volume) := by
        have h_eq : (fun q : ℝ × ℝ ↦
            starRingEnd ℂ (f q.1) * fourierIndicatorKernel A q.1 q.2 * f q.2) =
            fun q : ℝ × ℝ ↦ ∫ ξ : ℝ, G (ξ, q) ∂volume := funext fun q ↦ (h_inner_ξ q.1 q.2).symm
        rw [h_eq]
        exact hG_int.integral_prod_right
      exact integral_prod _ hprod_int
    have h_inner_q (ξ : ℝ) :
        (∫ q : ℝ × ℝ, G (ξ, q) ∂(volume.prod volume)) =
          A.indicator (fun _ : ℝ ↦ ((‖𝓕 f (-ξ)‖ ^ 2 : ℝ) : ℂ)) ξ := by
      let g₁ : ℝ → ℂ := fun x ↦ starRingEnd ℂ (f x * (Real.fourierChar (ξ * x) : ℂ))
      let g₂ : ℝ → ℂ := fun y ↦ f y * (Real.fourierChar (ξ * y) : ℂ)
      have hg₂_int : Integrable g₂ volume := by
        have hc : Continuous fun y : ℝ ↦ (Real.fourierChar (ξ * y) : ℂ) := by fun_prop
        refine Integrable.mono' hf_int.norm
          (hf_int.aestronglyMeasurable.mul hc.aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ ?_)
        simp [g₂, Circle.norm_coe]
      have hg₁_int : Integrable g₁ volume := by
        simpa [g₁, g₂] using Complex.conjCLE.toContinuousLinearMap.integrable_comp hg₂_int
      have hg₂_eq : ∫ y : ℝ, g₂ y ∂volume = 𝓕 f (-ξ) := by
        rw [Real.fourier_real_eq]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [g₂]
        rw [Circle.smul_def, smul_eq_mul, mul_neg, neg_neg, mul_comm y ξ, mul_comm]
      have hg₁_eq : ∫ x : ℝ, g₁ x ∂volume = starRingEnd ℂ (𝓕 f (-ξ)) := by
        dsimp only [g₁]
        rw [integral_conj, show (fun x ↦ f x * (Real.fourierChar (ξ * x) : ℂ)) = g₂ from rfl,
          hg₂_eq]
      have hG_split : (fun q : ℝ × ℝ ↦ G (ξ, q)) =
          fun q : ℝ × ℝ ↦ A.indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ * (g₁ q.1 * g₂ q.2) := rfl
      rw [hG_split, integral_const_mul, integral_prod_mul (f := g₁) (g := g₂), hg₁_eq, hg₂_eq]
      have hconj_mul : starRingEnd ℂ (𝓕 f (-ξ)) * 𝓕 f (-ξ) = ((‖𝓕 f (-ξ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]
        norm_cast
      rw [hconj_mul]
      by_cases hξ : ξ ∈ A
      · rw [indicator_of_mem hξ, indicator_of_mem hξ, one_mul]
      · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, zero_mul]
    have hF_L2 : MemLp (𝓕 f) 2 volume := hf_int.memLp_fourier_two hf_L2
    have hF_sq_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hF_L2.aestronglyMeasurable).mp hF_L2
    have hF_neg_sq_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 f (-ξ)‖ ^ 2) volume :=
      hF_sq_int.comp_neg
    have h_way2 :
        ∫ p : ℝ × (ℝ × ℝ), G p ∂(volume.prod (volume.prod volume)) =
          ((∫ ξ in A, ‖𝓕 f (-ξ)‖ ^ 2 ∂volume : ℝ) : ℂ) := by
      rw [integral_prod _ hG_int]
      have h_inner_q' : (fun ξ : ℝ ↦ ∫ q : ℝ × ℝ, G (ξ, q) ∂(volume.prod volume)) =
          A.indicator (fun ξ : ℝ ↦ ((‖𝓕 f (-ξ)‖ ^ 2 : ℝ) : ℂ)) := by
        ext ξ
        rw [h_inner_q ξ]
        by_cases hξ : ξ ∈ A <;> simp [hξ]
      rw [h_inner_q', integral_indicator hA]
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integral_comp_comm (μ := volume.restrict A) hF_neg_sq_int.integrableOn
    have h_eq_re :
        (∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * fourierIndicatorKernel A x y * f y ∂volume
            ∂volume).re =
          ∫ ξ in A, ‖𝓕 f (-ξ)‖ ^ 2 ∂volume := by
      have h_eq_c :
          ∫ x : ℝ, ∫ y : ℝ, starRingEnd ℂ (f x) * fourierIndicatorKernel A x y * f y ∂volume
              ∂volume =
            ((∫ ξ in A, ‖𝓕 f (-ξ)‖ ^ 2 ∂volume : ℝ) : ℂ) := h_way1.symm.trans h_way2
      rw [h_eq_c, Complex.ofReal_re]
    rw [h_eq_re]
    refine ⟨setIntegral_nonneg hA fun _ _ ↦ sq_nonneg _, ?_⟩
    have h_le_full :
        ∫ ξ in A, ‖𝓕 f (-ξ)‖ ^ 2 ∂volume ≤ ∫ ξ : ℝ, ‖𝓕 f (-ξ)‖ ^ 2 ∂volume :=
      setIntegral_le_integral hF_neg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h_neg_eq : ∫ ξ : ℝ, ‖𝓕 f (-ξ)‖ ^ 2 ∂volume = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ∂volume :=
      integral_neg_eq_self (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume
    have h_planch_sq : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ∂volume = ∫ x : ℝ, ‖f x‖ ^ 2 ∂volume := by
      have h1 : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ∂volume =
          ∫ ξ : ℝ, ‖(𝓕 (hf_L2.toLp f) : Lp ℂ 2 volume) ξ‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hf_int.coeFn_fourier_toLp hf_L2] with ξ hξ
        rw [hξ]
      have h2 : ∫ x : ℝ, ‖f x‖ ^ 2 ∂volume = ∫ x : ℝ, ‖(hf_L2.toLp f) x‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hf_L2.coeFn_toLp] with x hx
        rw [hx]
      have hnorm_eq : ‖(𝓕 (hf_L2.toLp f) : Lp ℂ 2 volume)‖ = ‖hf_L2.toLp f‖ :=
        Lp.norm_fourier_eq (hf_L2.toLp f)
      have h_lp_sq (g : Lp ℂ 2 volume) : ∫ x : ℝ, ‖g x‖ ^ 2 ∂volume = ‖g‖ ^ 2 := by
        have hg_sq : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
        have h_inner : ((∫ x : ℝ, ‖g x‖ ^ 2 ∂volume : ℝ) : ℂ) = inner ℂ g g := by
          rw [MeasureTheory.L2.inner_def, ← Complex.ofRealCLM_apply,
            ← Complex.ofRealCLM.integral_comp_comm hg_sq]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Complex.ofRealCLM_apply, RCLike.inner_apply, RCLike.mul_conj]
          norm_cast
        have h_re := congrArg Complex.re (h_inner.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g))
        simpa [Complex.ofReal_re, ← Complex.ofReal_pow] using h_re
      rw [h1, h_lp_sq, hnorm_eq, ← h_lp_sq, ← h2]
    linarith [h_le_full, h_neg_eq, h_planch_sq]

end FourierMercer

/-! ### Polarization and π-system measure extension for `soshnikovPointConfigLaw` -/

section DeterminantalBridge

private lemma sum_powerset_polarization {n : ℕ} (a : Fin n → Fin n → ℝ) :
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * ∏ j : Fin n, ∑ i ∈ S, a i j =
      ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, a (σ j) j := by
  classical
  have h1 (S : Finset (Fin n)) :
      ∏ j : Fin n, ∑ i ∈ S, a i j =
        ∑ f : Fin n → Fin n, if ∀ j, f j ∈ S then ∏ j, a (f j) j else 0 := by
    have h_inner (j : Fin n) : ∑ i ∈ S, a i j = ∑ i : Fin n, if i ∈ S then a i j else 0 := by
      simp [Finset.sum_ite_mem]
    simp_rw [h_inner]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : ∀ j, f j ∈ S
    · have hpos : (if ∀ j, f j ∈ S then ∏ j, a (f j) j else 0) = ∏ j, a (f j) j := by simp [hf]
      rw [hpos]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [hf j]
    · have hneg : (if ∀ j, f j ∈ S then ∏ j, a (f j) j else 0) = 0 := by simp [hf]
      rw [hneg]
      push Not at hf
      obtain ⟨j₀, hj₀⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h_swap :
      (∑ f : Fin n → Fin n, ∑ S : Finset (Fin n),
          (-1 : ℝ) ^ (n - S.card) * if ∀ j, f j ∈ S then ∏ j, a (f j) j else 0) =
        ∑ f : Fin n → Fin n,
          (if Function.Surjective f then ∏ j, a (f j) j else 0) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have h_re :
        (∑ S : Finset (Fin n),
            (-1 : ℝ) ^ (n - S.card) * if ∀ j, f j ∈ S then ∏ j, a (f j) j else 0) =
          (∏ j, a (f j) j) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ∀ j, f j ∈ S),
              (-1 : ℝ) ^ (n - S.card) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hf : ∀ j, f j ∈ S <;> simp [hf, mul_comm]
    rw [h_re]
    by_cases hsurj : Function.Surjective f
    · have h_only : Finset.univ.filter (fun S : Finset (Fin n) ↦ ∀ j, f j ∈ S) =
          {Finset.univ} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hS
          ext i
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨j, hj⟩ := hsurj i
          exact hj ▸ hS j
        · intro hS j; subst hS; exact Finset.mem_univ _
      rw [h_only, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero,
        mul_one]
      simp only [hsurj, ↓reduceIte]
    · simp only [hsurj, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hsurj
      have h_zero :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ∀ j, f j ∈ S),
            (-1 : ℝ) ^ (n - S.card) = 0 := by
        refine Finset.sum_involution
          (fun S _ ↦ if i₀ ∈ S then S.erase i₀ else insert i₀ S) ?_ ?_ ?_ ?_
        · intro S hS
          have hcard : S.card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ S
          by_cases hi : i₀ ∈ S
          · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi⟩
            have hce : (S.erase i₀).card = S.card - 1 := Finset.card_erase_of_mem hi
            simp only [hi, ↓reduceIte, hce]
            have hsub : n - (S.card - 1) = (n - S.card) + 1 := by omega
            rw [hsub, pow_succ]; ring
          · have hci : (insert i₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hi
            have hlt : S.card < n := by
              have hss : S ⊂ Finset.univ :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.subset_univ S, fun h ↦ hi (h ▸ Finset.mem_univ _)⟩
              simpa [Fintype.card_fin] using Finset.card_lt_card hss
            simp only [hi, ↓reduceIte, hci]
            have hsub : n - S.card = (n - (S.card + 1)) + 1 := by omega
            rw [hsub, pow_succ]; ring
        · intro S _ _
          by_cases hi : i₀ ∈ S
          · intro heq
            have : i₀ ∈ S.erase i₀ := by simp only [hi, ↓reduceIte] at heq; rw [heq]; exact hi
            exact (Finset.notMem_erase i₀ S) this
          · intro heq
            have : i₀ ∈ S := by
              simp only [hi, ↓reduceIte] at heq; rw [← heq]; exact Finset.mem_insert_self i₀ S
            exact hi this
        · intro S hS
          have hS' : ∀ j, f j ∈ S := (Finset.mem_filter.mp hS).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i₀ ∈ S
          · simp only [hi, ↓reduceIte]
            intro j
            exact Finset.mem_erase.mpr ⟨fun hfj ↦ hi₀ ⟨j, hfj⟩, hS' j⟩
          · simp only [hi, ↓reduceIte]
            intro j
            exact Finset.mem_insert_of_mem (hS' j)
        · intro S _
          by_cases hi : i₀ ∈ S
          · have hni : i₀ ∉ S.erase i₀ := Finset.notMem_erase i₀ S
            simp only [hi, hni, ↓reduceIte, Finset.insert_erase hi]
          · have hii : i₀ ∈ insert i₀ S := Finset.mem_insert_self i₀ S
            simp only [hi, hii, ↓reduceIte, Finset.erase_insert hi]
      rw [h_zero, mul_zero]
  have h_filt :
      (∑ f : Fin n → Fin n, if Function.Surjective f then ∏ j, a (f j) j else 0) =
        ∑ f ∈ Finset.univ.filter Function.Surjective, ∏ j, a (f j) j := by
    rw [Finset.sum_filter]
  rw [h_swap, h_filt]
  refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ (σ : Fin n → Fin n))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩)
    (fun σ₁ _ σ₂ _ h ↦ Equiv.ext (congrFun h))
    (fun f hf ↦ ?_) (fun σ _ ↦ rfl)).symm
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨(Finset.mem_filter.mp hf).2, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩

private lemma integrable_factorialIntegral_of_support_subset
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hBb : IsBounded B) (hBm : MeasurableSet B)
    {n : ℕ} {f : (Fin n → X) → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_C : ∀ z, |f z| ≤ C)
    (hf_supp : ∀ z : Fin n → X, f z ≠ 0 → ∀ i, z i ∈ B) :
    Integrable (fun ω : PointConfig X ↦ MeasureTheory.factorialIntegral n ω.toMeasure f)
      (soshnikovPointConfigLaw hK) := by
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hC_le : ∀ z, |f z| ≤ C₀ := fun z ↦ (hf_C z).trans (le_max_left C 0)
  have hm := measurable_factorialIntegral_pointConfig_of_support_subset hf_meas hBb hBm hf_supp
  have hpow := integrable_ncard_pow_soshnikovPointConfigLaw hK hBb hBm n
  refine Integrable.mono' (hpow.const_mul C₀) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hf_out : ∀ z : Fin n → X, (∃ i, z i ∉ B) → f z = 0 := by
    rintro z ⟨i, hi⟩
    by_contra hne
    exact hi (hf_supp z hne i)
  rw [Real.norm_eq_abs]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [MeasureTheory.factorialIntegral_zero, pow_zero, mul_one]
    exact hC_le Fin.elim0
  · rw [factorialIntegral_eq_sum_emb_of_support_subset n ω hBb hBm f hf_out]
    calc
      |∑ e : Fin n ↪ (ω.finite_inter hBb).toFinset, f (fun i ↦ (e i).1)|
        ≤ ∑ e : Fin n ↪ (ω.finite_inter hBb).toFinset, |f (fun i ↦ (e i).1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n ↪ (ω.finite_inter hBb).toFinset, C₀ :=
          Finset.sum_le_sum fun e _ ↦ hC_le _
      _ = (Fintype.card (Fin n ↪ (ω.finite_inter hBb).toFinset) : ℝ) * C₀ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((ω.finite_inter hBb).toFinset.card : ℝ) ^ n) * C₀ := by
          gcongr
          rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
          exact_mod_cast Nat.descFactorial_le_pow _ _
      _ = C₀ * ((ω.pts ∩ B).ncard : ℝ) ^ n := by
          rw [mul_comm, Set.ncard_eq_toFinset_card (ω.pts ∩ B) (ω.finite_inter hBb)]

private lemma measurable_det_kernel
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {K : X → X → ℂ} (hK : IsMercerContractionKernel μ K) (n : ℕ) :
    Measurable fun x : Fin n → X ↦ (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det := by
  have hKm : Measurable (Function.uncurry K) := (isMercerContractionKernel_iff.mp hK).1
  have hent (i j : Fin n) : Measurable fun x : Fin n → X ↦ K (x i) (x j) := by
    change Measurable fun x : Fin n → X ↦ Function.uncurry K (x i, x j)
    exact hKm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hent (σ i) i)

private lemma norm_det_kernel_le_of_compact
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hBc : IsCompact B) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin n → X, (∀ i, x i ∈ B ∩ μ.support) →
      ‖(Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det‖ ≤ (n.factorial : ℝ) * M ^ n := by
  obtain ⟨M, hM0, hM⟩ := mercerKernel_compact_bound hK hBc
  refine ⟨M, hM0, fun x hx ↦ ?_⟩
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  calc
    ‖∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, K (x (σ i)) (x i)‖
      ≤ ∑ σ : Equiv.Perm (Fin n),
          ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, K (x (σ i)) (x i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        rw [norm_mul, hsign, one_mul]
        calc
          ‖∏ i : Fin n, K (x (σ i)) (x i)‖ ≤ ∏ i : Fin n, ‖K (x (σ i)) (x i)‖ :=
            (norm_prod _ _).le
          _ ≤ ∏ _i : Fin n, M :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hM _ (hx _) _ (hx _))
          _ = M ^ n := by simp
    _ = (n.factorial : ℝ) * M ^ n := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma integrable_mul_det_of_support_subset
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hBc : IsCompact B)
    {n : ℕ} {ψ : (Fin n → X) → ℂ} (hψ_meas : Measurable ψ) {C : ℝ} (hψ_C : ∀ z, ‖ψ z‖ ≤ C)
    (hψ_supp : ∀ z : Fin n → X, (∃ i, z i ∉ B) → ψ z = 0) :
    Integrable (fun x : Fin n → X ↦ ψ x * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨M, hM0, hdet⟩ := norm_det_kernel_le_of_compact hK hBc n
  let C₀ := max C 0
  let B_n : Set (Fin n → X) := Set.univ.pi fun _ ↦ B
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have hBn_m : MeasurableSet B_n := MeasurableSet.univ_pi fun _ ↦ hBm
  have hBn_fin : (Measure.pi fun _ : Fin n ↦ μ) B_n < ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ hBc.measure_lt_top
  have hdom : Integrable (B_n.indicator (fun _ ↦ C₀ * ((n.factorial : ℝ) * M ^ n)))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (integrableOn_const hBn_fin.ne).integrable_indicator hBn_m
  refine Integrable.mono' hdom (hψ_meas.mul (measurable_det_kernel hK n)).aestronglyMeasurable ?_
  filter_upwards [ae_pi_mem_support (μ := μ) n] with x hx
  by_cases hxB : x ∈ B_n
  · have hx' : ∀ i, x i ∈ B ∩ μ.support := fun i ↦ ⟨hxB i trivial, hx i⟩
    rw [indicator_of_mem hxB, norm_mul]
    exact mul_le_mul ((hψ_C x).trans (le_max_left C 0)) (hdet x hx') (norm_nonneg _)
      (le_max_right C 0)
  · rw [indicator_of_notMem hxB]
    have hex : ∃ i, x i ∉ B := by
      by_contra hall
      push Not at hall
      exact hxB fun i _ ↦ hall i
    simp [hψ_supp x hex]

private lemma factorial_moment_prod_of_soshnikovPointConfigLaw
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hBc : IsCompact B)
    (n : ℕ) (h : Fin n → X → ℝ) (hh_meas : ∀ i, Measurable (h i))
    (hh_bdd : ∀ i, ∃ C : ℝ, ∀ x, |h i x| ≤ C) (hh_supp : ∀ i, Function.support (h i) ⊆ B) :
    ((∫ ω : PointConfig X,
        MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, h j (z j))
      ∂(soshnikovPointConfigLaw hK) : ℝ) : ℂ) =
      ∫ x : Fin n → X,
        (∏ j : Fin n, (h j (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  classical
  have hBb : IsBounded B := hBc.isBounded
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  choose C₀ hC₀ using hh_bdd
  let C : Fin n → ℝ := fun i ↦ max (C₀ i) 0
  have hC0 (i : Fin n) : 0 ≤ C i := le_max_right _ _
  have hC (i : Fin n) (x : X) : |h i x| ≤ C i := (hC₀ i x).trans (le_max_left _ _)
  let P := soshnikovPointConfigLaw hK
  let g : Finset (Fin n) → X → ℝ := fun S x ↦ ∑ i ∈ S, h i x
  have hg_meas (S : Finset (Fin n)) : Measurable (g S) :=
    Finset.measurable_sum S fun i _ ↦ hh_meas i
  have hg_bound (S : Finset (Fin n)) (x : X) : |g S x| ≤ ∑ i : Fin n, C i := by
    calc
      |∑ i ∈ S, h i x| ≤ ∑ i ∈ S, |h i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, C i := Finset.sum_le_sum fun i _ ↦ hC i x
      _ ≤ ∑ i : Fin n, C i := Finset.sum_le_univ_sum_of_nonneg fun i ↦ hC0 i
  have hg_supp (S : Finset (Fin n)) : Function.support (g S) ⊆ B := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxB
    apply hx
    exact Finset.sum_eq_zero fun i _ ↦
      Function.notMem_support.mp fun hs ↦ hxB (hh_supp i hs)
  have hdiag (S : Finset (Fin n)) :
      ((∫ ω : PointConfig X,
          MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, g S (z j))
        ∂P : ℝ) : ℂ) =
        ∫ x : Fin n → X,
          (∏ j : Fin n, (g S (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ) :=
    factorial_moment_diag_of_soshnikovPointConfigLaw hK hBc (hg_meas S)
      ⟨∑ i, C i, hg_bound S⟩ (hg_supp S) n
  have hsum_eq :
      ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n - S.card) : ℂ) *
        ((∫ ω : PointConfig X,
            MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, g S (z j))
          ∂P : ℝ) : ℂ) =
      ∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n - S.card) : ℂ) *
        ∫ x : Fin n → X,
          (∏ j : Fin n, (g S (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ) :=
    Finset.sum_congr rfl fun S _ ↦ by rw [hdiag S]
  have h_fact_int_S (S : Finset (Fin n)) :
      Integrable (fun ω : PointConfig X ↦
        MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, g S (z j))) P := by
    refine integrable_factorialIntegral_of_support_subset hK hBb hBm
      (Finset.univ.measurable_prod fun j _ ↦ (hg_meas S).comp (measurable_pi_apply j))
      (C := (∑ i, C i) ^ n) (fun z ↦ ?_) (fun z hz j ↦ ?_)
    · rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hg_bound S (z j)).trans_eq
        (by simp)
    · exact hg_supp S (Function.mem_support.mpr fun h0 ↦
        hz (Finset.prod_eq_zero (Finset.mem_univ j) h0))
  have hlhs :
      (∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n - S.card) : ℂ) *
        ((∫ ω : PointConfig X,
            MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, g S (z j))
          ∂P : ℝ) : ℂ)) =
      (n.factorial : ℂ) *
        ((∫ ω : PointConfig X,
            MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, h j (z j))
          ∂P : ℝ) : ℂ) := by
    have h_real_sum :
        (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
          ∫ ω : PointConfig X,
            MeasureTheory.factorialIntegral n ω.toMeasure
              (fun z : Fin n → X ↦ ∏ j, g S (z j)) ∂P) =
        (n.factorial : ℝ) *
          ∫ ω : PointConfig X,
            MeasureTheory.factorialIntegral n ω.toMeasure
              (fun z : Fin n → X ↦ ∏ j, h j (z j)) ∂P := by
      have h_pull : ∀ S : Finset (Fin n),
          (-1 : ℝ) ^ (n - S.card) *
            ∫ ω : PointConfig X,
              MeasureTheory.factorialIntegral n ω.toMeasure
                (fun z : Fin n → X ↦ ∏ j, g S (z j)) ∂P =
          ∫ ω : PointConfig X, (-1 : ℝ) ^ (n - S.card) *
            MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, g S (z j)) ∂P :=
        fun S ↦ (integral_const_mul _ _).symm
      simp_rw [h_pull]
      rw [← integral_finsetSum _ fun S _ ↦ (h_fact_int_S S).const_mul _, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have hg_out (S : Finset (Fin n)) :
          ∀ z : Fin n → X, (∃ j, z j ∉ B) → (∏ j, g S (z j)) = 0 := by
        rintro z ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (Function.notMem_support.mp fun hs ↦ hj (hg_supp S hs))
      have hh_out : ∀ z : Fin n → X, (∃ j, z j ∉ B) → (∏ j, h j (z j)) = 0 := by
        rintro z ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (Function.notMem_support.mp fun hs ↦ hj (hh_supp j hs))
      simp_rw [factorialIntegral_eq_sum_emb_of_support_subset n ω hBb hBm _ (hg_out _),
        factorialIntegral_eq_sum_emb_of_support_subset n ω hBb hBm _ hh_out, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h_inner (e : Fin n ↪ (ω.finite_inter hBb).toFinset) :
          (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) * ∏ j : Fin n, g S (e j).1) =
            ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, h (σ j) (e j).1 :=
        sum_powerset_polarization (fun i j ↦ h i (e j).1)
      simp_rw [h_inner]
      rw [Finset.sum_comm]
      have h_perm (σ : Equiv.Perm (Fin n)) :
          (∑ e : Fin n ↪ (ω.finite_inter hBb).toFinset, ∏ j : Fin n, h (σ j) (e j).1) =
            ∑ e : Fin n ↪ (ω.finite_inter hBb).toFinset, ∏ j : Fin n, h j (e j).1 := by
        let φEmb : (Fin n ↪ (ω.finite_inter hBb).toFinset) ≃
            (Fin n ↪ (ω.finite_inter hBb).toFinset) :=
          { toFun := fun e ↦ ⟨fun i ↦ e (σ⁻¹ i), e.injective.comp σ⁻¹.injective⟩
            invFun := fun e ↦ ⟨fun i ↦ e (σ i), e.injective.comp σ.injective⟩
            left_inv := fun e ↦ by ext i; simp
            right_inv := fun e ↦ by ext i; simp }
        refine (Fintype.sum_equiv φEmb _ _ fun e ↦ ?_)
        change (∏ j : Fin n, h (σ j) (e j).1) = ∏ i : Fin n, h i (e (σ⁻¹ i)).1
        refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
          (Equiv.prod_comp σ fun i ↦ h i (e (σ⁻¹ i)).1)
        simp
      simp_rw [h_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum]
    have h_cast := congrArg (fun r : ℝ ↦ (r : ℂ)) h_real_sum
    push_cast at h_cast ⊢
    exact h_cast
  have hrhs :
      (∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n - S.card) : ℂ) *
        ∫ x : Fin n → X,
          (∏ j : Fin n, (g S (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      (n.factorial : ℂ) *
        ∫ x : Fin n → X,
          (∏ j : Fin n, (h j (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    have h_int_S (S : Finset (Fin n)) :
        Integrable (fun x : Fin n → X ↦
          ((-1 : ℝ) ^ (n - S.card) : ℂ) *
            ((∏ j : Fin n, (g S (x j) : ℂ)) *
              (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det))
          (Measure.pi fun _ : Fin n ↦ μ) := by
      refine (integrable_mul_det_of_support_subset hK hBc (C := (∑ i, C i) ^ n) ?_ ?_ ?_).const_mul
        _
      · exact Finset.univ.measurable_prod fun j _ ↦
          Complex.measurable_ofReal.comp ((hg_meas S).comp (measurable_pi_apply j))
      · intro z
        rw [norm_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hg_bound S (z j)).trans_eq
          (by simp)
      · rintro z ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by
          simp [Function.notMem_support.mp fun hs ↦ hj (hg_supp S hs)])
    have h_int_σ (σ : Equiv.Perm (Fin n)) :
        Integrable (fun x : Fin n → X ↦
          (∏ j : Fin n, (h (σ j) (x j) : ℂ)) *
            (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det)
          (Measure.pi fun _ : Fin n ↦ μ) := by
      refine integrable_mul_det_of_support_subset hK hBc (C := ∏ i : Fin n, C i) ?_ ?_ ?_
      · exact Finset.univ.measurable_prod fun j _ ↦
          Complex.measurable_ofReal.comp ((hh_meas (σ j)).comp (measurable_pi_apply j))
      · intro z
        rw [norm_prod]
        calc
          ∏ j : Fin n, ‖(h (σ j) (z j) : ℂ)‖ ≤ ∏ j : Fin n, C (σ j) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
              simpa [Complex.norm_real, Real.norm_eq_abs] using hC (σ j) (z j)
          _ = ∏ i : Fin n, C i := Equiv.prod_comp σ fun i ↦ C i
      · rintro z ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by
          simp [Function.notMem_support.mp fun hs ↦ hj (hh_supp (σ j) hs)])
    have h_pull_S : ∀ S : Finset (Fin n),
        ((-1 : ℝ) ^ (n - S.card) : ℂ) *
          ∫ x : Fin n → X,
            (∏ j : Fin n, (g S (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
            ∂(Measure.pi fun _ : Fin n ↦ μ) =
        ∫ x : Fin n → X,
          ((-1 : ℝ) ^ (n - S.card) : ℂ) *
            ((∏ j : Fin n, (g S (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det)
            ∂(Measure.pi fun _ : Fin n ↦ μ) :=
      fun S ↦ (integral_const_mul _ _).symm
    simp_rw [h_pull_S]
    rw [← integral_finsetSum _ fun S _ ↦ h_int_S S]
    have h_integrand (x : Fin n → X) :
        (∑ S : Finset (Fin n), ((-1 : ℝ) ^ (n - S.card) : ℂ) *
          ((∏ j : Fin n, (g S (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det)) =
        ∑ σ : Equiv.Perm (Fin n),
          (∏ j : Fin n, (h (σ j) (x j) : ℂ)) *
            (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det := by
      have hpol := congrArg (fun r : ℝ ↦ (r : ℂ) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det)
        (sum_powerset_polarization (fun i j ↦ h i (x j)))
      dsimp only [g]
      push_cast at hpol ⊢
      simpa only [Finset.sum_mul, mul_assoc] using hpol
    simp_rw [h_integrand, integral_finsetSum _ fun σ _ ↦ h_int_σ σ]
    have h_perm_int (σ : Equiv.Perm (Fin n)) :
        ∫ x : Fin n → X,
          (∏ j : Fin n, (h (σ j) (x j) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ) =
        ∫ y : Fin n → X,
          (∏ i : Fin n, (h i (y i) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (y i) (y j)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      let eσ : (Fin n → X) ≃ᵐ (Fin n → X) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) σ
      have hmp : MeasurePreserving eσ
          (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ
      rw [← hmp.integral_comp' fun y : Fin n → X ↦
        (∏ i : Fin n, (h i (y i) : ℂ)) * (Matrix.of fun i j : Fin n ↦ K (y i) (y j)).det]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have h_prod : (∏ i : Fin n, (h i ((eσ x) i) : ℂ)) = ∏ j : Fin n, (h (σ j) (x j) : ℂ) := by
        refine (Equiv.prod_comp σ fun i ↦ (h i ((eσ x) i) : ℂ)).symm.trans ?_
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h_ap : (eσ x) (σ j) = x j := Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ X) σ x j
        rw [h_ap]
      have h_det :
          (Matrix.of fun i j : Fin n ↦ K ((eσ x) i) ((eσ x) j)).det =
            (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det := by
        rw [← Matrix.det_submatrix_equiv_self σ
          (Matrix.of fun i j : Fin n ↦ K ((eσ x) i) ((eσ x) j))]
        refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
        simp only [Matrix.submatrix_apply, Matrix.of_apply]
        rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ X) σ x i,
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ X) σ x j]
      dsimp only
      rw [← h_prod, h_det]
    simp_rw [h_perm_int, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have h_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ h_ne (hlhs.symm.trans (hsum_eq.trans hrhs))

/-- `soshnikovPointConfigLaw hK` is a determinantal point process on `PointConfig X` with
reference measure `μ` and correlation kernel `K` for any Mercer contraction kernel `K` on a
proper metric Borel space. -/
theorem isDeterminantalPointProcess_soshnikovPointConfigLaw
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableEq X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) :
    IsDeterminantalPointProcess (soshnikovPointConfigLaw hK) μ K := by
  intro n _hn φ hφ_meas hφ_supp ⟨C, hφ_C⟩
  have : IsProbabilityMeasure (soshnikovPointConfigLaw hK) :=
    isProbabilityMeasure_soshnikovPointConfigLaw hK
  let P := soshnikovPointConfigLaw hK
  let B : Set X := ⋃ k : Fin n, (fun z : Fin n → X ↦ z k) '' tsupport φ
  have hBc : IsCompact B := isCompact_iUnion fun k ↦ hφ_supp.image (continuous_apply k)
  have hBb : IsBounded B := hBc.isBounded
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have hφ_out : ∀ z : Fin n → X, (∃ k, z k ∉ B) → φ z = 0 := by
    rintro z ⟨k, hk⟩
    by_contra hne
    exact hk (mem_iUnion.mpr ⟨k, z, subset_tsupport φ hne, rfl⟩)
  have hre_int :
      Integrable (fun ω : PointConfig X ↦
        MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).re)) P := by
    refine integrable_factorialIntegral_of_support_subset hK hBb hBm
      (Complex.measurable_re.comp hφ_meas) (C := C)
      (fun z ↦ (Complex.abs_re_le_norm (φ z)).trans (hφ_C z)) ?_
    intro z hz k
    by_contra hnk
    exact hz (by simp [hφ_out z ⟨k, hnk⟩])
  have him_int :
      Integrable (fun ω : PointConfig X ↦
        MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).im)) P := by
    refine integrable_factorialIntegral_of_support_subset hK hBb hBm
      (Complex.measurable_im.comp hφ_meas) (C := C)
      (fun z ↦ (Complex.abs_im_le_norm (φ z)).trans (hφ_C z)) ?_
    intro z hz k
    by_contra hnk
    exact hz (by simp [hφ_out z ⟨k, hnk⟩])
  have h_cf_int :
      Integrable (fun ω : PointConfig X ↦ complexFactorialIntegral n ω.toMeasure φ) P := by
    change Integrable (fun ω : PointConfig X ↦
      ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).re) : ℝ) : ℂ) +
        Complex.I * ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).im) : ℝ) : ℂ)) P
    exact (Complex.ofRealCLM.integrable_comp hre_int).add
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I)
  refine ⟨h_cf_int, ?_⟩
  let B_n : Set (Fin n → X) := Set.univ.pi fun _ ↦ B
  have hBn_m : MeasurableSet B_n := MeasurableSet.univ_pi fun _ ↦ hBm
  have h_fact_meas (E : Set (Fin n → X)) (hE : MeasurableSet E) :
      Measurable fun ω : PointConfig X ↦
        MeasureTheory.factorialLIntegral n ω.toMeasure ((E ∩ B_n).indicator 1) := by
    refine measurable_factorialLIntegral_pointConfig_of_support_subset
      (measurable_const.indicator (hE.inter hBn_m)) hBb hBm fun z hz k ↦ ?_
    have hz_mem : z ∈ E ∩ B_n := by
      by_contra hnm
      exact hz (indicator_of_notMem hnm _)
    exact hz_mem.2 k trivial
  have h_fact_sum_emb {g : (Fin n → X) → ℝ≥0∞} (hg_out : ∀ z, z ∉ B_n → g z = 0)
      (ω : PointConfig X) :
      MeasureTheory.factorialLIntegral n ω.toMeasure g =
        ∑ e : Fin n ↪ (ω.finite_inter hBb).toFinset, g (fun i ↦ (e i).1) :=
    factorialLIntegral_eq_sum_emb_of_support_subset n ω hBb hBm g
      fun z ⟨k, hk⟩ ↦ hg_out z fun hBn ↦ hk (hBn k trivial)
  have hfact_zero (q : ℕ) (ξ : Measure X) :
      MeasureTheory.factorialLIntegral q ξ (fun _ ↦ 0) = 0 := by
    induction q generalizing ξ with
    | zero => rfl
    | succ q ih => rw [MeasureTheory.factorialLIntegral_succ]; simp [ih]
  let ν_fact : Measure (Fin n → X) :=
    Measure.ofMeasurable
      (fun E _ ↦ ∫⁻ ω : PointConfig X,
        MeasureTheory.factorialLIntegral n ω.toMeasure ((E ∩ B_n).indicator 1) ∂P)
      (by simp [hfact_zero])
      (fun E hEm hdisj ↦ by
        have hpt (ω : PointConfig X) :
            MeasureTheory.factorialLIntegral n ω.toMeasure (((⋃ k, E k) ∩ B_n).indicator 1) =
              ∑' k : ℕ,
                MeasureTheory.factorialLIntegral n ω.toMeasure ((E k ∩ B_n).indicator 1) := by
          rw [h_fact_sum_emb
            (fun z hz ↦ indicator_of_notMem (fun h : z ∈ (⋃ k, E k) ∩ B_n ↦ hz h.2) _) ω]
          have h_ind (z : Fin n → X) :
              (((⋃ k, E k) ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z =
                ∑' k : ℕ, ((E k ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z := by
            by_cases hzB : z ∈ B_n
            · by_cases hzu : ∃ k, z ∈ E k
              · obtain ⟨k₀, hk₀⟩ := hzu
                have hl : (((⋃ k, E k) ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z = 1 :=
                  indicator_of_mem (s := (⋃ k, E k) ∩ B_n) ⟨mem_iUnion.mpr ⟨k₀, hk₀⟩, hzB⟩ _
                have hr : ∑' k : ℕ,
                    ((E k ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z = 1 := by
                  rw [tsum_eq_single k₀]
                  · exact indicator_of_mem (s := E k₀ ∩ B_n) ⟨hk₀, hzB⟩ _
                  · intro k hk
                    exact indicator_of_notMem (s := E k ∩ B_n)
                      (fun h ↦ (hdisj hk).le_bot ⟨h.1, hk₀⟩) _
                rw [hl, hr]
              · push Not at hzu
                have hl : (((⋃ k, E k) ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z = 0 :=
                  indicator_of_notMem (s := (⋃ k, E k) ∩ B_n)
                    (fun h ↦ by rcases mem_iUnion.mp h.1 with ⟨k, hk⟩; exact hzu k hk) _
                have hr : ∑' k : ℕ,
                    ((E k ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z = 0 := by
                  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
                  exact indicator_of_notMem (s := E k ∩ B_n) (fun h ↦ hzu k h.1) _
                rw [hl, hr]
            · have hl : (((⋃ k, E k) ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z = 0 :=
                indicator_of_notMem (s := (⋃ k, E k) ∩ B_n) (fun h ↦ hzB h.2) _
              have hr : ∑' k : ℕ,
                  ((E k ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) z = 0 := by
                refine tsum_eq_zero_iff.mpr fun k ↦ ?_
                exact indicator_of_notMem (s := E k ∩ B_n) (fun h ↦ hzB h.2) _
              rw [hl, hr]
          simp_rw [h_ind]
          have h_tsum_sum (s : Finset (Fin n ↪ (ω.finite_inter hBb).toFinset)) :
              (∑ e ∈ s, ∑' k : ℕ,
                  ((E k ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) (fun i ↦ (e i).1)) =
                ∑' k : ℕ, ∑ e ∈ s,
                  ((E k ∩ B_n).indicator (1 : (Fin n → X) → ℝ≥0∞)) (fun i ↦ (e i).1) := by
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | @insert e s he ih =>
              simp only [Finset.sum_insert he, ih, ← tsum_add]
          rw [h_tsum_sum Finset.univ]
          exact tsum_congr fun k ↦
            (h_fact_sum_emb
              (fun z hz ↦ indicator_of_notMem (fun h : z ∈ E k ∩ B_n ↦ hz h.2) _) ω).symm
        simp_rw [hpt]
        exact lintegral_tsum fun k ↦ (h_fact_meas (E k) (hEm k)).aemeasurable)
  have hν_apply {E : Set (Fin n → X)} (hE : MeasurableSet E) :
      ν_fact E = ∫⁻ ω : PointConfig X,
        MeasureTheory.factorialLIntegral n ω.toMeasure ((E ∩ B_n).indicator 1) ∂P :=
    Measure.ofMeasurable_apply E hE
  have : IsFiniteMeasure ν_fact := by
    constructor
    rw [hν_apply MeasurableSet.univ]
    have hle (ω : PointConfig X) :
        MeasureTheory.factorialLIntegral n ω.toMeasure ((Set.univ ∩ B_n).indicator 1) ≤
          ENNReal.ofReal (((ω.pts ∩ B).ncard : ℝ) ^ n) := by
      rw [h_fact_sum_emb
        (fun z hz ↦ indicator_of_notMem (fun h : z ∈ Set.univ ∩ B_n ↦ hz h.2) _) ω]
      calc
        ∑ _e : Fin n ↪ (ω.finite_inter hBb).toFinset,
            ((Set.univ ∩ B_n).indicator (fun _ ↦ (1 : ℝ≥0∞))) _
          ≤ ∑ _e : Fin n ↪ (ω.finite_inter hBb).toFinset, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ ↦ indicator_le_self _ _ _
        _ = (Fintype.card (Fin n ↪ (ω.finite_inter hBb).toFinset) : ℝ≥0∞) := by simp
        _ ≤ (((ω.finite_inter hBb).toFinset.card : ℝ≥0∞) ^ n) := by
            rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
            exact_mod_cast Nat.descFactorial_le_pow _ _
        _ = ENNReal.ofReal (((ω.pts ∩ B).ncard : ℝ) ^ n) := by
            rw [Set.ncard_eq_toFinset_card (ω.pts ∩ B) (ω.finite_inter hBb)]
            norm_cast
    exact lt_of_le_of_lt (lintegral_mono hle)
      (integrable_ncard_pow_soshnikovPointConfigLaw hK hBb hBm n).lintegral_lt_top
  have hν_lintegral (g : (Fin n → X) → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ z, g z ∂ν_fact = ∫⁻ ω : PointConfig X,
        MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator g) ∂P := by
    refine hg.ennreal_induction (fun c E hE ↦ ?_)
      (fun g₁ g₂ _ hg₁m hg₂m ih₁ ih₂ ↦ ?_) (fun g hgm hgmono ih ↦ ?_)
    · have h_ind_eq :
          B_n.indicator (E.indicator fun _ ↦ c) = fun z ↦ c * ((E ∩ B_n).indicator 1) z := by
        ext z
        by_cases hz : z ∈ B_n <;> by_cases hzE : z ∈ E <;> simp [hz, hzE]
      have h_fact_mul (ω : PointConfig X) :
          MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator (E.indicator fun _ ↦ c)) =
            c * MeasureTheory.factorialLIntegral n ω.toMeasure ((E ∩ B_n).indicator 1) := by
        rw [h_ind_eq, h_fact_sum_emb (fun z hz ↦ by simp [hz]) ω,
          h_fact_sum_emb
            (fun z hz ↦ indicator_of_notMem (fun h : z ∈ E ∩ B_n ↦ hz h.2) _) ω, Finset.mul_sum]
      simp_rw [h_fact_mul]
      rw [lintegral_const_mul _ (h_fact_meas E hE), lintegral_indicator hE, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hν_apply hE]
    · have h_fact_add (ω : PointConfig X) :
          MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator (g₁ + g₂)) =
            MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator g₁) +
              MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator g₂) := by
        rw [h_fact_sum_emb (fun z hz ↦ indicator_of_notMem hz _) ω,
          h_fact_sum_emb (fun z hz ↦ indicator_of_notMem hz _) ω,
          h_fact_sum_emb (fun z hz ↦ indicator_of_notMem hz _) ω, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases he : (fun i ↦ (e i).1) ∈ B_n <;> simp [he]
      have hm₁ : Measurable fun ω : PointConfig X ↦
          MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator g₁) :=
        measurable_factorialLIntegral_pointConfig_of_support_subset (hg₁m.indicator hBn_m) hBb hBm
          fun z hz k ↦ by
            by_contra hnk
            exact hz (indicator_of_notMem (fun hBn : z ∈ B_n ↦ hnk (hBn k trivial)) _)
      simp only [Pi.add_apply]
      rw [lintegral_add_left hg₁m, ih₁, ih₂]
      simp_rw [h_fact_add]
      exact (lintegral_add_left hm₁ _).symm
    · have h_fact_sup (ω : PointConfig X) :
          MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator (fun z ↦ ⨆ k, g k z)) =
            ⨆ k, MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator (g k)) := by
        rw [h_fact_sum_emb (fun z hz ↦ indicator_of_notMem hz _) ω]
        simp_rw [h_fact_sum_emb (fun z hz ↦ indicator_of_notMem hz _) ω]
        have h_sup_ind (z : Fin n → X) :
            B_n.indicator (fun z ↦ ⨆ k, g k z) z = ⨆ k, B_n.indicator (g k) z := by
          by_cases hz : z ∈ B_n
          · simp [hz]
          · simp [hz]
        simp_rw [h_sup_ind]
        have h_mono_e (e : Fin n ↪ (ω.finite_inter hBb).toFinset) :
            Monotone fun k ↦ B_n.indicator (g k) (fun i ↦ (e i).1) := fun i j hij ↦ by
          by_cases he : (fun i ↦ (e i).1) ∈ B_n
          · simpa [he] using hgmono hij _
          · simp [he]
        have h_sup_sum (s : Finset (Fin n ↪ (ω.finite_inter hBb).toFinset)) :
            ∑ e ∈ s, ⨆ k, B_n.indicator (g k) (fun i ↦ (e i).1) =
              ⨆ k, ∑ e ∈ s, B_n.indicator (g k) (fun i ↦ (e i).1) := by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert e s he ih =>
            simp only [Finset.sum_insert he, ih]
            refine le_antisymm ?_ (iSup_le fun k ↦ add_le_add
              (le_iSup (fun k ↦ B_n.indicator (g k) (fun i ↦ (e i).1)) k)
              (le_iSup (fun k ↦ ∑ e' ∈ s, B_n.indicator (g k) (fun i ↦ (e' i).1)) k))
            rw [ENNReal.iSup_add]
            refine iSup_le fun k₁ ↦ ?_
            rw [ENNReal.add_iSup]
            refine iSup_le fun k₂ ↦ le_iSup_of_le (max k₁ k₂)
              (add_le_add (h_mono_e e (le_max_left _ _))
                (Finset.sum_le_sum fun e' _ ↦ h_mono_e e' (le_max_right _ _)))
        exact h_sup_sum Finset.univ
      have hm_k (k : ℕ) : Measurable fun ω : PointConfig X ↦
          MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator (g k)) :=
        measurable_factorialLIntegral_pointConfig_of_support_subset ((hgm k).indicator hBn_m) hBb
          hBm fun z hz i ↦ by
            by_contra hni
            exact hz (indicator_of_notMem (fun hBn : z ∈ B_n ↦ hni (hBn i trivial)) _)
      have h_mono_ω : Monotone fun (k : ℕ) (ω : PointConfig X) ↦
          MeasureTheory.factorialLIntegral n ω.toMeasure (B_n.indicator (g k)) :=
        fun k₁ k₂ hk ω ↦ by
          dsimp only
          rw [h_fact_sum_emb (fun z hz ↦ indicator_of_notMem hz _) ω,
            h_fact_sum_emb (fun z hz ↦ indicator_of_notMem hz _) ω]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          by_cases he : (fun i ↦ (e i).1) ∈ B_n
          · simpa [he] using hgmono hk _
          · simp [he]
      rw [lintegral_iSup hgm hgmono]
      simp_rw [ih, h_fact_sup]
      exact (lintegral_iSup hm_k h_mono_ω).symm
  let π_B : Measure (Fin n → X) := (Measure.pi fun _ : Fin n ↦ μ).restrict B_n
  have : IsFiniteMeasure π_B := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ hBc.measure_lt_top
  obtain ⟨M, _, hdet_le⟩ := norm_det_kernel_le_of_compact hK hBc n
  let S_n : Set (Fin n → X) := Set.univ.pi fun _ ↦ B ∩ μ.support
  have hSn_m : MeasurableSet S_n :=
    MeasurableSet.univ_pi fun _ ↦ hBm.inter Measure.isClosed_support.measurableSet
  let D : (Fin n → X) → ℂ := fun x ↦ (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det
  let D' : (Fin n → X) → ℂ := S_n.indicator D
  have hD_meas : Measurable D := measurable_det_kernel hK n
  have hD'_meas : Measurable D' := hD_meas.indicator hSn_m
  have hD'_bound (x : Fin n → X) : ‖D' x‖ ≤ (n.factorial : ℝ) * M ^ n := by
    dsimp only [D']
    by_cases hx : x ∈ S_n
    · rw [indicator_of_mem hx]
      exact hdet_le x fun i ↦ hx i trivial
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  have hD_ae : D =ᵐ[π_B] D' := by
    change ∀ᵐ x ∂((Measure.pi fun _ : Fin n ↦ μ).restrict B_n), D x = D' x
    rw [ae_restrict_iff' hBn_m]
    filter_upwards [ae_pi_mem_support (μ := μ) n] with x hx hxB
    exact (indicator_of_mem (fun i _ ↦ ⟨hxB i trivial, hx i⟩) D).symm
  let ρ_rp : (Fin n → X) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (D' x).re 0)
  let ρ_rn : (Fin n → X) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (-(D' x).re) 0)
  let ρ_ip : (Fin n → X) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (D' x).im 0)
  let ρ_in : (Fin n → X) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (-(D' x).im) 0)
  let μ_rp := π_B.withDensity ρ_rp
  let μ_rn := π_B.withDensity ρ_rn
  let μ_ip := π_B.withDensity ρ_ip
  let μ_in := π_B.withDensity ρ_in
  have hρ_le (r : (Fin n → X) → ℝ) (hr : ∀ x, |r x| ≤ (n.factorial : ℝ) * M ^ n) (x : (Fin n → X)) :
      ENNReal.ofReal (max (r x) 0) ≤ ENNReal.ofReal ((n.factorial : ℝ) * M ^ n) :=
    ENNReal.ofReal_le_ofReal (max_le ((le_abs_self _).trans (hr x)) (by positivity))
  have h_wd_fin (r : (Fin n → X) → ℝ) (hr : ∀ x, |r x| ≤ (n.factorial : ℝ) * M ^ n) :
      IsFiniteMeasure (π_B.withDensity fun x ↦ ENNReal.ofReal (max (r x) 0)) := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ hρ_le r hr x) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top π_B Set.univ)
  have hre_bd (z : Fin n → X) : |(D' z).re| ≤ (n.factorial : ℝ) * M ^ n :=
    (Complex.abs_re_le_norm _).trans (hD'_bound z)
  have him_bd (z : Fin n → X) : |(D' z).im| ≤ (n.factorial : ℝ) * M ^ n :=
    (Complex.abs_im_le_norm _).trans (hD'_bound z)
  have : IsFiniteMeasure μ_rp := h_wd_fin _ hre_bd
  have : IsFiniteMeasure μ_rn := h_wd_fin _ fun z ↦ (abs_neg (D' z).re).trans_le (hre_bd z)
  have : IsFiniteMeasure μ_ip := h_wd_fin _ him_bd
  have : IsFiniteMeasure μ_in := h_wd_fin _ fun z ↦ (abs_neg (D' z).im).trans_le (him_bd z)
  have h_pos_neg_mul (g r : (Fin n → X) → ℝ) (hg_m : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
      {C'₀ : ℝ} (hC'₀_nn : 0 ≤ C'₀) (hC'₀ : ∀ z, g z ≤ C'₀) (hr_m : Measurable r)
      (hr_C : ∀ z, |r z| ≤ (n.factorial : ℝ) * M ^ n) :
      ∫ z, g z * r z ∂π_B =
        (∫⁻ z, ENNReal.ofReal (g z)
          ∂(π_B.withDensity fun z ↦ ENNReal.ofReal (max (r z) 0))).toReal -
          (∫⁻ z, ENNReal.ofReal (g z)
            ∂(π_B.withDensity fun z ↦ ENNReal.ofReal (max (-r z) 0))).toReal := by
    have h_wd (q : (Fin n → X) → ℝ) (hq_m : Measurable q)
        (hq_C : ∀ z, |q z| ≤ (n.factorial : ℝ) * M ^ n) :
        Integrable (fun z ↦ g z * max (q z) 0) π_B ∧
          ∫ z, g z * max (q z) 0 ∂π_B =
            (∫⁻ z, ENNReal.ofReal (g z)
              ∂(π_B.withDensity fun z ↦ ENNReal.ofReal (max (q z) 0))).toReal := by
      have h_int : Integrable (fun z ↦ g z * max (q z) 0) π_B := by
        refine Integrable.of_bound (hg_m.mul (hq_m.max measurable_const)).aestronglyMeasurable
          (C'₀ * ((n.factorial : ℝ) * M ^ n)) (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hg_nn z) (le_max_right _ _))]
        exact mul_le_mul (hC'₀ z) (max_le ((le_abs_self _).trans (hq_C z)) (by positivity))
          (le_max_right _ _) hC'₀_nn
      refine ⟨h_int, ?_⟩
      rw [lintegral_withDensity_eq_lintegral_mul _ (hq_m.max measurable_const).ennreal_ofReal
          hg_m.ennreal_ofReal,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z ↦ mul_nonneg (hg_nn z) (le_max_right _ _))
          h_int.aestronglyMeasurable]
      congr 1; refine lintegral_congr fun z ↦ ?_
      simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul (hg_nn z), mul_comm]
    have hp := h_wd r hr_m hr_C
    have hn := h_wd (fun z ↦ -r z) hr_m.neg fun z ↦ (abs_neg (r z)).trans_le (hr_C z)
    have h_sub : (fun z ↦ g z * r z) =
        fun z ↦ g z * max (r z) 0 - g z * max (-r z) 0 := by
      ext z
      have h_eq : r z = max (r z) 0 - max (-r z) 0 := by
        rcases le_total 0 (r z) with h | h <;> simp [h]
      conv_lhs => rw [h_eq, mul_sub]
    rw [h_sub, integral_sub hp.1 hn.1, hp.2, hn.2]
  have hbox (S : Fin n → Set X) (hS : ∀ i, MeasurableSet (S i)) :
      (ν_fact + μ_rn) (Set.univ.pi S) = μ_rp (Set.univ.pi S) ∧
        μ_ip (Set.univ.pi S) = μ_in (Set.univ.pi S) := by
    let E := Set.univ.pi S
    have hEm : MeasurableSet E := MeasurableSet.univ_pi fun i ↦ hS i
    let h : Fin n → X → ℝ := fun i x ↦ (S i ∩ B).indicator (fun _ ↦ (1 : ℝ)) x
    have hh_m (i : Fin n) : Measurable (h i) := measurable_const.indicator ((hS i).inter hBm)
    have hh_bdd (i : Fin n) : ∃ C', ∀ x, |h i x| ≤ C' := ⟨1, fun x ↦ by
      by_cases hx : x ∈ S i ∩ B <;> simp [h, hx]⟩
    have hh_supp (i : Fin n) : Function.support (h i) ⊆ B := fun x hx ↦ by
      by_contra hxB; exact hx (by simp [h, hxB])
    have hprod := factorial_moment_prod_of_soshnikovPointConfigLaw hK hBc n h hh_m hh_bdd hh_supp
    have h_ind_eq (z : Fin n → X) :
        (∏ j : Fin n, h j (z j)) = ((E ∩ B_n).indicator (fun _ ↦ (1 : ℝ))) z := by
      dsimp only [h]
      by_cases hz : z ∈ E ∩ B_n
      · rw [indicator_of_mem hz]
        dsimp only [E, B_n] at hz
        exact Finset.prod_eq_one fun j _ ↦ by
          have hj : z j ∈ S j ∩ B := ⟨(Set.mem_univ_pi.mp hz.1) j, (Set.mem_univ_pi.mp hz.2) j⟩
          rw [indicator_of_mem hj]
      · rw [indicator_of_notMem hz]
        have hex : ∃ j, z j ∉ S j ∩ B := by
          by_contra hall; push Not at hall
          exact hz ⟨fun j _ ↦ (hall j).1, fun j _ ↦ (hall j).2⟩
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)
    have hlhs_val :
        (∫ ω : PointConfig X,
          MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, h j (z j)) ∂P) =
          (ν_fact E).toReal := by
      have h_eq_toReal (ω : PointConfig X) :
          MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, h j (z j)) =
            (MeasureTheory.factorialLIntegral n ω.toMeasure ((E ∩ B_n).indicator 1)).toReal := by
        simp_rw [h_ind_eq]
        rw [MeasureTheory.factorialIntegral_def]
        have hzero : MeasureTheory.factorialLIntegral n ω.toMeasure
            (fun y ↦ ENNReal.ofReal (-((E ∩ B_n).indicator (fun _ ↦ (1 : ℝ))) y)) = 0 := by
          rw [h_fact_sum_emb (fun z hz ↦ by
            rw [indicator_of_notMem (fun hmem : z ∈ E ∩ B_n ↦ hz hmem.2), neg_zero,
              ENNReal.ofReal_zero]) ω]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rw [ENNReal.ofReal_eq_zero, neg_nonpos]
          exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hone : (fun y ↦ ENNReal.ofReal (((E ∩ B_n).indicator (fun _ ↦ (1 : ℝ))) y)) =
            (E ∩ B_n).indicator 1 := by
          ext y; by_cases hy : y ∈ E ∩ B_n <;> simp [hy]
        rw [hone, hzero, ENNReal.toReal_zero, sub_zero]
      simp_rw [h_eq_toReal]
      rw [integral_toReal (h_fact_meas E hEm).aemeasurable
        (ae_lt_top (h_fact_meas E hEm)
          (by rw [← hν_apply hEm]; exact (measure_lt_top ν_fact E).ne)),
        hν_apply hEm]
    have hrhs_val :
        (∫ x : Fin n → X,
          (∏ j : Fin n, (h j (x j) : ℂ)) * D x ∂(Measure.pi fun _ : Fin n ↦ μ)) =
          (((μ_rp E).toReal - (μ_rn E).toReal : ℝ) : ℂ) +
            Complex.I * (((μ_ip E).toReal - (μ_in E).toReal : ℝ) : ℂ) := by
      have h_integrand_eq : (fun x : Fin n → X ↦ (∏ j : Fin n, (h j (x j) : ℂ)) * D x) =
          fun x : Fin n → X ↦ B_n.indicator (E.indicator D) x := by
        ext x
        have h_real : (∏ j : Fin n, (h j (x j) : ℂ)) =
            ((((E ∩ B_n).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) := by
          have := congrArg (fun r : ℝ ↦ (r : ℂ)) (h_ind_eq x)
          push_cast at this; exact this
        rw [h_real]
        by_cases hxB : x ∈ B_n <;> by_cases hxE : x ∈ E <;> simp [hxB, hxE]
      rw [h_integrand_eq, integral_indicator hBn_m]
      change (∫ x, E.indicator D x ∂π_B) = _
      rw [integral_indicator hEm]
      have hint_D' : ∫ x in E, D x ∂π_B = ∫ x in E, D' x ∂π_B :=
        setIntegral_congr_ae hEm (hD_ae.mono fun _ hx _ ↦ hx)
      rw [hint_D', ← integral_indicator hEm]
      have h_int_D' : Integrable (E.indicator D') π_B := by
        refine Integrable.of_bound (hD'_meas.indicator hEm).aestronglyMeasurable
          ((n.factorial : ℝ) * M ^ n) (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]; exact hD'_bound x
        · rw [indicator_of_notMem hx, norm_zero]; positivity
      let χE : (Fin n → X) → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
      have hχ_m : Measurable χE := measurable_const.indicator hEm
      have hχ_nn : ∀ z, 0 ≤ χE z := fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z
      have hχ_le : ∀ z, χE z ≤ 1 := fun z ↦ by
        by_cases hz : z ∈ E <;> simp [χE, hz]
      have hχ_enn (η : Measure (Fin n → X)) :
          ∫⁻ z, ENNReal.ofReal (χE z) ∂η = η E := by
        have hind : (fun z ↦ ENNReal.ofReal (χE z)) = E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext z; by_cases hz : z ∈ E <;> simp [χE, hz]
        rw [hind, lintegral_indicator hEm, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
      have h_re_split : (∫ x, E.indicator D' x ∂π_B).re = (μ_rp E).toReal - (μ_rn E).toReal := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h_int_D']
        have h_eq : (fun x ↦ Complex.reCLM (E.indicator D' x)) = fun x ↦ χE x * (D' x).re := by
          ext x; by_cases hx : x ∈ E <;> simp [χE, hx]
        rw [h_eq, h_pos_neg_mul χE (fun z ↦ (D' z).re) hχ_m hχ_nn zero_le_one hχ_le
          (Complex.measurable_re.comp hD'_meas)
          (fun z ↦ (Complex.abs_re_le_norm _).trans (hD'_bound z)),
          hχ_enn μ_rp, hχ_enn μ_rn]
      have h_im_split : (∫ x, E.indicator D' x ∂π_B).im = (μ_ip E).toReal - (μ_in E).toReal := by
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm h_int_D']
        have h_eq : (fun x ↦ Complex.imCLM (E.indicator D' x)) = fun x ↦ χE x * (D' x).im := by
          ext x; by_cases hx : x ∈ E <;> simp [χE, hx]
        rw [h_eq, h_pos_neg_mul χE (fun z ↦ (D' z).im) hχ_m hχ_nn zero_le_one hχ_le
          (Complex.measurable_im.comp hD'_meas)
          (fun z ↦ (Complex.abs_im_le_norm _).trans (hD'_bound z)),
          hχ_enn μ_ip, hχ_enn μ_in]
      rw [← Complex.re_add_im (∫ x, E.indicator D' x ∂π_B), h_re_split, h_im_split, mul_comm]
    have h_complex : ((ν_fact E).toReal : ℂ) =
        (((μ_rp E).toReal - (μ_rn E).toReal : ℝ) : ℂ) +
          Complex.I * (((μ_ip E).toReal - (μ_in E).toReal : ℝ) : ℂ) := by
      calc
        ((ν_fact E).toReal : ℂ) =
            ((∫ ω : PointConfig X,
              MeasureTheory.factorialIntegral n ω.toMeasure (fun z : Fin n → X ↦ ∏ j, h j (z j))
              ∂P : ℝ) : ℂ) := by rw [hlhs_val]
        _ = ∫ x : Fin n → X, (∏ j : Fin n, (h j (x j) : ℂ)) * D x
              ∂(Measure.pi fun _ : Fin n ↦ μ) := hprod
        _ = _ := hrhs_val
    have hre_eq : (ν_fact E).toReal + (μ_rn E).toReal = (μ_rp E).toReal := by
      have hre := congrArg Complex.re h_complex
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im] at hre
      linarith
    have him_eq : (μ_ip E).toReal = (μ_in E).toReal := by
      have him := congrArg Complex.im h_complex
      simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re] at him
      linarith
    have h_add_eq : (ν_fact + μ_rn) E = μ_rp E := by
      rw [FunLike.coe_add, Pi.add_apply, ← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν_fact E, measure_ne_top μ_rn E⟩)
        (measure_ne_top μ_rp E),
        ENNReal.toReal_add (measure_ne_top ν_fact E) (measure_ne_top μ_rn E)]
      exact hre_eq
    have h_im_eq : μ_ip E = μ_in E := by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ_ip E) (measure_ne_top μ_in E)]
      exact him_eq
    exact ⟨h_add_eq, h_im_eq⟩
  have h_univ_pi : (Set.univ : Set (Fin n → X)) = Set.univ.pi fun _ : Fin n ↦ Set.univ := by
    ext x; simp
  have h_pi_ext {η₁ η₂ : Measure (Fin n → X)} [IsFiniteMeasure η₁] [IsFiniteMeasure η₂]
      (h_box : ∀ S : Fin n → Set X, (∀ i, MeasurableSet (S i)) →
        η₁ (Set.univ.pi S) = η₂ (Set.univ.pi S)) : η₁ = η₂ := by
    refine ext_of_generate_finite
      (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦ {s : Set X | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨S, hS, rfl⟩; exact h_box S fun i ↦ hS i (mem_univ i)
    · rw [h_univ_pi]; exact h_box (fun _ ↦ Set.univ) fun _ ↦ MeasurableSet.univ
  have h_meas_re : ν_fact + μ_rn = μ_rp := h_pi_ext fun S hS ↦ (hbox S hS).1
  have h_meas_im : μ_ip = μ_in := h_pi_ext fun S hS ↦ (hbox S hS).2
  have h_nonneg_id (g : (Fin n → X) → ℝ) (hg_m : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
      (hg_C : ∃ C', ∀ z, g z ≤ C') (hg_out : ∀ z, z ∉ B_n → g z = 0) :
      ((∫ ω : PointConfig X,
          (MeasureTheory.factorialLIntegral n ω.toMeasure (fun z ↦ ENNReal.ofReal (g z))).toReal
        ∂P : ℝ) : ℂ) =
        ∫ x : Fin n → X, (g x : ℂ) * D x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    obtain ⟨C', hC'⟩ := hg_C
    let C'₀ := max C' 0
    have hC'₀_nn : 0 ≤ C'₀ := le_max_right _ _
    have hC'₀ : ∀ z, g z ≤ C'₀ := fun z ↦ (hC' z).trans (le_max_left _ _)
    let G : (Fin n → X) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (g z)
    have hG_m : Measurable G := hg_m.ennreal_ofReal
    have hG_ind : B_n.indicator G = G := by
      ext z; by_cases hz : z ∈ B_n
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]; simp [G, hg_out z hz]
    have hG_le (z : Fin n → X) : G z ≤ ENNReal.ofReal C'₀ := ENNReal.ofReal_le_ofReal (hC'₀ z)
    have h_fact_G_meas :
        Measurable fun ω : PointConfig X ↦ MeasureTheory.factorialLIntegral n ω.toMeasure G := by
      refine measurable_factorialLIntegral_pointConfig_of_support_subset
        hG_m hBb hBm fun z hz k ↦ ?_
      have hzB : z ∈ B_n := by by_contra hnm; exact hz (by simp [G, hg_out z hnm])
      exact hzB k trivial
    have h_lint_lt (η : Measure (Fin n → X)) [IsFiniteMeasure η] : ∫⁻ z, G z ∂η < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono hG_le) ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top η Set.univ)
    have h_lhs_lint :
        (∫ ω : PointConfig X, (MeasureTheory.factorialLIntegral n ω.toMeasure G).toReal ∂P) =
          (∫⁻ z, G z ∂ν_fact).toReal := by
      have h_eq := hν_lintegral G hG_m; rw [hG_ind] at h_eq
      rw [integral_toReal h_fact_G_meas.aemeasurable
        (ae_lt_top h_fact_G_meas (by rw [← h_eq]; exact (h_lint_lt ν_fact).ne)), ← h_eq]
    have h_re_lint :
        (∫⁻ z, G z ∂ν_fact).toReal = (∫⁻ z, G z ∂μ_rp).toReal - (∫⁻ z, G z ∂μ_rn).toReal := by
      have h_add := congrArg (fun η : Measure (Fin n → X) ↦ ∫⁻ z, G z ∂η) h_meas_re
      rw [lintegral_add_measure] at h_add
      have h_toR := congrArg ENNReal.toReal h_add
      rw [ENNReal.toReal_add (h_lint_lt ν_fact).ne (h_lint_lt μ_rn).ne] at h_toR; linarith
    have h_im_lint : (∫⁻ z, G z ∂μ_ip).toReal = (∫⁻ z, G z ∂μ_in).toReal :=
      congrArg (fun η : Measure (Fin n → X) ↦ (∫⁻ z, G z ∂η).toReal) h_meas_im
    have h_gD'_int : Integrable (fun z ↦ (g z : ℂ) * D' z) π_B := by
      refine Integrable.of_bound
        ((Complex.measurable_ofReal.comp hg_m).mul hD'_meas).aestronglyMeasurable
        (C'₀ * ((n.factorial : ℝ) * M ^ n)) (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn z)]
      exact mul_le_mul (hC'₀ z) (hD'_bound z) (norm_nonneg _) hC'₀_nn
    have h_re_int : (∫ z, (g z : ℂ) * D' z ∂π_B).re = (∫⁻ z, G z ∂ν_fact).toReal := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h_gD'_int]
      have h_eq : (fun z ↦ Complex.reCLM ((g z : ℂ) * D' z)) = fun z ↦ g z * (D' z).re := by
        ext z; simp
      rw [h_eq, h_pos_neg_mul g (fun z ↦ (D' z).re) hg_m hg_nn hC'₀_nn hC'₀
        (Complex.measurable_re.comp hD'_meas) (fun z ↦ hre_bd z), ← h_re_lint]
    have h_im_int : (∫ z, (g z : ℂ) * D' z ∂π_B).im = 0 := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm h_gD'_int]
      have h_eq : (fun z ↦ Complex.imCLM ((g z : ℂ) * D' z)) = fun z ↦ g z * (D' z).im := by
        ext z; simp
      rw [h_eq, h_pos_neg_mul g (fun z ↦ (D' z).im) hg_m hg_nn hC'₀_nn hC'₀
        (Complex.measurable_im.comp hD'_meas) (fun z ↦ him_bd z), h_im_lint, sub_self]
    have h_rhs_eq :
        ∫ x : Fin n → X, (g x : ℂ) * D x ∂(Measure.pi fun _ : Fin n ↦ μ) =
          ∫ z, (g z : ℂ) * D' z ∂π_B := by
      have h_ind_fun : (fun x : Fin n → X ↦ (g x : ℂ) * D x) =
          B_n.indicator (fun x : Fin n → X ↦ (g x : ℂ) * D x) := by
        ext x; by_cases hx : x ∈ B_n
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]; simp [hg_out x hx]
      rw [h_ind_fun, integral_indicator hBn_m]
      exact integral_congr_ae (hD_ae.mono fun z hz ↦ by simp [hz])
    rw [h_rhs_eq, ← Complex.re_add_im (∫ z, (g z : ℂ) * D' z ∂π_B), h_re_int, h_im_int, h_lhs_lint]
    simp
  have h_real_id (f : (Fin n → X) → ℝ) (hf_m : Measurable f)
      (hf_C : ∀ z, |f z| ≤ C) (hf_out : ∀ z, z ∉ B_n → f z = 0) :
      ((∫ ω : PointConfig X, MeasureTheory.factorialIntegral n ω.toMeasure f ∂P : ℝ) : ℂ) =
        ∫ x : Fin n → X, (f x : ℂ) * D x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    let f_pos : (Fin n → X) → ℝ := fun z ↦ max (f z) 0
    let f_neg : (Fin n → X) → ℝ := fun z ↦ max (-f z) 0
    have hfp_m : Measurable f_pos := hf_m.max measurable_const
    have hfn_m : Measurable f_neg := hf_m.neg.max measurable_const
    have hfp_nn : ∀ z, 0 ≤ f_pos z := fun z ↦ le_max_right _ _
    have hfn_nn : ∀ z, 0 ≤ f_neg z := fun z ↦ le_max_right _ _
    have hfp_C : ∀ z, f_pos z ≤ max C 0 := fun z ↦
      max_le ((le_abs_self _).trans (hf_C z |>.trans (le_max_left _ _))) (le_max_right _ _)
    have hfn_C : ∀ z, f_neg z ≤ max C 0 := fun z ↦
      max_le (((le_abs_self (-f z)).trans_eq (abs_neg (f z))).trans
        ((hf_C z).trans (le_max_left _ _))) (le_max_right _ _)
    have hfp_out : ∀ z, z ∉ B_n → f_pos z = 0 := fun z hz ↦ by simp [f_pos, hf_out z hz]
    have hfn_out : ∀ z, z ∉ B_n → f_neg z = 0 := fun z hz ↦ by simp [f_neg, hf_out z hz]
    have h_pos_int (g : (Fin n → X) → ℝ) (hg_m : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
        (hg_C : ∀ z, g z ≤ max C 0) (hg_out : ∀ z, z ∉ B_n → g z = 0) :
        Integrable (fun ω : PointConfig X ↦
          (MeasureTheory.factorialLIntegral n ω.toMeasure (fun z ↦ ENNReal.ofReal (g z))).toReal)
          P ∧ Integrable (fun x : Fin n → X ↦ (g x : ℂ) * D x) (Measure.pi fun _ : Fin n ↦ μ) := by
      have h_eq (ω : PointConfig X) :
          (MeasureTheory.factorialLIntegral n ω.toMeasure (fun z ↦ ENNReal.ofReal (g z))).toReal =
            MeasureTheory.factorialIntegral n ω.toMeasure g := by
        rw [MeasureTheory.factorialIntegral_def]
        have hz : MeasureTheory.factorialLIntegral n ω.toMeasure
            (fun z ↦ ENNReal.ofReal (-g z)) = 0 := by
          rw [h_fact_sum_emb (fun z hz' ↦ by simp [hg_out z hz']) ω]
          exact Finset.sum_eq_zero fun e _ ↦ by
            rw [ENNReal.ofReal_eq_zero, neg_nonpos]; exact hg_nn _
        rw [hz, ENNReal.toReal_zero, sub_zero]
      simp_rw [h_eq]
      refine ⟨?_, ?_⟩
      · refine integrable_factorialIntegral_of_support_subset hK hBb hBm hg_m (C := max C 0)
          (fun z ↦ (abs_of_nonneg (hg_nn z)).symm ▸ hg_C z) fun z hz k ↦ ?_
        by_contra hnk; exact hz (hg_out z fun hBn ↦ hnk (hBn k trivial))
      · refine integrable_mul_det_of_support_subset hK hBc
          (Complex.measurable_ofReal.comp hg_m) (C := max C 0)
          (fun z ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hg_nn z)]; exact hg_C z)
          fun z ⟨k, hk⟩ ↦ by simp [hg_out z fun hBn ↦ hk (hBn k trivial)]
    have h_pi := h_pos_int f_pos hfp_m hfp_nn hfp_C hfp_out
    have h_ni := h_pos_int f_neg hfn_m hfn_nn hfn_C hfn_out
    have hp := h_nonneg_id f_pos hfp_m hfp_nn ⟨max C 0, hfp_C⟩ hfp_out
    have hn := h_nonneg_id f_neg hfn_m hfn_nn ⟨max C 0, hfn_C⟩ hfn_out
    have h_lhs_sub :
        (∫ ω : PointConfig X, MeasureTheory.factorialIntegral n ω.toMeasure f ∂P) =
          (∫ ω : PointConfig X, (MeasureTheory.factorialLIntegral n ω.toMeasure
            (fun z ↦ ENNReal.ofReal (f_pos z))).toReal ∂P) -
            (∫ ω : PointConfig X, (MeasureTheory.factorialLIntegral n ω.toMeasure
              (fun z ↦ ENNReal.ofReal (f_neg z))).toReal ∂P) := by
      have h_pt (ω : PointConfig X) : MeasureTheory.factorialIntegral n ω.toMeasure f =
          (MeasureTheory.factorialLIntegral n ω.toMeasure
            (fun z ↦ ENNReal.ofReal (f_pos z))).toReal -
            (MeasureTheory.factorialLIntegral n ω.toMeasure
              (fun z ↦ ENNReal.ofReal (f_neg z))).toReal := by
        rw [MeasureTheory.factorialIntegral_def]
        have hp_eq : (fun z ↦ ENNReal.ofReal (f z)) = fun z ↦ ENNReal.ofReal (f_pos z) := by
          ext z; by_cases hz : 0 ≤ f z <;> simp [f_pos, hz, le_of_not_ge]
        have hn_eq : (fun z ↦ ENNReal.ofReal (-f z)) = fun z ↦ ENNReal.ofReal (f_neg z) := by
          ext z; by_cases hz : 0 ≤ -f z <;> simp [f_neg, hz, le_of_not_ge]
        rw [hp_eq, hn_eq]
      simp_rw [h_pt]; exact integral_sub h_pi.1 h_ni.1
    have h_rhs_sub :
        (∫ x : Fin n → X, (f x : ℂ) * D x ∂(Measure.pi fun _ : Fin n ↦ μ)) =
          (∫ x : Fin n → X, (f_pos x : ℂ) * D x ∂(Measure.pi fun _ : Fin n ↦ μ)) -
            (∫ x : Fin n → X, (f_neg x : ℂ) * D x ∂(Measure.pi fun _ : Fin n ↦ μ)) := by
      have h_pt (x : Fin n → X) : (f x : ℂ) * D x = (f_pos x : ℂ) * D x - (f_neg x : ℂ) * D x := by
        have hf_eq : f x = f_pos x - f_neg x := by
          dsimp only [f_pos, f_neg]; rcases le_total 0 (f x) with h | h <;> simp [h]
        have hf_c := congrArg (fun r : ℝ ↦ (r : ℂ)) hf_eq; push_cast at hf_c; rw [hf_c, sub_mul]
      simp_rw [h_pt]; exact integral_sub h_pi.2 h_ni.2
    rw [h_lhs_sub, Complex.ofReal_sub, hp, hn, h_rhs_sub]
  have hBn_out : ∀ z, z ∉ B_n → φ z = 0 := fun z hz ↦ by
    have hex : ∃ k, z k ∉ B := by by_contra hall; push Not at hall; exact hz fun k _ ↦ hall k
    exact hφ_out z hex
  have hre_id := h_real_id (fun z ↦ (φ z).re) (Complex.measurable_re.comp hφ_meas)
    (fun z ↦ (Complex.abs_re_le_norm (φ z)).trans (hφ_C z)) fun z hz ↦ by simp [hBn_out z hz]
  have him_id := h_real_id (fun z ↦ (φ z).im) (Complex.measurable_im.comp hφ_meas)
    (fun z ↦ (Complex.abs_im_le_norm (φ z)).trans (hφ_C z)) fun z hz ↦ by simp [hBn_out z hz]
  have h_cf_eq :
      (∫ ω : PointConfig X, complexFactorialIntegral n ω.toMeasure φ ∂P) =
        ((∫ ω : PointConfig X,
            MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).re) ∂P : ℝ) : ℂ) +
          Complex.I * ((∫ ω : PointConfig X,
            MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).im) ∂P : ℝ) : ℂ) := by
    simp_rw [complexFactorialIntegral_def]
    have hre_c : Integrable (fun ω : PointConfig X ↦
        ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).re) : ℝ) : ℂ)) P := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hre_int
    have him_c : Integrable (fun ω : PointConfig X ↦
        ((MeasureTheory.factorialIntegral n ω.toMeasure (fun z ↦ (φ z).im) : ℝ) : ℂ)) P := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp him_int
    rw [integral_add hre_c (him_c.const_mul Complex.I), integral_const_mul]
    congr 1
    · simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hre_int
    · congr 1
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm him_int
  have h_rhs_comp_int (ψ : (Fin n → X) → ℝ) (hψm : Measurable ψ) (hψC : ∀ z, |ψ z| ≤ C)
      (hψout : ∀ z, (∃ k, z k ∉ B) → ψ z = 0) :
      Integrable (fun x : Fin n → X ↦ (ψ x : ℂ) * D x) (Measure.pi fun _ : Fin n ↦ μ) :=
    integrable_mul_det_of_support_subset hK hBc (Complex.measurable_ofReal.comp hψm) (C := C)
      (fun z ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hψC z)
      (fun z hz ↦ by simp [hψout z hz])
  have h_rhs_re_int := h_rhs_comp_int (fun z ↦ (φ z).re) (Complex.measurable_re.comp hφ_meas)
    (fun z ↦ (Complex.abs_re_le_norm (φ z)).trans (hφ_C z)) (fun z hz ↦ by simp [hφ_out z hz])
  have h_rhs_im_int := h_rhs_comp_int (fun z ↦ (φ z).im) (Complex.measurable_im.comp hφ_meas)
    (fun z ↦ (Complex.abs_im_le_norm (φ z)).trans (hφ_C z)) (fun z hz ↦ by simp [hφ_out z hz])
  rw [h_cf_eq, hre_id, him_id, ← integral_const_mul,
    ← integral_add h_rhs_re_int (h_rhs_im_int.const_mul Complex.I)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hφ_split : ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ) = φ x := by
    simp [mul_comm Complex.I]
  calc
    ((φ x).re : ℂ) * D x + Complex.I * (((φ x).im : ℂ) * D x)
      = (((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ)) * D x := by ring
    _ = φ x * D x := by rw [hφ_split]

end DeterminantalBridge

/-! ### Existence of determinantal point processes for `fourierIndicatorKernel A` -/

section FourierDPPExistence

/-- Canonical determinantal point process on `PointConfig ℝ` with respect to Lebesgue measure
`volume` and correlation kernel `fourierIndicatorKernel A`, constructed via the
Macchi–Soshnikov–Shirai–Takahashi theorem for any finite-volume Borel set `A ⊆ ℝ`. -/
noncomputable def fourierIndicatorDPP {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) : Measure (PointConfig ℝ) :=
  soshnikovPointConfigLaw (isMercerContractionKernel_fourierIndicatorKernel hA hA_fin)

/-- Unfolding identity for `fourierIndicatorDPP`. -/
theorem fourierIndicatorDPP_def {A : Set ℝ} (hA : MeasurableSet A) (hA_fin : volume A < ∞) :
    fourierIndicatorDPP hA hA_fin =
      soshnikovPointConfigLaw (isMercerContractionKernel_fourierIndicatorKernel hA hA_fin) := by
  unfold fourierIndicatorDPP; rfl

/-- `fourierIndicatorDPP hA hA_fin` is a probability measure on `PointConfig ℝ`. -/
theorem isProbabilityMeasure_fourierIndicatorDPP {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) :
    IsProbabilityMeasure (fourierIndicatorDPP hA hA_fin) :=
  isProbabilityMeasure_soshnikovPointConfigLaw
    (isMercerContractionKernel_fourierIndicatorKernel hA hA_fin)

/-- `fourierIndicatorDPP hA hA_fin` satisfies `IsDeterminantalPointProcess` with respect to
Lebesgue measure `volume` and correlation kernel `fourierIndicatorKernel A`. -/
theorem isDeterminantalPointProcess_fourierIndicatorDPP {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) :
    IsDeterminantalPointProcess (fourierIndicatorDPP hA hA_fin) volume (fourierIndicatorKernel A) :=
  isDeterminantalPointProcess_soshnikovPointConfigLaw
    (isMercerContractionKernel_fourierIndicatorKernel hA hA_fin)

end FourierDPPExistence

end Papers.arxiv_2407_14168
