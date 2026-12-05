module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12205.Defs

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import PaperLib.Analysis.Convolution.Titchmarsh.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.arxiv_2407_12205.UniqueContinuation1D
import TauCeti.Analysis.Convolution.Basic

/-!
# Volterra Second-Kind Resolvent, Complex Titchmarsh, and Inhomogeneous Annihilation

Constructs the Volterra second-kind resolvent kernel `volterraResolvent` on `[0, T]` via Banach
contraction on `C([0, T], ℂ)` with exponentially weighted sup norm, proves resolvent inversion,
integrated Volterra identities, and `C^{1,2}` lifting, establishes the complex-to-real Titchmarsh
cancellation theorem `complex_titchmarsh_cancel_of_contDiffOn`, and proves
`inhomog_cauchy_rhs_eq_zero` with its joint non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2407.12205».volterraResolvent`, `volterraResolvent_eq`,
  `volterraResolvent_unique`, `volterraResolvent_inversion`, `volterraResolvent_integrated_eq`.
* `Papers.«arxiv-2407.12205».complex_titchmarsh_cancel_of_contDiffOn`.
* `Papers.«arxiv-2407.12205».inhomog_cauchy_rhs_eq_zero`,
  `Papers.«arxiv-2407.12205».inhomog_cauchy_rhs_eq_zero_nonvacuous`.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`, Section 3, lines 1174–1307).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff Convolution Interval NNReal

/-! ### 1. Causal Integral Continuity, Associativity, and Parametric Differentiation -/

section CausalCalculus

private lemma continuousOn_causalConv_param {T ℓ : ℝ} {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 T))
    {B : ℝ → ℝ → ℂ} (hB : ContinuousOn (Function.uncurry B) (Icc 0 T ×ˢ Icc 0 ℓ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.1, A (p.1 - τ) * B τ p.2)
      (Icc 0 T ×ˢ Icc 0 ℓ) := by
  let K := Icc 0 T ×ˢ Icc 0 ℓ
  let G : ℝ × ℝ → ℝ → ℂ := fun p s ↦ A (p.1 * (1 - s)) * B (p.1 * s) p.2
  have hG : ContinuousOn (Function.uncurry G) (K ×ˢ Icc (0 : ℝ) 1) :=
    (hA.comp ((continuous_fst.comp continuous_fst).mul
      (continuous_const.sub continuous_snd)).continuousOn
      fun q (hq : q ∈ K ×ˢ Icc (0 : ℝ) 1) ↦ ⟨mul_nonneg hq.1.1.1 (sub_nonneg.mpr hq.2.2),
        (mul_le_of_le_one_right hq.1.1.1 (sub_le_self 1 hq.2.1)).trans hq.1.1.2⟩).mul
      (hB.comp (((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
        fun q (hq : q ∈ K ×ˢ Icc (0 : ℝ) 1) ↦ ⟨⟨mul_nonneg hq.1.1.1 hq.2.1,
          (mul_le_of_le_one_right hq.1.1.1 hq.2.2).trans hq.1.1.2⟩, hq.1.2⟩)
  have hI : ContinuousOn (fun p ↦ ∫ s in (0 : ℝ)..1, G p s) K := fun p₀ hp₀ ↦ by
    obtain ⟨M, hM⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).bddAbove_image hG.norm
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp; rw [uIoc_of_le h01]
      exact (hG.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
        fun s hs ↦ ⟨hp, Ioc_subset_Icc_self hs⟩).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with p hp
      filter_upwards with s hs
      exact hM ⟨(p, s), ⟨hp, Ioc_subset_Icc_self (uIoc_of_le h01 ▸ hs)⟩, rfl⟩
    · filter_upwards with s hs
      exact (hG.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
        fun p hp ↦ ⟨hp, Ioc_subset_Icc_self (uIoc_of_le h01 ▸ hs)⟩) p₀ hp₀
  exact ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul hI).congr fun p _ ↦ by
    have h := intervalIntegral.smul_integral_comp_mul_left (fun τ ↦ A (p.1 - τ) * B τ p.2) p.1
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one] at h; rw [← h, Complex.real_smul]
    exact congrArg ((p.1 : ℂ) * ·) (intervalIntegral.integral_congr fun s _ ↦ by dsimp [G]; ring_nf)

private lemma continuousOn_causalConv {T : ℝ} {A B : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, A (t - τ) * B τ) (Icc 0 T) :=
  have hB2 : ContinuousOn (Function.uncurry fun τ (_ : ℝ) ↦ B τ) (Icc 0 T ×ˢ Icc (0 : ℝ) 0) :=
    hB.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 0) ↦ hp.1
  (continuousOn_causalConv_param hA hB2).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, le_rfl, le_rfl⟩

private lemma posConvolution_mul_eq_conv_indicator_Ioo {𝕜 : Type*} [RCLike 𝕜] {T : ℝ}
    (f g : ℝ → 𝕜) {τ : ℝ} (h0 : 0 ≤ τ) (hT : τ ≤ T) :
    posConvolution f g (ContinuousLinearMap.mul ℝ 𝕜) volume τ =
      ((Ioo 0 T).indicator f ⋆[ContinuousLinearMap.mul ℝ 𝕜, volume]
        (Ioo 0 T).indicator g) τ := by
  have hI (w : ℝ → 𝕜) :
      (Ioi (0 : ℝ)).indicator ((Ioo 0 T).indicator w) = (Ioo 0 T).indicator w := by
    ext x; by_cases hx : 0 < x
    · exact indicator_of_mem (mem_Ioi.mpr hx) _
    · exact (indicator_of_notMem (mem_Ioi.not.mpr hx) _).trans
        (indicator_of_notMem (fun h : x ∈ Ioo 0 T ↦ hx h.1) w).symm
  have hpe := congrFun (posConvolution_eq_convolution_indicator ((Ioo 0 T).indicator f)
    ((Ioo 0 T).indicator g) (ContinuousLinearMap.mul ℝ 𝕜) volume) τ
  rw [hI f, hI g] at hpe; rw [← hpe]
  rcases eq_or_lt_of_le h0 with rfl | hpos; · simp
  simp only [posConvolution_apply_of_pos _ _ _ _ hpos, intervalIntegral.integral_of_le hpos.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le hT⟩
  have htsT : τ - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, (sub_lt_self τ hs.1).trans_le hT⟩
  rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply',
    indicator_of_mem hsT, indicator_of_mem htsT]

private lemma posConvolution_mul_assoc_Icc {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} {f g h : ℝ → 𝕜}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hh : ContinuousOn h (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    posConvolution f (posConvolution g h (ContinuousLinearMap.mul ℝ 𝕜) volume)
        (ContinuousLinearMap.mul ℝ 𝕜) volume t =
      posConvolution (posConvolution f g (ContinuousLinearMap.mul ℝ 𝕜) volume) h
        (ContinuousLinearMap.mul ℝ 𝕜) volume t := by
  let L := ContinuousLinearMap.mul ℝ 𝕜
  let L' : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜 := ContinuousLinearMap.lsmul 𝕜 𝕜
  let If := (Ioo 0 T).indicator f; let Ig := (Ioo 0 T).indicator g; let Ih := (Ioo 0 T).indicator h
  have hib {u : ℝ → 𝕜} (hu : ContinuousOn u (Icc 0 T)) : Integrable ((Ioo 0 T).indicator u) volume ∧
      ∃ M ≥ 0, ∀ x, ‖(Ioo 0 T).indicator u x‖ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr
      ((hu.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self),
      max M₀ 0, le_max_right M₀ 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ Ioo 0 T
    · rw [indicator_of_mem hx]; exact (hM₀ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
    · simp [hx]
  obtain ⟨hf_int, _⟩ := hib hf; obtain ⟨hg_int, _⟩ := hib hg; obtain ⟨hh_int, _, _, hMh⟩ := hib hh
  have hcn (u v : ℝ → 𝕜) {x : ℝ} (hx : x ≤ 0) :
      ((Ioo 0 T).indicator u ⋆[L, volume] (Ioo 0 T).indicator v) x = 0 := by
    rw [convolution_def]; refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioo 0 T
    · simp [indicator_of_notMem (fun h' : x - y ∈ Ioo 0 T ↦ (by linarith [hy.1, h'.1] : False))]
    · simp [indicator_of_notMem hy]
  have h1 : posConvolution f (posConvolution g h L volume) L volume t =
      (If ⋆[L, volume] (Ig ⋆[L, volume] Ih)) t := by
    rw [posConvolution_mul_eq_conv_indicator_Ioo _ _ ht.1 ht.2, convolution_def, convolution_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [L, If, Ig, Ih]; simp only [ContinuousLinearMap.mul_apply']
    by_cases hy : y ∈ Ioo 0 T
    · by_cases hty : t - y ≤ 0
      · rw [indicator_of_notMem (fun h' : t - y ∈ Ioo 0 T ↦ hty.not_gt h'.1), hcn g h hty, mul_zero]
      · have hm : t - y ∈ Ioo 0 T := ⟨lt_of_not_ge hty, (sub_lt_self t hy.1).trans_le ht.2⟩
        rw [indicator_of_mem hm, posConvolution_mul_eq_conv_indicator_Ioo g h hm.1.le hm.2.le]
    · simp [hy]
  have h2 : posConvolution (posConvolution f g L volume) h L volume t =
      ((If ⋆[L, volume] Ig) ⋆[L, volume] Ih) t := by
    rw [posConvolution_mul_eq_conv_indicator_Ioo _ _ ht.1 ht.2, convolution_def, convolution_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [L, If, Ig, Ih]; simp only [ContinuousLinearMap.mul_apply']
    by_cases hty : t - y ∈ Ioo 0 T
    · by_cases hy : y ≤ 0
      · rw [indicator_of_notMem (fun h' : y ∈ Ioo 0 T ↦ hy.not_gt h'.1), hcn f g hy, zero_mul]
      · have hm : y ∈ Ioo 0 T := ⟨lt_of_not_ge hy, by linarith [hty.1, ht.2]⟩
        rw [indicator_of_mem hm, posConvolution_mul_eq_conv_indicator_Ioo f g hm.1.le hm.2.le]
    · simp [hty]
  have hLeq (u v : ℝ → 𝕜) : (u ⋆[L, volume] v) = (u ⋆[L', volume] v) := by
    ext x; simp [convolution_def, L, L']
  rw [h1, h2, hLeq Ig Ih, hLeq If (Ig ⋆[L', volume] Ih), hLeq If Ig, hLeq (If ⋆[L', volume] Ig) Ih]
  exact (congrFun (MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le L' L' L' L'
    mul_assoc hf_int hg_int hh_int.aestronglyMeasurable (.of_forall hMh)) t).symm

private lemma posConvolution_mul_eq_intervalIntegral {𝕜 : Type*} [RCLike 𝕜] (f g : ℝ → 𝕜)
    {t : ℝ} (ht : 0 ≤ t) :
    posConvolution f g (ContinuousLinearMap.mul ℝ 𝕜) volume t =
      ∫ τ in (0 : ℝ)..t, f (t - τ) * g τ := by
  rcases eq_or_lt_of_le ht with rfl | hpos; · simp
  rw [posConvolution_apply_of_pos _ _ _ _ hpos]
  simpa only [ContinuousLinearMap.mul_apply', sub_self, sub_zero, sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left (fun s ↦ f s * g (t - s)) t
      (a := (0 : ℝ)) (b := t)).symm

private lemma causalConv_assoc {T : ℝ} {f g h : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ τ in (0 : ℝ)..t, f (t - τ) * (∫ s in (0 : ℝ)..τ, g (τ - s) * h s) =
      ∫ s in (0 : ℝ)..t, (∫ u in (0 : ℝ)..(t - s), f (t - s - u) * g u) * h s := by
  have ha := posConvolution_mul_assoc_Icc hf hg hh ht
  rw [posConvolution_mul_eq_intervalIntegral _ _ ht.1,
    posConvolution_mul_eq_intervalIntegral _ _ ht.1] at ha
  rw [intervalIntegral.integral_congr (μ := volume) fun τ hτ ↦ congrArg (f (t - τ) * ·)
      (posConvolution_mul_eq_intervalIntegral g h (uIcc_of_le ht.1 ▸ hτ).1).symm,
    intervalIntegral.integral_congr (μ := volume) fun s hs ↦ congrArg (· * h s)
      (posConvolution_mul_eq_intervalIntegral f g
        (sub_nonneg.mpr (uIcc_of_le ht.1 ▸ hs).2)).symm, ha]

private lemma hasDerivWithinAt_causalConv_right {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} (hT : 0 < T)
    {γ h h' : ℝ → 𝕜} (hγ : ContinuousOn γ (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hh' : ContinuousOn h' (Icc 0 T))
    (hh_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt h (h' t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, γ s * h (τ - s))
      (γ t * h 0 + ∫ s in (0 : ℝ)..t, γ s * h' (t - s)) (Icc 0 T) t := by
  let γ₀ : ℝ → 𝕜 := fun r ↦ γ (projIcc 0 T hT.le r)
  let h'₀ : ℝ → 𝕜 := fun r ↦ h' (projIcc 0 T hT.le r)
  let h₀ : ℝ → 𝕜 := fun u ↦ h 0 + ∫ s in (0 : ℝ)..u, h'₀ s
  have hγ₀_c : Continuous γ₀ :=
    hγ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  have hh'₀_c : Continuous h'₀ :=
    hh'.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  have hh₀_d (u : ℝ) : HasDerivAt h₀ (h'₀ u) u :=
    (intervalIntegral.integral_hasDerivAt_right (hh'₀_c.intervalIntegrable 0 u)
      (hh'₀_c.stronglyMeasurableAtFilter _ _) hh'₀_c.continuousAt).const_add (h 0)
  have hh₀_c : Continuous h₀ := continuous_iff_continuousAt.mpr fun u ↦ (hh₀_d u).continuousAt
  have hh₀_eq {u : ℝ} (hu : u ∈ Icc 0 T) : h₀ u = h u := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
      (hh.mono (Icc_subset_Icc_right hu.2)) (fun s hs ↦ (hh_deriv s
        ⟨hs.1.le, hs.2.le.trans hu.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hu.2)))
      ((hh'.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
    have hie : ∫ s in (0 : ℝ)..u, h'₀ s = ∫ s in (0 : ℝ)..u, h' s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu.1] at hs; simp [h'₀, projIcc_of_mem hT.le ⟨hs.1, hs.2.trans hu.2⟩]
    dsimp only [h₀]; rw [hie, hftc, add_sub_cancel]
  let F : ℝ → 𝕜 := fun τ ↦ ∫ s in (0 : ℝ)..τ, γ₀ s * h₀ (τ - s)
  let F₁ : ℝ → 𝕜 := fun τ ↦ ∫ s in (0 : ℝ)..t, γ₀ s * h₀ (τ - s)
  let F₂ : ℝ → 𝕜 := fun τ ↦ ∫ s in t..τ, γ₀ s * h₀ (τ - s)
  have hF_eq {τ : ℝ} (hτ : τ ∈ Icc 0 T) : F τ = ∫ s in (0 : ℝ)..τ, γ s * h (τ - s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ.1] at hs
      simp [γ₀, projIcc_of_mem hT.le ⟨hs.1, hs.2.trans hτ.2⟩,
        hh₀_eq ⟨sub_nonneg.mpr hs.2, (sub_le_self τ hs.1).trans hτ.2⟩]
  have hF₁_d : HasDerivAt F₁ (∫ s in (0 : ℝ)..t, γ₀ s * h'₀ (t - s)) t := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := t)))
      |>.bddAbove_image ((hγ₀_c.comp continuous_snd).mul
        (hh'₀_c.comp (continuous_fst.sub continuous_snd))).continuousOn.norm
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ s ↦ γ₀ s * h₀ (τ - s)) (F' := fun τ s ↦ γ₀ s * h'₀ (τ - s))
      (Metric.ball_mem_nhds t one_pos) (bound := fun _ ↦ M)
      (Eventually.of_forall fun _ ↦
        (hγ₀_c.mul (hh₀_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.restrict)
      ((hγ₀_c.mul (hh₀_c.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t)
      ((hγ₀_c.mul (hh'₀_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun s hs τ hτ ↦
        hM ⟨(τ, s), ⟨Metric.ball_subset_closedBall hτ, uIoc_subset_uIcc hs⟩, rfl⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ τ _ ↦ by
        simpa only [Function.comp_def, id_eq, one_smul] using
          ((hh₀_d (τ - s)).scomp τ ((hasDerivAt_id τ).sub_const s)).const_mul (γ₀ s))).2
  have hF₂_d : HasDerivAt F₂ (γ₀ t * h₀ 0) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    have hc2 : Continuous fun p : ℝ × ℝ ↦ γ₀ p.2 * h₀ (p.1 - p.2) :=
      (hγ₀_c.comp continuous_snd).mul (hh₀_c.comp (continuous_fst.sub continuous_snd))
    obtain ⟨δ, hδ, hP⟩ := Metric.continuousAt_iff.mp (hc2.continuousAt (x := (t, t))) ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {τ} hτ ↦ ?_⟩
    have hi1 : IntervalIntegrable (fun s ↦ γ₀ s * h₀ (τ - s)) volume t τ :=
      (hγ₀_c.mul (hh₀_c.comp (continuous_const.sub continuous_id))).intervalIntegrable t τ
    have hconst : (τ - t) • (γ₀ t * h₀ 0) = ∫ _ in t..τ, γ₀ t * h₀ 0 := by
      simp [intervalIntegral.integral_const]
    have hsub_eq : F₂ τ - F₂ t - (τ - t) • (γ₀ t * h₀ 0) =
        ∫ s in t..τ, (γ₀ s * h₀ (τ - s) - γ₀ t * h₀ 0) := by
      rw [show F₂ t = 0 from intervalIntegral.integral_same, sub_zero, hconst,
        ← intervalIntegral.integral_sub hi1 intervalIntegrable_const]
    rw [hsub_eq]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      fun s hs ↦ by
        have hds : dist s t ≤ dist τ t := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases mem_uIcc.mp (uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
            linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
            linarith
        simpa only [sub_self, dist_eq_norm] using
          (hP (x := (τ, s)) (by rw [Prod.dist_eq]; exact max_lt hτ (hds.trans_lt hτ))).le
  have hFd : HasDerivAt F (γ₀ t * h₀ 0 + ∫ s in (0 : ℝ)..t, γ₀ s * h'₀ (t - s)) t := by
    rw [show F = F₁ + F₂ from funext fun τ ↦ by
      have hc : Continuous fun s ↦ γ₀ s * h₀ (τ - s) :=
        hγ₀_c.mul (hh₀_c.comp (continuous_const.sub continuous_id))
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t τ)).symm]
    convert hF₁_d.add hF₂_d using 1; ring
  have hdeq : γ₀ t * h₀ 0 + ∫ s in (0 : ℝ)..t, γ₀ s * h'₀ (t - s) =
      γ t * h 0 + ∫ s in (0 : ℝ)..t, γ s * h' (t - s) := by
    rw [show γ₀ t = γ t by simp [γ₀, projIcc_of_mem hT.le ht], hh₀_eq ⟨le_rfl, hT.le⟩]
    exact congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      simp [γ₀, h'₀, projIcc_of_mem hT.le ⟨hs.1, hs.2.trans ht.2⟩,
        projIcc_of_mem hT.le ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩])
  exact hdeq ▸ hFd.hasDerivWithinAt.congr (fun τ hτ ↦ (hF_eq hτ).symm) (hF_eq ht).symm

end CausalCalculus

/-! ### 2. Volterra Second-Kind Resolvent via `ContractingWith` -/

section VolterraResolvent

private def volterraLambda (T : ℝ) (k : ℝ → ℂ) : ℝ :=
  2 * max (sSup ((fun t ↦ ‖k t‖) '' Icc 0 T)) 0 + 1

private lemma volterraLambda_bound {T : ℝ} {k : ℝ → ℂ} (hk : ContinuousOn k (Icc 0 T)) :
    let M := max (sSup ((fun t ↦ ‖k t‖) '' Icc 0 T)) 0
    0 ≤ M ∧ 0 < volterraLambda T k ∧ M / volterraLambda T k ≤ 1 / 2 ∧
      ∀ t ∈ Icc 0 T, ‖k t‖ ≤ M := by
  intro M
  have hb := (isCompact_Icc.image_of_continuousOn hk.norm).bddAbove
  have hM0 : 0 ≤ M := le_max_right _ _
  have hl : 0 < volterraLambda T k := by dsimp [volterraLambda, M]; linarith
  refine ⟨hM0, hl, ?_, fun t ht ↦ (le_csSup hb (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩
  rw [div_le_iff₀ hl]; dsimp [volterraLambda, M]; linarith

private def volterraWeightedMap {T : ℝ} (hT : 0 < T) (k : ℝ → ℂ) (hk : ContinuousOn k (Icc 0 T))
    (g : Icc 0 T →ᵇ ℂ) : Icc 0 T →ᵇ ℂ :=
  let _inst : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let lam := volterraLambda T k
  let gExt : ℝ → ℂ := fun τ ↦ Real.exp (lam * τ) • g (projIcc 0 T hT.le τ)
  have hgExt : ContinuousOn gExt (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (g.continuous.comp continuous_projIcc).continuousOn
  have hfull : ContinuousOn (fun t ↦ Real.exp (-lam * t) •
      (k t + ∫ τ in (0 : ℝ)..t, k (t - τ) * gExt τ)) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hk.add (continuousOn_causalConv hk hgExt))
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Icc 0 T ↦ Real.exp (-lam * t.1) • (k t.1 + ∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt τ),
      continuousOn_iff_continuous_domRestrict.mp hfull⟩

private lemma contractingWith_volterraWeightedMap {T : ℝ} (hT : 0 < T) {k : ℝ → ℂ}
    (hk : ContinuousOn k (Icc 0 T)) :
    ContractingWith (1 / 2 : ℝ≥0) (volterraWeightedMap hT k hk) := by
  refine ⟨by norm_num, fun g₁ g₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have _instNE : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro t
  obtain ⟨_, hlam, hratio, hkM⟩ := volterraLambda_bound hk
  set M := max (sSup ((fun s ↦ ‖k s‖) '' Icc 0 T)) 0
  set lam := volterraLambda T k
  let gExt : (Icc 0 T →ᵇ ℂ) → ℝ → ℂ := fun g τ ↦ Real.exp (lam * τ) • g (projIcc 0 T hT.le τ)
  have hgC (g : Icc 0 T →ᵇ ℂ) : ContinuousOn (fun τ ↦ k (t.1 - τ) * gExt g τ) (Icc 0 t.1) :=
    (hk.comp (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Icc 0 t.1) ↦
      ⟨sub_nonneg.mpr hτ.2, (sub_le_self t.1 hτ.1).trans t.2.2⟩).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        (g.continuous.comp continuous_projIcc).continuousOn)
  have hint_sub : (∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₁ τ) -
        (∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₂ τ) =
      ∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * (gExt g₁ τ - gExt g₂ τ) := by
    rw [← intervalIntegral.integral_sub ((hgC g₁).intervalIntegrable_of_Icc t.2.1)
      ((hgC g₂).intervalIntegrable_of_Icc t.2.1)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have hnorm_sub (τ : ℝ) (hτ : τ ∈ Ioc 0 t.1) :
      ‖k (t.1 - τ) * (gExt g₁ τ - gExt g₂ τ)‖ ≤ (M * dist g₁ g₂) * Real.exp (lam * τ) := by
    have hg_le : ‖g₁ (projIcc 0 T hT.le τ) - g₂ (projIcc 0 T hT.le τ)‖ ≤ dist g₁ g₂ := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist _
    rw [norm_mul, show (M * dist g₁ g₂) * Real.exp (lam * τ) = M * (Real.exp (lam * τ) * dist g₁ g₂)
      by ring]
    gcongr
    · exact hkM _ ⟨sub_nonneg.mpr hτ.2, (sub_le_self t.1 hτ.1.le).trans t.2.2⟩
    · dsimp only [gExt]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le
  have hint_exp : ∫ τ in (0 : ℝ)..t.1, Real.exp (lam * τ) ≤ Real.exp (lam * t.1) / lam := by
    have hd (τ : ℝ) (_ : τ ∈ uIcc 0 t.1) :
        HasDerivAt (fun s ↦ Real.exp (lam * s) / lam) (Real.exp (lam * τ)) τ := by
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hlam.ne'] using
        (((hasDerivAt_id τ).const_mul lam).exp).div_const lam
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t.1)]
    linarith [div_nonneg (Real.exp_pos (lam * 0)).le hlam.le]
  rw [dist_eq_norm]
  change ‖Real.exp (-lam * t.1) • (k t.1 + ∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₁ τ) -
      Real.exp (-lam * t.1) • (k t.1 + ∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₂ τ)‖ ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist g₁ g₂
  rw [← smul_sub, show (k t.1 + ∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₁ τ) -
      (k t.1 + ∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₂ τ) =
      (∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₁ τ) -
        (∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * gExt g₂ τ) by ring,
    hint_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-lam * t.1) * Real.exp (lam * t.1) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-lam * t.1) * ‖∫ τ in (0 : ℝ)..t.1, k (t.1 - τ) * (gExt g₁ τ - gExt g₂ τ)‖
      ≤ Real.exp (-lam * t.1) * ∫ τ in (0 : ℝ)..t.1, (M * dist g₁ g₂) * Real.exp (lam * τ) := by
        gcongr
        exact intervalIntegral.norm_integral_le_of_norm_le t.2.1 (ae_of_all _ hnorm_sub)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 t.1)
    _ ≤ Real.exp (-lam * t.1) * ((M * dist g₁ g₂) * (Real.exp (lam * t.1) / lam)) := by
        rw [intervalIntegral.integral_const_mul]; gcongr
    _ = (M / lam) * dist g₁ g₂ := by linear_combination (M / lam) * dist g₁ g₂ * hexp
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist g₁ g₂ :=
        mul_le_mul_of_nonneg_right (hratio.trans_eq (by norm_num)) dist_nonneg

/-- Volterra second-kind resolvent kernel `γ` on `[0, T]` solving
`γ(t) = k(t) + ∫₀ᵗ k(t - τ) γ(τ) dτ` for `k` continuous on `[0, T]`, constructed via
`ContractingWith` on `C([0, T], ℂ)` with exponentially weighted sup norm. -/
def volterraResolvent (T : ℝ) (k : ℝ → ℂ) (t : ℝ) : ℂ :=
  by
    classical
    exact if h : 0 < T ∧ ContinuousOn k (Icc 0 T) then
      let hc := contractingWith_volterraWeightedMap h.1 h.2
      Real.exp (volterraLambda T k * projIcc 0 T h.1.le t) •
        (hc.fixedPoint (volterraWeightedMap h.1 k h.2)) (projIcc 0 T h.1.le t)
    else 0

private lemma volterraResolvent_def_of_pos {T : ℝ} (hT : 0 < T) {k : ℝ → ℂ}
    (hk : ContinuousOn k (Icc 0 T)) (t : ℝ) :
    volterraResolvent T k t = Real.exp (volterraLambda T k * projIcc 0 T hT.le t) •
      (contractingWith_volterraWeightedMap hT hk).fixedPoint (volterraWeightedMap hT k hk)
        (projIcc 0 T hT.le t) := by
  classical
  have h : 0 < T ∧ ContinuousOn k (Icc 0 T) := ⟨hT, hk⟩
  simp [volterraResolvent, h]

/-- Continuity of `volterraResolvent T k` on `[0, T]`. -/
theorem continuousOn_volterraResolvent {T : ℝ} (hT : 0 < T) {k : ℝ → ℂ}
    (hk : ContinuousOn k (Icc 0 T)) : ContinuousOn (volterraResolvent T k) (Icc 0 T) := by
  rw [show volterraResolvent T k = fun t ↦ _ from funext (volterraResolvent_def_of_pos hT hk)]
  exact ((Real.continuous_exp.comp (continuous_const.mul
    (continuous_subtype_val.comp continuous_projIcc))).smul
    (((contractingWith_volterraWeightedMap hT hk).fixedPoint
      (volterraWeightedMap hT k hk)).continuous.comp continuous_projIcc)).continuousOn

/-- The resolvent equation `γ(t) = k(t) + ∫₀ᵗ k(t - τ) γ(τ) dτ` on `[0, T]`. -/
theorem volterraResolvent_eq {T : ℝ} (hT : 0 < T) {k : ℝ → ℂ} (hk : ContinuousOn k (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    volterraResolvent T k t = k t + ∫ τ in (0 : ℝ)..t, k (t - τ) * volterraResolvent T k τ := by
  let hc := contractingWith_volterraWeightedMap hT hk
  have hpt := congrFun (congrArg DFunLike.coe hc.fixedPoint_isFixedPt) ⟨t, ht⟩
  have hint_eq : ∫ τ in (0 : ℝ)..t, k (t - τ) * (Real.exp (volterraLambda T k * τ) •
        hc.fixedPoint (volterraWeightedMap hT k hk) (projIcc 0 T hT.le τ)) =
      ∫ τ in (0 : ℝ)..t, k (t - τ) * volterraResolvent T k τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ
      rw [volterraResolvent_def_of_pos hT hk τ, projIcc_of_mem hT.le ⟨hτ.1, hτ.2.trans ht.2⟩]
  have hval : hc.fixedPoint (volterraWeightedMap hT k hk) ⟨t, ht⟩ =
      Real.exp (-volterraLambda T k * t) •
        (k t + ∫ τ in (0 : ℝ)..t, k (t - τ) * volterraResolvent T k τ) := by
    rw [← hint_eq]; exact hpt.symm
  rw [volterraResolvent_def_of_pos hT hk t,
    show (projIcc 0 T hT.le t : ℝ) = t by simp [projIcc_of_mem hT.le ht],
    show projIcc 0 T hT.le t = ⟨t, ht⟩ from Subtype.ext (by simp [projIcc_of_mem hT.le ht]),
    hval, smul_smul, ← Real.exp_add]
  simp

/-- Uniqueness of the continuous solution to the resolvent integral equation on `[0, T]`. -/
theorem volterraResolvent_unique {T : ℝ} (hT : 0 < T) {k γ₁ : ℝ → ℂ}
    (hk : ContinuousOn k (Icc 0 T)) (hγ₁ : ContinuousOn γ₁ (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, γ₁ t = k t + ∫ τ in (0 : ℝ)..t, k (t - τ) * γ₁ τ) :
    ∀ t ∈ Icc 0 T, γ₁ t = volterraResolvent T k t := by
  have _inst : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let lam := volterraLambda T k
  let g₁ : Icc 0 T →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Icc 0 T ↦ Real.exp (-lam * t.1) • γ₁ t.1,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (continuousOn_iff_continuous_domRestrict.mp hγ₁)⟩
  let hc := contractingWith_volterraWeightedMap hT hk
  have hfix : Function.IsFixedPt (volterraWeightedMap hT k hk) g₁ := by
    ext ⟨t, ht⟩
    change Real.exp (-lam * t) • (k t + ∫ τ in (0 : ℝ)..t, k (t - τ) *
        (Real.exp (lam * τ) • g₁ (projIcc 0 T hT.le τ))) = Real.exp (-lam * t) • γ₁ t
    have hint : ∫ τ in (0 : ℝ)..t, k (t - τ) * (Real.exp (lam * τ) • g₁ (projIcc 0 T hT.le τ)) =
        ∫ τ in (0 : ℝ)..t, k (t - τ) * γ₁ τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ
        have hp : projIcc 0 T hT.le τ = ⟨τ, ⟨hτ.1, hτ.2.trans ht.2⟩⟩ :=
          Subtype.ext (by simp [projIcc_of_mem hT.le ⟨hτ.1, hτ.2.trans ht.2⟩])
        dsimp only [g₁]; rw [hp, BoundedContinuousFunction.mkOfCompact_apply]
        change k (t - τ) * (Real.exp (lam * τ) • (Real.exp (-lam * τ) • γ₁ τ)) = k (t - τ) * γ₁ τ
        rw [smul_smul, ← Real.exp_add]; simp
    rw [hint, ← heq t ht]
  intro t ht
  have hpt := congrFun (congrArg DFunLike.coe (hc.fixedPoint_unique hfix)) ⟨t, ht⟩
  rw [volterraResolvent_def_of_pos hT hk t,
    show (projIcc 0 T hT.le t : ℝ) = t by simp [projIcc_of_mem hT.le ht],
    show projIcc 0 T hT.le t = ⟨t, ht⟩ from Subtype.ext (by simp [projIcc_of_mem hT.le ht]), ← hpt]
  change γ₁ t = Real.exp (lam * t) • (Real.exp (-lam * t) • γ₁ t)
  rw [smul_smul, ← Real.exp_add]; simp

/-- Resolvent inversion identity: `U(t) = h(t) + ∫₀ᵗ γ(t - τ) h(τ) dτ` is continuous on `[0, T]`
and solves `U(t) - ∫₀ᵗ k(t - τ) U(τ) dτ = h(t)` for all `t ∈ [0, T]`. -/
theorem volterraResolvent_inversion {T : ℝ} (hT : 0 < T) {k h : ℝ → ℂ}
    (hk : ContinuousOn k (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T)) :
    let γ := volterraResolvent T k
    let U : ℝ → ℂ := fun t ↦ h t + ∫ τ in (0 : ℝ)..t, γ (t - τ) * h τ
    ContinuousOn U (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, U t - ∫ τ in (0 : ℝ)..t, k (t - τ) * U τ = h t := by
  intro γ U
  have hγ := continuousOn_volterraResolvent hT hk; have hcc := continuousOn_causalConv hγ hh
  refine ⟨hh.add hcc, fun t ht ↦ ?_⟩
  have hkt : ContinuousOn (fun τ ↦ k (t - τ)) (Icc 0 t) := hk.comp
    (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Icc 0 t) ↦
      ⟨sub_nonneg.mpr hτ.2, (sub_le_self t hτ.1).trans ht.2⟩
  have hi1 : IntervalIntegrable (fun τ ↦ k (t - τ) * h τ) volume 0 t :=
    (hkt.mul (hh.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hi2 : IntervalIntegrable (fun τ ↦ k (t - τ) * ∫ s in (0 : ℝ)..τ, γ (τ - s) * h s)
      volume 0 t :=
    (hkt.mul (hcc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hia : IntervalIntegrable (fun s ↦ (∫ u in (0 : ℝ)..(t - s), k (t - s - u) * γ u) * h s)
      volume 0 t := (((continuousOn_causalConv hk hγ).comp
    (continuous_const.sub continuous_id).continuousOn fun s (hs : s ∈ Icc 0 t) ↦
      ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩).mul
    (hh.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hsplit : ∫ τ in (0 : ℝ)..t, k (t - τ) * U τ = (∫ τ in (0 : ℝ)..t, k (t - τ) * h τ) +
      ∫ τ in (0 : ℝ)..t, k (t - τ) * ∫ s in (0 : ℝ)..τ, γ (τ - s) * h s := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp [U]; ring
  have hres : (∫ τ in (0 : ℝ)..t, k (t - τ) * h τ) +
        (∫ s in (0 : ℝ)..t, (∫ u in (0 : ℝ)..(t - s), k (t - s - u) * γ u) * h s) =
      ∫ s in (0 : ℝ)..t, γ (t - s) * h s := by
    rw [← intervalIntegral.integral_add hi1 hia]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [← add_mul, ← volterraResolvent_eq hT hk
      ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩]
  rw [hsplit, causalConv_assoc hk hγ hh ht, hres]; dsimp only [U]; ring

/-- Integrated Volterra identity for `R ∈ C¹([0, T])` with `R(0) ≠ 0`: if `U` is the resolvent
transform of `h / R(0)`, then `∫₀ᵗ R(τ) U(t - τ) dτ = ∫₀ᵗ h(s) ds` for all `t ∈ [0, T]`. -/
theorem volterraResolvent_integrated_eq {T : ℝ} (hT : 0 < T) {R h : ℝ → ℂ}
    (hR : ContDiffOn ℝ 1 R (Icc 0 T)) (hR0 : R 0 ≠ 0) (hh : ContinuousOn h (Icc 0 T)) :
    let R' := derivWithin R (Icc 0 T)
    let γ := volterraResolvent T (fun t ↦ -R' t / R 0)
    let U : ℝ → ℂ := fun t ↦ h t / R 0 + ∫ τ in (0 : ℝ)..t, γ (t - τ) * (h τ / R 0)
    ContinuousOn U (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ τ in (0 : ℝ)..t, R τ * U (t - τ) = ∫ s in (0 : ℝ)..t, h s := by
  intro R' γ U
  have hRp := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mp hR
  have hk_cont : ContinuousOn (fun t ↦ -R' t / R 0) (Icc 0 T) := hRp.2.neg.div_const (R 0)
  have hinv_all := volterraResolvent_inversion hT hk_cont (hh.div_const (R 0))
  have hUc : ContinuousOn U (Icc 0 T) := hinv_all.1
  have hinv : ∀ t ∈ Icc 0 T, U t - ∫ τ in (0 : ℝ)..t, (-R' (t - τ) / R 0) * U τ = h t / R 0 :=
    hinv_all.2
  refine ⟨hUc, fun t ht ↦ ?_⟩
  have hpt (s : ℝ) (hs : s ∈ Icc 0 T) : R 0 * U s + ∫ τ in (0 : ℝ)..s, R' (s - τ) * U τ = h s := by
    have hm : R 0 * U s - R 0 * ∫ τ in (0 : ℝ)..s, (-R' (s - τ) / R 0) * U τ =
        R 0 * (h s / R 0) := by
      simpa only [mul_sub] using congrArg (R 0 * ·) (hinv s hs)
    have him : R 0 * ∫ τ in (0 : ℝ)..s, (-R' (s - τ) / R 0) * U τ =
        -∫ τ in (0 : ℝ)..s, R' (s - τ) * U τ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun τ _ ↦ by field_simp [hR0]
    rw [him, mul_div_cancel₀ _ hR0] at hm; linear_combination hm
  have hUi : IntervalIntegrable (fun s ↦ R 0 * U s) volume 0 t :=
    ((continuousOn_const.mul hUc).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hci : IntervalIntegrable (fun s ↦ ∫ τ in (0 : ℝ)..s, R' (s - τ) * U τ) volume 0 t :=
    ((continuousOn_causalConv hRp.2 hUc).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hsum : ∫ s in (0 : ℝ)..t, h s = (∫ s in (0 : ℝ)..t, R 0 * U s) +
      ∫ s in (0 : ℝ)..t, (1 : ℂ) * (∫ τ in (0 : ℝ)..s, R' (s - τ) * U τ) := by
    have hc : ∫ s in (0 : ℝ)..t, h s =
        ∫ s in (0 : ℝ)..t, (R 0 * U s + ∫ τ in (0 : ℝ)..s, R' (s - τ) * U τ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; exact (hpt s ⟨hs.1, hs.2.trans ht.2⟩).symm
    rw [hc, intervalIntegral.integral_add hUi hci]; simp only [one_mul]
  have hsub_eq : ∫ τ in (0 : ℝ)..t, (∫ u in (0 : ℝ)..(t - τ), (1 : ℂ) * R' u) * U τ =
      ∫ τ in (0 : ℝ)..t, (R (t - τ) - R 0) * U τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ
      have hts : t - τ ∈ Icc 0 T := ⟨sub_nonneg.mpr hτ.2, (sub_le_self t hτ.1).trans ht.2⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hts.1
        (hR.continuousOn.mono (Icc_subset_Icc_right hts.2))
        (fun u hu ↦ (hRp.1 u ⟨hu.1.le, hu.2.le.trans hts.2⟩).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le hts.2)))
        ((hRp.2.mono (Icc_subset_Icc_right hts.2)).intervalIntegrable_of_Icc hts.1)
      simpa only [one_mul] using congrArg (· * U τ) hftc
  have hsi : IntervalIntegrable (fun τ ↦ (R (t - τ) - R 0) * U τ) volume 0 t :=
    (((hR.continuousOn.comp (continuous_const.sub continuous_id).continuousOn fun τ
      (hτ : τ ∈ Icc 0 t) ↦ ⟨sub_nonneg.mpr hτ.2, (sub_le_self t hτ.1).trans ht.2⟩).sub
      continuousOn_const).mul (hUc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hswap : ∫ τ in (0 : ℝ)..t, R τ * U (t - τ) = ∫ τ in (0 : ℝ)..t, R (t - τ) * U τ := by
    simpa only [sub_self, sub_zero, sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_left (fun s ↦ R s * U (t - s)) t
        (a := (0 : ℝ)) (b := t)).symm
  have hca := causalConv_assoc (continuousOn_const (c := (1 : ℂ))) hRp.2 hUc ht
  rw [hswap, hsum, hca, hsub_eq, ← intervalIntegral.integral_add hUi hsi]
  exact intervalIntegral.integral_congr fun τ _ ↦ by ring

end VolterraResolvent

/-! ### 3. Resolvent Lifting of `C^{1,2}` Solutions -/

section ResolventLift

private def resolventApply (γ : ℝ → ℂ) (R₀ : ℂ) (w : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  w t x / R₀ + ∫ τ in (0 : ℝ)..t, γ (t - τ) * (w τ x / R₀)

private lemma continuousOn_resolventApply {T ℓ : ℝ} {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 T))
    (R₀ : ℂ) {w : ℝ → ℝ → ℂ} (hw : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc 0 ℓ)) :
    ContinuousOn (Function.uncurry (resolventApply γ R₀ w)) (Icc 0 T ×ˢ Icc 0 ℓ) :=
  have hdiv : ContinuousOn (Function.uncurry fun t x ↦ w t x / R₀) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hw.div_const R₀
  hdiv.add (continuousOn_causalConv_param hγ hdiv)

private lemma hasDerivWithinAt_causal_x {T ℓ : ℝ} {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 T))
    (R₀ : ℂ) {g g' : ℝ → ℝ → ℂ} (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 ℓ))
    (hg' : ContinuousOn (Function.uncurry g') (Icc 0 T ×ˢ Icc 0 ℓ))
    (hderiv : ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc 0 ℓ, HasDerivWithinAt (g τ) (g' τ y) (Icc 0 ℓ) y)
    {t x₀ : ℝ} (ht : t ∈ Icc 0 T) (hx₀ : x₀ ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..t, γ (t - τ) * (g τ x / R₀))
      (∫ τ in (0 : ℝ)..t, γ (t - τ) * (g' τ x₀ / R₀)) (Icc 0 ℓ) x₀ := by
  let G : ℝ → ℝ → ℂ := fun τ x ↦ γ (t - τ) * (g τ x / R₀)
  let G' : ℝ → ℝ → ℂ := fun τ x ↦ γ (t - τ) * (g' τ x / R₀)
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hγt : ContinuousOn (fun τ ↦ γ (t - τ)) (Icc 0 t) :=
    hγ.comp (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Icc 0 t) ↦
      ⟨sub_nonneg.mpr hτ.2, (sub_le_self t hτ.1).trans ht.2⟩
  have hm {u : ℝ → ℝ → ℂ} (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ)) :
      ContinuousOn (Function.uncurry fun τ x ↦ γ (t - τ) * (u τ x / R₀)) (Icc 0 t ×ˢ Icc 0 ℓ) :=
    (hγt.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Icc 0 t ×ˢ Icc 0 ℓ) ↦ hp.1).mul
      ((hu.mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)).div_const R₀)
  have hGc := hm hg; have hG'c := hm hg'
  have hUC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG'c
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hUC (c / (T + 1)) (by positivity)
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {x} hx_b hx_I ↦ ?_⟩
  have hmvt (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
      ‖G τ x - G τ x₀ - (x - x₀) • G' τ x₀‖ ≤ (c / (T + 1)) * ‖x - x₀‖ := by
    have hf (y : ℝ) (hy : y ∈ Icc 0 ℓ ∩ Metric.ball x₀ δ) : HasFDerivWithinAt (G τ)
        (ContinuousLinearMap.toSpanSingleton ℝ (G' τ y)) (Icc 0 ℓ ∩ Metric.ball x₀ δ) y :=
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp
        (((hderiv τ ⟨hτ.1, hτ.2.trans ht.2⟩ y hy.1).div_const R₀).const_mul (γ (t - τ)))).mono
        inter_subset_left
    have hbd (y : ℝ) (hy : y ∈ Icc 0 ℓ ∩ Metric.ball x₀ δ) :
        ‖ContinuousLinearMap.toSpanSingleton ℝ (G' τ y) -
          ContinuousLinearMap.toSpanSingleton ℝ (G' τ x₀)‖ ≤ c / (T + 1) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r ↦ by
        rw [sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.toSpanSingleton_apply, ← smul_sub, norm_smul, mul_comm ‖r‖]
        gcongr
        have hdy : dist (τ, y) (τ, x₀) < δ := by simpa [Prod.dist_eq] using Metric.mem_ball.mp hy.2
        simpa [Function.uncurry, dist_eq_norm] using
          (huc (τ, y) ⟨hτ, hy.1⟩ (τ, x₀) ⟨hτ, hx₀⟩ hdy).le
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using
      ((convex_Icc 0 ℓ).inter (convex_ball x₀ δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        hf hbd ⟨hx₀, Metric.mem_ball_self hδ⟩ ⟨hx_I, hx_b⟩
  have hi (F : ℝ → ℝ → ℂ) (y : ℝ) (hF : ContinuousOn (Function.uncurry F) (Icc 0 t ×ˢ Icc 0 ℓ))
      (hy : y ∈ Icc 0 ℓ) : IntervalIntegrable (fun τ ↦ F τ y) volume 0 t :=
    (hF.comp (Continuous.continuousOn (Continuous.prodMk_left y))
      fun τ hτ ↦ ⟨uIcc_of_le ht.1 ▸ hτ, hy⟩).intervalIntegrable
  have hx := hi G x hGc hx_I; have hx₀i := hi G x₀ hGc hx₀
  have hint_smul : IntervalIntegrable (fun τ ↦ (x - x₀) • G' τ x₀) volume 0 t :=
    (hi G' x₀ hG'c hx₀).smul (x - x₀)
  have hdiff_eq : (∫ τ in (0 : ℝ)..t, G τ x) - (∫ τ in (0 : ℝ)..t, G τ x₀) -
      (x - x₀) • ∫ τ in (0 : ℝ)..t, G' τ x₀ =
      ∫ τ in (0 : ℝ)..t, (G τ x - G τ x₀ - (x - x₀) • G' τ x₀) := by
    rw [← intervalIntegral.integral_sub hx hx₀i,
      ← intervalIntegral.integral_smul (x - x₀) (fun τ ↦ G' τ x₀),
      ← intervalIntegral.integral_sub (hx.sub hx₀i) hint_smul]
  rw [hdiff_eq]
  have ht_le : |t - 0| ≤ T + 1 := by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  calc ‖∫ τ in (0 : ℝ)..t, (G τ x - G τ x₀ - (x - x₀) • G' τ x₀)‖
      ≤ (c / (T + 1)) * ‖x - x₀‖ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
        fun τ hτ ↦ hmvt τ (uIcc_of_le ht.1 ▸ uIoc_subset_uIcc hτ)
    _ ≤ (c / (T + 1)) * ‖x - x₀‖ * (T + 1) := by gcongr
    _ = c * ‖x - x₀‖ := by field_simp

private lemma isC12On_resolventApply {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 T)) (R₀ : ℂ) {w : ℝ → ℝ → ℂ} (hw : IsC12On T ℓ w)
    (hw0 : ∀ x ∈ Icc 0 ℓ, w 0 x = 0) :
    let Z := resolventApply γ R₀ w
    IsC12On T ℓ Z ∧ (∀ x ∈ Icc 0 ℓ, Z 0 x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T Z t x = resolventApply γ R₀ (dt T w) t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ Z t x = resolventApply γ R₀ (dx ℓ w) t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ Z t x = resolventApply γ R₀ (dxx ℓ w) t x) := by
  intro Z
  have hZ0 (x : ℝ) (hx : x ∈ Icc 0 ℓ) : Z 0 x = 0 := by simp [Z, resolventApply, hw0 x hx]
  have hZt_d (x : ℝ) (hx : x ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun τ ↦ Z τ x) (resolventApply γ R₀ (dt T w) t x) (Icc 0 T) t := by
    have heq_s : EqOn (fun τ ↦ Z τ x)
        (fun τ ↦ w τ x / R₀ + ∫ s in (0 : ℝ)..τ, γ s * (w (τ - s) x / R₀)) (Icc 0 T) := fun τ _ ↦ by
      dsimp only [Z, resolventApply]; congr 1
      simpa only [sub_self, sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
        (fun s ↦ γ s * (w (τ - s) x / R₀)) τ (a := (0 : ℝ)) (b := τ)
    have hct {u : ℝ → ℝ → ℂ} (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ)) :
        ContinuousOn (fun τ ↦ u τ x) (Icc 0 T) :=
      hu.comp (Continuous.prodMk continuous_id continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, hx⟩
    have hdc := hasDerivWithinAt_causalConv_right hT hγ ((hct hw.continuousOn).div_const R₀)
      ((hct hw.continuousOn_dt).div_const R₀)
      (fun τ hτ ↦ (hw.hasDerivWithinAt_t hτ hx).div_const R₀) ht
    have hd_eq : dt T w t x / R₀ +
          (γ t * (w 0 x / R₀) + ∫ s in (0 : ℝ)..t, γ s * (dt T w (t - s) x / R₀)) =
        resolventApply γ R₀ (dt T w) t x := by
      rw [hw0 x hx, zero_div, mul_zero, zero_add]; dsimp only [resolventApply]; congr 1
      simpa only [sub_self, sub_zero, sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
        (fun s ↦ γ s * (dt T w (t - s) x / R₀)) t (a := (0 : ℝ)) (b := t)).symm
    exact hd_eq ▸ (((hw.hasDerivWithinAt_t ht hx).div_const R₀).add hdc).congr heq_s (heq_s ht)
  have hdt (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 ℓ) :
      dt T Z t x = resolventApply γ R₀ (dt T w) t x := by
    rw [dt_def]; exact (hZt_d x hx t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hZx_d (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 ℓ) :
      HasDerivWithinAt (Z t) (resolventApply γ R₀ (dx ℓ w) t x) (Icc 0 ℓ) x :=
    ((hw.hasDerivWithinAt_x ht hx).div_const R₀).add (hasDerivWithinAt_causal_x hγ R₀
      hw.continuousOn hw.continuousOn_dx (fun τ hτ y hy ↦ hw.hasDerivWithinAt_x hτ hy) ht hx)
  have hdx (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 ℓ) :
      dx ℓ Z t x = resolventApply γ R₀ (dx ℓ w) t x := by
    rw [dx_def]; exact (hZx_d t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hZxx_d (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 ℓ) :
      HasDerivWithinAt (dx ℓ Z t) (resolventApply γ R₀ (dxx ℓ w) t x) (Icc 0 ℓ) x :=
    (((hw.hasDerivWithinAt_dx ht hx).div_const R₀).add
      (hasDerivWithinAt_causal_x hγ R₀ hw.continuousOn_dx hw.continuousOn_dxx
        (fun τ hτ y hy ↦ hw.hasDerivWithinAt_dx hτ hy) ht hx)).congr
      (fun y hy ↦ hdx t ht y hy) (hdx t ht x hx)
  have hdxx (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 ℓ) :
      dxx ℓ Z t x = resolventApply γ R₀ (dxx ℓ w) t x := by
    rw [dxx_def]; exact (hZxx_d t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  rw [isC12On_iff]
  refine ⟨⟨continuousOn_resolventApply hγ R₀ hw.continuousOn,
    fun x hx t ht ↦ (hZt_d x hx t ht).differentiableWithinAt,
    fun t ht x hx ↦ (hZx_d t ht x hx).differentiableWithinAt,
    fun t ht x hx ↦ (hZxx_d t ht x hx).differentiableWithinAt,
    (continuousOn_resolventApply hγ R₀ hw.continuousOn_dt).congr
      fun p (hp : p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hdt p.1 hp.1 p.2 hp.2,
    (continuousOn_resolventApply hγ R₀ hw.continuousOn_dx).congr
      fun p (hp : p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hdx p.1 hp.1 p.2 hp.2,
    (continuousOn_resolventApply hγ R₀ hw.continuousOn_dxx).congr
      fun p (hp : p ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hdxx p.1 hp.1 p.2 hp.2⟩,
    hZ0, hdt, hdx, hdxx⟩

end ResolventLift

/-! ### 4. Complex-to-Real Titchmarsh Theorem -/

section ComplexTitchmarsh

private lemma contDiffOn_posConvolution_self {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) :
    let K := posConvolution f f (ContinuousLinearMap.mul ℝ ℝ) volume
    ContDiffOn ℝ 1 K (Icc 0 T) ∧ derivWithin K (Icc 0 T) 0 = f 0 ^ 2 := by
  intro K
  have hp := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mp hf
  let f' := derivWithin f (Icc 0 T)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt K
      (f 0 * f t + posConvolution f f' (ContinuousLinearMap.mul ℝ ℝ) volume t) (Icc 0 T) t := by
    have hdeq : f t * f 0 + ∫ s in (0 : ℝ)..t, f s * f' (t - s) =
        f 0 * f t + posConvolution f f' (ContinuousLinearMap.mul ℝ ℝ) volume t := by
      rw [mul_comm (f t) (f 0), posConvolution_mul_eq_intervalIntegral_of_nonneg f f' ht.1]
    exact hdeq ▸ (hasDerivWithinAt_causalConv_right hT hf.continuousOn hf.continuousOn hp.2
      (fun s hs ↦ (hp.1 s hs).hasDerivWithinAt) ht).congr
      (fun τ hτ ↦ posConvolution_mul_eq_intervalIntegral_of_nonneg f f hτ.1)
      (posConvolution_mul_eq_intervalIntegral_of_nonneg f f ht.1)
  have hc : ContinuousOn
      (fun t ↦ f 0 * f t + posConvolution f f' (ContinuousLinearMap.mul ℝ ℝ) volume t)
      (Icc 0 T) := (continuousOn_const.mul hf.continuousOn).add
    (continuousOn_posConvolution_Icc hf.continuousOn hp.2)
  exact ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr
      ⟨fun t ht ↦ (hd t ht).differentiableWithinAt,
        hc.congr fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Icc hT t ht)⟩,
    by simpa [posConvolution_zero, sq] using
      (hd 0 ⟨le_rfl, hT.le⟩).derivWithin (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩)⟩

private lemma eqOn_zero_Icc_of_ae_eq_zero_Ioo {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hae : u =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  have hint : EqOn u 0 (Ioo 0 T) := fun t₀ ht₀ ↦ by
    by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      ((hu t₀ (Ioo_subset_Icc_self ht₀)).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))
      (‖u t₀‖ / 2) (div_pos (norm_pos_iff.mpr hne) two_pos)
    let r := min δ (min t₀ (T - t₀))
    have hne_on : Ioo (t₀ - r) (t₀ + r) ⊆ {s : ℝ | u s ≠ 0} := fun s hs h0 ↦ by
      have hds : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1, min_le_left δ (min t₀ (T - t₀))],
          by linarith [hs.2, min_le_left δ (min t₀ (T - t₀))]⟩
      have hd := hball hds; rw [h0, dist_zero_left] at hd; linarith [norm_nonneg (u t₀)]
    have hsub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo 0 T := fun s hs ↦
      ⟨by linarith [hs.1, min_le_right δ (min t₀ (T - t₀)), min_le_left t₀ (T - t₀)],
        by linarith [hs.2, min_le_right δ (min t₀ (T - t₀)), min_le_right t₀ (T - t₀)]⟩
    have hzm := measure_mono_null hne_on (ae_iff.mp hae)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo] at hzm
    have hr : 0 < r := lt_min hδ (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
    exact (ENNReal.ofReal_pos.mpr (by linarith : (0 : ℝ) < t₀ + r - (t₀ - r))).ne' hzm
  exact fun t ht ↦ (hint.of_subset_closure hu continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])) ht

private lemma complex_titchmarsh_re_eq_zero {T : ℝ} (hT : 0 < T) {R F : ℝ → ℂ}
    (hR : ContDiffOn ℝ 1 R (Icc 0 T)) (hR0 : R 0 ≠ 0) (hF : ContinuousOn F (Icc 0 T))
    (hconv : ∀ t ∈ Icc 0 T, ∫ τ in (0 : ℝ)..t, R τ * F (t - τ) = 0) :
    ∀ t ∈ Icc 0 T, (F t).re = 0 := by
  let R₁ : ℝ → ℝ := fun t ↦ (R t).re; let R₂ : ℝ → ℝ := fun t ↦ (R t).im
  let F₁ : ℝ → ℝ := fun t ↦ (F t).re; let F₂ : ℝ → ℝ := fun t ↦ (F t).im
  let mulR := ContinuousLinearMap.mul ℝ ℝ
  have hR₁ : ContDiffOn ℝ 1 R₁ (Icc 0 T) := Complex.reCLM.contDiff.comp_contDiffOn hR
  have hR₂ : ContDiffOn ℝ 1 R₂ (Icc 0 T) := Complex.imCLM.contDiff.comp_contDiffOn hR
  have hF₁ : ContinuousOn F₁ (Icc 0 T) := Complex.continuous_re.comp_continuousOn hF
  have hF₂ : ContinuousOn F₂ (Icc 0 T) := Complex.continuous_im.comp_continuousOn hF
  have hi_real {A B : ℝ → ℝ} (t : ℝ) (ht : t ∈ Icc 0 T) (hA : ContinuousOn A (Icc 0 T))
      (hB : ContinuousOn B (Icc 0 T)) : IntervalIntegrable (fun τ ↦ A τ * B (t - τ)) volume 0 t :=
    ((hA.mono (Icc_subset_Icc_right ht.2)).mul
      (hB.comp (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Icc 0 t) ↦
        ⟨sub_nonneg.mpr hτ.2, (sub_le_self t hτ.1).trans ht.2⟩)).intervalIntegrable_of_Icc ht.1
  have hsplit (t : ℝ) (ht : t ∈ Icc 0 T) :
      posConvolution R₁ F₁ mulR volume t = posConvolution R₂ F₂ mulR volume t ∧
      posConvolution R₁ F₂ mulR volume t = -posConvolution R₂ F₁ mulR volume t := by
    have hip : IntervalIntegrable (fun τ ↦ R τ * F (t - τ)) volume 0 t :=
      ((hR.continuousOn.mono (Icc_subset_Icc_right ht.2)).mul
        (hF.comp (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Icc 0 t) ↦
          ⟨sub_nonneg.mpr hτ.2, (sub_le_self t hτ.1).trans ht.2⟩)).intervalIntegrable_of_Icc ht.1
    have hre := congrArg RCLike.re (hconv t ht); have him := congrArg RCLike.im (hconv t ht)
    rw [← intervalIntegral.intervalIntegral_re hip] at hre
    rw [← intervalIntegral.intervalIntegral_im hip] at him
    have hre_eq : ∫ τ in (0 : ℝ)..t, RCLike.re (R τ * F (t - τ)) =
        (∫ τ in (0 : ℝ)..t, R₁ τ * F₁ (t - τ)) - ∫ τ in (0 : ℝ)..t, R₂ τ * F₂ (t - τ) := by
      rw [← intervalIntegral.integral_sub (hi_real t ht hR₁.continuousOn hF₁)
        (hi_real t ht hR₂.continuousOn hF₂)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp [R₁, R₂, F₁, F₂]
    have him_eq : ∫ τ in (0 : ℝ)..t, RCLike.im (R τ * F (t - τ)) =
        (∫ τ in (0 : ℝ)..t, R₁ τ * F₂ (t - τ)) + ∫ τ in (0 : ℝ)..t, R₂ τ * F₁ (t - τ) := by
      rw [← intervalIntegral.integral_add (hi_real t ht hR₁.continuousOn hF₂)
        (hi_real t ht hR₂.continuousOn hF₁)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp [R₁, R₂, F₁, F₂]
    rw [hre_eq, map_zero, sub_eq_zero] at hre; rw [him_eq, map_zero, add_eq_zero_iff_eq_neg] at him
    simp only [mulR, posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht.1]; exact ⟨hre, him⟩
  let K₂ : ℝ → ℝ := posConvolution R₁ R₁ mulR volume + posConvolution R₂ R₂ mulR volume
  have hK₂_conv (t : ℝ) (ht : t ∈ Icc 0 T) : posConvolution K₂ F₁ mulR volume t = 0 := by
    have hpc {A u v : ℝ → ℝ} (huv : ∀ s ∈ Icc 0 T, u s = v s) :
        posConvolution A u mulR volume t = posConvolution A v mulR volume t := by
      simp only [mulR, posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht.1]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [huv (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩]
    have hL1 := hpc (A := R₁) fun s hs ↦ (hsplit s hs).1
    have hL2 := hpc (A := R₂) fun s hs ↦ (hsplit s hs).2
    have hneg : posConvolution R₂ (fun s ↦ -posConvolution R₂ F₁ mulR volume s) mulR volume t =
        -posConvolution R₂ (posConvolution R₂ F₁ mulR volume) mulR volume t := by
      simp only [mulR, posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht.1, mul_neg,
        intervalIntegral.integral_neg]
    rw [hneg] at hL2
    rw [posConvolution_mul_assoc_Icc hR₁.continuousOn hR₁.continuousOn hF₁ ht,
      posConvolution_mul_assoc_Icc hR₁.continuousOn hR₂.continuousOn hF₂ ht] at hL1
    rw [posConvolution_mul_assoc_Icc hR₂.continuousOn hR₁.continuousOn hF₂ ht,
      posConvolution_mul_assoc_Icc hR₂.continuousOn hR₂.continuousOn hF₁ ht,
      show posConvolution R₂ R₁ mulR volume = posConvolution R₁ R₂ mulR volume from
        posConvolution_mul_comm R₂ R₁] at hL2
    have hsum : posConvolution (posConvolution R₁ R₁ mulR volume) F₁ mulR volume t +
        posConvolution (posConvolution R₂ R₂ mulR volume) F₁ mulR volume t = 0 := by linarith
    rw [← hsum]; dsimp only [mulR]
    rw [posConvolution_mul_eq_intervalIntegral_of_nonneg K₂ F₁ ht.1,
      posConvolution_mul_eq_intervalIntegral_of_nonneg _ F₁ ht.1,
      posConvolution_mul_eq_intervalIntegral_of_nonneg _ F₁ ht.1,
      ← intervalIntegral.integral_add
        (hi_real t ht (continuousOn_posConvolution_Icc hR₁.continuousOn hR₁.continuousOn) hF₁)
        (hi_real t ht (continuousOn_posConvolution_Icc hR₂.continuousOn hR₂.continuousOn) hF₁)]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [K₂]; ring
  obtain ⟨hK₁_cd, hK₁_0⟩ := contDiffOn_posConvolution_self hT hR₁
  obtain ⟨hK₂_cd, hK₂_0⟩ := contDiffOn_posConvolution_self hT hR₂
  have hK₂_0' : iteratedDerivWithin 1 K₂ (Icc 0 T) 0 ≠ 0 := by
    rw [iteratedDerivWithin_one]
    change derivWithin (posConvolution R₁ R₁ (ContinuousLinearMap.mul ℝ ℝ) volume +
      posConvolution R₂ R₂ (ContinuousLinearMap.mul ℝ ℝ) volume) (Icc 0 T) 0 ≠ 0
    have hns : R₁ 0 ^ 2 + R₂ 0 ^ 2 = Complex.normSq (R 0) := by
      simp [R₁, R₂, Complex.normSq_apply, sq]
    rw [derivWithin_add (hK₁_cd.differentiableOn one_ne_zero 0 ⟨le_rfl, hT.le⟩)
      (hK₂_cd.differentiableOn one_ne_zero 0 ⟨le_rfl, hT.le⟩), hK₁_0, hK₂_0, hns]
    exact (Complex.normSq_pos.mpr hR0).ne'
  exact eqOn_zero_Icc_of_ae_eq_zero_Ioo hT hF₁
    (MeasureTheory.ae_eq_zero_of_posConvolution_ae_eq_zero_of_contDiffOn hT (hK₁_cd.add hK₂_cd)
      hK₂_0' ((hF₁.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      (Eventually.mono (ae_restrict_mem measurableSet_Ioo) fun t ht ↦
        hK₂_conv t (Ioo_subset_Icc_self ht)))

/-- **Complex-to-real Titchmarsh cancellation**: if `0 < T`, `R ∈ C¹([0, T]; ℂ)` with `R(0) ≠ 0`,
`F ∈ C⁰([0, T]; ℂ)`, and `∫₀ᵗ R(τ) F(t - τ) dτ = 0` for all `t ∈ [0, T]`, then `F(t) = 0` for all
`t ∈ [0, T]`. -/
theorem complex_titchmarsh_cancel_of_contDiffOn {T : ℝ} (hT : 0 < T) {R F : ℝ → ℂ}
    (hR : ContDiffOn ℝ 1 R (Icc 0 T)) (hR0 : R 0 ≠ 0) (hF : ContinuousOn F (Icc 0 T))
    (hconv : ∀ t ∈ Icc 0 T, ∫ τ in (0 : ℝ)..t, R τ * F (t - τ) = 0) :
    ∀ t ∈ Icc 0 T, F t = 0 := by
  have hre := complex_titchmarsh_re_eq_zero hT hR hR0 hF hconv
  have him := complex_titchmarsh_re_eq_zero hT hR hR0
    ((continuousOn_const (c := -Complex.I)).mul hF) fun t ht ↦ by
      have hi : ∫ τ in (0 : ℝ)..t, R τ * ((-Complex.I) * F (t - τ)) =
          (-Complex.I) * ∫ τ in (0 : ℝ)..t, R τ * F (t - τ) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun τ _ ↦ by ring
      simpa only [Pi.mul_apply] using hi.trans (by rw [hconv t ht, mul_zero])
  exact fun t ht ↦ Complex.ext (hre t ht) (by simpa using him t ht)

end ComplexTitchmarsh

/-! ### 5. Inhomogeneous Cauchy-Data Volterra Annihilation and Non-Vacuity -/

section InhomogAnnihilation

private lemma isC12On_shift_t {T ℓ h : ℝ} (hTh : 0 < T - h) (hh0 : 0 ≤ h) {u : ℝ → ℝ → ℂ}
    (hu : IsC12On T ℓ u) :
    let v : ℝ → ℝ → ℂ := fun t x ↦ u (t + h) x
    IsC12On (T - h) ℓ v ∧
      (∀ t ∈ Icc 0 (T - h), ∀ x ∈ Icc 0 ℓ, dt (T - h) v t x = dt T u (t + h) x) ∧
      (∀ t ∈ Icc 0 (T - h), ∀ x ∈ Icc 0 ℓ, dx ℓ v t x = dx ℓ u (t + h) x) ∧
      (∀ t ∈ Icc 0 (T - h), ∀ x ∈ Icc 0 ℓ, dxx ℓ v t x = dxx ℓ u (t + h) x) := by
  intro v
  have hm : MapsTo (fun t ↦ t + h) (Icc 0 (T - h)) (Icc 0 T) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmR : MapsTo (fun p : ℝ × ℝ ↦ (p.1 + h, p.2)) (Icc 0 (T - h) ×ˢ Icc 0 ℓ)
      (Icc 0 T ×ˢ Icc 0 ℓ) := fun p hp ↦ ⟨hm hp.1, hp.2⟩
  have hcR : Continuous (fun p : ℝ × ℝ ↦ (p.1 + h, p.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hdt (t : ℝ) (ht : t ∈ Icc 0 (T - h)) (x : ℝ) (hx : x ∈ Icc 0 ℓ) :
      dt (T - h) v t x = dt T u (t + h) x := by
    rw [dt_def]
    simpa only [v, Function.comp_def, id_eq, one_smul] using ((hu.hasDerivWithinAt_t (hm ht)
      hx).scomp t ((hasDerivAt_id t).add_const h).hasDerivWithinAt hm).derivWithin
      (uniqueDiffOn_Icc hTh t ht)
  have hdx (t : ℝ) (_ : t ∈ Icc 0 (T - h)) (x : ℝ) (_ : x ∈ Icc 0 ℓ) :
      dx ℓ v t x = dx ℓ u (t + h) x := by simp only [dx_def, v]
  have hdxx (t : ℝ) (ht : t ∈ Icc 0 (T - h)) (x : ℝ) (hx : x ∈ Icc 0 ℓ) :
      dxx ℓ v t x = dxx ℓ u (t + h) x := by
    simp only [dxx_def]; exact derivWithin_congr (fun y hy ↦ hdx t ht y hy) (hdx t ht x hx)
  rw [isC12On_iff]
  refine ⟨⟨hu.continuousOn.comp hcR.continuousOn hmR,
    fun x hx ↦ (hu.differentiableOn_t hx).comp (differentiableOn_id.add_const h) hm,
    fun t ht ↦ hu.differentiableOn_x (hm ht),
    fun t ht ↦ (hu.differentiableOn_dx (hm ht)).congr fun x hx ↦ hdx t ht x hx,
    (hu.continuousOn_dt.comp hcR.continuousOn hmR).congr fun p hp ↦ hdt p.1 hp.1 p.2 hp.2,
    (hu.continuousOn_dx.comp hcR.continuousOn hmR).congr fun p hp ↦ hdx p.1 hp.1 p.2 hp.2,
    (hu.continuousOn_dxx.comp hcR.continuousOn hmR).congr fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2⟩,
    hdt, hdx, hdxx⟩

/-- **Inhomogeneous Cauchy-data Volterra annihilation**: if `w̃ ∈ C^{1,2}([0, T] × [0, ℓ]; ℂ)`
solves `σ ∂_t w̃ - ∂_x^2 w̃ + Q(x) w̃ = -R(t) g(x)` on `(0, T) × (0, ℓ)` with `w̃(0, ·) = 0`,
`w̃(·, 0) = ∂_x w̃(·, 0) = 0`, arbitrary `σ : ℂ`, `Q, g ∈ C⁰([0, ℓ])`, and `R ∈ C¹([0, T])` with
`R(0) ≠ 0`, then `g(x) = 0` for all `x ∈ [0, ℓ]`. -/
theorem inhomog_cauchy_rhs_eq_zero {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {Q g : ℝ → ℂ} (hQ : ContinuousOn Q (Icc 0 ℓ)) (hg : ContinuousOn g (Icc 0 ℓ))
    {R : ℝ → ℂ} (hR : ContDiffOn ℝ 1 R (Icc 0 T)) (hR0 : R 0 ≠ 0)
    {wTilde : ℝ → ℝ → ℂ} (hwTilde : IsC12On T ℓ wTilde)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      scalarEvolutionOp σ T ℓ Q wTilde t x = -R t * g x)
    (hinit : ∀ x ∈ Ioo 0 ℓ, wTilde 0 x = 0)
    (hdir : ∀ t ∈ Ioo 0 T, wTilde t 0 = 0)
    (hneu : ∀ t ∈ Ioo 0 T, dx ℓ wTilde t 0 = 0) :
    ∀ x ∈ Icc 0 ℓ, g x = 0 := by
  have hcl1 {b : ℝ} {f : ℝ → ℂ} (hb : 0 < b) (hf : ContinuousOn f (Icc 0 b))
      (h0 : ∀ y ∈ Ioo 0 b, f y = 0) : ∀ y ∈ Icc 0 b, f y = 0 :=
    (EqOn.of_subset_closure h0 hf continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hb.ne]))
  have hct {u : ℝ → ℝ → ℂ} (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ))
      {x : ℝ} (hx : x ∈ Icc 0 ℓ) : ContinuousOn (fun τ ↦ u τ x) (Icc 0 T) :=
    hu.comp (Continuous.prodMk continuous_id continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, hx⟩
  have hw0 : ∀ x ∈ Icc 0 ℓ, wTilde 0 x = 0 := hcl1 hℓ (hwTilde.continuousOn.comp
    (Continuous.prodMk continuous_const continuous_id).continuousOn
    fun y hy ↦ ⟨left_mem_Icc.mpr hT.le, hy⟩) hinit
  have hdir_Icc : ∀ t ∈ Icc 0 T, wTilde t 0 = 0 :=
    hcl1 hT (hct hwTilde.continuousOn (left_mem_Icc.mpr hℓ.le)) hdir
  have hneu_Icc : ∀ t ∈ Icc 0 T, dx ℓ wTilde t 0 = 0 :=
    hcl1 hT (hct hwTilde.continuousOn_dx (left_mem_Icc.mpr hℓ.le)) hneu
  have hpde_Icc : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      scalarEvolutionOp σ T ℓ Q wTilde t x = -R t * g x := by
    have hres_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        scalarEvolutionOp σ T ℓ Q wTilde p.1 p.2 + R p.1 * g p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
      ((((continuousOn_const (c := σ)).mul hwTilde.continuousOn_dt).sub
        hwTilde.continuousOn_dxx).add
        ((hQ.comp continuous_snd.continuousOn
          fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.2).mul hwTilde.continuousOn)).add
        ((hR.continuousOn.comp continuous_fst.continuousOn
          fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.1).mul
          (hg.comp continuous_snd.continuousOn
            fun _ (hp : _ ∈ Icc 0 T ×ˢ Icc 0 ℓ) ↦ hp.2)) |>.congr fun p _ ↦ by
              dsimp [Function.uncurry]; rw [scalarEvolutionOp_def]
    have hz := EqOn.of_subset_closure (fun p (hp : p ∈ Ioo 0 T ×ˢ Ioo 0 ℓ) ↦ by
      show scalarEvolutionOp σ T ℓ Q wTilde p.1 p.2 + R p.1 * g p.2 = (0 : ℂ)
      rw [hpde p.1 hp.1 p.2 hp.2]; ring) hres_cont (continuousOn_const (c := (0 : ℂ)))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (by rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hℓ.ne])
    intro t ht x hx; linear_combination hz (mk_mem_prod ht hx)
  let k : ℝ → ℂ := fun t ↦ -derivWithin R (Icc 0 T) t / R 0
  have hk_cont : ContinuousOn k (Icc 0 T) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mp hR).2.neg.div_const (R 0)
  let γ := volterraResolvent T k
  have hγ_cont : ContinuousOn γ (Icc 0 T) := continuousOn_volterraResolvent hT hk_cont
  let Z := resolventApply γ (R 0) wTilde
  have hZ_pack : IsC12On T ℓ Z ∧ (∀ x ∈ Icc 0 ℓ, Z 0 x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T Z t x = resolventApply γ (R 0) (dt T wTilde) t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ Z t x = resolventApply γ (R 0) (dx ℓ wTilde) t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ Z t x = resolventApply γ (R 0) (dxx ℓ wTilde) t x) :=
    isC12On_resolventApply hT hℓ hγ_cont (R 0) hwTilde hw0
  have hres0 {u : ℝ → ℝ → ℂ} (hu : ∀ t ∈ Icc 0 T, u t 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
      resolventApply γ (R 0) u t 0 = 0 := by
    dsimp only [resolventApply]; rw [hu t ht, zero_div, zero_add]
    trans ∫ _ in (0 : ℝ)..t, (0 : ℂ)
    · exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ; rw [hu τ ⟨hτ.1, hτ.2.trans ht.2⟩, zero_div, mul_zero]
    · exact intervalIntegral.integral_zero
  have hZ_dir : ∀ t ∈ Icc 0 T, Z t 0 = 0 := hres0 hdir_Icc
  have hZ_neu : ∀ t ∈ Icc 0 T, dx ℓ Z t 0 = 0 := fun t ht ↦ by
    rw [hZ_pack.2.2.2.1 t ht 0 (left_mem_Icc.mpr hℓ.le)]; exact hres0 hneu_Icc t ht
  have hZ_pde : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, scalarEvolutionOp σ T ℓ Q Z t x + g x = 0 := by
    intro t ht x hx
    let F : ℝ → ℂ := fun τ ↦ scalarEvolutionOp σ T ℓ Q Z τ x + g x
    have hF_cont : ContinuousOn F (Icc 0 T) :=
      ((((continuousOn_const (c := σ)).mul (hct hZ_pack.1.continuousOn_dt hx)).sub
        (hct hZ_pack.1.continuousOn_dxx hx)).add
        ((continuousOn_const (c := Q x)).mul (hct hZ_pack.1.continuousOn hx))).add
        (continuousOn_const (c := g x)) |>.congr fun τ _ ↦ by dsimp [F]; rw [scalarEvolutionOp_def]
    refine complex_titchmarsh_cancel_of_contDiffOn hT hR hR0 hF_cont (fun s hs ↦ ?_) t ht
    let U (τ : ℝ) : ℂ := (-R τ * g x) / R 0 + ∫ r in (0 : ℝ)..τ, γ (τ - r) * ((-R r * g x) / R 0)
    have hlin (r : ℝ) (hr : r ∈ Icc 0 T) : σ * (dt T wTilde r x / R 0) -
        dxx ℓ wTilde r x / R 0 + Q x * (wTilde r x / R 0) = (-R r * g x) / R 0 := by
      have hp := hpde_Icc r hr x hx; rw [scalarEvolutionOp_def] at hp
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, hp]
    have hLU (τ : ℝ) (hτ : τ ∈ Icc 0 T) : scalarEvolutionOp σ T ℓ Q Z τ x = U τ := by
      have hii {u : ℝ → ℝ → ℂ} (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc 0 ℓ)) :
          IntervalIntegrable (fun r ↦ γ (τ - r) * (u r x / R 0)) volume 0 τ :=
        ((hγ_cont.comp (continuous_const.sub continuous_id).continuousOn fun r (hr : r ∈ Icc 0 τ) ↦
          ⟨sub_nonneg.mpr hr.2, (sub_le_self τ hr.1).trans hτ.2⟩).mul
          (((hct hu hx).mono (Icc_subset_Icc_right hτ.2)).div_const
            (R 0))).intervalIntegrable_of_Icc hτ.1
      have hi1 := hii hwTilde.continuousOn_dt; have hi2 := hii hwTilde.continuousOn_dxx
      have hi3 := hii hwTilde.continuousOn
      rw [scalarEvolutionOp_def, hZ_pack.2.2.1 τ hτ x hx, hZ_pack.2.2.2.2 τ hτ x hx]
      change σ * resolventApply γ (R 0) (dt T wTilde) τ x -
        resolventApply γ (R 0) (dxx ℓ wTilde) τ x + Q x * resolventApply γ (R 0) wTilde τ x = U τ
      dsimp only [resolventApply, U]
      rw [mul_add, mul_add _ (wTilde τ x / R 0), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      have h_int : (∫ r in (0 : ℝ)..τ, σ * (γ (τ - r) * (dt T wTilde r x / R 0))) -
            (∫ r in (0 : ℝ)..τ, γ (τ - r) * (dxx ℓ wTilde r x / R 0)) +
            (∫ r in (0 : ℝ)..τ, Q x * (γ (τ - r) * (wTilde r x / R 0))) =
          ∫ r in (0 : ℝ)..τ, γ (τ - r) * ((-R r * g x) / R 0) := by
        rw [← intervalIntegral.integral_sub (hi1.const_mul σ) hi2,
          ← intervalIntegral.integral_add ((hi1.const_mul σ).sub hi2) (hi3.const_mul (Q x))]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hτ.1] at hr
        linear_combination γ (τ - r) * hlin r ⟨hr.1, hr.2.trans hτ.2⟩
      linear_combination hlin τ hτ + h_int
    have hrhs_c : ContinuousOn (fun r ↦ -R r * g x) (Icc 0 T) :=
      hR.continuousOn.neg.mul (continuousOn_const (c := g x))
    have hvol := (volterraResolvent_integrated_eq hT hR hR0 hrhs_c).2 s hs
    have hiU : IntervalIntegrable (fun τ ↦ R τ * U (s - τ)) volume 0 s :=
      ((hR.continuousOn.mono (Icc_subset_Icc_right hs.2)).mul
        ((volterraResolvent_integrated_eq hT hR hR0 hrhs_c).1.comp
          (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Icc 0 s) ↦
            ⟨sub_nonneg.mpr hτ.2, (sub_le_self s hτ.1).trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
    have hiRg : IntervalIntegrable (fun τ ↦ R τ * g x) volume 0 s :=
      ((hR.continuousOn.mono (Icc_subset_Icc_right hs.2)).mul
        continuousOn_const).intervalIntegrable_of_Icc hs.1
    have hiNeg : IntervalIntegrable (fun r ↦ -R r * g x) volume 0 s :=
      (hrhs_c.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    calc ∫ τ in (0 : ℝ)..s, R τ * F (s - τ)
        = ∫ τ in (0 : ℝ)..s, (R τ * U (s - τ) + R τ * g x) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hs.1] at hτ; dsimp only [F]
            rw [hLU (s - τ) ⟨sub_nonneg.mpr hτ.2, (sub_le_self s hτ.1).trans hs.2⟩]; ring
      _ = (∫ τ in (0 : ℝ)..s, R τ * U (s - τ)) + ∫ τ in (0 : ℝ)..s, R τ * g x :=
          intervalIntegral.integral_add hiU hiRg
      _ = (∫ r in (0 : ℝ)..s, (-R r * g x)) + ∫ τ in (0 : ℝ)..s, R τ * g x := by rw [hvol]
      _ = 0 := by rw [← intervalIntegral.integral_add hiNeg hiRg]; simp
  have hZ_zero_int (h : ℝ) (hh : h ∈ Ioo 0 T) (x : ℝ) (hx : x ∈ Icc 0 ℓ) : Z h x = 0 := by
    have hTh : 0 < T - h := sub_pos.mpr hh.2
    let v : ℝ → ℝ → ℂ := fun t y ↦ Z (t + h) y - Z t y
    have hv_eq : v = (fun t y ↦ Z (t + h) y) - Z := rfl
    have hZ_sub := hZ_pack.1.mono_rectangle hTh hℓ (sub_le_self T hh.1.le) le_rfl
    have hZ_sh := isC12On_shift_t hTh hh.1.le hZ_pack.1
    have hv_c12 : IsC12On (T - h) ℓ v := hZ_sh.1.sub hTh hℓ hZ_sub.1
    have hv0 := scalar_unique_continuation_1d hTh hℓ hQ hv_c12
      (fun t ht y hy ↦ by
        have htI := Ioo_subset_Icc_self ht; have hyI := Ioo_subset_Icc_self hy
        rw [scalarEvolutionOp_def, hv_eq, hZ_sh.1.dt_sub hTh hZ_sub.1 htI hyI,
          hZ_sh.1.dxx_sub hℓ hZ_sub.1 htI hyI, hZ_sh.2.1 t htI y hyI, hZ_sub.2.1 t htI y hyI,
          hZ_sh.2.2.2 t htI y hyI, hZ_sub.2.2.2 t htI y hyI]
        have h1 := hZ_pde (t + h) ⟨by linarith [htI.1, hh.1], by linarith [htI.2]⟩ y hyI
        have h2 := hZ_pde t ⟨htI.1, htI.2.trans (sub_le_self T hh.1.le)⟩ y hyI
        rw [scalarEvolutionOp_def] at h1 h2; dsimp only [Pi.sub_apply]; linear_combination h1 - h2)
      (fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht; dsimp only [v]
        rw [hZ_dir (t + h) ⟨by linarith [htI.1, hh.1], by linarith [htI.2]⟩,
          hZ_dir t ⟨htI.1, htI.2.trans (sub_le_self T hh.1.le)⟩, sub_zero])
      (fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht; have h0I : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.mpr hℓ.le
        rw [hv_eq, hZ_sh.1.dx_sub hℓ hZ_sub.1 htI h0I, hZ_sh.2.2.1 t htI 0 h0I,
          hZ_sub.2.2.1 t htI 0 h0I,
          hZ_neu (t + h) ⟨by linarith [htI.1, hh.1], by linarith [htI.2]⟩,
          hZ_neu t ⟨htI.1, htI.2.trans (sub_le_self T hh.1.le)⟩, sub_zero])
      0 ⟨le_rfl, hTh.le⟩ x hx
    dsimp only [v] at hv0; rw [zero_add, hZ_pack.2.1 x hx, sub_zero] at hv0; exact hv0
  have hZ_zero : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, Z t x = 0 := fun t ht x hx ↦
    hcl1 hT (hct hZ_pack.1.continuousOn hx) (fun τ hτ ↦ hZ_zero_int τ hτ x hx) t ht
  intro x hx
  have hp0 := hZ_pde 0 (left_mem_Icc.mpr hT.le) x hx
  rw [scalarEvolutionOp_def, dt_congr_Icc (v := 0) hZ_zero (left_mem_Icc.mpr hT.le) hx, dt_zero,
    dxx_congr_Icc (v := 0) hZ_zero (left_mem_Icc.mpr hT.le) hx, dxx_zero, hZ_pack.2.1 x hx] at hp0
  simpa using hp0

/-- Joint non-vacuity of `inhomog_cauchy_rhs_eq_zero`: for any `0 < T` and `0 < ℓ`, the full
hypothesis package holds with `σ = 1`, `Q = 1`, `R(t) = 1 + t` (`R(0) = 1 ≠ 0`), `g = 0`, and
`wTilde = 0`. -/
theorem inhomog_cauchy_rhs_eq_zero_nonvacuous {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) :
    ∃ (σ : ℂ) (Q g R : ℝ → ℂ) (wTilde : ℝ → ℝ → ℂ),
      σ ≠ 0 ∧ ContinuousOn Q (Icc 0 ℓ) ∧ ContinuousOn g (Icc 0 ℓ) ∧
      ContDiffOn ℝ 1 R (Icc 0 T) ∧ R 0 ≠ 0 ∧ IsC12On T ℓ wTilde ∧
      (∃ t ∈ Ioo 0 T, R t ≠ 0) ∧ (∃ x ∈ Ioo 0 ℓ, Q x ≠ 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp σ T ℓ Q wTilde t x = -R t * g x) ∧
      (∀ x ∈ Ioo 0 ℓ, wTilde 0 x = 0) ∧ (∀ t ∈ Ioo 0 T, wTilde t 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ wTilde t 0 = 0) :=
  ⟨1, fun _ ↦ 1, 0, fun t ↦ 1 + (t : ℂ), 0, one_ne_zero, continuousOn_const, continuousOn_const,
    contDiffOn_const.add (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_id), by simp,
    IsC12On.zero T ℓ, ⟨T / 2, ⟨by linarith, by linarith⟩, fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith⟩,
    ⟨ℓ / 2, ⟨by linarith, by linarith⟩, one_ne_zero⟩,
    fun _ _ _ _ ↦ by simp [scalarEvolutionOp_def], fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ by simp [dx_zero]⟩

end InhomogAnnihilation

end Papers.arxiv_2407_12205
