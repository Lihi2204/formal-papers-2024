module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import Papers.arxiv_2406_09886.LevyOccupation
public import Papers.arxiv_2406_09886.Sampling

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Sums
import Papers.arxiv_2406_09886.PoissonSampling
import Papers.arxiv_2406_09886.SpitzerBell

/-!
# Moments of Occupation Times for One-Dimensional Lévy Processes

This module formalizes Section 1.3 (`sec:levysection`) and Section 2.2.1 of Aurzada, Döring, and
Pitters (*Occupation times and areas derived from random sampling*, `arXiv:2406.09886`), under
standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2406.09886».levy_occupationTime_moment_pos` and
  `Papers.«arxiv-2406.09886».levy_occupationTime_moment_nonneg`: Theorem `thm:occupation_time`
  (`eq:occupation_time`), expressing `𝔼[A_t^m]` for every `m ≥ 1` and `t ≥ 0` as a sum over
  partitions `ρ ∈ Finpartition (Finset.univ : Finset (Fin m))` of integrated Volterra
  convolutions of `u ↦ u^(|B| - 1) ℙ(X_u > 0)` (and `ℙ(X_u ≥ 0)`).
- `Papers.«arxiv-2406.09886».levy_occupationTime_first_moment_pos`,
  `Papers.«arxiv-2406.09886».levy_occupationTime_first_moment_nonneg`,
  `Papers.«arxiv-2406.09886».levy_occupationTime_second_moment_pos`, and
  `Papers.«arxiv-2406.09886».levy_occupationTime_second_moment_nonneg`: specializations to `m = 1`
  and `m = 2` (`eq:occupation_time_moments`).
- `Papers.«arxiv-2406.09886».unitPoissonProcess_occupationTime_first_moment`: non-vacuity witness
  evaluating the first occupation-time moment on `unitPoissonProcess`.

## Source correspondence

- `occupation_time.tex`: Section 1.3 (`thm:occupation_time`,
  `eq:occupation_time`, `eq:occupation_time_moments`, lines 349–362) and Section 2.2.1 (lines
  760–779).
-/

@[expose] public section

namespace Papers.arxiv_2406_09886

open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal

section LevyOccupationMoments

private lemma measurable_levy_halfline_prob_enn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun s : ℝ ↦ P {ω | X (max s 0) ω ∈ S}) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm_un : Measurable (fun p : Ω × ℝ ↦ X (max p.2 0) p.1) := hX.measurable_uncurry
  have hset : MeasurableSet {p : Ω × ℝ | X (max p.2 0) p.1 ∈ S} := hm_un hS
  have hcomp : (fun s : ℝ ↦ P {ω | X (max s 0) ω ∈ S}) =
      fun s : ℝ ↦ ∫⁻ ω, ({p : Ω × ℝ | X (max p.2 0) p.1 ∈ S}.indicator 1) (ω, s) ∂P := by
    ext s
    have hs_set : MeasurableSet {ω : Ω | X (max s 0) ω ∈ S} :=
      (hm_un.comp (measurable_id.prodMk (measurable_const (a := s)))) hS
    rw [← lintegral_indicator_one hs_set]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : X (max s 0) ω ∈ S <;> simp [hω]
  rw [hcomp]
  exact Measurable.lintegral_prod_left' (measurable_const.indicator hset)

private lemma measurable_levy_halfline_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun s : ℝ ↦ P.real {ω | X (max s 0) ω ∈ S}) :=
  ENNReal.measurable_toReal.comp (measurable_levy_halfline_prob_enn hX hS)

private lemma continuous_intervalIntegral_of_bounded {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) {B : ℝ} (hB : 0 ≤ B)
    (hg_bound : ∀ t : ℝ, |g t| ≤ B) :
    Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (B + 1), div_pos hε (by linarith), fun t' ht' ↦ ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have hint_t : IntervalIntegrable g volume 0 t := by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.restrict B (ae_of_all _ hg_bound)
  have hint_t' : IntervalIntegrable g volume 0 t' := by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.restrict B (ae_of_all _ hg_bound)
  have hdiff : (∫ s in (0 : ℝ)..t', g s) - (∫ s in (0 : ℝ)..t, g s) =
      ∫ s in t..t', g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_t (hint_t.symm.trans hint_t')]
    ring
  rw [hdiff]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t') (C := B)
    (f := g) (fun s _ ↦ by simpa [Real.norm_eq_abs] using hg_bound s)
  rw [Real.norm_eq_abs] at hle
  calc |∫ s in t..t', g s| ≤ B * |t' - t| := hle
    _ ≤ (B + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left ht' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma continuousOn_expectation_occupationTime_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {S : Set ℝ} (hS : MeasurableSet S) (m : ℕ) :
    ContinuousOn (fun t : ℝ ↦
      ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 t)) X S ω) ^ m ∂P) (Set.Ioi 0) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Xr : ℝ≥0 → Ω → ℝ := fun r ω ↦ X (r : ℝ) ω
  have hXr : Measurable (fun p : Ω × ℝ≥0 ↦ Xr p.2 p.1) := by
    have heq : (fun p : Ω × ℝ≥0 ↦ Xr p.2 p.1) =
        fun p : Ω × ℝ≥0 ↦ X (max (p.2 : ℝ) 0) p.1 := by
      ext ⟨ω, r⟩; simp [Xr]
    rw [heq]; exact hX.measurable_uncurry.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hocc_eq : ∀ t : ℝ, ∀ ω : Ω,
      occupationTime (volume.restrict (Set.Icc 0 t)) X S ω =
        occupationTime (volume.restrict (Set.Icc 0 t)) (fun r ω ↦ Xr r.toNNReal ω) S ω := by
    intro t ω
    simp only [occupationTime_def]
    refine setIntegral_congr_fun measurableSet_Icc fun s (hs : 0 ≤ s ∧ s ≤ t) ↦ ?_
    simp [Xr, Real.coe_toNNReal s hs.1]
  have hbound : ∀ t : ℝ, ∀ ω : Ω,
      |(occupationTime (volume.restrict (Set.Icc 0 t)) X S ω) ^ m| ≤ (|t| + 1) ^ m := by
    intro t ω
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
    rw [abs_of_nonneg (occupationTime_nonneg _ _ _ _)]
    calc occupationTime (volume.restrict (Set.Icc 0 t)) X S ω
        ≤ (volume.restrict (Set.Icc 0 t)).real Set.univ :=
          occupationTime_le_measureReal_univ X ω
      _ = ENNReal.toReal (volume (Set.Icc 0 t)) := by simp [Measure.real]
      _ ≤ |t| + 1 := by
          rw [Real.volume_Icc]
          by_cases h0 : 0 ≤ t
          · rw [ENNReal.toReal_ofReal (by linarith), sub_zero, abs_of_nonneg h0]; linarith
          · push Not at h0
            have hle0 : t - 0 ≤ 0 := by linarith
            rw [ENNReal.ofReal_of_nonpos hle0, ENNReal.toReal_zero]; positivity
  have hpt_cont : ∀ ω : Ω, ContinuousOn
      (fun t : ℝ ↦ (occupationTime (volume.restrict (Set.Icc 0 t)) X S ω) ^ m) (Set.Ioi 0) := by
    intro ω
    refine ContinuousOn.pow ?_ m
    let gω : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
      if 0 ≤ s then S.indicator (fun _ ↦ (1 : ℝ)) (X s ω) else 0
    have hgω_cont : Continuous gω := by
      refine continuous_intervalIntegral_of_bounded ?_ zero_le_one (fun s ↦ ?_)
      · have hm_ω : Measurable (fun s : ℝ ↦ X (max s 0) ω) :=
          hX.measurable_uncurry.comp (measurable_const.prodMk measurable_id)
        have heq_f : (fun s : ℝ ↦ if 0 ≤ s then S.indicator (fun _ ↦ (1 : ℝ)) (X s ω) else 0) =
            (Set.Ici (0 : ℝ)).indicator
              (fun s ↦ S.indicator (fun _ ↦ (1 : ℝ)) (X (max s 0) ω)) := by
          ext s; by_cases hs : 0 ≤ s <;> simp [hs]
        rw [heq_f]
        exact ((measurable_const.indicator hS).comp hm_ω |>.indicator
          measurableSet_Ici).aestronglyMeasurable
      · split_ifs
        · by_cases hxs : X s ω ∈ S <;> simp [hxs]
        · simp
    refine hgω_cont.continuousOn.congr fun t (ht : 0 < t) ↦ ?_
    dsimp only [gω]
    rw [intervalIntegral.integral_of_le ht.le,
      occupationTime_def, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp [hs.1]
  intro t₀ (ht₀ : 0 < t₀)
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (|t₀| + 2) ^ m) ?_ ?_ (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simp_rw [hocc_eq]
    have hXr_r : Measurable (fun p : Ω × ℝ ↦ Xr p.2.toNNReal p.1) :=
      hXr.comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
    exact ((measurable_occupationTime (α := volume.restrict (Set.Icc 0 t))
      hXr_r hS).pow_const m).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hbound t ω).trans (pow_le_pow_left₀ (by positivity) ?_ m)
    have : |t| ≤ |t₀| + 1 := by
      have := abs_sub_abs_le_abs_sub t t₀; linarith
    linarith
  · exact Filter.Eventually.of_forall fun ω ↦
      (hpt_cont ω t₀ ht₀).continuousAt (isOpen_Ioi.mem_nhds ht₀)

private lemma measurable_volConvList {L : List (ℝ → ℝ)} (hL : ∀ f ∈ L, Measurable f) :
    Measurable (volConvList L) := by
  induction L with
  | nil => exact measurable_const
  | cons f L ih =>
    cases L with
    | nil =>
      rw [show volConvList [f] = f from funext (volConvList_singleton f)]
      exact hL f List.mem_cons_self
    | cons g L =>
      change Measurable (halfLineConv f (volConvList (g :: L)))
      exact measurable_halfLineConv (hL f List.mem_cons_self)
        (ih fun h hh ↦ hL h (List.mem_cons_of_mem _ hh))

private lemma halfLineConv_bound_Icc {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {T Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hfb : ∀ t ∈ Set.Icc 0 T, |f t| ≤ Cf) (hgb : ∀ t ∈ Set.Icc 0 T, |g t| ≤ Cg)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |halfLineConv f g t| ≤ Cf * Cg * T := by
  rw [halfLineConv_eq_setIntegral_Ioc]
  have hint : IntegrableOn (fun y ↦ f y * g (t - y)) (Set.Ioc 0 t) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hf.mul (hg.comp (measurable_const.sub measurable_id))).aestronglyMeasurable.restrict)
      (Cf * Cg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y ⟨hy0, hyt⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hfb y ⟨hy0.le, hyt.trans ht.2⟩)
      (hgb (t - y) ⟨sub_nonneg.mpr hyt, by linarith [ht.2]⟩) (abs_nonneg _) hCf
  calc |∫ y in Set.Ioc 0 t, f y * g (t - y)|
      ≤ ∫ y in Set.Ioc 0 t, |f y * g (t - y)| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Ioc 0 t, Cf * Cg := by
        refine setIntegral_mono_on hint.abs (integrableOn_const measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun y ⟨hy0, hyt⟩ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hfb y ⟨hy0.le, hyt.trans ht.2⟩)
          (hgb (t - y) ⟨sub_nonneg.mpr hyt, by linarith [ht.2]⟩) (abs_nonneg _) hCf
    _ = (volume.real (Set.Ioc 0 t)) * (Cf * Cg) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ T * (Cf * Cg) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.1]), sub_zero]
        exact ht.2
    _ = Cf * Cg * T := by ring

private lemma volConvList_bound_Icc {L : List (ℝ → ℝ)} (hL : ∀ f ∈ L, Measurable f)
    {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ f ∈ L, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, |f t| ≤ C) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, |volConvList L t| ≤ C := by
  induction L with
  | nil => exact ⟨1, zero_le_one, fun _ _ ↦ by simp [volConvList_nil]⟩
  | cons f L ih =>
    cases L with
    | nil =>
      obtain ⟨C, hC, hfb⟩ := hb f List.mem_cons_self
      exact ⟨C, hC, fun t ht ↦ by simpa [volConvList_singleton] using hfb t ht⟩
    | cons g L =>
      obtain ⟨Cf, hCf, hfb⟩ := hb f List.mem_cons_self
      obtain ⟨CgL, hCgL, hgLb⟩ := ih
        (fun h hh ↦ hL h (List.mem_cons_of_mem _ hh))
        (fun h hh ↦ hb h (List.mem_cons_of_mem _ hh))
      refine ⟨Cf * CgL * T, by positivity, fun t ht ↦ ?_⟩
      rw [volConvList_cons_cons]
      exact halfLineConv_bound_Icc (hL f List.mem_cons_self)
        (measurable_volConvList fun h hh ↦ hL h (List.mem_cons_of_mem _ hh))
        hCf hCgL hfb hgLb ht

private lemma levy_poisson_joint_prob_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {S : Set ℝ} (hS : MeasurableSet S)
    {m : ℕ} {q : ℝ} (hq : 0 < q)
    (hspitz : ∀ {P' : Measure (Ω × (ℕ → ℝ))} [IsProbabilityMeasure P']
      {ξ : ℕ → Ω × (ℕ → ℝ) → ℝ}, iIndepFun ξ P' → (∀ j, IdentDistrib (ξ j) (ξ 0) P' P') →
        P'.real {ω' | ∀ i ∈ Finset.Icc 1 m, (∑ j ∈ Finset.range i, ξ j ω') ∈ S} =
          (m.factorial : ℝ)⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
            ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) *
              P'.real {ω' | (∑ j ∈ Finset.range B.card, ξ j ω') ∈ S}) :
    (P.prod (Measure.pi fun _ : Fin m ↦ expMeasure q)).real
        {p : Ω × (Fin m → ℝ) |
          ∀ k : Fin m, X (max (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) 0) p.1 ∈ S} =
      (m.factorial : ℝ)⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        ∏ B ∈ ρ.parts, q ^ B.card *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(q * s)) *
            (s ^ (B.card - 1) * P.real {ω | X s ω ∈ S}) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μ₀ := expMeasure q
  refine (fun {Q : Prop} (f : [IsProbabilityMeasure μ₀] → Q) ↦
    @f (isProbabilityMeasure_expMeasure hq)) fun [IsProbabilityMeasure μ₀] ↦ ?_
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let P' : Measure (Ω × (ℕ → ℝ)) := P.prod μInf
  let T : ℕ → (ℕ → ℝ) → ℝ := fun k e ↦ ∑ j ∈ Finset.range k, e j
  let ξ : ℕ → Ω × (ℕ → ℝ) → ℝ := fun j ω' ↦
    X (max (T (j + 1) ω'.2) 0) ω'.1 - X (max (T j ω'.2) 0) ω'.1
  have hT_meas : ∀ k : ℕ, Measurable (T k) :=
    fun k ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hξ_meas : ∀ j : ℕ, Measurable (ξ j) := fun j ↦
    (hX.measurable_uncurry.comp (measurable_fst.prodMk ((hT_meas (j + 1)).comp measurable_snd))).sub
      (hX.measurable_uncurry.comp (measurable_fst.prodMk ((hT_meas j).comp measurable_snd)))
  have hae_pos : ∀ᵐ e ∂μInf, ∀ j : ℕ, 0 < e j := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) j).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure q)
  have hFubini : ∀ (n : ℕ) (B : Fin n → Set ℝ), (∀ j, MeasurableSet (B j)) →
      P' {ω' | ∀ j : Fin n, ξ j ω' ∈ B j} =
        ∏ j : Fin n, ∫⁻ r, P {ω | X (max r 0) ω ∈ B j} ∂μ₀ := by
    intro n B hB
    have hset_m : MeasurableSet {ω' : Ω × (ℕ → ℝ) | ∀ j : Fin n, ξ j ω' ∈ B j} := by
      rw [show {ω' : Ω × (ℕ → ℝ) | ∀ j : Fin n, ξ j ω' ∈ B j} =
          ⋂ j : Fin n, ξ j ⁻¹' B j by ext; simp]
      exact MeasurableSet.iInter fun j ↦ hξ_meas j (hB j)
    rw [Measure.prod_apply_symm hset_m]
    have hinner : ∀ᵐ e ∂μInf,
        P ((fun ω ↦ (ω, e)) ⁻¹' {ω' | ∀ j : Fin n, ξ j ω' ∈ B j}) =
          ∏ j : Fin n, P {ω | X (max (e j) 0) ω ∈ B j} := by
      filter_upwards [hae_pos] with e he
      have hT_mono : Monotone (fun k : ℕ ↦ (T k e).toNNReal) := fun a b hab ↦
        Real.toNNReal_mono (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hab) fun j _ _ ↦ (he j).le)
      have hind := hX.hasIndepIncrements n (fun k : Fin (n + 1) ↦ (T k.val e).toNNReal)
        (fun a b hab ↦ hT_mono hab)
      have hpre : (fun ω ↦ (ω, e)) ⁻¹' {ω' | ∀ j : Fin n, ξ j ω' ∈ B j} =
          ⋂ j ∈ (Finset.univ : Finset (Fin n)),
            (fun ω ↦ (fun t : ℝ≥0 ↦ X t) (T j.succ.val e).toNNReal ω -
              (fun t : ℝ≥0 ↦ X t) (T j.castSucc.val e).toNNReal ω) ⁻¹' B j := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ,
          forall_true_left, ξ, Fin.val_succ, Fin.val_castSucc]
        refine forall_congr' fun j ↦ ?_
        have h1 : (0 : ℝ) ≤ T (j.val + 1) e := Finset.sum_nonneg fun i _ ↦ (he i).le
        have h2 : (0 : ℝ) ≤ T j.val e := Finset.sum_nonneg fun i _ ↦ (he i).le
        rw [max_eq_left h1, max_eq_left h2, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
      rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
        (fun j _ ↦ hB j)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hT_nn : 0 ≤ T j e := Finset.sum_nonneg fun i _ ↦ (he i).le
      have hT_le : T j e ≤ T (j + 1) e := by
        dsimp only [T]; rw [Finset.sum_range_succ]; linarith [he j]
      have hsub_eq : T (j + 1) e - T j e = e j := by
        dsimp only [T]; rw [Finset.sum_range_succ]; ring
      have hmap := hX.map_sub_eq hT_nn hT_le
      rw [hsub_eq] at hmap
      have heq_fn : (fun ω ↦ (fun t : ℝ≥0 ↦ X t) (T j.succ.val e).toNNReal ω -
          (fun t : ℝ≥0 ↦ X t) (T j.castSucc.val e).toNNReal ω) =
          fun ω ↦ X (T (j + 1) e) ω - X (T j e) ω := by
        ext ω
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Real.coe_toNNReal _ (hT_nn.trans hT_le), Real.coe_toNNReal _ hT_nn]
      rw [heq_fn, ← Measure.map_apply
          (f := fun ω ↦ X (T (j.val + 1) e) ω - X (T j.val e) ω)
          ((hX.measurable_eval (hT_nn.trans hT_le)).sub
            (hX.measurable_eval hT_nn)) (hB j),
        hmap, Measure.map_apply (hX.measurable_eval (he j).le) (hB j)]
      simp only [max_eq_left (he j).le]; rfl
    rw [lintegral_congr_ae hinner]
    have hind_inf : iIndepFun (fun (j : Fin n) (e : ℕ → ℝ) ↦ e j.val) μInf :=
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp Fin.val_injective
    have hind_comp : iIndepFun (fun (j : Fin n) (e : ℕ → ℝ) ↦
        P {ω | X (max (e j.val) 0) ω ∈ B j}) μInf :=
      hind_inf.comp (fun j r ↦ P {ω | X (max r 0) ω ∈ B j})
        (fun j ↦ measurable_levy_halfline_prob_enn hX (hB j))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_comp
      (fun j ↦ (measurable_levy_halfline_prob_enn hX (hB j)).comp (measurable_pi_apply j.val))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← lintegral_map (measurable_levy_halfline_prob_enn hX (hB j)) (measurable_pi_apply j.val),
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) j.val).map_eq]
  have hξ_one : ∀ (j : ℕ) (A : Set ℝ), MeasurableSet A →
      P' (ξ j ⁻¹' A) = ∫⁻ r, P {ω | X (max r 0) ω ∈ A} ∂μ₀ := by
    intro j A hA
    have h := hFubini (j + 1) (fun i ↦ if i.val = j then A else Set.univ)
      (fun i ↦ by split_ifs <;> simp [hA])
    have hpre : {ω' : Ω × (ℕ → ℝ) | ∀ i : Fin (j + 1),
        ξ i.val ω' ∈ if i.val = j then A else Set.univ} = ξ j ⁻¹' A := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      refine ⟨fun h0 ↦ by simpa using h0 ⟨j, Nat.lt_succ_self j⟩, fun h0 i ↦ ?_⟩
      split_ifs with hij
      · simpa [hij] using h0
      · exact Set.mem_univ _
    rw [hpre] at h; rw [h, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ite_true]
    have hhead : ∏ i : Fin j, ∫⁻ r, P {ω | X (max r 0) ω ∈
        if i.val = j then A else Set.univ} ∂μ₀ = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hne : i.val ≠ j := Nat.ne_of_lt i.isLt
      simp [hne]
    rw [hhead, one_mul]
  have hξ_indep : iIndepFun ξ P' := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hsets
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · let N : ℕ := s.sup id + 1
      have hltN : ∀ j ∈ s, j < N := fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      have h := hFubini N (fun i : Fin N ↦ if hi : i.val ∈ s then sets i.val else Set.univ)
        (fun i ↦ by by_cases hi : i.val ∈ s <;> simp [hi, hsets i.val])
      have hpre : {ω' : Ω × (ℕ → ℝ) | ∀ i : Fin N,
          ξ i.val ω' ∈ if hi : i.val ∈ s then sets i.val else Set.univ} =
          ⋂ j ∈ s, ξ j ⁻¹' sets j := by
        ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
        refine ⟨fun h0 j hj ↦ ?_, fun h0 i ↦ ?_⟩
        · have := h0 ⟨j, hltN j hj⟩; simpa [hj] using this
        · split_ifs with hi
          · exact h0 i.val hi
          · exact Set.mem_univ _
      rw [hpre] at h; rw [h]
      have hprod_eq : (∏ i : Fin N, ∫⁻ r, P {ω | X (max r 0) ω ∈
            if hi : i.val ∈ s then sets i.val else Set.univ} ∂μ₀) =
          ∏ j ∈ s, ∫⁻ r, P {ω | X (max r 0) ω ∈ sets j} ∂μ₀ := by
        have hbij : ∏ j ∈ s, ∫⁻ r, P {ω | X (max r 0) ω ∈ sets j} ∂μ₀ =
            ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val ∈ s),
              ∫⁻ r, P {ω | X (max r 0) ω ∈
                if hi : i.val ∈ s then sets i.val else Set.univ} ∂μ₀ := by
          refine Finset.prod_bij (fun j hj ↦ (⟨j, hltN j hj⟩ : Fin N))
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2, rfl⟩)
            (fun j hj ↦ by simp [hj])
        rw [hbij, ← Finset.prod_subset
          (Finset.filter_subset (fun i : Fin N ↦ i.val ∈ s) Finset.univ)]
        intro i _ hi
        have hnot : ¬ (i.val ∈ s) := by simpa using hi
        simp [hnot, measure_univ]
      rw [hprod_eq]
      exact Finset.prod_congr rfl fun j hj ↦ (hξ_one j (sets j) (hsets j hj)).symm
  have hξ_ident : ∀ j : ℕ, IdentDistrib (ξ j) (ξ 0) P' P' := by
    intro j
    refine ⟨(hξ_meas j).aemeasurable, (hξ_meas 0).aemeasurable, ?_⟩
    ext A hA
    rw [Measure.map_apply (hξ_meas j) hA, Measure.map_apply (hξ_meas 0) hA,
      hξ_one j A hA, hξ_one 0 A hA]
  have hsum_ξ : ∀ (k : ℕ) (ω' : Ω × (ℕ → ℝ)),
      ∑ j ∈ Finset.range k, ξ j ω' = X (max (T k ω'.2) 0) ω'.1 := by
    intro k ω'
    induction k with
    | zero => simp [T, hX.zero_apply ω'.1]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [ξ]; ring
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun e i ↦ e i.val
  have hproj_mp : MeasurePreserving proj μInf (Measure.pi fun _ : Fin m ↦ μ₀) := by
    have hind_m : iIndepFun (fun (i : Fin m) (e : ℕ → ℝ) ↦ e i.val) μInf :=
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp Fin.val_injective
    have hlaw_m : ∀ i : Fin m, HasLaw (fun e : ℕ → ℝ ↦ e i.val) μ₀ μInf := fun i ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) i.val).hasLaw
    exact ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
      (hind_m.hasLaw_pi hlaw_m).map_eq⟩
  have hLHS_eq : (P.prod (Measure.pi fun _ : Fin m ↦ μ₀)).real
        {p : Ω × (Fin m → ℝ) |
          ∀ k : Fin m, X (max (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) 0) p.1 ∈ S} =
      P'.real {ω' | ∀ i ∈ Finset.Icc 1 m, (∑ j ∈ Finset.range i, ξ j ω') ∈ S} := by
    let E : Set (Ω × (Fin m → ℝ)) :=
      {p | ∀ k : Fin m, X (max (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) 0) p.1 ∈ S}
    have hE : MeasurableSet E := by
      rw [show E = ⋂ k : Fin m,
          (fun p : Ω × (Fin m → ℝ) ↦
            X (max (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) 0) p.1) ⁻¹' S by
        ext; simp [E]]
      exact MeasurableSet.iInter fun k ↦
        (hX.measurable_uncurry.comp (measurable_fst.prodMk
          ((Finset.measurable_sum (Finset.univ.filter (· ≤ k))
            fun i _ ↦ measurable_pi_apply i).comp measurable_snd))) hS
    have hmp := (MeasurePreserving.id P).prod hproj_mp
    rw [Measure.real, Measure.real, ← hmp.measure_preimage hE.nullMeasurableSet]
    congr 2
    ext ⟨ω, e⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, proj, hsum_ξ]
    have hsum_k : ∀ k : Fin m, ∑ i ∈ Finset.univ.filter (· ≤ k), e i.val = T (k.val + 1) e := by
      intro k; dsimp only [T]
      refine Finset.sum_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    refine ⟨fun h i hi ↦ ?_, fun h k ↦ ?_⟩
    · obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
      have hk := h ⟨i - 1, by omega⟩
      dsimp only [Prod.map_apply, id_eq] at hk
      rw [hsum_k, Nat.sub_add_cancel hi1] at hk; exact hk
    · dsimp only [Prod.map_apply, id_eq]
      rw [hsum_k]; exact h (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)
  rw [hLHS_eq, hspitz (P' := P') hξ_indep hξ_ident]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  refine Finset.prod_congr rfl fun B hB ↦ ?_
  have hB_ne : B.Nonempty := ρ.nonempty_of_mem_parts hB
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
  let k := B.card
  have hk_pos : 1 ≤ k := hB_pos
  let proj_k : (ℕ → ℝ) → (Fin k → ℝ) := fun e i ↦ e i.val
  have hproj_k : MeasurePreserving proj_k μInf (Measure.pi fun _ : Fin k ↦ μ₀) := by
    have hind_k : iIndepFun (fun (i : Fin k) (e : ℕ → ℝ) ↦ e i.val) μInf :=
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp Fin.val_injective
    have hlaw_k : ∀ i : Fin k, HasLaw (fun e : ℕ → ℝ ↦ e i.val) μ₀ μInf := fun i ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) i.val).hasLaw
    exact ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
      (hind_k.hasLaw_pi hlaw_k).map_eq⟩
  have hsum_Tk : ∀ e : ℕ → ℝ, T k e = ∑ i : Fin k, proj_k e i := by
    intro e; dsimp only [T, proj_k]; exact (Fin.sum_univ_eq_sum_range e k).symm
  have hTk_law : HasLaw (T k) (gammaMeasure k q) μInf := by
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    have hmap_sum : μInf.map (T k) = gammaMeasure k q := by
      have heq_f : T k = (fun x : Fin k → ℝ ↦ ∑ i, x i) ∘ proj_k := funext hsum_Tk
      rw [heq_f, ← Measure.map_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
        hproj_k.measurable, hproj_k.map_eq, TauCeti.Probability.map_sum_pi_expMeasure hq]
      simp
    exact ⟨(hT_meas k).aemeasurable, hmap_sum⟩
  have hblock_prob : P'.real {ω' | (∑ j ∈ Finset.range k, ξ j ω') ∈ S} =
      ∫ s in Set.Ioi (0 : ℝ), gammaPDFReal k q s * P.real {ω | X s ω ∈ S} := by
    have hset_k : MeasurableSet {ω' : Ω × (ℕ → ℝ) | X (max (T k ω'.2) 0) ω'.1 ∈ S} :=
      (hX.measurable_uncurry.comp (measurable_fst.prodMk ((hT_meas k).comp measurable_snd))) hS
    simp_rw [hsum_ξ]
    rw [Measure.real, Measure.prod_apply_symm hset_k]
    have hmap_g : (∫⁻ e, P {ω | X (max (T k e) 0) ω ∈ S} ∂μInf) =
        ∫⁻ s, P {ω | X (max s 0) ω ∈ S} ∂(gammaMeasure k q) := by
      rw [← hTk_law.map_eq, lintegral_map (measurable_levy_halfline_prob_enn hX hS) (hT_meas k)]
    have hpre_eq : ∀ e : ℕ → ℝ,
        (fun ω ↦ (ω, e)) ⁻¹' {ω' | X (max (T k ω'.2) 0) ω'.1 ∈ S} =
          {ω | X (max (T k e) 0) ω ∈ S} := fun _ ↦ rfl
    simp_rw [hpre_eq]
    rw [hmap_g, TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi k q,
      lintegral_withDensity_eq_lintegral_mul₀
        (g := fun s ↦ P {ω | X (max s 0) ω ∈ S})
        (TauCeti.Probability.measurable_gammaPDF k q).aemeasurable
        (measurable_levy_halfline_prob_enn hX hS).aemeasurable]
    have hreal_eq : (∫⁻ s in Set.Ioi (0 : ℝ),
          (gammaPDF k q * fun s ↦ P {ω | X (max s 0) ω ∈ S}) s).toReal =
        ∫ s in Set.Ioi (0 : ℝ), gammaPDFReal k q s * P.real {ω | X s ω ∈ S} := by
      have hint_gamma : IntegrableOn (fun s ↦
          gammaPDFReal k q s * P.real {ω | X s ω ∈ S}) (Set.Ioi 0) := by
        have hint0 : IntegrableOn (fun s ↦
            P.real {ω | X (max s 0) ω ∈ S} * gammaPDFReal k q s) (Set.Ioi 0) := by
          refine (TauCeti.Probability.integrable_gammaPDFReal (a := (k : ℝ))
            (by positivity) hq).integrableOn.bdd_mul (c := 1)
            (measurable_levy_halfline_prob hX hS).aestronglyMeasurable ?_
          filter_upwards with s
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
        refine IntegrableOn.congr_fun hint0 (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
        rw [max_eq_left hs.le, mul_comm]
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s ↦
          gammaPDFReal k q s * P.real {ω | X s ω ∈ S} :=
        Filter.Eventually.of_forall fun s ↦
          mul_nonneg (gammaPDFReal_nonneg (by positivity) hq s) measureReal_nonneg
      have hlin : (∫⁻ s in Set.Ioi (0 : ℝ),
            (gammaPDF k q * fun s ↦ P {ω | X (max s 0) ω ∈ S}) s) =
          ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (gammaPDFReal k q s * P.real {ω | X s ω ∈ S}) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        dsimp only [Pi.mul_apply]
        rw [show gammaPDF (k : ℝ) q s = ENNReal.ofReal (gammaPDFReal k q s) from rfl,
          max_eq_left hs.le,
          show P {ω | X s ω ∈ S} = ENNReal.ofReal (P.real {ω | X s ω ∈ S}) from
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm,
          ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by positivity) hq s)]
      rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hint_gamma hnn,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
    exact hreal_eq
  rw [hblock_prob]
  have hrewrite : (∫ s in Set.Ioi (0 : ℝ),
        gammaPDFReal k q s * P.real {ω | X s ω ∈ S}) =
      (q ^ k / ((k - 1).factorial : ℝ)) *
        ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-(q * s)) * (s ^ (k - 1) * P.real {ω | X s ω ∈ S}) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_nat_eq hk_pos hs.le]; ring
  rw [hrewrite]
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  dsimp only [k] at hfac_ne ⊢
  simp_rw [← mul_assoc]
  field_simp [hfac_ne]

private lemma levy_occupationTime_moment_of_spitzer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {S : Set ℝ} (hS : MeasurableSet S)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (hspitz : ∀ {P' : Measure (Ω × (ℕ → ℝ))} [IsProbabilityMeasure P']
      {ξ : ℕ → Ω × (ℕ → ℝ) → ℝ}, iIndepFun ξ P' → (∀ j, IdentDistrib (ξ j) (ξ 0) P' P') →
        P'.real {ω' | ∀ i ∈ Finset.Icc 1 m, (∑ j ∈ Finset.range i, ξ j ω') ∈ S} =
          (m.factorial : ℝ)⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
            ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) *
              P'.real {ω' | (∑ j ∈ Finset.range B.card, ξ j ω') ∈ S}) :
    ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 t)) X S ω) ^ m ∂P =
      ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        ∫ s in (0 : ℝ)..t,
          finpartitionVolConv ρ
            (fun B u ↦ u ^ (B.card - 1) * P.real {ω | X u ω ∈ S}) s := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let f : ℝ → ℝ := fun r ↦
    ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 r)) X S ω) ^ m ∂P
  let F_block : Finset (Fin m) → ℝ → ℝ :=
    fun B u ↦ u ^ (B.card - 1) * P.real {ω | X (max u 0) ω ∈ S}
  let g : ℝ → ℝ := fun r ↦
    ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
      ∫ s in (0 : ℝ)..r, finpartitionVolConv ρ F_block s
  have hg_eq_pos : ∀ r : ℝ, 0 ≤ r →
      g r = ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        ∫ s in (0 : ℝ)..r,
          finpartitionVolConv ρ
            (fun B u ↦ u ^ (B.card - 1) * P.real {ω | X u ω ∈ S}) s := by
    intro r hr
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr]
    refine setIntegral_congr_fun measurableSet_Ioc fun s (hs : 0 < s ∧ s ≤ r) ↦ ?_
    rw [finpartitionVolConv_apply, finpartitionVolConv_apply]
    have heq_on : ∀ {L₁ L₂ : List (ℝ → ℝ)},
        List.Forall₂ (fun f₁ f₂ ↦ ∀ u : ℝ, 0 ≤ u → f₁ u = f₂ u) L₁ L₂ →
        ∀ u : ℝ, 0 ≤ u → volConvList L₁ u = volConvList L₂ u := by
      intro L₁ L₂ hL
      induction hL with
      | nil => intro u _; simp [volConvList_nil]
      | @cons f₁ f₂ L₁ L₂ hf hL ih =>
        cases L₁ with
        | nil =>
          cases hL
          intro u hu
          rw [volConvList_singleton, volConvList_singleton]
          exact hf u hu
        | cons g₁ L₁' =>
          cases hL with
          | cons hg hL' =>
            intro u hu
            rw [volConvList_cons_cons, volConvList_cons_cons, halfLineConv_apply,
              halfLineConv_apply]
            refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
            rw [hf x hx.1, ih (u - x) (sub_nonneg.mpr hx.2)]
    have hfor2 : ∀ (L : List (Colex (Finset (Fin m))))
        (F₁ F₂ : Finset (Fin m) → ℝ → ℝ),
        (∀ B (u : ℝ), 0 ≤ u → F₁ B u = F₂ B u) →
        List.Forall₂ (fun f₁ f₂ ↦ ∀ u : ℝ, 0 ≤ u → f₁ u = f₂ u)
          (L.map fun B ↦ F₁ (ofColex B)) (L.map fun B ↦ F₂ (ofColex B)) := by
      intro L F₁ F₂ hF
      induction L with
      | nil => exact List.Forall₂.nil
      | cons B L ih => exact List.Forall₂.cons (hF (ofColex B)) ih
    refine heq_on (hfor2 _ F_block (fun B u ↦ u ^ (B.card - 1) * P.real {ω | X u ω ∈ S})
      fun B u hu ↦ ?_) s hs.1.le
    dsimp only [F_block]; rw [max_eq_left hu]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hm0 : m ≠ 0 := by omega
    simp only [occupationTime_Icc_eq_Ioc, occupationTime_Ioc_eq_intervalIntegral _ le_rfl,
      intervalIntegral.integral_same, hm0, ne_eq, not_false_eq_true, zero_pow,
      integral_zero, Finset.sum_const_zero]
  · have hF_meas : ∀ B : Finset (Fin m), Measurable (F_block B) := fun B ↦
      (measurable_id.pow_const _).mul (measurable_levy_halfline_prob hX hS)
    have hpart_meas : ∀ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        Measurable (finpartitionVolConv ρ F_block) := fun ρ ↦
      measurable_volConvList fun h hh ↦ by
        rw [List.mem_map] at hh; rcases hh with ⟨B, _, rfl⟩; exact hF_meas _
    have hpart_bound : ∀ (ρ : Finpartition (Finset.univ : Finset (Fin m))) (T : ℝ), 0 ≤ T →
        ∃ C ≥ 0, ∀ s ∈ Set.Icc 0 T, |finpartitionVolConv ρ F_block s| ≤ C := by
      intro ρ T hT
      refine volConvList_bound_Icc (fun h hh ↦ by
          rw [List.mem_map] at hh; rcases hh with ⟨B, _, rfl⟩; exact hF_meas _) hT
        (fun h hh ↦ ?_)
      rw [List.mem_map] at hh; rcases hh with ⟨B, _, rfl⟩
      refine ⟨(T + 1) ^ ((ofColex B).card - 1), by positivity, fun s ⟨hs0, hsT⟩ ↦ ?_⟩
      dsimp only [F_block]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _), abs_of_nonneg measureReal_nonneg]
      calc s ^ ((ofColex B).card - 1) * P.real {ω | X (max s 0) ω ∈ S}
          ≤ s ^ ((ofColex B).card - 1) :=
            mul_le_of_le_one_right (pow_nonneg hs0 _) measureReal_le_one
        _ ≤ (T + 1) ^ ((ofColex B).card - 1) :=
            pow_le_pow_left₀ hs0 (by linarith) _
    have hterm : ∀ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        ContinuousOn (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, finpartitionVolConv ρ F_block s)
          (Set.Ioi 0) := by
      intro ρ r₀ (hr₀ : 0 < r₀)
      refine ContinuousAt.continuousWithinAt ?_
      have hT : 0 ≤ |r₀| + 1 := by positivity
      obtain ⟨C, hC, hbC⟩ := hpart_bound ρ (|r₀| + 1) hT
      let g_cut : ℝ → ℝ := (Set.Icc 0 (|r₀| + 1)).indicator (finpartitionVolConv ρ F_block)
      have hcut_cont : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g_cut s) :=
        continuous_intervalIntegral_of_bounded
          ((hpart_meas ρ).indicator measurableSet_Icc).aestronglyMeasurable hC
          (fun s ↦ by
            by_cases hs : s ∈ Set.Icc 0 (|r₀| + 1)
            · simp [g_cut, Set.indicator_of_mem hs, hbC s hs]
            · simp [g_cut, Set.indicator_of_notMem hs, hC])
      have hδ : 0 < min (r₀ / 2) 1 := lt_min (half_pos hr₀) zero_lt_one
      have hev : (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, finpartitionVolConv ρ F_block s) =ᶠ[𝓝 r₀]
          fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g_cut s := by
        filter_upwards [Metric.ball_mem_nhds r₀ hδ] with r hr
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have hlt_half : |r - r₀| < r₀ / 2 := hr.trans_le (min_le_left _ _)
        have hlt_one : |r - r₀| < 1 := hr.trans_le (min_le_right _ _)
        have hr0 : 0 ≤ r := by linarith [(abs_lt.mp hlt_half).1]
        have hr_le : r ≤ |r₀| + 1 := by
          have := le_abs_self r₀; linarith [(abs_lt.mp hlt_one).2]
        rw [intervalIntegral.integral_of_le hr0, intervalIntegral.integral_of_le hr0]
        refine setIntegral_congr_fun measurableSet_Ioc fun s ⟨hs0, hsr⟩ ↦ ?_
        have hmem : s ∈ Set.Icc 0 (|r₀| + 1) := ⟨hs0.le, hsr.trans hr_le⟩
        simp [g_cut, Set.indicator_of_mem hmem]
      exact hcut_cont.continuousAt.congr_of_eventuallyEq hev
    have hg_cont : ContinuousOn g (Set.Ioi 0) := by
      suffices h : ∀ S : Finset (Finpartition (Finset.univ : Finset (Fin m))),
          ContinuousOn (fun r ↦ ∑ ρ ∈ S, ∫ s in (0 : ℝ)..r, finpartitionVolConv ρ F_block s)
            (Set.Ioi 0) from h Finset.univ
      intro S
      induction S using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert ρ S hρ ih =>
        simp_rw [Finset.sum_insert hρ]
        exact (hterm ρ).add ih
    have hlap : ∀ q : ℝ, 0 < q →
        IntegrableOn (fun r ↦ Real.exp (-(q * r)) * f r) (Set.Ioi 0) ∧
        IntegrableOn (fun r ↦ Real.exp (-(q * r)) * g r) (Set.Ioi 0) ∧
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(q * r)) * f r =
          ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(q * r)) * g r := by
      intro q hq
      let Xr : ℝ≥0 → Ω → ℝ := fun r ω ↦ X (r : ℝ) ω
      have hXr : Measurable (fun p : Ω × ℝ≥0 ↦ Xr p.2 p.1) := by
        have heq : (fun p : Ω × ℝ≥0 ↦ Xr p.2 p.1) =
            fun p : Ω × ℝ≥0 ↦ X (max (p.2 : ℝ) 0) p.1 := by
          ext ⟨ω, r⟩; simp [Xr]
        rw [heq]; exact hX.measurable_uncurry.comp
          (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
      have hf_eq_Xr : ∀ r : ℝ, 0 ≤ r →
          f r = ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 r))
            (fun u ω ↦ Xr u.toNNReal ω) S ω) ^ m ∂P := by
        intro r _
        dsimp only [f]; congr 1; ext ω; congr 1; simp only [occupationTime_def]
        refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
        simp [Xr, Real.coe_toNNReal u hu.1]
      obtain ⟨hf_int_Xr, hf_lap_Xr⟩ := poisson_sampling_laplace_eq (P := P) hXr hS m hq
      have hf_int : IntegrableOn (fun r ↦ Real.exp (-(q * r)) * f r) (Set.Ioi 0) :=
        hf_int_Xr.congr_fun (fun r (hr : 0 < r) ↦ by rw [hf_eq_Xr r hr.le]) measurableSet_Ioi
      have hf_lap : (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(q * r)) * f r) =
          ((m.factorial : ℝ) / q ^ (m + 1)) *
            (P.prod (Measure.pi fun _ : Fin m ↦ expMeasure q)).real
              {p : Ω × (Fin m → ℝ) |
                ∀ k : Fin m, X (max (∑ i ∈ Finset.univ.filter (· ≤ k), p.2 i) 0) p.1 ∈ S} :=
        (setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
          rw [hf_eq_Xr r hr.le]).trans hf_lap_Xr
      rw [levy_poisson_joint_prob_eq hX hS hq hspitz] at hf_lap
      have hblock_int : ∀ B : Finset (Fin m), 1 ≤ B.card →
          IntegrableOn (fun s ↦ Real.exp (-(q * s)) * F_block B s) (Set.Ioi 0) := by
        intro B hB_pos
        have h_er : IntegrableOn (gammaPDFReal B.card q) (Set.Ioi 0) :=
          (TauCeti.Probability.integrable_gammaPDFReal (a := (B.card : ℝ))
            (Nat.cast_pos.mpr hB_pos) hq).integrableOn
        have heq_f : ∀ s ∈ Set.Ioi (0 : ℝ),
            Real.exp (-(q * s)) * F_block B s =
              (((B.card - 1).factorial : ℝ) / q ^ B.card) *
                (gammaPDFReal B.card q s * P.real {ω | X s ω ∈ S}) := by
          intro s (hs : 0 < s)
          dsimp only [F_block]
          rw [max_eq_left hs.le, TauCeti.Probability.gammaPDFReal_nat_eq hB_pos hs.le]
          field_simp [hq.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (B.card - 1))]
        have h_mul : IntegrableOn (fun s ↦
            P.real {ω | X (max s 0) ω ∈ S} * gammaPDFReal B.card q s) (Set.Ioi 0) := by
          refine h_er.bdd_mul (c := 1) (measurable_levy_halfline_prob hX hS).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        refine IntegrableOn.congr_fun
          (h_mul.const_mul (((B.card - 1).factorial : ℝ) / q ^ B.card)) ?_ measurableSet_Ioi
        intro s (hs : 0 < s)
        dsimp only
        rw [heq_f s hs, max_eq_left hs.le, mul_comm (gammaPDFReal B.card q s)]
      have hrho_lap : ∀ ρ : Finpartition (Finset.univ : Finset (Fin m)),
          IntegrableOn (fun r ↦ Real.exp (-(q * r)) *
            ∫ s in (0 : ℝ)..r, finpartitionVolConv ρ F_block s) (Set.Ioi 0) ∧
          (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(q * r)) *
            ∫ s in (0 : ℝ)..r, finpartitionVolConv ρ F_block s) =
            q⁻¹ * ∏ B ∈ ρ.parts, ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(q * s)) * F_block B s := by
        intro ρ
        obtain ⟨hconv_int, hconv_eq⟩ := laplace_finpartitionVolConv hm ρ fun B hB ↦
          hblock_int B (Finset.card_pos.mpr (ρ.nonempty_of_mem_parts hB))
        obtain ⟨h1_int, h1_eq⟩ := laplace_halfLineConv_one_left hq hconv_int
        exact ⟨h1_int, h1_eq.trans (by rw [hconv_eq])⟩
      have hg_int : IntegrableOn (fun r ↦ Real.exp (-(q * r)) * g r) (Set.Ioi 0) := by
        have heq_sum : (fun r ↦ Real.exp (-(q * r)) * g r) =
            fun r ↦ ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
              Real.exp (-(q * r)) * ∫ s in (0 : ℝ)..r, finpartitionVolConv ρ F_block s := by
          ext r; dsimp only [g]; rw [Finset.mul_sum]
        rw [heq_sum]
        exact integrable_finsetSum _ fun ρ _ ↦ (hrho_lap ρ).1
      have hg_lap : (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(q * r)) * g r) =
          q⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
            ∏ B ∈ ρ.parts, ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(q * s)) * F_block B s := by
        simp_rw [g, Finset.mul_sum]
        rw [integral_finsetSum _ fun ρ _ ↦ (hrho_lap ρ).1]
        exact Finset.sum_congr rfl fun ρ _ ↦ (hrho_lap ρ).2
      refine ⟨hf_int, hg_int, ?_⟩
      rw [hf_lap, hg_lap]
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hq_ne : q ≠ 0 := hq.ne'
      calc ((m.factorial : ℝ) / q ^ (m + 1)) *
            ((m.factorial : ℝ)⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
              ∏ B ∈ ρ.parts, q ^ B.card *
                ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(q * s)) *
                  (s ^ (B.card - 1) * P.real {ω | X s ω ∈ S}))
          = q⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
              q ^ (-m : ℤ) * ∏ B ∈ ρ.parts, q ^ B.card *
                ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(q * s)) *
                  (s ^ (B.card - 1) * P.real {ω | X s ω ∈ S}) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [pow_succ', zpow_neg, zpow_natCast]; field_simp [hfac_ne, hq_ne]
        _ = q⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
              ∏ B ∈ ρ.parts, ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(q * s)) * F_block B s := by
            congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [Finset.prod_mul_distrib]
            have hq_prod : q ^ (-m : ℤ) * ∏ B ∈ ρ.parts, q ^ B.card = 1 := by
              rw [Finset.prod_pow_eq_pow_sum, ρ.sum_card_parts, Finset.card_univ,
                Fintype.card_fin, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hq_ne)]
            rw [← mul_assoc, hq_prod, one_mul]
            refine Finset.prod_congr rfl fun B _ ↦ ?_
            refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
            dsimp only [F_block]; rw [max_eq_left hs.le]
    have heq_t := eq_of_laplace_eq_of_continuousOn
      (continuousOn_expectation_occupationTime_pow hX hS m)
      hg_cont (hlap 1 zero_lt_one).1 (hlap 1 zero_lt_one).2.1
      (fun q hq ↦ (hlap q (by linarith)).2.2) ht_pos
    exact heq_t.trans (hg_eq_pos t ht)

/-- **Theorem (`thm:occupation_time`, `eq:occupation_time`, strict half-line)**: for any
real-valued Lévy process `X`, `m ≥ 1`, and `t ≥ 0`, the `m`-th moment of the occupation time
`A_t = ∫_0^t 𝟙_{X_s > 0} ds` is
`𝔼[A_t^m] = ∑_{ρ ∈ 𝒫_m} ∫_0^t (⊛_{B ∈ ρ} (u ↦ u^{|B|-1} ℙ(X_u > 0)))(s) ds`. -/
theorem levy_occupationTime_moment_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω) ^ m ∂P =
      ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        ∫ s in (0 : ℝ)..t,
          finpartitionVolConv ρ
            (fun B u ↦ u ^ (B.card - 1) * P.real {ω | 0 < X u ω}) s :=
  levy_occupationTime_moment_of_spitzer hX measurableSet_Ioi hm ht
    (fun {_} _ {_} h_indep h_ident ↦ spitzer_survival_partition_pos h_indep h_ident m)

/-- **Theorem (`thm:occupation_time`, `eq:occupation_time`, weak half-line)**: for any
real-valued Lévy process `X`, `m ≥ 1`, and `t ≥ 0`, the `m`-th moment of the occupation time
`A_t = ∫_0^t 𝟙_{X_s ≥ 0} ds` is
`𝔼[A_t^m] = ∑_{ρ ∈ 𝒫_m} ∫_0^t (⊛_{B ∈ ρ} (u ↦ u^{|B|-1} ℙ(X_u ≥ 0)))(s) ds`. -/
theorem levy_occupationTime_moment_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ici 0) ω) ^ m ∂P =
      ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        ∫ s in (0 : ℝ)..t,
          finpartitionVolConv ρ
            (fun B u ↦ u ^ (B.card - 1) * P.real {ω | 0 ≤ X u ω}) s :=
  levy_occupationTime_moment_of_spitzer hX measurableSet_Ici hm ht
    (fun {_} _ {_} h_indep h_ident ↦ spitzer_survival_partition_nonneg h_indep h_ident m)

private lemma finset_univ_finpartition_fin1 :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) =
      {Finpartition.indiscrete Finset.univ_nonempty.ne_empty} := by
  ext ρ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext B
  have hne_u : (Finset.univ : Finset (Fin 1)).Nonempty := Finset.univ_nonempty
  simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
  refine ⟨fun hB ↦ Finset.Subset.antisymm (ρ.le hB) (fun x _ ↦ by
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (ρ.ne_empty hB)
    simpa [Subsingleton.elim x y] using hy), fun hB ↦ ?_⟩
  subst hB; obtain ⟨B₀, hB₀⟩ := ρ.parts_nonempty hne_u.ne_empty
  have heq : B₀ = Finset.univ := Finset.Subset.antisymm (ρ.le hB₀) (fun x _ ↦ by
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (ρ.ne_empty hB₀)
    simpa [Subsingleton.elim x y] using hy)
  exact heq ▸ hB₀

/-- **First moment formula (`eq:occupation_time_moments`, strict half-line)**:
`𝔼[∫_0^t 𝟙_{X_s > 0} ds] = ∫_0^t ℙ(X_s > 0) ds`. -/
theorem levy_occupationTime_first_moment_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω ∂P =
      ∫ s in (0 : ℝ)..t, P.real {ω | 0 < X s ω} := by
  have h1 := levy_occupationTime_moment_pos hX le_rfl ht
  simp only [pow_one] at h1
  rw [h1, finset_univ_finpartition_fin1, Finset.sum_singleton]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [finpartitionVolConv_apply, volConvList_singleton]

/-- **First moment formula (`eq:occupation_time_moments`, weak half-line)**:
`𝔼[∫_0^t 𝟙_{X_s ≥ 0} ds] = ∫_0^t ℙ(X_s ≥ 0) ds`. -/
theorem levy_occupationTime_first_moment_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ici 0) ω ∂P =
      ∫ s in (0 : ℝ)..t, P.real {ω | 0 ≤ X s ω} := by
  have h1 := levy_occupationTime_moment_nonneg hX le_rfl ht
  simp only [pow_one] at h1
  rw [h1, finset_univ_finpartition_fin1, Finset.sum_singleton]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [finpartitionVolConv_apply, volConvList_singleton]

private def fin2PairPartition : Finpartition (Finset.univ : Finset (Fin 2)) where
  parts := {{0}, {1}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega
    · exact absurd rfl hne
  sup_parts := by ext x; fin_cases x <;> simp
  bot_notMem := by simp

private lemma finset_univ_finpartition_fin2 :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) =
      {Finpartition.indiscrete Finset.univ_nonempty.ne_empty, fin2PairPartition} := by
  ext ρ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hcard_le : ρ.parts.card ≤ 2 := by simpa using ρ.card_parts_le_card
  have hcard_pos : 1 ≤ ρ.parts.card :=
    Finset.card_pos.mpr (ρ.parts_nonempty Finset.univ_nonempty.ne_empty)
  rcases (by omega : ρ.parts.card = 1 ∨ ρ.parts.card = 2) with h1 | h2c
  · left; obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
    ext C; simp only [Finpartition.indiscrete_parts, hB, Finset.mem_singleton]
    have hsup := ρ.sup_parts; rw [hB, Finset.sup_singleton, id_eq] at hsup; rw [← hsup]
  · right
    have hall_one : ∀ B ∈ ρ.parts, B.card = 1 := by
      intro B hB
      have hsum : ∑ C ∈ ρ.parts, C.card = 2 := by simpa using ρ.sum_card_parts
      have hpos_all : ∀ C ∈ ρ.parts, 1 ≤ C.card :=
        fun C hC ↦ Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (ρ.ne_empty hC))
      have herase := Finset.add_sum_erase ρ.parts (fun C ↦ C.card) hB
      have hcard_er : (ρ.parts.erase B).card = 1 := by rw [Finset.card_erase_of_mem hB, h2c]
      let r := ∑ C ∈ ρ.parts.erase B, C.card
      have hge : 1 ≤ r := hcard_er ▸ by
        simpa using Finset.sum_le_sum fun C hC ↦ hpos_all C (Finset.mem_of_mem_erase hC)
      have hsum' : B.card + r = 2 := herase.trans hsum
      have hB_pos : 1 ≤ B.card := hpos_all B hB
      omega
    have hsub : ρ.parts ⊆ ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))) := by
      intro B hB; obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hall_one B hB)
      fin_cases x <;> simp
    have heq_parts : ρ.parts = {{0}, {1}} :=
      Finset.eq_of_subset_of_card_le hsub (by simp [h2c])
    ext C; simp [fin2PairPartition, heq_parts]

private lemma finpartition_fin2_pair_volConv (p : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    finpartitionVolConv fin2PairPartition (fun B u ↦ u ^ (B.card - 1) * p u) s =
      ∫ u in (0 : ℝ)..s, p u * p (s - u) := by
  rw [finpartitionVolConv_apply]
  have h1 : (((fin2PairPartition.parts.image toColex).sort (· ≤ ·)).map fun B ↦
      fun u ↦ u ^ ((ofColex B).card - 1) * p u) =
      (((fin2PairPartition.parts.image toColex).sort (· ≤ ·)).map ofColex).map
        (fun B : Finset (Fin 2) ↦ fun u ↦ u ^ (B.card - 1) * p u) := by
    rw [List.map_map]; rfl
  rw [h1]
  have hnodup_l : (((fin2PairPartition.parts.image toColex).sort (· ≤ ·)).map ofColex).Nodup :=
    ((fin2PairPartition.parts.image toColex).sort_nodup _).map ofColex.injective
  have hperm : List.Perm
      (((fin2PairPartition.parts.image toColex).sort (· ≤ ·)).map ofColex) [{0}, {1}] := by
    refine (List.perm_ext_iff_of_nodup hnodup_l (by simp)).mpr fun B ↦ ?_
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun ⟨_, ⟨A, hA, rfl⟩, hAB⟩ ↦ ?_, fun hB ↦ ?_⟩
    · rw [ofColex_toColex] at hAB; subst hAB; simpa [fin2PairPartition] using hA
    · refine ⟨toColex B, ⟨B, by simpa [fin2PairPartition] using hB, rfl⟩, ofColex_toColex B⟩
  have hpair : ∀ {L : List (Finset (Fin 2))}, L.Nodup →
      List.Perm L [{0}, {1}] → L = [{0}, {1}] ∨ L = [{1}, {0}] := by
    intro L hnd hp
    cases L with
    | nil => simpa using hp.length_eq
    | cons x L =>
      cases L with
      | nil => simpa using hp.length_eq
      | cons y L =>
        cases L with
        | cons z L => simpa using hp.length_eq
        | nil =>
          have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
          have hx := hp.mem_iff.mp List.mem_cons_self
          have hy := hp.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · left; rfl
          · right; rfl
          · exact absurd rfl hxy
  rcases hpair hnodup_l hperm with h_eq | h_eq
  · rw [h_eq]; simp only [List.map_cons, List.map_nil, volConvList_cons_cons,
      volConvList_singleton, halfLineConv_eq_intervalIntegral _ _ hs]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; simp
  · rw [h_eq]; simp only [List.map_cons, List.map_nil, volConvList_cons_cons,
      volConvList_singleton, halfLineConv_eq_intervalIntegral _ _ hs]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; simp

/-- **Second moment formula (`eq:occupation_time_moments`, strict half-line)**:
`𝔼[A_t^2] = ∫_0^t s ℙ(X_s > 0) ds + ∫_0^t ∫_0^s ℙ(X_u > 0) ℙ(X_{s - u} > 0) du ds`. -/
theorem levy_occupationTime_second_moment_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ioi 0) ω) ^ 2 ∂P =
      (∫ s in (0 : ℝ)..t, s * P.real {ω | 0 < X s ω}) +
        ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s,
          P.real {ω | 0 < X u ω} * P.real {ω | 0 < X (s - u) ω} := by
  rw [levy_occupationTime_moment_pos hX (by norm_num) ht]
  have hne12 : Finpartition.indiscrete Finset.univ_nonempty.ne_empty ≠ fin2PairPartition :=
    fun h ↦ by
      have := congrArg (fun ρ ↦ ρ.parts.card) h; simp [fin2PairPartition] at this
  rw [finset_univ_finpartition_fin2, Finset.sum_pair hne12]
  congr 1
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [finpartitionVolConv_apply, volConvList_singleton]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    exact finpartition_fin2_pair_volConv (fun u ↦ P.real {ω | 0 < X u ω}) hs.1

/-- **Second moment formula (`eq:occupation_time_moments`, weak half-line)**:
`𝔼[A_t^2] = ∫_0^t s ℙ(X_s ≥ 0) ds + ∫_0^t ∫_0^s ℙ(X_u ≥ 0) ℙ(X_{s - u} ≥ 0) du ds`. -/
theorem levy_occupationTime_second_moment_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsLevyProcess P X) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (occupationTime (volume.restrict (Set.Icc 0 t)) X (Set.Ici 0) ω) ^ 2 ∂P =
      (∫ s in (0 : ℝ)..t, s * P.real {ω | 0 ≤ X s ω}) +
        ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s,
          P.real {ω | 0 ≤ X u ω} * P.real {ω | 0 ≤ X (s - u) ω} := by
  rw [levy_occupationTime_moment_nonneg hX (by norm_num) ht]
  have hne12 : Finpartition.indiscrete Finset.univ_nonempty.ne_empty ≠ fin2PairPartition :=
    fun h ↦ by
      have := congrArg (fun ρ ↦ ρ.parts.card) h; simp [fin2PairPartition] at this
  rw [finset_univ_finpartition_fin2, Finset.sum_pair hne12]
  congr 1
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [finpartitionVolConv_apply, volConvList_singleton]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    exact finpartition_fin2_pair_volConv (fun u ↦ P.real {ω | 0 ≤ X u ω}) hs.1

/-- Non-vacuity witness: on `unitPoissonProcess`, `X_s = N_s ≥ 0` a.s. for every `s ≥ 0`,
so `levy_occupationTime_first_moment_nonneg` evaluates `𝔼[∫_0^1 𝟙_{N_s ≥ 0} ds] = 1`. -/
theorem unitPoissonProcess_occupationTime_first_moment :
    let P := ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
    ∫ ω, occupationTime (volume.restrict (Set.Icc 0 1))
      unitPoissonProcess (Set.Ici 0) ω ∂P = 1 := by
  intro P
  have hX : IsLevyProcess P unitPoissonProcess :=
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
  rw [levy_occupationTime_first_moment_nonneg hX zero_le_one]
  have hone : ∀ s ∈ Set.Icc (0 : ℝ) 1, P.real {ω | 0 ≤ unitPoissonProcess s ω} = 1 := by
    intro s hs
    have hlaw := hasLaw_unitPoissonProcess hs.1
    rw [Measure.real, show {ω | 0 ≤ unitPoissonProcess s ω} =
        unitPoissonProcess s ⁻¹' Set.Ici 0 by rfl,
      ← Measure.map_apply (hX.measurable_eval hs.1) measurableSet_Ici, hlaw.map_eq,
      Measure.map_apply Measurable.of_discrete measurableSet_Ici]
    have hsub : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici 0 = Set.univ := by ext n; simp
    rw [hsub, measure_univ]; simp
  rw [intervalIntegral.integral_congr fun s hs ↦ hone s (by simpa using hs)]
  simp

end LevyOccupationMoments

end Papers.arxiv_2406_09886
