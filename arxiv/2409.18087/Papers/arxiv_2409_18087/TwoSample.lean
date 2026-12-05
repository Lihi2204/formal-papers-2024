module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas G. Underwood, Fabien Paillusson,
   "One and two sample Dvoretzky-Kiefer-Wolfowitz-Massart type inequalities for differing
   underlying distributions", arXiv:2409.18087, https://arxiv.org/abs/2409.18087. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18087.Defs
public import Papers.arxiv_2409_18087.MetricAndOneSample
public import Papers.arxiv_2409_18087.Integrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Two-Sample DKWM-Type Inequalities for Differing Underlying Distributions

This module formalizes the two-sample results of Underwood–Paillusson (arXiv:2409.18087):
- Lemma 2 (`lemma2_two_sample_integral_lower`): convolution lower bound via `mu1`;
- Proposition 2a (`prop2a_two_sample_inequality` and `prop2a_two_sample_inequality_eq`):
  first two-sample concentration bound (`twoSampleBound1` and `alpha1`);
- Lemma 4 (`lemma4_one_sided_sum_prob_ge` and `lemma4_one_sided_sum_prob_ge_symm`):
  one-sided convolution lower bounds via `mu2` over the clipped domain `omega2`;
- Proposition 2b (`prop2b_two_sample_inequality` and `prop2b_two_sample_inequality_eq`):
  sharper two-sample concentration bound (`twoSampleBound2` and `alpha2`);
- `two_sample_hypotheses_nonvacuous`: joint non-vacuity witness on distinct continuous
  probability distributions `Uniform(0, 1)` and `Uniform(1/2, 3/2)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2409_18087

/-! ### Integrability and Convolution Helpers -/

private lemma integrable_mu1 {n : ℕ} (hn : 0 < n) : Integrable (mu1 n) volume := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmeas : AEStronglyMeasurable (mu1 n) volume := (measurable_mu1 n).aestronglyMeasurable
  have hIic : IntegrableOn (mu1 n) (Iic (0 : ℝ)) volume := by
    have hzero : EqOn (mu1 n) (fun _ ↦ (0 : ℝ)) (Iic 0) := fun x hx ↦
      mu1_eq_zero_of_lt (hx.trans_lt (dkwmThreshold_pos hn))
    exact (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun hzero.symm
      measurableSet_Iic
  have hIoi : IntegrableOn (mu1 n) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (I := 1) (a := 0) (b := id)
      (l := atTop) ?_ tendsto_id ?_
    · intro b
      by_cases hb : 0 ≤ b
      · have hsub : Ioc 0 b ⊆ Icc 0 b := Ioc_subset_Icc_self
        have hfin : volume (Ioc (0 : ℝ) b) < ⊤ :=
          (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
        refine Measure.integrableOn_of_bounded hfin.ne hmeas (M := 8 * (n : ℝ) * b) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_of_nonneg (mu1_nonneg n x), mu1_def]
        split_ifs
        · have hx0 : 0 ≤ x := hx.1.le
          have hexp : Real.exp (-2 * (n : ℝ) * x ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
          have h1 : 8 * (n : ℝ) * x * Real.exp (-2 * (n : ℝ) * x ^ 2) ≤ 8 * (n : ℝ) * x :=
            mul_le_of_le_one_right (by positivity) hexp
          exact h1.trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))
        · positivity
      · rw [Ioc_eq_empty (by dsimp [id]; linarith)]
        exact integrableOn_empty
    · have hev : ∀ᶠ b : ℝ in atTop,
          (∫ x in (0 : ℝ)..b, ‖mu1 n x‖) = 1 - 2 * Real.exp (-2 * (n : ℝ) * b ^ 2) := by
        filter_upwards [eventually_ge_atTop (dkwmThreshold n)] with b hb
        have hb0 : 0 ≤ b := (dkwmThreshold_nonneg n).trans hb
        have hnorm : (fun x ↦ ‖mu1 n x‖) = mu1 n := funext fun x ↦
          Real.norm_of_nonneg (mu1_nonneg n x)
        rw [hnorm, integral_mu1_eq hn hb0]
        have hsq : (dkwmThreshold n) ^ 2 ≤ b ^ 2 := by nlinarith [dkwmThreshold_nonneg n]
        have hexp_le : Real.exp (-2 * (n : ℝ) * b ^ 2) ≤
            Real.exp (-2 * (n : ℝ) * (dkwmThreshold n) ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h2c : 2 * Real.exp (-2 * (n : ℝ) * (dkwmThreshold n) ^ 2) = 1 := by
          have hsq' : -2 * (n : ℝ) * (dkwmThreshold n) ^ 2 = -Real.log 2 := by
            linarith [two_mul_nat_mul_dkwmThreshold_sq hn]
          rw [hsq', Real.exp_neg, Real.exp_log zero_lt_two]
          norm_num
        exact max_eq_right (by linarith)
      have hlim_exp : Tendsto (fun b : ℝ ↦ Real.exp (-2 * (n : ℝ) * b ^ 2)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hpow : Tendsto (fun b : ℝ ↦ b ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hmul : Tendsto (fun b : ℝ ↦ 2 * (n : ℝ) * b ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * (n : ℝ)) hpow
        have hneg : Tendsto (fun b : ℝ ↦ -(2 * (n : ℝ) * b ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hmul
        simpa only [neg_mul] using hneg
      have hlim : Tendsto (fun b : ℝ ↦ 1 - 2 * Real.exp (-2 * (n : ℝ) * b ^ 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hlim_exp.const_mul (2 : ℝ))
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hunion : IntegrableOn (mu1 n) (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) volume := hIic.union hIoi
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

private lemma indicator_add_le_slice (z y : ℝ) :
    (fun x : ℝ ↦ ({p : ℝ × ℝ | p.1 + p.2 ≤ z}).indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
      (Iic (z - y)).indicator (1 : ℝ → ℝ) := by
  ext x
  by_cases h : x ≤ z - y
  · have hmem : (x, y) ∈ {p : ℝ × ℝ | p.1 + p.2 ≤ z} := by simp; linarith
    simp [Set.indicator, h, hmem]
  · have hnot : (x, y) ∉ {p : ℝ × ℝ | p.1 + p.2 ≤ z} := by simp; linarith
    simp [Set.indicator, h, hnot]

private lemma integrable_measureReal_Iic_sub (νU νV : Measure ℝ)
    [IsProbabilityMeasure νU] [IsProbabilityMeasure νV] (z : ℝ) :
    Integrable (fun y : ℝ ↦ νU.real (Iic (z - y))) νV := by
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ z}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hint1 : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (νU.prod νV) :=
    (integrable_const (1 : ℝ)).indicator hS
  refine hint1.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [indicator_add_le_slice z y, integral_indicator_one measurableSet_Iic]

private lemma measureReal_add_le_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V μ) (z : ℝ) :
    μ.real {ω | U ω + V ω ≤ z} =
      ∫ y, (μ.map U).real (Iic (z - y)) ∂(μ.map V) := by
  let νU : Measure ℝ := μ.map U
  let νV : Measure ℝ := μ.map V
  have : IsProbabilityMeasure νU :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νV :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ z}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hprod : μ.map (fun ω ↦ (U ω, V ω)) = νU.prod νV :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hind
  have hpre : (fun ω ↦ (U ω, V ω)) ⁻¹' S = {ω | U ω + V ω ≤ z} := rfl
  have hreal : μ.real {ω | U ω + V ω ≤ z} = (νU.prod νV).real S := by
    rw [← hpre, ← map_measureReal_apply (hU.prodMk hV) hS, hprod]
  rw [hreal, ← integral_indicator_one hS]
  have hint : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (νU.prod νV) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [MeasureTheory.integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [indicator_add_le_slice z y, integral_indicator_one measurableSet_Iic]

/-! ### Lemma 2 and Proposition 2a -/

/-- Lemma 2 (`1.tex:203-210`): for independent i.i.d. samples
`X : Fin n → Ω → ℝ` with law `F` and `Y : Fin m → Ω → ℝ` with law `G`,
`∫_{ω_1(z)} μ_1(n, x_F) μ_1(m, x_G) dx_F dx_G ≤ P(d(F_n, F) + d(G_m, G) ≤ z)`.
(Holds for all `z : ℝ`, including `z ≤ 1`.) -/
theorem lemma2_two_sample_integral_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {n m : ℕ} [NeZero n] [NeZero m]
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hmapX : ∀ i, μ.map (X i) = F) (hmapY : ∀ j, μ.map (Y j) = G)
    (hindepX : iIndepFun X μ) (hindepY : iIndepFun Y μ)
    (hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    (z : ℝ) :
    ∫ p in omega1 z, mu1 n p.1 * mu1 m p.2 ≤
      μ.real {ω | kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F +
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G ≤ z} := by
  let xF : Ω → ℝ := fun ω ↦ kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F
  let xG : Ω → ℝ := fun ω ↦ kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G
  have hxF : Measurable xF :=
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype F).comp (measurable_pi_iff.mpr hX)
  have hxG : Measurable xG :=
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype G).comp (measurable_pi_iff.mpr hY)
  have hind : IndepFun xF xG μ :=
    hindepXY.comp (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype F)
      (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype G)
  let νF : Measure ℝ := μ.map xF
  let νG : Measure ℝ := μ.map xG
  have : IsProbabilityMeasure νF :=
    (Measure.isProbabilityMeasure_map_iff hxF.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νG :=
    (Measure.isProbabilityMeasure_map_iff hxG.aemeasurable).mpr inferInstance
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ z}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hmu1n : Integrable (mu1 n) volume := integrable_mu1 (NeZero.pos n)
  have hmu1m : Integrable (mu1 m) volume := integrable_mu1 (NeZero.pos m)
  -- Step 1: apply two-sided DKWM to xF
  have hdkwF : ∀ y : ℝ, ∫ x in Iic (z - y), mu1 n x ≤ νF.real (Iic (z - y)) := fun y ↦ by
    rw [setIntegral_Iic_mu1_eq (NeZero.pos n) (z - y)]
    split_ifs with hzy
    · rw [← integral_mu1_eq (NeZero.pos n) hzy]
      have hmap_eq : νF.real (Iic (z - y)) = μ.real {ω | xF ω ≤ z - y} :=
        map_measureReal_apply hxF measurableSet_Iic
      rw [hmap_eq]
      exact recast_dkwm_two_sided hX hmapX hindepX hzy
    · exact measureReal_nonneg
  have hdkwG : ∀ x : ℝ, ∫ y in Iic (z - x), mu1 m y ≤ νG.real (Iic (z - x)) := fun x ↦ by
    rw [setIntegral_Iic_mu1_eq (NeZero.pos m) (z - x)]
    split_ifs with hzx
    · rw [← integral_mu1_eq (NeZero.pos m) hzx]
      have hmap_eq : νG.real (Iic (z - x)) = μ.real {ω | xG ω ≤ z - x} :=
        map_measureReal_apply hxG measurableSet_Iic
      rw [hmap_eq]
      exact recast_dkwm_two_sided hY hmapY hindepY hzx
    · exact measureReal_nonneg
  have hint_prod1 : Integrable (S.indicator fun p : ℝ × ℝ ↦ mu1 n p.1) (volume.prod νG) := by
    have hbase : Integrable (fun p : ℝ × ℝ ↦ mu1 n p.1 * (1 : ℝ)) (volume.prod νG) :=
      hmu1n.mul_prod (integrable_const (1 : ℝ))
    simpa only [mul_one] using hbase.indicator hS
  have hint_prod2 :
      Integrable (S.indicator fun p : ℝ × ℝ ↦ mu1 n p.1 * mu1 m p.2) (volume.prod volume) :=
    (hmu1n.mul_prod hmu1m).indicator hS
  have hnuF_int : Integrable (fun y : ℝ ↦ νF.real (Iic (z - y))) νG :=
    integrable_measureReal_Iic_sub νF νG z
  -- Evaluate inner x-integral of S.indicator (mu1 n ·.1)
  have hinner1 : ∀ y : ℝ,
      (∫ x, S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y) ∂volume) =
        ∫ x in Iic (z - y), mu1 n x := fun y ↦ by
    rw [← integral_indicator measurableSet_Iic]
    congr 1
    ext x
    by_cases h : x ≤ z - y
    · have hSmem : (x, y) ∈ S := by simp [S]; linarith
      simp [Set.indicator, h, hSmem]
    · have hSnot : (x, y) ∉ S := by simp [S]; linarith
      simp [Set.indicator, h, hSnot]
  -- Evaluate inner y-integral of S.indicator (mu1 n ·.1) wrt νG
  have hinner2 : ∀ x : ℝ,
      (∫ y, S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y) ∂νG) =
        mu1 n x * νG.real (Iic (z - x)) := fun x ↦ by
    have hslice : (fun y : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y)) =
        fun y ↦ mu1 n x * (Iic (z - x)).indicator (1 : ℝ → ℝ) y := by
      ext y
      by_cases h : y ≤ z - x
      · have hSmem : (x, y) ∈ S := by simp [S]; linarith
        simp [Set.indicator, h, hSmem]
      · have hSnot : (x, y) ∉ S := by simp [S]; linarith
        simp [Set.indicator, h, hSnot]
    rw [hslice, integral_const_mul, integral_indicator_one measurableSet_Iic]
  -- Evaluate inner y-integral of S.indicator (mu1 n ·.1 * mu1 m ·.2) wrt volume
  have hinner3 : ∀ x : ℝ,
      (∫ y, S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1 * mu1 m p.2) (x, y) ∂volume) =
        mu1 n x * ∫ y in Iic (z - x), mu1 m y := fun x ↦ by
    rw [← integral_indicator measurableSet_Iic, ← integral_const_mul]
    congr 1
    ext y
    by_cases h : y ≤ z - x
    · have hSmem : (x, y) ∈ S := by simp [S]; linarith
      simp [Set.indicator, h, hSmem]
    · have hSnot : (x, y) ∉ S := by simp [S]; linarith
      simp [Set.indicator, h, hSnot]
  have hstep1 :
      ∫ y, (∫ x, S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y) ∂volume) ∂νG ≤
        μ.real {ω | xF ω + xG ω ≤ z} := by
    rw [measureReal_add_le_eq_integral hxF hxG hind z]
    refine integral_mono hint_prod1.integral_prod_right hnuF_int fun y ↦ ?_
    rw [hinner1 y]
    exact hdkwF y
  have hswap :
      ∫ x, (∫ y, S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y) ∂νG) ∂volume =
        ∫ y, (∫ x, S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y) ∂volume) ∂νG :=
    MeasureTheory.integral_integral_swap
      (f := fun x y ↦ S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y))
      hint_prod1
  have hstep2 :
      ∫ p in S, mu1 n p.1 * mu1 m p.2 ≤
        ∫ x, (∫ y, S.indicator (fun p : ℝ × ℝ ↦ mu1 n p.1) (x, y) ∂νG) ∂volume := by
    rw [← integral_indicator hS, Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ hint_prod2]
    refine integral_mono hint_prod2.integral_prod_left hint_prod1.integral_prod_left fun x ↦ ?_
    rw [hinner3 x, hinner2 x]
    exact mul_le_mul_of_nonneg_left (hdkwG x) (mu1_nonneg n x)
  rw [← integral_omega1_eq_full (NeZero.pos n) (NeZero.pos m) z]
  exact hstep2.trans (hswap.le.trans hstep1)

/-- Proposition 2a (`1.tex:133-140`): first non-asymptotic
two-sample DKWM-type inequality for differing underlying distributions `F` and `G` and sample
sizes `n, m ≥ 1`, valid for all `z ≥ √(log(2)/2) * (n^{-1/2} + m^{-1/2})`. -/
theorem prop2a_two_sample_inequality
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {n m : ℕ} [NeZero n] [NeZero m]
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hmapX : ∀ i, μ.map (X i) = F) (hmapY : ∀ j, μ.map (Y j) = G)
    (hindepX : iIndepFun X μ) (hindepY : iIndepFun Y μ)
    (hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {z : ℝ}
    (hz : Real.sqrt (Real.log 2 / 2) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((m : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ z) :
    μ.real {ω | z < |kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
        kolmogorovSmirnovDist F G|} ≤
      twoSampleBound1 n m z := by
  have hz' : dkwmThreshold n + dkwmThreshold m ≤ z := by
    rwa [dkwmThreshold_add_eq n m]
  have hcor := corollary1_two_sample_prob_inequality (μ := μ) (F := F) (G := G) X Y z
  have hlem := lemma2_two_sample_integral_lower hX hY hmapX hmapY hindepX hindepY hindepXY z
  have heval := one_sub_integral_omega1_eq_twoSampleBound1 (NeZero.pos n) (NeZero.pos m) hz'
  let xF : Ω → ℝ := fun ω ↦ kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F
  let xG : Ω → ℝ := fun ω ↦ kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G
  have hmeas_le : MeasurableSet {ω | xF ω + xG ω ≤ z} :=
    measurableSet_le
      (((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype F).comp
        (measurable_pi_iff.mpr hX)).add
      ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype G).comp
        (measurable_pi_iff.mpr hY)))
      measurable_const
  have hcompl : {ω | z < xF ω + xG ω} = ({ω | xF ω + xG ω ≤ z})ᶜ := by
    ext ω
    simp
  have hprob_gt : μ.real {ω | z < xF ω + xG ω} = 1 - μ.real {ω | xF ω + xG ω ≤ z} := by
    rw [hcompl, probReal_compl_eq_one_sub hmeas_le]
  calc
    μ.real {ω | z < |kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
        kolmogorovSmirnovDist F G|}
        ≤ μ.real {ω | z < xF ω + xG ω} := hcor
    _ = 1 - μ.real {ω | xF ω + xG ω ≤ z} := hprob_gt
    _ ≤ 1 - ∫ p in omega1 z, mu1 n p.1 * mu1 m p.2 := by linarith
    _ = twoSampleBound1 n m z := heval

private lemma sqrt_log2_mul_sqrt_two_div_eq {n : ℕ} (hn : 0 < n) :
    Real.sqrt (Real.log 2) * Real.sqrt (2 / (n : ℝ)) =
      Real.sqrt (Real.log 2 / 2) *
        (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← dkwmThreshold_add_eq n n, dkwmThreshold_def, ← Real.sqrt_mul (Real.log_nonneg one_le_two)]
  have h2 : Real.sqrt (Real.log 2 / (2 * (n : ℝ))) + Real.sqrt (Real.log 2 / (2 * (n : ℝ))) =
      Real.sqrt (2 ^ 2) * Real.sqrt (Real.log 2 / (2 * (n : ℝ))) := by
    rw [Real.sqrt_sq zero_le_two]
    ring
  rw [h2, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hn'.ne']

/-- Equal-sample-size specialization of Proposition 2a (`1.tex:141-146`): for `m = n` and all `z
≥ √(log 2)`,
`P(√(n/2) |d(F_n, G_n) - d(F, G)| > z) ≤ α_1(z)`. -/
theorem prop2a_two_sample_inequality_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {n : ℕ} [NeZero n]
    {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hmapX : ∀ i, μ.map (X i) = F) (hmapY : ∀ j, μ.map (Y j) = G)
    (hindepX : iIndepFun X μ) (hindepY : iIndepFun Y μ)
    (hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {z : ℝ} (hz : Real.sqrt (Real.log 2) ≤ z) :
    μ.real {ω | z < Real.sqrt ((n : ℝ) / 2) * |kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
        kolmogorovSmirnovDist F G|} ≤
      alpha1 z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hinv : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 / (n : ℝ)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [h1, Real.sqrt_one]
  have hset :
      {ω | z < Real.sqrt ((n : ℝ) / 2) * |kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
          kolmogorovSmirnovDist F G|} =
      {ω | z * Real.sqrt (2 / (n : ℝ)) < |kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
          kolmogorovSmirnovDist F G|} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hmul : z * Real.sqrt (2 / (n : ℝ)) = z / Real.sqrt ((n : ℝ) / 2) := by
      rw [eq_div_iff hsqrt_pos.ne', mul_assoc, mul_comm (Real.sqrt (2 / (n : ℝ))), hinv, mul_one]
    rw [hmul, div_lt_iff₀' hsqrt_pos]
  have hz_scaled : Real.sqrt (Real.log 2 / 2) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((n : ℝ) ^ (-(1 / 2 : ℝ)))) ≤
      z * Real.sqrt (2 / (n : ℝ)) := by
    rw [← sqrt_log2_mul_sqrt_two_div_eq (NeZero.pos n)]
    exact mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
  have hz0 : 0 ≤ z := (Real.sqrt_nonneg _).trans hz
  rw [hset, ← twoSampleBound1_eq_alpha1 (NeZero.pos n) hz0]
  exact prop2a_two_sample_inequality hX hY hmapX hmapY hindepX hindepY hindepXY hz_scaled

/-! ### Lemma 4 and Proposition 2b -/

private lemma one_sided_sum_prob_ge_alpha3
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hV0 : ∀ ω, 0 ≤ V ω) (hind : IndepFun U V μ)
    (hdkwU : ∀ t : ℝ, dkwmThreshold n ≤ t → ∫ x in (0 : ℝ)..t, mu2 n x ≤ μ.real {ω | U ω ≤ t})
    (hdkwV : ∀ t : ℝ, dkwmThreshold m ≤ t → ∫ y in (0 : ℝ)..t, mu2 m y ≤ μ.real {ω | V ω ≤ t})
    {z : ℝ} (hz : dkwmThreshold n + dkwmThreshold m ≤ z) :
    alpha3 n m z ≤ μ.real {ω | U ω + V ω ≤ z} := by
  let νU : Measure ℝ := μ.map U
  let νV : Measure ℝ := μ.map V
  have : IsProbabilityMeasure νU :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νV :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hW : MeasurableSet (omega2 n m z) := measurableSet_omega2 n m z
  have hcn_pos : 0 < dkwmThreshold n := dkwmThreshold_pos hn
  have hcm_pos : 0 < dkwmThreshold m := dkwmThreshold_pos hm
  have hzn_ge : dkwmThreshold m ≤ z - dkwmThreshold n := by linarith
  have hzm_ge : dkwmThreshold n ≤ z - dkwmThreshold m := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hint_mu2_box : Integrable ((Icc 0 (max 0 z)).indicator (mu2 n)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_mu2 n).continuousOn.integrableOn_compact isCompact_Icc)
  have hint_prod1 :
      Integrable ((omega2 n m z).indicator fun p : ℝ × ℝ ↦ mu2 n p.1) (volume.prod νV) := by
    have hbase : Integrable (fun p : ℝ × ℝ ↦ (Icc 0 (max 0 z)).indicator (mu2 n) p.1 * (1 : ℝ))
        (volume.prod νV) :=
      hint_mu2_box.mul_prod (integrable_const (1 : ℝ))
    refine (hbase.indicator hW).congr (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ omega2 n m z
    · have hp1 : p.1 ∈ Icc 0 (max 0 z) := by
        rw [omega2_def] at hp
        exact ⟨hp.1, le_max_of_le_right (by linarith [hp.2.1, hp.2.2.1])⟩
      simp [Set.indicator, hp, hp1]
    · simp [Set.indicator, hp]
  have hint_prod2 :
      Integrable ((omega2 n m z).indicator fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2)
        (volume.prod volume) := by
    rw [integrable_indicator_iff hW]
    have hsub : omega2 n m z ⊆ Icc 0 (max 0 z) ×ˢ Icc 0 (max 0 z) := by
      intro ⟨x, y⟩ h
      rw [omega2_def] at h
      exact ⟨⟨h.1, le_max_of_le_right (by linarith [h.2.1, h.2.2.1])⟩,
        ⟨h.2.1, le_max_of_le_right (by linarith [h.1, h.2.2.1])⟩⟩
    have hcont : Continuous (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) :=
      ((continuous_mu2 n).comp continuous_fst).mul ((continuous_mu2 m).comp continuous_snd)
    rw [← Measure.volume_eq_prod]
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hnuU_int : Integrable (fun y : ℝ ↦ νU.real (Iic (z - y))) νV :=
    integrable_measureReal_Iic_sub νU νV z
  -- Step 1: bound inner x-integral by νU.real (Iic (z - y))
  have hbound1 : ∀ y : ℝ,
      (∫ x, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) ∂volume) ≤
        νU.real (Iic (z - y)) := fun y ↦ by
    by_cases hy : y ∈ Icc 0 (z - dkwmThreshold n)
    · let M : ℝ := min (z - y) (z - dkwmThreshold m)
      have hM_nonneg : 0 ≤ M := le_min (by linarith [hy.2]) (by linarith)
      have hM_le : M ≤ z - y := min_le_left _ _
      have hzy_ge : dkwmThreshold n ≤ z - y := by linarith [hy.2]
      have hslice : (fun x : ℝ ↦ (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y)) =
          (Icc 0 M).indicator (mu2 n) := by
        ext x
        have hiff : (x, y) ∈ omega2 n m z ↔ x ∈ Icc 0 M := by
          rw [omega2_def, mem_ofPred_eq, mem_Icc, le_min_iff]
          constructor
          · rintro ⟨hx0, _, hxy, hxm, _⟩
            exact ⟨hx0, by linarith, hxm⟩
          · rintro ⟨hx0, hxy, hxm⟩
            exact ⟨hx0, hy.1, by linarith, hxm, hy.2⟩
        by_cases hx : x ∈ Icc 0 M
        · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx]
      rw [hslice, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hM_nonneg]
      have hmono : ∫ x in (0 : ℝ)..M, mu2 n x ≤ ∫ x in (0 : ℝ)..(z - y), mu2 n x := by
        rw [intervalIntegral.integral_of_le hM_nonneg,
          intervalIntegral.integral_of_le (hM_nonneg.trans hM_le)]
        refine setIntegral_mono_set
          ((continuous_mu2 n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
          (Eventually.of_forall (Ioc_subset_Ioc_right hM_le))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact mu2_nonneg n hx.1.le
      have hmap_eq : νU.real (Iic (z - y)) = μ.real {ω | U ω ≤ z - y} :=
        map_measureReal_apply hU measurableSet_Iic
      rw [hmap_eq]
      exact hmono.trans (hdkwU (z - y) hzy_ge)
    · have hzero : ∀ x : ℝ,
          (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) = 0 := fun x ↦ by
        refine indicator_of_notMem ?_ _
        intro hmem
        rw [omega2_def] at hmem
        exact hy ⟨hmem.2.1, hmem.2.2.2.2⟩
      simp_rw [hzero, integral_zero]
      exact measureReal_nonneg
  have hstep1 :
      ∫ y, (∫ x, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) ∂volume) ∂νV ≤
        μ.real {ω | U ω + V ω ≤ z} := by
    rw [measureReal_add_le_eq_integral hU hV hind z]
    exact integral_mono hint_prod1.integral_prod_right hnuU_int hbound1
  have hswap :
      ∫ x, (∫ y, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) ∂νV) ∂volume =
        ∫ y, (∫ x, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) ∂volume) ∂νV :=
    MeasureTheory.integral_integral_swap
      (f := fun x y ↦ (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y))
      hint_prod1
  -- Step 2: bound inner y-integral using one-sided DKWM for V
  have hbound2 : ∀ x : ℝ,
      (∫ y, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) (x, y) ∂volume) ≤
        ∫ y, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) ∂νV := fun x ↦ by
    by_cases hx : x ∈ Icc 0 (z - dkwmThreshold m)
    · let N : ℝ := min (z - x) (z - dkwmThreshold n)
      have hN_ge : dkwmThreshold m ≤ N := le_min (by linarith [hx.2]) hzn_ge
      have hN_nonneg : 0 ≤ N := hcm_pos.le.trans hN_ge
      have hiff : ∀ y : ℝ, (x, y) ∈ omega2 n m z ↔ y ∈ Icc 0 N := fun y ↦ by
        rw [omega2_def, mem_ofPred_eq, mem_Icc, le_min_iff]
        constructor
        · rintro ⟨_, hy0, hxy, _, hyn⟩
          exact ⟨hy0, by linarith, hyn⟩
        · rintro ⟨hy0, hxy, hyn⟩
          exact ⟨hx.1, hy0, by linarith, hx.2, hyn⟩
      have hslice_lhs :
          (fun y : ℝ ↦ (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) (x, y)) =
            (Icc 0 N).indicator (fun y ↦ mu2 n x * mu2 m y) := by
        ext y
        by_cases hy : y ∈ Icc 0 N
        · rw [indicator_of_mem ((hiff y).mpr hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (mt (hiff y).mp hy), indicator_of_notMem hy]
      have hslice_rhs :
          (fun y : ℝ ↦ (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y)) =
            fun y ↦ mu2 n x * (Icc 0 N).indicator (1 : ℝ → ℝ) y := by
        ext y
        by_cases hy : y ∈ Icc 0 N
        · rw [indicator_of_mem ((hiff y).mpr hy), indicator_of_mem hy]
          simp
        · rw [indicator_of_notMem (mt (hiff y).mp hy), indicator_of_notMem hy]
          simp
      rw [hslice_lhs, hslice_rhs, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hN_nonneg, intervalIntegral.integral_const_mul,
        integral_const_mul, integral_indicator_one measurableSet_Icc]
      have hV_eq : νV.real (Icc 0 N) = μ.real {ω | V ω ≤ N} := by
        rw [map_measureReal_apply hV measurableSet_Icc]
        congr 1
        ext ω
        simp [hV0 ω]
      rw [hV_eq]
      exact mul_le_mul_of_nonneg_left (hdkwV N hN_ge) (mu2_nonneg n hx.1)
    · have hzero1 : ∀ y : ℝ,
          (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1 * mu2 m p.2) (x, y) = 0 :=
        fun y ↦ by
        refine indicator_of_notMem ?_ _
        intro hmem
        rw [omega2_def] at hmem
        exact hx ⟨hmem.1, hmem.2.2.2.1⟩
      have hzero2 : ∀ y : ℝ,
          (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) = 0 := fun y ↦ by
        refine indicator_of_notMem ?_ _
        intro hmem
        rw [omega2_def] at hmem
        exact hx ⟨hmem.1, hmem.2.2.2.1⟩
      simp_rw [hzero1, hzero2, integral_zero]
      exact le_rfl
  have hstep2 :
      alpha3 n m z ≤
        ∫ x, (∫ y, (omega2 n m z).indicator (fun p : ℝ × ℝ ↦ mu2 n p.1) (x, y) ∂νV) ∂volume := by
    rw [alpha3_def, ← integral_indicator hW, Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ hint_prod2]
    exact integral_mono hint_prod2.integral_prod_left hint_prod1.integral_prod_left hbound2
  exact hstep2.trans (hswap.le.trans hstep1)

/-- Lemma 4 (`1.tex:308-316`): for independent i.i.d. samples `X`
(law `F`) and `Y` (law `G`) and all `z ≥ √(log(2)/2) * (n^{-1/2} + m^{-1/2})`,
`α_3(n, m, z) ≤ P(x_F^+ + x_G^- ≤ z)`. -/
theorem lemma4_one_sided_sum_prob_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {n m : ℕ} [NeZero n] [NeZero m]
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hmapX : ∀ i, μ.map (X i) = F) (hmapY : ∀ j, μ.map (Y j) = G)
    (hindepX : iIndepFun X μ) (hindepY : iIndepFun Y μ)
    (hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {z : ℝ}
    (hz : Real.sqrt (Real.log 2 / 2) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((m : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ z) :
    alpha3 n m z ≤
      μ.real {ω | ksPos
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F +
        ksPos G
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) ≤ z} := by
  have hz' : dkwmThreshold n + dkwmThreshold m ≤ z := by
    rwa [dkwmThreshold_add_eq n m]
  exact one_sided_sum_prob_ge_alpha3 (NeZero.pos n) (NeZero.pos m)
    ((measurable_ksPos_empirical_right F).comp (measurable_pi_iff.mpr hX))
    ((measurable_ksPos_empirical_left G).comp (measurable_pi_iff.mpr hY))
    (fun _ ↦ ksPos_nonneg _ _)
    (hindepXY.comp (measurable_ksPos_empirical_right F) (measurable_ksPos_empirical_left G))
    (fun _ ht ↦ recast_dkwm_one_sided_pos hX hmapX hindepX ht)
    (fun _ ht ↦ recast_dkwm_one_sided_neg hY hmapY hindepY ht)
    hz'

/-- Companion symmetric bound of Lemma 4 (`1.tex:317`):
`α_3(n, m, z) ≤ P(x_F^- + x_G^+ ≤ z)` for all `z ≥ √(log(2)/2) * (n^{-1/2} + m^{-1/2})`. -/
theorem lemma4_one_sided_sum_prob_ge_symm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {n m : ℕ} [NeZero n] [NeZero m]
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hmapX : ∀ i, μ.map (X i) = F) (hmapY : ∀ j, μ.map (Y j) = G)
    (hindepX : iIndepFun X μ) (hindepY : iIndepFun Y μ)
    (hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {z : ℝ}
    (hz : Real.sqrt (Real.log 2 / 2) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((m : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ z) :
    alpha3 n m z ≤
      μ.real {ω | ksPos F
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) +
        ksPos
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G ≤ z} := by
  have hz' : dkwmThreshold n + dkwmThreshold m ≤ z := by
    rwa [dkwmThreshold_add_eq n m]
  exact one_sided_sum_prob_ge_alpha3 (NeZero.pos n) (NeZero.pos m)
    ((measurable_ksPos_empirical_left F).comp (measurable_pi_iff.mpr hX))
    ((measurable_ksPos_empirical_right G).comp (measurable_pi_iff.mpr hY))
    (fun _ ↦ ksPos_nonneg _ _)
    (hindepXY.comp (measurable_ksPos_empirical_left F) (measurable_ksPos_empirical_right G))
    (fun _ ht ↦ recast_dkwm_one_sided_neg hX hmapX hindepX ht)
    (fun _ ht ↦ recast_dkwm_one_sided_pos hY hmapY hindepY ht)
    hz'

/-- Proposition 2b (`1.tex:151-159`): sharper non-asymptotic
two-sample DKWM-type inequality for differing underlying distributions `F` and `G` and sample
sizes `n, m ≥ 1`, valid for all `z ≥ √(log(2)/2) * (n^{-1/2} + m^{-1/2})`. -/
theorem prop2b_two_sample_inequality
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {n m : ℕ} [NeZero n] [NeZero m]
    {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hmapX : ∀ i, μ.map (X i) = F) (hmapY : ∀ j, μ.map (Y j) = G)
    (hindepX : iIndepFun X μ) (hindepY : iIndepFun Y μ)
    (hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {z : ℝ}
    (hz : Real.sqrt (Real.log 2 / 2) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((m : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ z) :
    μ.real {ω | z < |kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
        kolmogorovSmirnovDist F G|} ≤
      twoSampleBound2 n m z := by
  have hz' : dkwmThreshold n + dkwmThreshold m ≤ z := by
    rwa [dkwmThreshold_add_eq n m]
  rw [twoSampleBound2_def, ← two_sub_two_mul_alpha3_eq (NeZero.pos n) (NeZero.pos m) hz']
  refine le_min (by simp) ?_
  have hcor := corollary2_two_sample_one_sided_prob_inequality (μ := μ) (F := F) (G := G) X Y z
  have h1 := lemma4_one_sided_sum_prob_ge hX hY hmapX hmapY hindepX hindepY hindepXY hz
  have h2 := lemma4_one_sided_sum_prob_ge_symm hX hY hmapX hmapY hindepX hindepY hindepXY hz
  let A : Set Ω := {ω | ksPos
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F +
    ksPos G
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) ≤ z}
  let B : Set Ω := {ω | ksPos F
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) +
    ksPos
      (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G ≤ z}
  have hAm : MeasurableSet A :=
    measurableSet_le
      (((measurable_ksPos_empirical_right F).comp (measurable_pi_iff.mpr hX)).add
        ((measurable_ksPos_empirical_left G).comp (measurable_pi_iff.mpr hY)))
      measurable_const
  have hBm : MeasurableSet B :=
    measurableSet_le
      (((measurable_ksPos_empirical_left F).comp (measurable_pi_iff.mpr hX)).add
        ((measurable_ksPos_empirical_right G).comp (measurable_pi_iff.mpr hY)))
      measurable_const
  have hunion_eq :
      {ω | z < max
        (ksPos
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) F +
          ksPos G
            (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ))
        (ksPos F
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) +
          ksPos
            (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) G)} =
      Aᶜ ∪ Bᶜ := by
    ext ω
    simp [A, B]
  have hAc : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hAm
  have hBc : μ.real Bᶜ = 1 - μ.real B := probReal_compl_eq_one_sub hBm
  have hunion_le : μ.real (Aᶜ ∪ Bᶜ) ≤ μ.real Aᶜ + μ.real Bᶜ := measureReal_union_le Aᶜ Bᶜ
  rw [hunion_eq] at hcor
  linarith

/-- Equal-sample-size specialization of Proposition 2b (`1.tex:160-165`): for `m = n` and all `z
≥ √(log 2)`,
`P(√(n/2) |d(F_n, G_n) - d(F, G)| > z) ≤ α_2(z)`. -/
theorem prop2b_two_sample_inequality_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {n : ℕ} [NeZero n]
    {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hmapX : ∀ i, μ.map (X i) = F) (hmapY : ∀ j, μ.map (Y j) = G)
    (hindepX : iIndepFun X μ) (hindepY : iIndepFun Y μ)
    (hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ)
    {z : ℝ} (hz : Real.sqrt (Real.log 2) ≤ z) :
    μ.real {ω | z < Real.sqrt ((n : ℝ) / 2) * |kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
        kolmogorovSmirnovDist F G|} ≤
      alpha2 z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hinv : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (2 / (n : ℝ)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [h1, Real.sqrt_one]
  have hset :
      {ω | z < Real.sqrt ((n : ℝ) / 2) * |kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
          kolmogorovSmirnovDist F G|} =
      {ω | z * Real.sqrt (2 / (n : ℝ)) < |kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Y j ω) : Measure ℝ) -
          kolmogorovSmirnovDist F G|} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hmul : z * Real.sqrt (2 / (n : ℝ)) = z / Real.sqrt ((n : ℝ) / 2) := by
      rw [eq_div_iff hsqrt_pos.ne', mul_assoc, mul_comm (Real.sqrt (2 / (n : ℝ))), hinv, mul_one]
    rw [hmul, div_lt_iff₀' hsqrt_pos]
  have hz_scaled : Real.sqrt (Real.log 2 / 2) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ))) + ((n : ℝ) ^ (-(1 / 2 : ℝ)))) ≤
      z * Real.sqrt (2 / (n : ℝ)) := by
    rw [← sqrt_log2_mul_sqrt_two_div_eq (NeZero.pos n)]
    exact mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
  have hz0 : 0 ≤ z := (Real.sqrt_nonneg _).trans hz
  rw [hset, ← twoSampleBound2_eq_alpha2 (NeZero.pos n) hz0]
  exact prop2b_two_sample_inequality hX hY hmapX hmapY hindepX hindepY hindepXY hz_scaled

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity of the standing two-sample hypotheses: for all `n, m : ℕ`, there exist a
probability space, distinct continuous-CDF probability measures `F ≠ G` on `ℝ`, and independent
i.i.d. samples `X : Fin n → Ω → ℝ` (law `F`) and `Y : Fin m → Ω → ℝ` (law `G`) satisfying all
hypotheses of Propositions 1, 2a, and 2b. -/
theorem two_sample_hypotheses_nonvacuous (n m : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F G : Measure ℝ) (_ : IsProbabilityMeasure F) (_ : IsProbabilityMeasure G)
      (X : Fin n → Ω → ℝ) (Y : Fin m → Ω → ℝ),
      Continuous (cdf F) ∧ Continuous (cdf G) ∧ F ≠ G ∧
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      (∀ i, μ.map (X i) = F) ∧ (∀ j, μ.map (Y j) = G) ∧
      iIndepFun X μ ∧ iIndepFun Y μ ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ := by
  let F : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let G : Measure ℝ := TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2)
  have h01 : (0 : ℝ) < 1 := by norm_num
  have h12 : (1 / 2 : ℝ) < 3 / 2 := by norm_num
  have hFprob : IsProbabilityMeasure F :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h01
  have hGprob : IsProbabilityMeasure G :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h12
  let μX : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F
  let μY : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ G
  let μ : Measure ((Fin n → ℝ) × (Fin m → ℝ)) := μX.prod μY
  let X : Fin n → (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun i ω ↦ ω.1 i
  let Y : Fin m → (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun j ω ↦ ω.2 j
  have hFcont : Continuous (cdf F) := by
    have hfun : (cdf F : ℝ → ℝ) = fun t ↦ max 0 (min 1 t) := by
      ext t
      rw [TauCeti.Probability.cdf_uniformMeasure h01 t]
      split_ifs with h1 h2
      · rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
      · rw [min_eq_left h2, max_eq_right zero_le_one]
      · push Not at h1 h2
        rw [min_eq_right h2.le, max_eq_right h1.le]
        ring
    rw [hfun]
    fun_prop
  have hGcont : Continuous (cdf G) := by
    have hfun : (cdf G : ℝ → ℝ) = fun t ↦ max 0 (min 1 (t - 1 / 2)) := by
      ext t
      rw [TauCeti.Probability.cdf_uniformMeasure h12 t]
      have hdenom : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
      rw [hdenom, div_one]
      split_ifs with h1 h2
      · have hle : t - 1 / 2 ≤ 0 := by linarith
        rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
      · have hge : 1 ≤ t - 1 / 2 := by linarith
        rw [min_eq_left hge, max_eq_right zero_le_one]
      · push Not at h1 h2
        rw [min_eq_right (by linarith : t - 1 / 2 ≤ 1),
          max_eq_right (by linarith : 0 ≤ t - 1 / 2)]
    rw [hfun]
    fun_prop
  have hFG_ne : F ≠ G := by
    intro heq
    have hval : cdf F (1 / 2) = cdf G (1 / 2) := by rw [heq]
    rw [TauCeti.Probability.cdf_uniformMeasure h01, TauCeti.Probability.cdf_uniformMeasure h12]
      at hval
    norm_num at hval
  have hX : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hY : ∀ j, Measurable (Y j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hmap_fst : μ.map Prod.fst = μX := by simp [μ, Measure.map_fst_prod]
  have hmap_snd : μ.map Prod.snd = μY := by simp [μ, Measure.map_snd_prod]
  have hmapX : ∀ i, μ.map (X i) = F := fun i ↦ by
    change μ.map ((fun u : Fin n → ℝ ↦ u i) ∘ Prod.fst) = F
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, hmap_fst]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ F) i).map_eq
  have hmapY : ∀ j, μ.map (Y j) = G := fun j ↦ by
    change μ.map ((fun v : Fin m → ℝ ↦ v j) ∘ Prod.snd) = G
    rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, hmap_snd]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ G) j).map_eq
  have hindepX : iIndepFun X μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)]
    have hfun : (fun ω i ↦ X i ω) = Prod.fst := rfl
    rw [hfun, hmap_fst]
    simp_rw [hmapX]
    rfl
  have hindepY : iIndepFun Y μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hY j).aemeasurable)]
    have hfun : (fun ω j ↦ Y j ω) = Prod.snd := rfl
    rw [hfun, hmap_snd]
    simp_rw [hmapY]
    rfl
  have hindepXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hid : (fun ω : (Fin n → ℝ) × (Fin m → ℝ) ↦ (ω.1, ω.2)) = id := rfl
    rw [hid, Measure.map_id, hmap_fst, hmap_snd]
  exact ⟨(Fin n → ℝ) × (Fin m → ℝ), inferInstance, μ, inferInstance, F, G, hFprob, hGprob,
    X, Y, hFcont, hGcont, hFG_ne, hX, hY, hmapX, hmapY, hindepX, hindepY, hindepXY⟩

end Papers.arxiv_2409_18087
