module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, S. M. Sunoj, Sabana
   Anwar, "On weighted failure rate, its means and associated quantile version",
   arXiv:2404.06909v1, https://arxiv.org/abs/2404.06909v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06909.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Hazard
import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# Exponential and Proportionality Characterizations via Weighted Means of Failure Rates

Formalization of `arXiv:2404.06909v1`, Subsection 2.1 (`main.tex`,
lines 134–195): exponential and constant-mean characterizations via `weightedAFR`, `weightedGFR`,
and `weightedHFR`, proportionality ODE characterizations, power-weight Weibull specializations, and
weight-independent monotonicity criteria.

## Main declarations

- **Exponential**: `tfae_const_of_weightedMeans`, `const_iff_weightedAFR_eq_weightedGFR`,
  `const_iff_weightedGFR_eq_weightedHFR`, `const_iff_weightedAFR_eq_weightedHFR`,
  `weightedAFR_eq_const_iff`, `weightedGFR_eq_const_iff`, `weightedHFR_eq_const_iff`,
  `tfae_expMeasure_of_weightedMeans`, `exists_expMeasure_iff_weightedAFR_eq_weightedGFR`,
  `exists_expMeasure_iff_weightedGFR_eq_weightedHFR`,
  `exists_expMeasure_iff_weightedAFR_eq_weightedHFR`, `eq_expMeasure_iff_weightedAFR_eq_const`,
  `eq_expMeasure_iff_weightedGFR_eq_const`, `eq_expMeasure_iff_weightedHFR_eq_const`,
  `expMeasure_satisfies_weightedMeans_hyps`.
- **Proportionality & erratum**: `weightedAFR_eq_mul_iff`, `weightedGFR_eq_mul_iff`,
  `weightedGFR_eq_mul_iff_neg_log`, `weightedHFR_eq_mul_iff`, `weightedHFR_eq_mul_iff_source_form`,
  `weightedHFR_eq_mul_source_erratum_at_one`.
- **Weibull & monotonicity**: `hazardRate_weibullMeasure_eq_power_weight_AFR`,
  `weightedAFR_pow_weibullMeasure`, `hazardRate_weibullMeasure_eq_power_weight_GFR`,
  `weightedGFR_pow_weibullMeasure`, `hazardRate_weibullMeasure_eq_power_weight_HFR`,
  `weightedHFR_pow_weibullMeasure`, `monotoneOn_iff_le_one_of_weightedAFR_eq_mul`,
  `antitoneOn_iff_one_le_of_weightedAFR_eq_mul`, `monotoneOn_iff_le_one_of_weightedGFR_eq_mul`,
  `antitoneOn_iff_one_le_of_weightedGFR_eq_mul`, `monotoneOn_iff_le_one_of_weightedHFR_eq_mul`,
  `antitoneOn_iff_one_le_of_weightedHFR_eq_mul`, `exp_weight_neg_prob_measure_afr_witness`,
  `exp_weight_pos_prob_measure_afr_witness`, `not_tendsto_integral_exp_weight_pos_of_one_lt`.

## Source correspondence

- `main.tex` (lines 136–175): Proposition 2.1 and constant-mean characterizations.
- `main.tex` (lines 177–186, 188, 194): Proposition 2.2, Weibull specialization
  ($w(x) = x^n$, rate parameterization $h(x) = \alpha\beta x^{\beta-1}$ with $\alpha = s^{-\beta}$),
  exponential-weight ($w(x) = e^{nx}$) analysis, and Remark 2.1.

## Formalization Notes

- In `main.tex` (line 183, Proposition 2.2(iii)), the solution of $H^w(x) = c h(x)$ is written as
  $h(x) = \bigl(\frac{1}{kc} \int_0^x w(u)\,du\bigr)^{1 - c}$, which collapses to $h(x) = 1$ at
  $c = 1$ and misses positive constants $h(x) = k \neq 1$. The repaired formula
  $h(x) = k \bigl(\int_0^x w(u)\,du\bigr)^{1 - c}$ ($k > 0$) holds for all $c > 0$
  (`weightedHFR_eq_mul_iff`), agrees with the source form for $c \neq 1$
  (`weightedHFR_eq_mul_iff_source_form`), and `weightedHFR_eq_mul_source_erratum_at_one` gives a
  counterexample at $c = 1$ via `expMeasure 2`.
- In `main.tex` (line 188), following Proposition 2.2, the paper asserts without restriction on $n$
  or $a$ that choosing $w(x) = e^{nx}$ produces a failure rate $h(x)$ that does not correspond to a
  well-defined probability distribution. For $w(x) = e^{nx}$ with $n < 0$, or with $n > 0$ and
  $0 < a \le 1$, the resulting $h(x)$ has $\int_0^x h(u)\,\mathrm{d}u \to +\infty$ and defines a
  genuine probability law (`exp_weight_neg_prob_measure_afr_witness` at $n = -1, a = 1/2$ and
  `exp_weight_pos_prob_measure_afr_witness` at $n = 1, a = 1/2$); failure occurs specifically when
  $n > 0$ and $a > 1$ (`not_tendsto_integral_exp_weight_pos_of_one_lt`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_06909

/-! ### 1. Analytic helpers on `(0, ∞)` -/

section Helpers

private lemma intervalIntegrable_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : IntervalIntegrable f volume 0 x :=
  (hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx

private lemma intervalIntegral_pos_Ici {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) {x : ℝ} (hx : 0 < x) : 0 < ∫ u in (0 : ℝ)..x, w u :=
  intervalIntegral.integral_pos hx (hw_cont.mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ (hw_pos u hu.1).le) ⟨x, ⟨hx.le, le_rfl⟩, hw_pos x hx⟩

private lemma strictMonoOn_primitive_Ici {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) : StrictMonoOn (fun x ↦ ∫ u in (0 : ℝ)..x, w u) (Set.Ioi 0) := by
  intro x hx y hy hxy; have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hcont_xy : ContinuousOn w (Set.Icc x y) := hw_cont.mono fun u hu ↦ hx0.le.trans hu.1
  have hpos_xy := intervalIntegral.integral_pos hxy hcont_xy
    (fun u hu ↦ (hw_pos u (hx0.trans hu.1)).le)
    ⟨y, ⟨hxy.le, le_rfl⟩, hw_pos y (Set.mem_Ioi.mp hy)⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_Ici hw_cont hx0.le)
    (hcont_xy.intervalIntegrable_of_Icc hxy.le)]

private lemma hasDerivAt_integral_right_Ioi {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_int : ∀ x > 0, IntervalIntegrable f volume 0 x) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf_int x hx)
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((hf_cont x hx).continuousAt (Ioi_mem_nhds hx))

private lemma hasDerivAt_primitive_Ici {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    {x : ℝ} (hx : 0 < x) : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, w u) (w x) x :=
  hasDerivAt_integral_right_Ioi (hw_cont.mono Set.Ioi_subset_Ici_self)
    (fun _ ht ↦ intervalIntegrable_Ici hw_cont ht.le) hx

private lemma continuousOn_primitive_Ici {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, w u) (Set.Icc 0 x) :=
  Set.uIcc_of_le hx ▸ intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_Ici hw_cont hx) left_mem_uIcc

private lemma tendsto_primitive_Ici_nhdsGT_zero {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0)) :
    Tendsto (fun ε ↦ ∫ u in (0 : ℝ)..ε, w u) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, w u) (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 0) := by
    simpa [intervalIntegral.integral_same] using
      ((continuousOn_primitive_Ici hw_cont (zero_le_one : (0 : ℝ) ≤ 1)) 0
        ⟨le_rfl, zero_le_one⟩).tendsto
  exact h0.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self))

private lemma intervalIntegral_eq_of_hasDerivAt_nhdsGT_zero {f F : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_int : IntervalIntegrable f volume 0 x) (hF_cont : ContinuousOn F (Set.Icc 0 x))
    (hF_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt F (f t) t) (hF_lim : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    ∫ u in (0 : ℝ)..x, f u = F x := by
  have hftc : ∀ ε ∈ Set.Ioo 0 x, ∫ u in ε..x, f u = F x - F ε := fun ε hε ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
      (hF_cont.mono (Set.Icc_subset_Icc hε.1.le le_rfl))
      (fun t ht ↦ hF_deriv t ⟨hε.1.trans ht.1, ht.2⟩)
      (hf_int.mono_set (Set.uIcc_subset_uIcc (a₁ := ε) (b₁ := x) (a₂ := 0) (b₂ := x)
        (Set.uIcc_of_le hx.le ▸ ⟨hε.1.le, hε.2.le⟩) right_mem_uIcc))
  have hcont : ContinuousOn (fun ε ↦ (∫ u in (0 : ℝ)..x, f u) - ∫ u in (0 : ℝ)..ε, f u)
      (Set.Icc 0 x) := continuousOn_const.sub (Set.uIcc_of_le hx.le ▸
    intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc)
  have h0 : Tendsto (fun ε ↦ (∫ u in (0 : ℝ)..x, f u) - ∫ u in (0 : ℝ)..ε, f u)
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..x, f u)) := by
    have ht := (hcont 0 ⟨le_rfl, hx.le⟩).tendsto
    simp only [intervalIntegral.integral_same, sub_zero] at ht
    exact ht.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hx) Set.Ioo_subset_Icc_self))
  have hlimL : Tendsto (fun ε ↦ ∫ u in ε..x, f u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..x, f u)) := by
    refine h0.congr' (Eventually.mono (Ioo_mem_nhdsGT hx) fun ε hε ↦ ?_)
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (Set.uIcc_subset_uIcc (a₁ := (0 : ℝ)) (b₁ := ε) (a₂ := 0) (b₂ := x)
        left_mem_uIcc (Set.uIcc_of_le hx.le ▸ ⟨hε.1.le, hε.2.le⟩)))
      (hf_int.mono_set (Set.uIcc_subset_uIcc (a₁ := ε) (b₁ := x) (a₂ := 0) (b₂ := x)
        (Set.uIcc_of_le hx.le ▸ ⟨hε.1.le, hε.2.le⟩) right_mem_uIcc))]
  exact tendsto_nhds_unique (hlimL.congr' (Eventually.mono (Ioo_mem_nhdsGT hx) hftc))
    (by simpa using tendsto_const_nhds.sub hF_lim)

private lemma eq_zero_on_Ioc_of_integral_eq_zero_Ioi {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ u ∈ Set.Ioc 0 x, 0 ≤ f u)
    (hf_int : IntervalIntegrable f volume 0 x) (hzero : ∫ u in (0 : ℝ)..x, f u = 0) :
    ∀ u ∈ Set.Ioc 0 x, f u = 0 := by
  intro u hu; by_contra hne
  have ha_pos : 0 < u / 2 := half_pos hu.1
  have hax : u / 2 < x := (half_lt_self hu.1).trans_le hu.2
  have hint_pos : 0 < ∫ t in (u / 2)..x, f t := intervalIntegral.integral_pos hax
    (hf_cont.mono fun t ht ↦ ha_pos.trans_le ht.1) (fun t ht ↦ hf_nn t ⟨ha_pos.trans ht.1, ht.2⟩)
    ⟨u, ⟨(half_lt_self hu.1).le, hu.2⟩, lt_of_le_of_ne (hf_nn u hu) (Ne.symm hne)⟩
  have hle : ∫ t in (u / 2)..x, f t ≤ ∫ t in (0 : ℝ)..x, f t := by
    rw [intervalIntegral.integral_of_le hax.le, intervalIntegral.integral_of_le hx.le]
    exact setIntegral_mono_set hf_int.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ hf_nn)) (Eventually.of_forall fun t ht ↦ ⟨ha_pos.trans ht.1, ht.2⟩)
  linarith

private lemma eq_one_of_sub_one_sub_log_eq_zero {y : ℝ} (hy : 0 < y)
    (h0 : y - 1 - Real.log y = 0) : y = 1 := by
  by_contra hne; linarith [Real.log_lt_sub_one_of_pos hy hne]

private lemma eq_weightedAFR_of_weightedAFR_eq_weightedGFR_Ioi {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (heq : weightedAFR w h x = weightedGFR w h x) :
    ∀ u ∈ Set.Ioc 0 x, h u = weightedAFR w h x := by
  set W := ∫ u in (0 : ℝ)..x, w u; set G := weightedGFR w h x
  have hW_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx; have hG_pos := weightedGFR_pos w h x
  set diff : ℝ → ℝ := fun u ↦ w u * (h u / G - 1 - Real.log (h u / G))
  have hdiff_cont : ContinuousOn diff (Set.Ioi 0) := (hw_cont.mono Set.Ioi_subset_Ici_self).mul
    (((hh_cont.div_const G).sub continuousOn_const).sub
      ((hh_cont.div_const G).log fun u hu ↦ (div_pos (hh_pos u hu) hG_pos).ne'))
  have h1 := hmul_int.const_mul G⁻¹; have h2 := (intervalIntegrable_Ici hw_cont hx.le).const_mul
    (Real.log G - 1)
  have hcongr : ∀ u ∈ Set.Ioc 0 x,
      diff u = G⁻¹ * (w u * h u) - w u * Real.log (h u) + (Real.log G - 1) * w u :=
    fun u hu ↦ by dsimp only [diff]; rw [Real.log_div (hh_pos u hu.1).ne' hG_pos.ne']; ring
  have hdiff_int : IntervalIntegrable diff volume 0 x := ((h1.sub hlog_int).add h2).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_of_all _ fun u hu ↦ (hcongr u (Set.uIoc_of_le hx.le ▸ hu)).symm))
  have hzero : ∫ u in (0 : ℝ)..x, diff u = 0 := by
    rw [show ∫ u in (0 : ℝ)..x, diff u = ∫ u in (0 : ℝ)..x,
        (G⁻¹ * (w u * h u) - w u * Real.log (h u) + (Real.log G - 1) * w u) by
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc hcongr,
      intervalIntegral.integral_add (h1.sub hlog_int) h2,
      intervalIntegral.integral_sub h1 hlog_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      show ∫ u in (0 : ℝ)..x, w u * h u = W * weightedAFR w h x by
        simp [weightedAFR_def, W, mul_div_cancel₀ _ hW_pos.ne'],
      show ∫ u in (0 : ℝ)..x, w u * Real.log (h u) = W * Real.log G by
        simp [G, weightedGFR_def, W, mul_div_cancel₀ _ hW_pos.ne'], heq]
    dsimp only [W, G]; field_simp [hG_pos.ne']; ring
  have hdiff_zero := eq_zero_on_Ioc_of_integral_eq_zero_Ioi hx hdiff_cont
    (fun u hu ↦ mul_nonneg (hw_pos u hu.1).le
      (by linarith [Real.log_le_sub_one_of_pos (div_pos (hh_pos u hu.1) hG_pos)])) hdiff_int hzero
  intro u hu; rw [heq]; exact (div_eq_one_iff_eq hG_pos.ne').mp
    (eq_one_of_sub_one_sub_log_eq_zero (div_pos (hh_pos u hu.1) hG_pos)
      ((mul_eq_zero.mp (hdiff_zero u hu)).resolve_left (hw_pos u hu.1).ne'))

private lemma eq_weightedHFR_of_weightedGFR_eq_weightedHFR_Ioi {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x)
    (heq : weightedGFR w h x = weightedHFR w h x) :
    ∀ u ∈ Set.Ioc 0 x, h u = weightedHFR w h x := by
  set W := ∫ u in (0 : ℝ)..x, w u; set G := weightedGFR w h x; set H := weightedHFR w h x
  have hW_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx; have hG_pos := weightedGFR_pos w h x
  have hH_pos : 0 < H := by
    simpa [H, weightedHFR_def] using div_pos hW_pos (intervalIntegral_div_pos hx
      (fun u hu ↦ (hw_pos u hu.1).le) hW_pos (fun u hu ↦ hh_pos u hu.1) hdiv_int)
  set diff : ℝ → ℝ := fun u ↦ w u * (G / h u - 1 - Real.log (G / h u))
  have hdiff_cont : ContinuousOn diff (Set.Ioi 0) := (hw_cont.mono Set.Ioi_subset_Ici_self).mul
    (((continuousOn_const.div hh_cont fun u hu ↦ (hh_pos u hu).ne').sub continuousOn_const).sub
      ((continuousOn_const.div hh_cont fun u hu ↦ (hh_pos u hu).ne').log
        fun u hu ↦ (div_pos hG_pos (hh_pos u hu)).ne'))
  have h1 := hdiv_int.const_mul G; have h2 := (intervalIntegrable_Ici hw_cont hx.le).const_mul
    (Real.log G + 1)
  have hcongr : ∀ u ∈ Set.Ioc 0 x,
      diff u = G * (w u / h u) + w u * Real.log (h u) - (Real.log G + 1) * w u :=
    fun u hu ↦ by dsimp only [diff]; rw [Real.log_div hG_pos.ne' (hh_pos u hu.1).ne']; ring
  have hdiff_int : IntervalIntegrable diff volume 0 x := ((h1.add hlog_int).sub h2).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_of_all _ fun u hu ↦ (hcongr u (Set.uIoc_of_le hx.le ▸ hu)).symm))
  have hzero : ∫ u in (0 : ℝ)..x, diff u = 0 := by
    rw [show ∫ u in (0 : ℝ)..x, diff u = ∫ u in (0 : ℝ)..x,
        (G * (w u / h u) + w u * Real.log (h u) - (Real.log G + 1) * w u) by
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc hcongr,
      intervalIntegral.integral_sub (h1.add hlog_int) h2,
      intervalIntegral.integral_add h1 hlog_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      show ∫ u in (0 : ℝ)..x, w u / h u = W / H by
        simp only [H, weightedHFR_def, W]
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hW_pos.ne'],
      show ∫ u in (0 : ℝ)..x, w u * Real.log (h u) = W * Real.log G by
        simp [G, weightedGFR_def, W, mul_div_cancel₀ _ hW_pos.ne'], ← heq]
    dsimp only [W, G]; field_simp [hG_pos.ne', hH_pos.ne']; ring
  have hdiff_zero := eq_zero_on_Ioc_of_integral_eq_zero_Ioi hx hdiff_cont
    (fun u hu ↦ mul_nonneg (hw_pos u hu.1).le
      (by linarith [Real.log_le_sub_one_of_pos (div_pos hG_pos (hh_pos u hu.1))])) hdiff_int hzero
  intro u hu; rw [← heq]; exact ((div_eq_one_iff_eq (hh_pos u hu.1).ne').mp
    (eq_one_of_sub_one_sub_log_eq_zero (div_pos hG_pos (hh_pos u hu.1))
      ((mul_eq_zero.mp (hdiff_zero u hu)).resolve_left (hw_pos u hu.1).ne'))).symm

private lemma eq_const_of_integral_mul_eq {w g : ℝ → ℝ} {c : ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * g u) volume 0 x)
    (hEq : ∀ x > 0, ∫ u in (0 : ℝ)..x, w u * g u = c * ∫ u in (0 : ℝ)..x, w u) :
    ∀ x > 0, g x = c := fun x hx ↦ by
  have hd_lhs := hasDerivAt_integral_right_Ioi
    ((hw_cont.mono Set.Ioi_subset_Ici_self).mul hg_cont) hg_int hx
  have hd_rhs := ((hasDerivAt_primitive_Ici hw_cont hx).const_mul c).congr_deriv (mul_comm c (w x))
  have heq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) hEq))
  exact mul_left_cancel₀ (hw_pos x hx).ne' (by simpa only [Pi.mul_apply] using heq)

private lemma pow_const_solution_of_log_deriv {w h : ℝ → ℝ} {p : ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hode : ∀ x > 0, deriv h x / h x = p * (w x / ∫ u in (0 : ℝ)..x, w u)) :
    ∃ k > 0, ∀ x > 0, h x = k * (∫ u in (0 : ℝ)..x, w u) ^ p := by
  set W : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u
  set g : ℝ → ℝ := fun t ↦ Real.log (h t) - p * Real.log (W t)
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 x := fun x hx ↦ by
    have hhd := ((hh_diff x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have hWd := (hasDerivAt_primitive_Ici hw_cont hx).log
      (intervalIntegral_pos_Ici hw_cont hw_pos hx).ne'
    refine ((hhd.log (hh_pos x hx).ne').sub (hWd.const_mul p)).congr_deriv ?_
    rw [hode x hx, sub_self]
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hg_deriv x hx).deriv)
  refine ⟨Real.exp C, Real.exp_pos C, fun x hx ↦ ?_⟩
  have hWx_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
  refine Real.log_injOn_pos (hh_pos x hx)
    (mul_pos (Real.exp_pos C) (Real.rpow_pos_of_pos hWx_pos p)) ?_
  rw [Real.log_mul (Real.exp_pos C).ne' (Real.rpow_pos_of_pos hWx_pos p).ne', Real.log_exp,
    Real.log_rpow hWx_pos]; linarith [hC x hx]

end Helpers

/-! ### 2. Exponential characterization via weighted means of failure rates -/

section ExponentialCharacterization

private lemma weightedMeans_of_const {w h : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) {c : ℝ} (hc : 0 < c) (hconst : ∀ x > 0, h x = c)
    {x : ℝ} (hx : 0 < x) :
    weightedAFR w h x = c ∧ weightedGFR w h x = c ∧ weightedHFR w h x = c := by
  have hW_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
  have hA : ∫ u in (0 : ℝ)..x, w u * h u = c * ∫ u in (0 : ℝ)..x, w u := by
    rw [intervalIntegral.integral_of_le hx.le,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hconst u hu.1, mul_comm],
      ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_const_mul]
  have hG : ∫ u in (0 : ℝ)..x, w u * Real.log (h u) = Real.log c * ∫ u in (0 : ℝ)..x, w u := by
    rw [intervalIntegral.integral_of_le hx.le,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hconst u hu.1, mul_comm],
      ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_const_mul]
  have hH : ∫ u in (0 : ℝ)..x, w u / h u = (∫ u in (0 : ℝ)..x, w u) / c := by
    rw [intervalIntegral.integral_of_le hx.le,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hconst u hu.1],
      ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_div]
  exact ⟨by rw [weightedAFR_def, hA, mul_div_cancel_right₀ _ hW_pos.ne'],
    by rw [weightedGFR_def, hG, mul_div_cancel_right₀ _ hW_pos.ne', Real.exp_log hc],
    by rw [weightedHFR_def, hH, div_div_eq_mul_div, mul_div_cancel_left₀ _ hW_pos.ne']⟩

/-- Equivalence between constancy of `h` on `(0, ∞)` and `weightedAFR w h = weightedGFR w h`. -/
theorem const_iff_weightedAFR_eq_weightedGFR {w h : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    (∃ c > 0, ∀ x > 0, h x = c) ↔ ∀ x > 0, weightedAFR w h x = weightedGFR w h x := by
  refine ⟨fun ⟨c, hc, hconst⟩ x hx ↦ ?_, fun hAG ↦ ⟨h 1, hh_pos 1 one_pos, fun x hx ↦ ?_⟩⟩
  · obtain ⟨hA, hG, _⟩ := weightedMeans_of_const hw_cont hw_pos hc hconst hx; rw [hA, hG]
  · set M := max x 1; have hM : 0 < M := lt_max_of_lt_right one_pos
    exact (eq_weightedAFR_of_weightedAFR_eq_weightedGFR_Ioi hM hw_cont hw_pos hh_cont hh_pos
      (hmul_int M hM) (hlog_int M hM) (hAG M hM) x ⟨hx, le_max_left x 1⟩).trans
      (eq_weightedAFR_of_weightedAFR_eq_weightedGFR_Ioi hM hw_cont hw_pos hh_cont hh_pos
      (hmul_int M hM) (hlog_int M hM) (hAG M hM) 1 ⟨one_pos, le_max_right x 1⟩).symm

/-- Equivalence between constancy of `h` on `(0, ∞)` and `weightedGFR w h = weightedHFR w h`. -/
theorem const_iff_weightedGFR_eq_weightedHFR {w h : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    (∃ c > 0, ∀ x > 0, h x = c) ↔ ∀ x > 0, weightedGFR w h x = weightedHFR w h x := by
  refine ⟨fun ⟨c, hc, hconst⟩ x hx ↦ ?_, fun hGH ↦ ⟨h 1, hh_pos 1 one_pos, fun x hx ↦ ?_⟩⟩
  · obtain ⟨_, hG, hH⟩ := weightedMeans_of_const hw_cont hw_pos hc hconst hx; rw [hG, hH]
  · set M := max x 1; have hM : 0 < M := lt_max_of_lt_right one_pos
    exact (eq_weightedHFR_of_weightedGFR_eq_weightedHFR_Ioi hM hw_cont hw_pos hh_cont hh_pos
      (hlog_int M hM) (hdiv_int M hM) (hGH M hM) x ⟨hx, le_max_left x 1⟩).trans
      (eq_weightedHFR_of_weightedGFR_eq_weightedHFR_Ioi hM hw_cont hw_pos hh_cont hh_pos
      (hlog_int M hM) (hdiv_int M hM) (hGH M hM) 1 ⟨one_pos, le_max_right x 1⟩).symm

private lemma eq_weightedAFR_of_weightedAFR_eq_weightedHFR_Ioi {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x)
    (heq : weightedAFR w h x = weightedHFR w h x) :
    ∀ u ∈ Set.Ioc 0 x, h u = weightedAFR w h x := by
  set W := ∫ u in (0 : ℝ)..x, w u; set A := weightedAFR w h x; set H := weightedHFR w h x
  have hW_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
  have hA_pos : 0 < A := weightedAFR_pos hx (fun u hu ↦ (hw_pos u hu.1).le) hW_pos
    (fun u hu ↦ hh_pos u hu.1) hmul_int
  have hH_pos : 0 < H := weightedHFR_pos hx (fun u hu ↦ (hw_pos u hu.1).le) hW_pos
    (fun u hu ↦ hh_pos u hu.1) hdiv_int
  set diff : ℝ → ℝ := fun u ↦ A⁻¹ * (w u * h u) + A * (w u / h u) - 2 * w u
  have hdiff_cont : ContinuousOn diff (Set.Ioi 0) :=
    ((continuousOn_const.mul ((hw_cont.mono Set.Ioi_subset_Ici_self).mul hh_cont)).add
      (continuousOn_const.mul ((hw_cont.mono Set.Ioi_subset_Ici_self).div hh_cont
        fun u hu ↦ (hh_pos u hu).ne'))).sub
      (continuousOn_const.mul (hw_cont.mono Set.Ioi_subset_Ici_self))
  have h1 := hmul_int.const_mul A⁻¹; have h2 := hdiv_int.const_mul A
  have h3 := (intervalIntegrable_Ici hw_cont hx.le).const_mul 2
  have hzero : ∫ u in (0 : ℝ)..x, diff u = 0 := by
    dsimp only [diff]
    rw [intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      show ∫ u in (0 : ℝ)..x, w u * h u = W * A by
        simp [A, weightedAFR_def, W, mul_div_cancel₀ _ hW_pos.ne'],
      show ∫ u in (0 : ℝ)..x, w u / h u = W / H by
        simp only [H, weightedHFR_def, W]
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hW_pos.ne'], heq]
    dsimp only [W, A]; field_simp [hH_pos.ne']; ring
  have hsq : ∀ u ∈ Set.Ioc 0 x, diff u = w u * (h u - A) ^ 2 / (A * h u) := fun u hu ↦ by
    dsimp only [diff]; field_simp [hA_pos.ne', (hh_pos u hu.1).ne']; ring
  have hdiff_nn : ∀ u ∈ Set.Ioc 0 x, 0 ≤ diff u := fun u hu ↦ by
    rw [hsq u hu]
    exact div_nonneg (mul_nonneg (hw_pos u hu.1).le (sq_nonneg _))
      (mul_pos hA_pos (hh_pos u hu.1)).le
  have hdiff_zero := eq_zero_on_Ioc_of_integral_eq_zero_Ioi hx hdiff_cont hdiff_nn
    ((h1.add h2).sub h3) hzero
  intro u hu; have h0 := hdiff_zero u hu; rw [hsq u hu, div_eq_zero_iff] at h0
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (h0.resolve_right (mul_pos hA_pos (hh_pos u hu.1)).ne')).resolve_left (hw_pos u hu.1).ne'))

/-- Equivalence between constancy of `h` on `(0, ∞)` and `weightedAFR w h = weightedHFR w h`. -/
theorem const_iff_weightedAFR_eq_weightedHFR {w h : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    (∃ c > 0, ∀ x > 0, h x = c) ↔ ∀ x > 0, weightedAFR w h x = weightedHFR w h x := by
  refine ⟨fun ⟨c, hc, hconst⟩ x hx ↦ ?_, fun hAH ↦ ⟨h 1, hh_pos 1 one_pos, fun x hx ↦ ?_⟩⟩
  · obtain ⟨hA, _, hH⟩ := weightedMeans_of_const hw_cont hw_pos hc hconst hx; rw [hA, hH]
  · set M := max x 1; have hM : 0 < M := lt_max_of_lt_right one_pos
    exact (eq_weightedAFR_of_weightedAFR_eq_weightedHFR_Ioi hM hw_cont hw_pos hh_cont hh_pos
      (hmul_int M hM) (hdiv_int M hM) (hAH M hM) x ⟨hx, le_max_left x 1⟩).trans
      (eq_weightedAFR_of_weightedAFR_eq_weightedHFR_Ioi hM hw_cont hw_pos hh_cont hh_pos
      (hmul_int M hM) (hdiv_int M hM) (hAH M hM) 1 ⟨one_pos, le_max_right x 1⟩).symm

/-- Function-level characterization of constant failure rates on `(0, ∞)` by equality of any two
weighted means (`weightedAFR`, `weightedGFR`, `weightedHFR`). -/
theorem tfae_const_of_weightedMeans {w h : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    List.TFAE [∃ c > 0, ∀ x > 0, h x = c,
      ∀ x > 0, weightedAFR w h x = weightedGFR w h x,
      ∀ x > 0, weightedGFR w h x = weightedHFR w h x,
      ∀ x > 0, weightedAFR w h x = weightedHFR w h x] := by
  tfae_have 1 ↔ 2 := const_iff_weightedAFR_eq_weightedGFR hw_cont hw_pos hh_cont hh_pos hmul_int
    hlog_int
  tfae_have 1 ↔ 3 := const_iff_weightedGFR_eq_weightedHFR hw_cont hw_pos hh_cont hh_pos hlog_int
    hdiv_int
  tfae_have 1 ↔ 4 := const_iff_weightedAFR_eq_weightedHFR hw_cont hw_pos hh_cont hh_pos hmul_int
    hdiv_int
  tfae_finish

/-- Constant weighted arithmetic mean failure rate characterizes constant failure rate `c`. -/
theorem weightedAFR_eq_const_iff {w h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_cont : ContinuousOn h (Set.Ioi 0))
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x) :
    (∀ x > 0, weightedAFR w h x = c) ↔ ∀ x > 0, h x = c :=
  ⟨fun hA ↦ eq_const_of_integral_mul_eq hw_cont hw_pos hh_cont hmul_int fun t ht ↦ by
    have hAt := hA t ht; rw [weightedAFR_def] at hAt
    exact (div_eq_iff (intervalIntegral_pos_Ici hw_cont hw_pos ht).ne').mp hAt,
   fun hconst _ hx ↦ (weightedMeans_of_const hw_cont hw_pos hc hconst hx).1⟩

/-- Constant weighted geometric mean failure rate characterizes constant failure rate `c`. -/
theorem weightedGFR_eq_const_iff {w h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    (∀ x > 0, weightedGFR w h x = c) ↔ ∀ x > 0, h x = c :=
  ⟨fun hG x hx ↦ (Real.log_injOn_pos (hh_pos x hx) hc) (eq_const_of_integral_mul_eq hw_cont hw_pos
    (hh_cont.log fun u hu ↦ (hh_pos u hu).ne') hlog_int (fun t ht ↦ by
      have hGt := congrArg Real.log (hG t ht); rw [weightedGFR_def, Real.log_exp] at hGt
      exact (div_eq_iff (intervalIntegral_pos_Ici hw_cont hw_pos ht).ne').mp hGt) x hx),
   fun hconst _ hx ↦ (weightedMeans_of_const hw_cont hw_pos hc hconst hx).2.1⟩

/-- Constant weighted harmonic mean failure rate characterizes constant failure rate `c`. -/
theorem weightedHFR_eq_const_iff {w h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_cont : ContinuousOn h (Set.Ioi 0)) (hh_pos : ∀ u > 0, 0 < h u)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    (∀ x > 0, weightedHFR w h x = c) ↔ ∀ x > 0, h x = c :=
  ⟨fun hH x hx ↦ inv_injective (eq_const_of_integral_mul_eq (g := fun u ↦ (h u)⁻¹) (c := c⁻¹)
    hw_cont hw_pos (hh_cont.inv₀ fun u hu ↦ (hh_pos u hu).ne')
    (by simpa [div_eq_mul_inv] using hdiv_int) (fun t ht ↦ by
      have hdiv_pos := intervalIntegral_div_pos ht (fun u hu ↦ (hw_pos u hu.1).le)
        (intervalIntegral_pos_Ici hw_cont hw_pos ht) (fun u hu ↦ hh_pos u hu.1) (hdiv_int t ht)
      have hHt := hH t ht; rw [weightedHFR_def] at hHt
      simp only [← div_eq_mul_inv]; rw [(div_eq_iff hdiv_pos.ne').mp hHt]
      field_simp [hc.ne']) x hx),
   fun hconst _ hx ↦ (weightedMeans_of_const hw_cont hw_pos hc hconst hx).2.2⟩

private theorem eq_expMeasure_of_hazardRate_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) {r : ℝ} (hr : 0 < r)
    (hh : ∀ t > 0, hazardRate μ t = r) : μ = expMeasure r := by
  let _ := isProbabilityMeasure_expMeasure hr
  refine (survivalFun_eq_iff μ (expMeasure r)).mp fun t ↦ ?_
  rcases le_or_gt t 0 with ht | ht
  · rw [survivalFun_eq_one_of_measure_Iic_eq_zero
      (measure_mono_null (Set.Iic_subset_Iic.mpr ht) h0)]
    rcases ht.eq_or_lt with rfl | ht_lt
    · rw [survivalFun_expMeasure_of_nonneg hr le_rfl]; simp
    · rw [survivalFun_expMeasure_of_neg hr ht_lt]
  · have hΛ : cumHazardFun μ t = r * t := by
      rw [cumHazardFun_eq_integral_hazardRate (survivalFun_eq_one_of_measure_Iic_eq_zero h0)
        (hac t ht) (fun u hu ↦ (hS t ht).trans_le (antitone_survivalFun μ
          (Set.uIcc_of_le ht.le ▸ hu).2)),
        show ∫ u in (0 : ℝ)..t, hazardRate μ u = ∫ _ in (0 : ℝ)..t, r by
          rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hh u hu.1,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [survivalFun_eq_exp_neg_cumHazardFun (hS t ht), hΛ,
      survivalFun_expMeasure_of_nonneg hr ht.le, neg_mul]

private theorem exists_expMeasure_iff_hazardRate_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) :
    (∃ r > 0, μ = expMeasure r) ↔ ∃ c > 0, ∀ t > 0, hazardRate μ t = c :=
  ⟨fun ⟨r, hr, hμ⟩ ↦ ⟨r, hr, fun _ ht ↦ hμ ▸ hazardRate_expMeasure hr ht.le⟩,
   fun ⟨c, hc, hh⟩ ↦ ⟨c, hc, eq_expMeasure_of_hazardRate_const h0 hac hS hc hh⟩⟩

private theorem eq_expMeasure_iff_hazardRate_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) {c : ℝ} (hc : 0 < c) :
    (∀ t > 0, hazardRate μ t = c) ↔ μ = expMeasure c :=
  ⟨eq_expMeasure_of_hazardRate_const h0 hac hS hc,
    fun hμ _ ht ↦ hμ ▸ hazardRate_expMeasure hc ht.le⟩

/-- Measure-level exponential characterization: a probability law on `(0, ∞)` with AC CDF and
positive continuous hazard rate is exponential iff any two weighted means agree on `(0, ∞)`. -/
theorem tfae_expMeasure_of_weightedMeans {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u) (h0 : μ (Set.Iic 0) = 0)
    (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t) (hS : ∀ t > 0, 0 < survivalFun μ t)
    (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0)) (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    List.TFAE [∃ r > 0, μ = expMeasure r,
      ∀ x > 0, weightedAFR w (hazardRate μ) x = weightedGFR w (hazardRate μ) x,
      ∀ x > 0, weightedGFR w (hazardRate μ) x = weightedHFR w (hazardRate μ) x,
      ∀ x > 0, weightedAFR w (hazardRate μ) x = weightedHFR w (hazardRate μ) x] := by
  have hfun := tfae_const_of_weightedMeans hw_cont hw_pos hh_cont hh_pos hmul_int hlog_int hdiv_int
  tfae_have 1 ↔ 2 := (exists_expMeasure_iff_hazardRate_const h0 hac hS).trans (hfun.out 1 2)
  tfae_have 2 ↔ 3 := hfun.out 2 3; tfae_have 3 ↔ 4 := hfun.out 3 4; tfae_finish

/-- Measure-level exponential characterization via `weightedAFR = weightedGFR`. -/
theorem exists_expMeasure_iff_weightedAFR_eq_weightedGFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0))
    (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x) :
    (∃ r > 0, μ = expMeasure r) ↔
      ∀ x > 0, weightedAFR w (hazardRate μ) x = weightedGFR w (hazardRate μ) x :=
  (exists_expMeasure_iff_hazardRate_const h0 hac hS).trans
    (const_iff_weightedAFR_eq_weightedGFR hw_cont hw_pos hh_cont hh_pos hmul_int hlog_int)

/-- Measure-level exponential characterization via `weightedGFR = weightedHFR`. -/
theorem exists_expMeasure_iff_weightedGFR_eq_weightedHFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0))
    (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    (∃ r > 0, μ = expMeasure r) ↔
      ∀ x > 0, weightedGFR w (hazardRate μ) x = weightedHFR w (hazardRate μ) x :=
  (exists_expMeasure_iff_hazardRate_const h0 hac hS).trans
    (const_iff_weightedGFR_eq_weightedHFR hw_cont hw_pos hh_cont hh_pos hlog_int hdiv_int)

/-- Measure-level exponential characterization via `weightedAFR = weightedHFR`. -/
theorem exists_expMeasure_iff_weightedAFR_eq_weightedHFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0))
    (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    (∃ r > 0, μ = expMeasure r) ↔
      ∀ x > 0, weightedAFR w (hazardRate μ) x = weightedHFR w (hazardRate μ) x :=
  (exists_expMeasure_iff_hazardRate_const h0 hac hS).trans
    (const_iff_weightedAFR_eq_weightedHFR hw_cont hw_pos hh_cont hh_pos hmul_int hdiv_int)

/-- Constant weighted arithmetic mean failure rate `c` characterizes `expMeasure c`. -/
theorem eq_expMeasure_iff_weightedAFR_eq_const {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0))
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate μ u) volume 0 x) :
    (∀ x > 0, weightedAFR w (hazardRate μ) x = c) ↔ μ = expMeasure c :=
  (weightedAFR_eq_const_iff hc hw_cont hw_pos hh_cont hmul_int).trans
    (eq_expMeasure_iff_hazardRate_eq h0 hac hS hc)

/-- Constant weighted geometric mean failure rate `c` characterizes `expMeasure c`. -/
theorem eq_expMeasure_iff_weightedGFR_eq_const {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0))
    (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x) :
    (∀ x > 0, weightedGFR w (hazardRate μ) x = c) ↔ μ = expMeasure c :=
  (weightedGFR_eq_const_iff hc hw_cont hw_pos hh_cont hh_pos hlog_int).trans
    (eq_expMeasure_iff_hazardRate_eq h0 hac hS hc)

/-- Constant weighted harmonic mean failure rate `c` characterizes `expMeasure c`. -/
theorem eq_expMeasure_iff_weightedHFR_eq_const {μ : Measure ℝ} [IsProbabilityMeasure μ] {w : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (h0 : μ (Set.Iic 0) = 0) (hac : ∀ t > 0, AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ t > 0, 0 < survivalFun μ t) (hh_cont : ContinuousOn (hazardRate μ) (Set.Ioi 0))
    (hh_pos : ∀ t > 0, 0 < hazardRate μ t)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate μ u) volume 0 x) :
    (∀ x > 0, weightedHFR w (hazardRate μ) x = c) ↔ μ = expMeasure c :=
  (weightedHFR_eq_const_iff hc hw_cont hw_pos hh_cont hh_pos hdiv_int).trans
    (eq_expMeasure_iff_hazardRate_eq h0 hac hS hc)

/-- Verification that `expMeasure r` (`0 < r`) with any continuous positive weight satisfies every
standing hypothesis of the measure-level exponential characterization theorems. -/
theorem expMeasure_satisfies_weightedMeans_hyps {r : ℝ} (hr : 0 < r) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) :
    IsProbabilityMeasure (expMeasure r) ∧ expMeasure r (Set.Iic 0) = 0 ∧
      (∀ t > 0, AbsolutelyContinuousOnInterval (cdf (expMeasure r)) 0 t) ∧
      (∀ t > 0, 0 < survivalFun (expMeasure r) t) ∧
      ContinuousOn (hazardRate (expMeasure r)) (Set.Ioi 0) ∧
      (∀ t > 0, 0 < hazardRate (expMeasure r) t) ∧
      (∀ x > 0, IntervalIntegrable (fun u ↦ w u * hazardRate (expMeasure r) u) volume 0 x) ∧
      (∀ x > 0, IntervalIntegrable
        (fun u ↦ w u * Real.log (hazardRate (expMeasure r) u)) volume 0 x) ∧
      (∀ x > 0, IntervalIntegrable (fun u ↦ w u / hazardRate (expMeasure r) u) volume 0 x) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hIic : expMeasure r (Set.Iic 0) = 0 := by
    rw [show (Set.Iic (0 : ℝ)) = Set.Iio 0 ∪ {0} by ext; simp [le_iff_lt_or_eq],
      measure_union (by simp) (measurableSet_singleton 0), measure_eq_zero_iff_ae_notMem.mpr
        ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt),
      measure_singleton, add_zero]
  have hh_cont : ContinuousOn (hazardRate (expMeasure r)) (Set.Ici 0) :=
    continuousOn_const.congr fun t ht ↦ hazardRate_expMeasure hr (Set.mem_Ici.mp ht)
  refine ⟨isProbabilityMeasure_expMeasure hr, hIic, fun _ _ ↦
      TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        (by rw [TauCeti.Probability.expMeasure_eq_withDensity]; rfl)
        (measurable_exponentialPDFReal r).aemeasurable
        (ae_of_all _ (exponentialPDFReal_nonneg hr)) 0 _,
    fun t _ ↦ survivalFun_expMeasure_pos hr t, hh_cont.mono Set.Ioi_subset_Ici_self,
    fun _ ht ↦ by rw [hazardRate_expMeasure hr ht.le]; exact hr,
    fun _ hx ↦ intervalIntegrable_Ici (hw_cont.mul hh_cont) hx.le,
    fun _ hx ↦ intervalIntegrable_Ici (hw_cont.mul (hh_cont.log fun t ht ↦ by
      rw [hazardRate_expMeasure hr (Set.mem_Ici.mp ht)]; exact hr.ne')) hx.le,
    fun _ hx ↦ intervalIntegrable_Ici (hw_cont.div hh_cont fun t ht ↦ by
      rw [hazardRate_expMeasure hr (Set.mem_Ici.mp ht)]; exact hr.ne') hx.le⟩

end ExponentialCharacterization

/-! ### 3. Proportionality characterizations and erratum counterexample -/

section ProportionalityCharacterization

/-- Proportionality characterization for `weightedAFR`: for `a > 0`, `A^w(x) = a h(x)` on `(0, ∞)`
if and only if `h(x) = k (∫_0^x w(u) du)^((1 - a)/a)` for some `k > 0`. -/
theorem weightedAFR_eq_mul_iff {w h : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x) :
    (∀ x > 0, weightedAFR w h x = a * h x) ↔
      ∃ k > 0, ∀ x > 0, h x = k * (∫ u in (0 : ℝ)..x, w u) ^ ((1 - a) / a) := by
  constructor
  · intro hA
    refine pow_const_solution_of_log_deriv hw_cont hw_pos hh_diff hh_pos fun x hx ↦ ?_
    have hEq : ∀ t ∈ Set.Ioi (0 : ℝ),
        ∫ u in (0 : ℝ)..t, w u * h u = a * (∫ u in (0 : ℝ)..t, w u) * h t := fun t ht ↦ by
      have hAt := hA t ht; rw [weightedAFR_def] at hAt
      linarith [(div_eq_iff (intervalIntegral_pos_Ici hw_cont hw_pos ht).ne').mp hAt]
    have hd_lhs := hasDerivAt_integral_right_Ioi
      ((hw_cont.mono Set.Ioi_subset_Ici_self).mul hh_diff.continuousOn) hmul_int hx
    have hhd := ((hh_diff x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have heq := hd_lhs.unique ((((hasDerivAt_primitive_Ici hw_cont hx).const_mul a).mul
      hhd).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) hEq))
    dsimp only [Pi.mul_apply] at heq
    have hWx_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
    field_simp [ha.ne', hWx_pos.ne', (hh_pos x hx).ne']; linarith
  · rintro ⟨k, hk, hsol⟩ x hx
    set W : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u; set F : ℝ → ℝ := fun t ↦ a * k * W t ^ (1 / a)
    have hWx_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
    have hF_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt F (w t * h t) t := fun t ht ↦ by
      have hpow := (hasDerivAt_primitive_Ici hw_cont ht.1).rpow_const (p := 1 / a)
        (Or.inl (intervalIntegral_pos_Ici hw_cont hw_pos ht.1).ne')
      refine (hpow.const_mul (a * k)).congr_deriv ?_
      rw [hsol t ht.1, show (1 / a - 1 : ℝ) = (1 - a) / a by field_simp [ha.ne']]
      field_simp [ha.ne']
    have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hpow0 := (Real.continuous_rpow_const (div_pos one_pos ha).le).continuousAt.tendsto.comp
        (tendsto_primitive_Ici_nhdsGT_zero hw_cont)
      change Tendsto (fun ε ↦ W ε ^ (1 / a)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / a))) at hpow0
      rw [Real.zero_rpow (div_pos one_pos ha).ne'] at hpow0
      simpa [F] using (tendsto_const_nhds (x := a * k)).mul hpow0
    have hint_eq := intervalIntegral_eq_of_hasDerivAt_nhdsGT_zero hx (hmul_int x hx)
      (continuousOn_const.mul ((continuousOn_primitive_Ici hw_cont hx.le).rpow_const
        fun _ _ ↦ Or.inr (div_pos one_pos ha).le)) hF_deriv hF_lim
    rw [weightedAFR_def, hint_eq]; change a * k * W x ^ (1 / a) / W x = a * h x
    rw [show W x ^ (1 / a) = W x * W x ^ ((1 - a) / a) by
      rw [show (1 / a : ℝ) = 1 + (1 - a) / a by field_simp [ha.ne']; ring,
        Real.rpow_add hWx_pos, Real.rpow_one], hsol x hx]; dsimp only [W]; field_simp [hWx_pos.ne']

private theorem log_exp_one_div_sub_one {b : ℝ} (hb : 0 < b) :
    Real.log (Real.exp 1 / b) - 1 = -Real.log b := by
  rw [Real.log_div (Real.exp_pos 1).ne' hb.ne', Real.log_exp]; ring

/-- Proportionality characterization for `weightedGFR`: for `b > 0`, `G^w(x) = b h(x)` on `(0, ∞)`
if and only if `h(x) = k (∫_0^x w(u) du)^(log(e / b) - 1)` for some `k > 0`. -/
theorem weightedGFR_eq_mul_iff {w h : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    (∀ x > 0, weightedGFR w h x = b * h x) ↔
      ∃ k > 0, ∀ x > 0, h x = k * (∫ u in (0 : ℝ)..x, w u) ^ (Real.log (Real.exp 1 / b) - 1) := by
  constructor
  · intro hG
    refine pow_const_solution_of_log_deriv hw_cont hw_pos hh_diff hh_pos fun x hx ↦ ?_
    have hEq : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ u in (0 : ℝ)..t, w u * Real.log (h u) =
        (∫ u in (0 : ℝ)..t, w u) * (Real.log b + Real.log (h t)) := fun t ht ↦ by
      have hGt := congrArg Real.log (hG t ht)
      rw [weightedGFR_def, Real.log_exp, Real.log_mul hb.ne' (hh_pos t ht).ne'] at hGt
      rw [mul_comm]; exact (div_eq_iff (intervalIntegral_pos_Ici hw_cont hw_pos ht).ne').mp hGt
    have hd_lhs := hasDerivAt_integral_right_Ioi ((hw_cont.mono Set.Ioi_subset_Ici_self).mul
      (hh_diff.continuousOn.log fun u hu ↦ (hh_pos u hu).ne')) hlog_int hx
    have hhd := ((hh_diff x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have heq := hd_lhs.unique (((hasDerivAt_primitive_Ici hw_cont hx).mul
      (by simpa using (hhd.log (hh_pos x hx).ne').const_add (Real.log b))).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hx) hEq))
    dsimp only [Pi.mul_apply] at heq
    have hWx_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
    have hcancel : (∫ u in (0 : ℝ)..x, w u) * (deriv h x / h x) = -Real.log b * w x := by linarith
    rw [log_exp_one_div_sub_one hb, ← mul_div_cancel_left₀ (deriv h x / h x) hWx_pos.ne',
      hcancel]; ring
  · rintro ⟨k, hk, hsol⟩ x hx
    set W : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u
    set F : ℝ → ℝ := fun t ↦ Real.log k * W t - Real.log b * (W t * Real.log (W t) - W t)
    have hWx_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
    have hF_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt F (w t * Real.log (h t)) t := fun t ht ↦ by
      have hWt_pos := intervalIntegral_pos_Ici hw_cont hw_pos ht.1
      have hWd := hasDerivAt_primitive_Ici hw_cont ht.1
      have hWlog : HasDerivAt (fun u ↦ W u * Real.log (W u) - W u) (w t * Real.log (W t)) t := by
        refine ((hWd.mul (hWd.log hWt_pos.ne')).sub hWd).congr_deriv ?_
        field_simp [hWt_pos.ne']; ring
      refine ((hWd.const_mul (Real.log k)).sub (hWlog.const_mul (Real.log b))).congr_deriv ?_
      rw [hsol t ht.1, log_exp_one_div_sub_one hb,
        Real.log_mul hk.ne' (Real.rpow_pos_of_pos hWt_pos _).ne', Real.log_rpow hWt_pos]; ring
    have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hlimW := tendsto_primitive_Ici_nhdsGT_zero hw_cont
      have hmul_log : Tendsto (fun ε ↦ W ε * Real.log (W ε)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul, Function.comp_def] using
          (Real.continuous_mul_log.tendsto 0).comp hlimW
      simpa [F] using ((tendsto_const_nhds (x := Real.log k)).mul hlimW).sub
        ((tendsto_const_nhds (x := Real.log b)).mul (hmul_log.sub hlimW))
    have hW_cont := continuousOn_primitive_Ici hw_cont hx.le
    have hF_cont : ContinuousOn F (Set.Icc 0 x) := (continuousOn_const.mul hW_cont).sub
      (continuousOn_const.mul ((Real.continuous_mul_log.comp_continuousOn hW_cont).sub hW_cont))
    have hint_eq := intervalIntegral_eq_of_hasDerivAt_nhdsGT_zero hx (hlog_int x hx) hF_cont
      hF_deriv hF_lim
    rw [weightedGFR_def, hint_eq, show F x / W x = Real.log (b * h x) by
      dsimp only [F, W]; rw [hsol x hx, log_exp_one_div_sub_one hb,
        Real.log_mul hb.ne' (mul_pos hk (Real.rpow_pos_of_pos hWx_pos _)).ne',
        Real.log_mul hk.ne' (Real.rpow_pos_of_pos hWx_pos _).ne', Real.log_rpow hWx_pos]
      field_simp [hWx_pos.ne']; ring, Real.exp_log (mul_pos hb (hh_pos x hx))]

/-- Simplified-exponent form of `weightedGFR_eq_mul_iff` using `log(e / b) - 1 = -log b`. -/
theorem weightedGFR_eq_mul_iff_neg_log {w h : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    (∀ x > 0, weightedGFR w h x = b * h x) ↔
      ∃ k > 0, ∀ x > 0, h x = k * (∫ u in (0 : ℝ)..x, w u) ^ (-Real.log b) := by
  simpa only [log_exp_one_div_sub_one hb] using
    weightedGFR_eq_mul_iff hb hw_cont hw_pos hh_diff hh_pos hlog_int

/-- Proportionality characterization for `weightedHFR` (repaired form valid for all `c > 0`):
`H^w(x) = c h(x)` on `(0, ∞)` iff `h(x) = k (∫_0^x w(u) du)^(1 - c)` for some `k > 0`. -/
theorem weightedHFR_eq_mul_iff {w h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    (∀ x > 0, weightedHFR w h x = c * h x) ↔
      ∃ k > 0, ∀ x > 0, h x = k * (∫ u in (0 : ℝ)..x, w u) ^ (1 - c) := by
  constructor
  · intro hH
    refine pow_const_solution_of_log_deriv hw_cont hw_pos hh_diff hh_pos fun x hx ↦ ?_
    have hEq : ∀ t ∈ Set.Ioi (0 : ℝ),
        ∫ u in (0 : ℝ)..t, w u / h u = (∫ u in (0 : ℝ)..t, w u) / (c * h t) := fun t ht ↦ by
      have hdiv_pos := intervalIntegral_div_pos ht (fun u hu ↦ (hw_pos u hu.1).le)
        (intervalIntegral_pos_Ici hw_cont hw_pos ht) (fun u hu ↦ hh_pos u hu.1) (hdiv_int t ht)
      have hHt := hH t ht; rw [weightedHFR_def] at hHt
      exact (eq_div_iff (mul_pos hc (hh_pos t ht)).ne').mpr
        (by linarith [(div_eq_iff hdiv_pos.ne').mp hHt])
    have hd_lhs := hasDerivAt_integral_right_Ioi ((hw_cont.mono Set.Ioi_subset_Ici_self).div
      hh_diff.continuousOn fun u hu ↦ (hh_pos u hu).ne') hdiv_int hx
    have hhd := ((hh_diff x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have heq := hd_lhs.unique (((hasDerivAt_primitive_Ici hw_cont hx).div (hhd.const_mul c)
      (mul_pos hc (hh_pos x hx)).ne').congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) hEq))
    have hWx_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx; have hhx_pos := hh_pos x hx
    have hcross : w x / h x * (c * h x) ^ 2 =
        w x * (c * h x) - (∫ u in (0 : ℝ)..x, w u) * (c * deriv h x) :=
      (eq_div_iff (sq_pos_of_pos (mul_pos hc hhx_pos)).ne').mp heq
    have hmain : c * w x * h x = w x * h x - (∫ u in (0 : ℝ)..x, w u) * deriv h x := by
      have h1 : w x / h x * (c * h x) ^ 2 = c * (c * w x * h x) := by field_simp [hhx_pos.ne']
      have h2 : w x * (c * h x) - (∫ u in (0 : ℝ)..x, w u) * (c * deriv h x) =
          c * (w x * h x - (∫ u in (0 : ℝ)..x, w u) * deriv h x) := by ring
      rw [h1, h2] at hcross; exact mul_left_cancel₀ hc.ne' hcross
    field_simp [hWx_pos.ne', hhx_pos.ne']; linarith
  · rintro ⟨k, hk, hsol⟩ x hx
    set W : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, w u; set F : ℝ → ℝ := fun t ↦ (k * c)⁻¹ * W t ^ c
    have hWx_pos := intervalIntegral_pos_Ici hw_cont hw_pos hx
    have hF_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt F (w t / h t) t := fun t ht ↦ by
      have hWt_pos := intervalIntegral_pos_Ici hw_cont hw_pos ht.1
      have hpow := (hasDerivAt_primitive_Ici hw_cont ht.1).rpow_const (p := c) (Or.inl hWt_pos.ne')
      refine (hpow.const_mul (k * c)⁻¹).congr_deriv ?_
      rw [hsol t ht.1, show (c - 1 : ℝ) = -(1 - c) by ring, Real.rpow_neg hWt_pos.le]
      field_simp [hk.ne', hc.ne', (Real.rpow_pos_of_pos hWt_pos (1 - c)).ne']
    have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hpow0 := (Real.continuous_rpow_const hc.le).continuousAt.tendsto.comp
        (tendsto_primitive_Ici_nhdsGT_zero hw_cont)
      change Tendsto (fun ε ↦ W ε ^ c) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ c)) at hpow0
      rw [Real.zero_rpow hc.ne'] at hpow0
      simpa [F] using (tendsto_const_nhds (x := (k * c)⁻¹)).mul hpow0
    have hint_eq := intervalIntegral_eq_of_hasDerivAt_nhdsGT_zero hx (hdiv_int x hx)
      (continuousOn_const.mul ((continuousOn_primitive_Ici hw_cont hx.le).rpow_const
        fun _ _ ↦ Or.inr hc.le)) hF_deriv hF_lim
    rw [weightedHFR_def, hint_eq]; change W x / ((k * c)⁻¹ * W x ^ c) = c * h x; rw [hsol x hx]
    rw [show W x / ((k * c)⁻¹ * W x ^ c) = c * (k * (W x / W x ^ c)) by
        field_simp [hk.ne', hc.ne', (Real.rpow_pos_of_pos hWx_pos c).ne'],
      show W x / W x ^ c = W x ^ (1 - c) by
        conv_lhs => arg 1; rw [← Real.rpow_one (W x)]
        rw [← Real.rpow_sub hWx_pos]]

/-- For `c > 0` with `c ≠ 1`, `weightedHFR w h x = c * h x` is equivalent to the alternate
parameterization `h(x) = ((1 / (k * c)) * ∫_0^x w(u) du)^(1 - c)` for some `k > 0`. -/
theorem weightedHFR_eq_mul_iff_source_form {w h : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    (∀ x > 0, weightedHFR w h x = c * h x) ↔
      ∃ k > 0, ∀ x > 0, h x = (1 / (k * c) * ∫ u in (0 : ℝ)..x, w u) ^ (1 - c) := by
  rw [weightedHFR_eq_mul_iff hc hw_cont hw_pos hh_diff hh_pos hdiv_int]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  refine ⟨fun ⟨k, hk, hsol⟩ ↦ ⟨k ^ (-1 / (1 - c)) / c, div_pos (Real.rpow_pos_of_pos hk _) hc,
      fun x hx ↦ ?_⟩, fun ⟨k, hk, hsol⟩ ↦ ⟨(1 / (k * c)) ^ (1 - c),
      Real.rpow_pos_of_pos (by positivity) _, fun x hx ↦ by rw [hsol x hx, Real.mul_rpow
        (by positivity) (intervalIntegral_pos_Ici hw_cont hw_pos hx).le]⟩⟩
  have hkc : 1 / (k ^ (-1 / (1 - c)) / c * c) = k ^ (1 / (1 - c)) := by
    rw [div_mul_cancel₀ _ hc.ne', one_div, ← Real.rpow_neg hk.le]; congr 1; ring
  rw [Real.mul_rpow (by positivity) (intervalIntegral_pos_Ici hw_cont hw_pos hx).le, hkc,
    ← Real.rpow_mul hk.le, div_mul_cancel₀ _ h1c, Real.rpow_one, hsol x hx]

/-- Counterexample showing that `((1 / (k * c)) * ∫_0^x w(u) du)^(1 - c)` fails at `c = 1`:
`expMeasure 2` with unit weight satisfies `H^w(x) = 1 * h(x)` on `(0, ∞)`, yet the source formula
evaluates to `1 ≠ 2 = hazardRate (expMeasure 2) 1` for every `k : ℝ`. -/
theorem weightedHFR_eq_mul_source_erratum_at_one :
    (∀ x > 0, weightedHFR (fun _ ↦ 1) (hazardRate (expMeasure 2)) x =
        1 * hazardRate (expMeasure 2) x) ∧
      ∀ k : ℝ, (1 / (k * 1) * ∫ _ in (0 : ℝ)..1, (1 : ℝ)) ^ (1 - (1 : ℝ)) ≠
        hazardRate (expMeasure 2) 1 := by
  refine ⟨fun x hx ↦ ?_, fun _ ↦ ?_⟩
  · rw [weightedHFR_def, show ∫ u in (0 : ℝ)..x, (1 : ℝ) / hazardRate (expMeasure 2) u =
        ∫ _ in (0 : ℝ)..x, (1 : ℝ) / 2 by
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ by
        rw [hazardRate_expMeasure two_pos hu.1.le],
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, smul_eq_mul, hazardRate_expMeasure two_pos hx.le]; field_simp [hx.ne']
  · rw [sub_self, Real.rpow_zero, hazardRate_expMeasure two_pos zero_le_one]; norm_num

end ProportionalityCharacterization

/-! ### 4. Weibull specialization and monotonicity criteria -/

section WeibullAndMonotonicity

private lemma power_weight_integral {n x : ℝ} (hn : -1 < n) :
    ∫ u in (0 : ℝ)..x, u ^ n = x ^ (n + 1) / (n + 1) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  rw [_root_.integral_rpow (Or.inl hn), Real.zero_rpow hn1, sub_zero]

private lemma hazardRate_weibull_power_eq {n p k x β s : ℝ} (hn : -1 < n) (hk : 0 < k)
    (hβ : 0 < β) (hx : 0 < x) (hβ_eq : β = 1 + (n + 1) * p)
    (hs_eq : s = (β * (n + 1) ^ p / k) ^ (1 / β)) :
    k * (∫ u in (0 : ℝ)..x, u ^ n) ^ p =
      hazardRate (TauCeti.Probability.weibullMeasure β s) x := by
  have hn1 : 0 < n + 1 := by linarith
  have hbase_pos := div_pos (mul_pos hβ (Real.rpow_pos_of_pos hn1 p)) hk
  have hs_pos : 0 < s := by rw [hs_eq]; exact Real.rpow_pos_of_pos hbase_pos _
  have hsβ : s ^ β = β * (n + 1) ^ p / k := by
    rw [hs_eq, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hL : k * (∫ u in (0 : ℝ)..x, u ^ n) ^ p = (k / (n + 1) ^ p) * x ^ (β - 1) := by
    rw [power_weight_integral hn, Real.div_rpow (Real.rpow_nonneg hx.le _) hn1.le,
      ← Real.rpow_mul hx.le, show (n + 1) * p = β - 1 by linarith]; ring
  have hR : hazardRate (TauCeti.Probability.weibullMeasure β s) x = (β / s ^ β) * x ^ (β - 1) := by
    rw [hazardRate_weibullMeasure hβ hs_pos hx, Real.div_rpow hx.le hs_pos.le,
      Real.rpow_sub_one hs_pos.ne']; field_simp [hs_pos.ne']
  rw [hL, hR, hsβ]; congr 1; field_simp [hk.ne', hβ.ne', (Real.rpow_pos_of_pos hn1 p).ne']

/-- Power-weight specialization of `weightedAFR` proportionality: for `w(u) = u^n` (`n > -1`),
the solution `k * (∫_0^x u^n du)^((1 - a)/a)` equals the hazard rate of a two-parameter Weibull
distribution whenever `β = (n - a * n + 1) / a > 0`. -/
theorem hazardRate_weibullMeasure_eq_power_weight_AFR {n a k x : ℝ} (hn : -1 < n) (ha : 0 < a)
    (hk : 0 < k) (hβ : 0 < (n - a * n + 1) / a) (hx : 0 < x) :
    let β : ℝ := (n - a * n + 1) / a
    let s : ℝ := ((n - a * n + 1) * (n + 1) ^ ((1 - a) / a) / (k * a)) ^ (1 / β)
    k * (∫ u in (0 : ℝ)..x, u ^ n) ^ ((1 - a) / a) =
      hazardRate (TauCeti.Probability.weibullMeasure β s) x :=
  hazardRate_weibull_power_eq hn hk hβ hx
    (by field_simp [ha.ne']; ring) (by congr 1; field_simp [ha.ne'])

/-- The Weibull law identified in `hazardRate_weibullMeasure_eq_power_weight_AFR` satisfies
`weightedAFR (fun u ↦ u ^ n) (hazardRate _) x = a * hazardRate _ x` for all `x > 0`. -/
theorem weightedAFR_pow_weibullMeasure {n a k x : ℝ} (hn : -1 < n) (ha : 0 < a) (hk : 0 < k)
    (hβ : 0 < (n - a * n + 1) / a) (hx : 0 < x) :
    let β : ℝ := (n - a * n + 1) / a
    let s : ℝ := ((n - a * n + 1) * (n + 1) ^ ((1 - a) / a) / (k * a)) ^ (1 / β)
    weightedAFR (fun u ↦ u ^ n) (hazardRate (TauCeti.Probability.weibullMeasure β s)) x =
      a * hazardRate (TauCeti.Probability.weibullMeasure β s) x := by
  intro β s; have hn1 : 0 < n + 1 := by linarith
  have hhr : ∀ u > 0, hazardRate (TauCeti.Probability.weibullMeasure β s) u =
      (k / (n + 1) ^ ((1 - a) / a)) * u ^ ((n + 1) * ((1 - a) / a)) := fun u hu ↦ by
    rw [← hazardRate_weibullMeasure_eq_power_weight_AFR hn ha hk hβ hu,
      power_weight_integral hn, Real.div_rpow (Real.rpow_nonneg hu.le _) hn1.le,
      ← Real.rpow_mul hu.le]; ring
  have hmul_int : ∫ u in (0 : ℝ)..x,
      u ^ n * hazardRate (TauCeti.Probability.weibullMeasure β s) u =
      (k / (n + 1) ^ ((1 - a) / a)) * (x ^ ((n + 1) / a) / ((n + 1) / a)) := by
    rw [show ∫ u in (0 : ℝ)..x, u ^ n * hazardRate (TauCeti.Probability.weibullMeasure β s) u =
        (k / (n + 1) ^ ((1 - a) / a)) * ∫ u in (0 : ℝ)..x, u ^ (n + (n + 1) * ((1 - a) / a)) by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx.le,
        intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [hhr u hu.1, ← mul_assoc, mul_comm (u ^ n), mul_assoc, ← Real.rpow_add hu.1],
      power_weight_integral (by rw [show n + (n + 1) * ((1 - a) / a) = (n + 1) / a - 1 by
        field_simp [ha.ne']; ring]; linarith [div_pos hn1 ha]),
      show n + (n + 1) * ((1 - a) / a) + 1 = (n + 1) / a by field_simp [ha.ne']; ring]
  rw [weightedAFR_def, hmul_int, power_weight_integral hn, hhr x hx,
    show x ^ ((n + 1) / a) = x ^ (n + 1) * x ^ ((n + 1) * ((1 - a) / a)) by
      rw [← Real.rpow_add hx]; congr 1; field_simp [ha.ne']; ring]
  field_simp [ha.ne', hn1.ne', (Real.rpow_pos_of_pos hx (n + 1)).ne']

/-- Power-weight specialization of `weightedGFR` proportionality to a two-parameter Weibull
distribution when `β = 1 - (n + 1) * log b > 0`. -/
theorem hazardRate_weibullMeasure_eq_power_weight_GFR {n b k x : ℝ} (hn : -1 < n) (hb : 0 < b)
    (hk : 0 < k) (hβ : 0 < 1 - (n + 1) * Real.log b) (hx : 0 < x) :
    let β : ℝ := 1 - (n + 1) * Real.log b
    let s : ℝ := (β * (n + 1) ^ (Real.log (Real.exp 1 / b) - 1) / k) ^ (1 / β)
    k * (∫ u in (0 : ℝ)..x, u ^ n) ^ (Real.log (Real.exp 1 / b) - 1) =
      hazardRate (TauCeti.Probability.weibullMeasure β s) x :=
  hazardRate_weibull_power_eq hn hk hβ hx (by rw [log_exp_one_div_sub_one hb]; ring) rfl

private lemma intervalIntegrable_rpow_mul_log {n x : ℝ} (hn : -1 < n) (hx : 0 ≤ x) :
    IntervalIntegrable (fun u ↦ u ^ n * Real.log u) volume 0 x := by
  let ε : ℝ := (n + 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ ε * Real.log u) (Set.Icc 0 x) := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ u ^ ε * Real.log u)
        (fun u : ℝ ↦ ε⁻¹ * (u ^ ε * Real.log (u ^ ε))) (Set.Icc 0 x) := fun u hu ↦ by
      dsimp only
      rcases (Set.mem_Icc.mp hu).1.eq_or_lt with rfl | hu_pos
      · simp [Real.zero_rpow hε.ne']
      · rw [Real.log_rpow hu_pos]; field_simp [hε.ne']
    exact ContinuousOn.congr (continuousOn_const.mul (Real.continuous_mul_log.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hε.le))) hcongr
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hdom : IntervalIntegrable (fun u : ℝ ↦ M * u ^ (n - ε)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by dsimp [ε]; linarith)).const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hdom ⊢
  have hf_cont : ContinuousOn (fun u : ℝ ↦ u ^ n * Real.log u) (Set.Ioc 0 x) :=
    (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ioc 0 x) ↦ Or.inl hu.1.ne').mul
      (continuousOn_id.log fun u (hu : u ∈ Set.Ioc 0 x) ↦ hu.1.ne')
  refine hdom.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioc) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
  have h1 : u ^ n * Real.log u = u ^ (n - ε) * (u ^ ε * Real.log u) := by
    rw [← mul_assoc, ← Real.rpow_add hu.1]; ring_nf
  rw [h1, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), Real.norm_eq_abs,
    mul_comm M]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM u ⟨hu.1.le, hu.2⟩)
    (Real.rpow_nonneg hu.1.le _)

private lemma power_weight_log_integral {n x : ℝ} (hn : -1 < n) (hx : 0 < x) :
    ∫ u in (0 : ℝ)..x, u ^ n * Real.log u =
      x ^ (n + 1) / (n + 1) * (Real.log x - 1 / (n + 1)) := by
  have hn1 : 0 < n + 1 := by linarith
  let F : ℝ → ℝ := fun u ↦ u ^ (n + 1) / (n + 1) * (Real.log u - 1 / (n + 1))
  have hF_cont : ContinuousOn F (Set.Icc 0 x) := by
    have hcongr : Set.EqOn F (fun u ↦ (n + 1)⁻¹ * ((n + 1)⁻¹ * (u ^ (n + 1) *
        Real.log (u ^ (n + 1))) - u ^ (n + 1) / (n + 1))) (Set.Icc 0 x) := fun u hu ↦ by
      dsimp only [F]
      rcases (Set.mem_Icc.mp hu).1.eq_or_lt with rfl | hu_pos
      · simp [Real.zero_rpow hn1.ne']
      · rw [Real.log_rpow hu_pos]; field_simp [hn1.ne']
    have hpow : ContinuousOn (fun u : ℝ ↦ u ^ (n + 1)) (Set.Icc 0 x) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hn1.le
    exact ContinuousOn.congr (continuousOn_const.mul ((continuousOn_const.mul
      (Real.continuous_mul_log.comp_continuousOn hpow)).sub (hpow.div_const _))) hcongr
  have hF_deriv : ∀ u ∈ Set.Ioo 0 x, HasDerivAt F (u ^ n * Real.log u) u := fun u hu ↦ by
    have hp := (Real.hasDerivAt_rpow_const (p := n + 1) (Or.inl hu.1.ne')).div_const (n + 1)
    have hl := (Real.hasDerivAt_log hu.1.ne').sub_const (1 / (n + 1))
    refine (hp.mul hl).congr_deriv ?_
    rw [add_sub_cancel_right,
      show u ^ (n + 1) = u ^ n * u by rw [Real.rpow_add hu.1, Real.rpow_one]]
    field_simp [hn1.ne', hu.1.ne']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hF_cont hF_deriv
    (intervalIntegrable_rpow_mul_log hn hx.le)
  dsimp only [F] at hftc
  rwa [Real.zero_rpow hn1.ne', zero_div, zero_mul, sub_zero] at hftc

/-- The Weibull law identified in `hazardRate_weibullMeasure_eq_power_weight_GFR` satisfies
`weightedGFR (fun u ↦ u ^ n) (hazardRate _) x = b * hazardRate _ x` for all `x > 0`. -/
theorem weightedGFR_pow_weibullMeasure {n b k x : ℝ} (hn : -1 < n) (hb : 0 < b) (hk : 0 < k)
    (hβ : 0 < 1 - (n + 1) * Real.log b) (hx : 0 < x) :
    let β : ℝ := 1 - (n + 1) * Real.log b
    let s : ℝ := (β * (n + 1) ^ (Real.log (Real.exp 1 / b) - 1) / k) ^ (1 / β)
    weightedGFR (fun u ↦ u ^ n) (hazardRate (TauCeti.Probability.weibullMeasure β s)) x =
      b * hazardRate (TauCeti.Probability.weibullMeasure β s) x := by
  intro β s; have hn1 : 0 < n + 1 := by linarith
  let p : ℝ := Real.log (Real.exp 1 / b) - 1
  let C : ℝ := k / (n + 1) ^ p
  have hC : 0 < C := div_pos hk (Real.rpow_pos_of_pos hn1 p)
  have hp : p = -Real.log b := log_exp_one_div_sub_one hb
  have hhr : ∀ u > 0, hazardRate (TauCeti.Probability.weibullMeasure β s) u =
      C * u ^ ((n + 1) * p) := fun u hu ↦ by
    rw [← hazardRate_weibullMeasure_eq_power_weight_GFR hn hb hk hβ hu,
      power_weight_integral hn, Real.div_rpow (Real.rpow_nonneg hu.le _) hn1.le,
      ← Real.rpow_mul hu.le]
    dsimp only [C, p]; ring
  have hint1 : IntervalIntegrable (fun u ↦ Real.log C * u ^ n) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' hn).const_mul (Real.log C)
  have hint2 : IntervalIntegrable (fun u ↦ (n + 1) * p * (u ^ n * Real.log u)) volume 0 x :=
    (intervalIntegrable_rpow_mul_log hn hx.le).const_mul ((n + 1) * p)
  have hlog_int : ∫ u in (0 : ℝ)..x, u ^ n * Real.log (hazardRate
      (TauCeti.Probability.weibullMeasure β s) u) = (x ^ (n + 1) / (n + 1)) *
      (Real.log C + (n + 1) * p * (Real.log x - 1 / (n + 1))) := by
    rw [show ∫ u in (0 : ℝ)..x,
        u ^ n * Real.log (hazardRate (TauCeti.Probability.weibullMeasure β s) u) =
        ∫ u in (0 : ℝ)..x, (Real.log C * u ^ n + (n + 1) * p * (u ^ n * Real.log u)) by
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [hhr u hu.1, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hu.1 _).ne',
        Real.log_rpow hu.1]; ring,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, power_weight_integral hn,
      power_weight_log_integral hn hx]
    ring
  rw [weightedGFR_def, hlog_int, power_weight_integral hn, mul_div_cancel_left₀ _
    (div_pos (Real.rpow_pos_of_pos hx _) hn1).ne', hhr x hx,
    show Real.log C + (n + 1) * p * (Real.log x - 1 / (n + 1)) =
      Real.log (b * (C * x ^ ((n + 1) * p))) by
      rw [Real.log_mul hb.ne' (mul_pos hC (Real.rpow_pos_of_pos hx _)).ne',
        Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx, hp]
      field_simp [hn1.ne']; ring,
    Real.exp_log (mul_pos hb (mul_pos hC (Real.rpow_pos_of_pos hx _)))]

/-- Power-weight specialization of `weightedHFR` proportionality to a two-parameter Weibull
distribution when `β = 1 + (n + 1) * (1 - c) > 0`. -/
theorem hazardRate_weibullMeasure_eq_power_weight_HFR {n c k x : ℝ} (hn : -1 < n)
    (hk : 0 < k) (hβ : 0 < 1 + (n + 1) * (1 - c)) (hx : 0 < x) :
    let β : ℝ := 1 + (n + 1) * (1 - c)
    let s : ℝ := (β * (n + 1) ^ (1 - c) / k) ^ (1 / β)
    k * (∫ u in (0 : ℝ)..x, u ^ n) ^ (1 - c) =
      hazardRate (TauCeti.Probability.weibullMeasure β s) x :=
  hazardRate_weibull_power_eq hn hk hβ hx rfl rfl

/-- The Weibull law identified in `hazardRate_weibullMeasure_eq_power_weight_HFR` satisfies
`weightedHFR (fun u ↦ u ^ n) (hazardRate _) x = c * hazardRate _ x` for all `x > 0`. -/
theorem weightedHFR_pow_weibullMeasure {n c k x : ℝ} (hn : -1 < n) (hc : 0 < c) (hk : 0 < k)
    (hβ : 0 < 1 + (n + 1) * (1 - c)) (hx : 0 < x) :
    let β : ℝ := 1 + (n + 1) * (1 - c)
    let s : ℝ := (β * (n + 1) ^ (1 - c) / k) ^ (1 / β)
    weightedHFR (fun u ↦ u ^ n) (hazardRate (TauCeti.Probability.weibullMeasure β s)) x =
      c * hazardRate (TauCeti.Probability.weibullMeasure β s) x := by
  intro β s; have hn1 : 0 < n + 1 := by linarith
  have hhr : ∀ u > 0, hazardRate (TauCeti.Probability.weibullMeasure β s) u =
      (k / (n + 1) ^ (1 - c)) * u ^ ((n + 1) * (1 - c)) := fun u hu ↦ by
    rw [← hazardRate_weibullMeasure_eq_power_weight_HFR hn hk hβ hu,
      power_weight_integral hn, Real.div_rpow (Real.rpow_nonneg hu.le _) hn1.le,
      ← Real.rpow_mul hu.le]; ring
  have hdiv_int : ∫ u in (0 : ℝ)..x,
      u ^ n / hazardRate (TauCeti.Probability.weibullMeasure β s) u =
      ((n + 1) ^ (1 - c) / k) * (x ^ (c * (n + 1)) / (c * (n + 1))) := by
    rw [show ∫ u in (0 : ℝ)..x, u ^ n / hazardRate (TauCeti.Probability.weibullMeasure β s) u =
        ((n + 1) ^ (1 - c) / k) * ∫ u in (0 : ℝ)..x, u ^ (c * (n + 1) - 1) by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx.le,
        intervalIntegral.integral_of_le hx.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [hhr u hu.1, show c * (n + 1) - 1 = n - (n + 1) * (1 - c) by ring, Real.rpow_sub hu.1]
      field_simp [hk.ne', (Real.rpow_pos_of_pos hn1 (1 - c)).ne'],
      power_weight_integral (by linarith [mul_pos hc hn1]),
      show c * (n + 1) - 1 + 1 = c * (n + 1) by ring]
  rw [weightedHFR_def, hdiv_int, power_weight_integral hn, hhr x hx,
    show x ^ (n + 1) = x ^ (c * (n + 1)) * x ^ ((n + 1) * (1 - c)) by
      rw [← Real.rpow_add hx]; congr 1; ring]
  field_simp [hc.ne', hk.ne', hn1.ne', (Real.rpow_pos_of_pos hn1 (1 - c)).ne',
    (Real.rpow_pos_of_pos hx (c * (n + 1))).ne']

private lemma monotoneOn_mul_rpow_iff_of_eq {w h : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) {k p : ℝ} (hk : 0 < k)
    (hsol : ∀ x > 0, h x = k * (∫ u in (0 : ℝ)..x, w u) ^ p) :
    MonotoneOn h (Set.Ioi 0) ↔ 0 ≤ p := by
  let W : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, w u
  have hW_pos : ∀ x > 0, 0 < W x := fun _ hx ↦ intervalIntegral_pos_Ici hw_cont hw_pos hx
  rw [show MonotoneOn h (Set.Ioi 0) ↔ MonotoneOn (fun x ↦ k * W x ^ p) (Set.Ioi 0) from
    ⟨fun hm _ hx _ hy hxy ↦ by
        change k * W _ ^ p ≤ k * W _ ^ p; rw [← hsol _ hx, ← hsol _ hy]; exact hm hx hy hxy,
     fun hm _ hx _ hy hxy ↦ by rw [hsol _ hx, hsol _ hy]; exact hm hx hy hxy⟩]
  refine ⟨fun hm ↦ ?_, fun hp x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (hW_pos x hx).le ((strictMonoOn_primitive_Ici hw_cont hw_pos).monotoneOn hx hy hxy) hp) hk.le⟩
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (hW_pos 1 one_pos) p) (le_of_mul_le_mul_left
    (hm (one_pos : (1 : ℝ) ∈ Set.Ioi 0) (two_pos : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num)) hk)
  rw [Real.log_rpow (hW_pos 1 one_pos), Real.log_rpow (hW_pos 2 two_pos)] at hlog
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ p * (Real.log (W 2) - Real.log (W 1)))
    (sub_pos.mpr (Real.log_lt_log (hW_pos 1 one_pos) (strictMonoOn_primitive_Ici hw_cont hw_pos
      (one_pos : (1 : ℝ) ∈ Set.Ioi 0) (two_pos : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num))))

private lemma antitoneOn_mul_rpow_iff_of_eq {w h : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_pos : ∀ u > 0, 0 < w u) {k p : ℝ} (hk : 0 < k)
    (hsol : ∀ x > 0, h x = k * (∫ u in (0 : ℝ)..x, w u) ^ p) :
    AntitoneOn h (Set.Ioi 0) ↔ p ≤ 0 := by
  have hpos : ∀ x > 0, 0 < h x := fun x hx ↦ by
    rw [hsol x hx]; exact mul_pos hk
      (Real.rpow_pos_of_pos (intervalIntegral_pos_Ici hw_cont hw_pos hx) p)
  have hinv : ∀ x > 0, (h x)⁻¹ = k⁻¹ * (∫ u in (0 : ℝ)..x, w u) ^ (-p) := fun x hx ↦ by
    rw [hsol x hx, mul_inv, Real.rpow_neg (intervalIntegral_pos_Ici hw_cont hw_pos hx).le]
  rw [show AntitoneOn h (Set.Ioi 0) ↔ MonotoneOn (fun x ↦ (h x)⁻¹) (Set.Ioi 0) from
      ⟨fun ha _ hx _ hy hxy ↦ (inv_le_inv₀ (hpos _ hx) (hpos _ hy)).mpr (ha hx hy hxy),
       fun hm _ hx _ hy hxy ↦ (inv_le_inv₀ (hpos _ hx) (hpos _ hy)).mp (hm hx hy hxy)⟩,
    monotoneOn_mul_rpow_iff_of_eq hw_cont hw_pos (inv_pos.mpr hk) hinv, Left.nonneg_neg_iff]

/-- If `weightedAFR w h x = a * h x` on `(0, ∞)` (`a > 0`), `h` is monotone iff `a ≤ 1`. -/
theorem monotoneOn_iff_le_one_of_weightedAFR_eq_mul {w h : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hA : ∀ x > 0, weightedAFR w h x = a * h x) : MonotoneOn h (Set.Ioi 0) ↔ a ≤ 1 := by
  obtain ⟨k, hk, hsol⟩ := (weightedAFR_eq_mul_iff ha hw_cont hw_pos hh_diff hh_pos hmul_int).mp hA
  rw [monotoneOn_mul_rpow_iff_of_eq hw_cont hw_pos hk hsol]
  exact ⟨fun h ↦ by linarith [mul_nonneg h ha.le, div_mul_cancel₀ (1 - a) ha.ne'],
    fun h ↦ div_nonneg (sub_nonneg.mpr h) ha.le⟩

/-- If `weightedAFR w h x = a * h x` on `(0, ∞)` (`a > 0`), `h` is antitone iff `1 ≤ a`. -/
theorem antitoneOn_iff_one_le_of_weightedAFR_eq_mul {w h : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hmul_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hA : ∀ x > 0, weightedAFR w h x = a * h x) : AntitoneOn h (Set.Ioi 0) ↔ 1 ≤ a := by
  obtain ⟨k, hk, hsol⟩ := (weightedAFR_eq_mul_iff ha hw_cont hw_pos hh_diff hh_pos hmul_int).mp hA
  rw [antitoneOn_mul_rpow_iff_of_eq hw_cont hw_pos hk hsol]
  refine ⟨fun h ↦ ?_, fun h ↦ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le⟩
  linarith [mul_nonpos_of_nonpos_of_nonneg h ha.le, div_mul_cancel₀ (1 - a) ha.ne']

/-- If `weightedGFR w h x = b * h x` on `(0, ∞)` (`b > 0`), `h` is monotone iff `b ≤ 1`. -/
theorem monotoneOn_iff_le_one_of_weightedGFR_eq_mul {w h : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hG : ∀ x > 0, weightedGFR w h x = b * h x) : MonotoneOn h (Set.Ioi 0) ↔ b ≤ 1 := by
  obtain ⟨k, hk, hsol⟩ :=
    (weightedGFR_eq_mul_iff_neg_log hb hw_cont hw_pos hh_diff hh_pos hlog_int).mp hG
  rw [monotoneOn_mul_rpow_iff_of_eq hw_cont hw_pos hk hsol, Left.nonneg_neg_iff,
    Real.log_nonpos_iff hb.le]

/-- If `weightedGFR w h x = b * h x` on `(0, ∞)` (`b > 0`), `h` is antitone iff `1 ≤ b`. -/
theorem antitoneOn_iff_one_le_of_weightedGFR_eq_mul {w h : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hlog_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hG : ∀ x > 0, weightedGFR w h x = b * h x) : AntitoneOn h (Set.Ioi 0) ↔ 1 ≤ b := by
  obtain ⟨k, hk, hsol⟩ :=
    (weightedGFR_eq_mul_iff_neg_log hb hw_cont hw_pos hh_diff hh_pos hlog_int).mp hG
  rw [antitoneOn_mul_rpow_iff_of_eq hw_cont hw_pos hk hsol, Left.neg_nonpos_iff,
    Real.log_nonneg_iff hb]

/-- If `weightedHFR w h x = c * h x` on `(0, ∞)` (`c > 0`), `h` is monotone iff `c ≤ 1`. -/
theorem monotoneOn_iff_le_one_of_weightedHFR_eq_mul {w h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x)
    (hH : ∀ x > 0, weightedHFR w h x = c * h x) : MonotoneOn h (Set.Ioi 0) ↔ c ≤ 1 := by
  obtain ⟨k, hk, hsol⟩ := (weightedHFR_eq_mul_iff hc hw_cont hw_pos hh_diff hh_pos hdiv_int).mp hH
  rw [monotoneOn_mul_rpow_iff_of_eq hw_cont hw_pos hk hsol, sub_nonneg]

/-- If `weightedHFR w h x = c * h x` on `(0, ∞)` (`c > 0`), `h` is antitone iff `1 ≤ c`. -/
theorem antitoneOn_iff_one_le_of_weightedHFR_eq_mul {w h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ u > 0, 0 < w u)
    (hh_diff : DifferentiableOn ℝ h (Set.Ioi 0)) (hh_pos : ∀ x > 0, 0 < h x)
    (hdiv_int : ∀ x > 0, IntervalIntegrable (fun u ↦ w u / h u) volume 0 x)
    (hH : ∀ x > 0, weightedHFR w h x = c * h x) : AntitoneOn h (Set.Ioi 0) ↔ 1 ≤ c := by
  obtain ⟨k, hk, hsol⟩ := (weightedHFR_eq_mul_iff hc hw_cont hw_pos hh_diff hh_pos hdiv_int).mp hH
  rw [antitoneOn_mul_rpow_iff_of_eq hw_cont hw_pos hk hsol, sub_nonpos]

/-- Witness refuting the unrestricted exponential-weight impossibility claim: for `w(x) = exp (-x)`
and `h(x) = 1 - exp (-x)`, `μ := weightedSurvivalMeasure (fun _ ↦ 1) h` is a genuine probability
measure with `hazardRate μ x = h x` and `weightedAFR w (hazardRate μ) x = (1 / 2) * hazardRate μ x`
for all `x > 0`. -/
theorem exp_weight_neg_prob_measure_afr_witness :
    let w : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let h : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x)
    let μ : Measure ℝ := weightedSurvivalMeasure (fun _ ↦ 1) h
    IsProbabilityMeasure μ ∧ (∀ x > 0, hazardRate μ x = h x) ∧
      (∀ x > 0, weightedAFR w (hazardRate μ) x = (1 / 2) * hazardRate μ x) := by
  intro w h μ
  have hw1 : ∀ u ∈ Set.Ici (0 : ℝ), (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hh_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ h u := fun u hu ↦ by
    dsimp only [h]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ici.mp hu))]
  have hcont : ContinuousOn (fun u ↦ (1 : ℝ) * h u) (Set.Ici 0) :=
    (continuous_const.mul
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).continuousOn
  have htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, (1 : ℝ) * h u) atTop atTop := by
    have hev : ∀ x : ℝ, ∫ u in (0 : ℝ)..x, (1 : ℝ) * h u = x + Real.exp (-x) - 1 := fun x ↦ by
      have hder : ∀ u ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun t ↦ t + Real.exp (-t)) ((1 : ℝ) * h u) u := fun u _ ↦
        ((hasDerivAt_id u).add (hasDerivAt_id u).neg.exp).congr_deriv (by simp [h]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((continuous_const.mul
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 x)]
      norm_num
    simp_rw [hev]
    exact tendsto_atTop.mpr fun b ↦
      eventually_atTop.mpr ⟨b + 1, fun x hx ↦ by linarith [Real.exp_pos (-x)]⟩
  have hhr : ∀ x > 0, hazardRate μ x = h x := fun x hx ↦ by
    simpa only [one_mul] using hazardRate_weightedSurvivalMeasure hw1 hh_nn hcont htop hx
  refine ⟨isProbabilityMeasure_weightedSurvivalMeasure hw1 hh_nn hcont htop, hhr, fun x hx ↦ ?_⟩
  have hW : ∫ u in (0 : ℝ)..x, w u = h x := by
    have hder : ∀ u ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t ↦ -Real.exp (-t)) (w u) u :=
      fun u _ ↦ ((hasDerivAt_id u).neg.exp.neg).congr_deriv (by simp [w])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x)]
    simp [h]; ring
  have hnum_h : ∫ u in (0 : ℝ)..x, w u * h u = (1 / 2) * h x ^ 2 := by
    have hder : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (1 - Real.exp (-t)) ^ 2) (w u * h u) u := fun u _ ↦
      ((((hasDerivAt_id u).neg.exp.const_sub 1).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp [w, h]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (((Real.continuous_exp.comp
      continuous_neg).mul (continuous_const.sub
        (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 x)]
    simp [h]
  have hnum : ∫ u in (0 : ℝ)..x, w u * hazardRate μ u = (1 / 2) * h x ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.le,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hhr u hu.1],
      ← intervalIntegral.integral_of_le hx.le, hnum_h]
  have hhx_pos : 0 < h x := by
    dsimp only [h]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]
  rw [weightedAFR_def, hnum, hW, hhr x hx]; field_simp [hhx_pos.ne']

/-- Witness refuting the unrestricted exponential-weight impossibility claim for positive rate:
for `w(x) = exp x` and `h(x) = exp x - 1`, `μ := weightedSurvivalMeasure (fun _ ↦ 1) h` is a
genuine probability measure with `hazardRate μ x = h x` and
`weightedAFR w (hazardRate μ) x = (1 / 2) * hazardRate μ x` for all `x > 0`. -/
theorem exp_weight_pos_prob_measure_afr_witness :
    let w : ℝ → ℝ := fun x ↦ Real.exp x
    let h : ℝ → ℝ := fun x ↦ Real.exp x - 1
    let μ : Measure ℝ := weightedSurvivalMeasure (fun _ ↦ 1) h
    IsProbabilityMeasure μ ∧ (∀ x > 0, hazardRate μ x = h x) ∧
      (∀ x > 0, weightedAFR w (hazardRate μ) x = (1 / 2) * hazardRate μ x) := by
  intro w h μ
  have hw1 : ∀ u ∈ Set.Ici (0 : ℝ), (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hh_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ h u := fun u hu ↦ by
    dsimp only [h]; linarith [Real.one_le_exp (Set.mem_Ici.mp hu)]
  have hcont : ContinuousOn (fun u ↦ (1 : ℝ) * h u) (Set.Ici 0) :=
    (continuous_const.mul (Real.continuous_exp.sub continuous_const)).continuousOn
  have htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, (1 : ℝ) * h u) atTop atTop := by
    have hev : ∀ x : ℝ, ∫ u in (0 : ℝ)..x, (1 : ℝ) * h u = Real.exp x - x - 1 := fun x ↦ by
      have hder : ∀ u ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun t ↦ Real.exp t - t) ((1 : ℝ) * h u) u := fun u _ ↦
        ((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).congr_deriv (by simp [h])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((continuous_const.mul
        (Real.continuous_exp.sub continuous_const)).intervalIntegrable 0 x)]
      norm_num
    simp_rw [hev]
    refine tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨max 4 b, fun x hx ↦ ?_⟩
    have hx4 : 4 ≤ x := (le_max_left 4 b).trans hx
    have hxb : b ≤ x := (le_max_right 4 b).trans hx
    have hexp_sq : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
    have h2 : (1 + x / 2) * (1 + x / 2) ≤ Real.exp x := by
      rw [hexp_sq]; exact mul_le_mul h1 h1 (by linarith) (Real.exp_pos _).le
    nlinarith
  have hhr : ∀ x > 0, hazardRate μ x = h x := fun x hx ↦ by
    simpa only [one_mul] using hazardRate_weightedSurvivalMeasure hw1 hh_nn hcont htop hx
  refine ⟨isProbabilityMeasure_weightedSurvivalMeasure hw1 hh_nn hcont htop, hhr, fun x hx ↦ ?_⟩
  have hW : ∫ u in (0 : ℝ)..x, w u = h x := by
    dsimp only [w, h]; rw [_root_.integral_exp, Real.exp_zero]
  have hnum_h : ∫ u in (0 : ℝ)..x, w u * h u = (1 / 2) * h x ^ 2 := by
    have hder : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (Real.exp t - 1) ^ 2) (w u * h u) u := fun u _ ↦
      ((((Real.hasDerivAt_exp u).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp [w, h]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((Real.continuous_exp.mul
      (Real.continuous_exp.sub continuous_const)).intervalIntegrable 0 x)]
    simp [h]
  have hnum : ∫ u in (0 : ℝ)..x, w u * hazardRate μ u = (1 / 2) * h x ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.le,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hhr u hu.1],
      ← intervalIntegral.integral_of_le hx.le, hnum_h]
  have hhx_pos : 0 < h x := by dsimp only [h]; linarith [Real.one_lt_exp_iff.mpr hx]
  rw [weightedAFR_def, hnum, hW, hhr x hx]; field_simp [hhx_pos.ne']

private lemma exp_weight_pos_continuousOn_and_pos {n a k : ℝ} (hn : 0 < n) (hk : 0 < k) :
    let h : ℝ → ℝ := fun u ↦ k * ((Real.exp (n * u) - 1) / n) ^ ((1 - a) / a)
    ContinuousOn h (Set.Ioi 0) ∧ ∀ u > 0, 0 < h u := by
  intro h
  have hbase_cont : Continuous fun u : ℝ ↦ (Real.exp (n * u) - 1) / n :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div_const n
  have hbase_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < (Real.exp (n * u) - 1) / n := fun u hu ↦
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hn hu))) hn
  exact ⟨continuousOn_const.mul
      (hbase_cont.continuousOn.rpow_const fun u hu ↦ Or.inl (hbase_pos u hu).ne'),
    fun u hu ↦ mul_pos hk (Real.rpow_pos_of_pos (hbase_pos u hu) _)⟩

private lemma intervalIntegrable_exp_weight_pos_of_one_lt {n a k x : ℝ} (hn : 0 < n)
    (ha : 1 < a) (hk : 0 < k) (hx : 0 ≤ x) :
    IntervalIntegrable (fun u ↦ k * ((Real.exp (n * u) - 1) / n) ^ ((1 - a) / a)) volume 0 x := by
  let p : ℝ := (1 - a) / a; have ha0 : 0 < a := zero_lt_one.trans ha
  have hp_neg : p < 0 := div_neg_of_neg_of_pos (sub_neg.mpr ha) ha0
  have hp_gt : -1 < p := by
    have hp1 : p + 1 = 1 / a := by dsimp [p]; field_simp [ha0.ne']; ring
    linarith [div_pos one_pos ha0]
  obtain ⟨hh_cont, hh_pos⟩ := exp_weight_pos_continuousOn_and_pos (a := a) hn hk
  have hdom := (intervalIntegral.intervalIntegrable_rpow' hp_gt (a := 0) (b := x)).const_mul k
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hdom ⊢
  refine hdom.mono' ((hh_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
    measurableSet_Ioc) ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_))
  have hu_le : u ≤ (Real.exp (n * u) - 1) / n := by
    rw [le_div_iff₀ hn]; linarith [Real.add_one_le_exp (n * u)]
  rw [Real.norm_of_nonneg (hh_pos u hu.1).le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu.1 hu_le hp_neg.le) hk.le

private lemma integral_exp_weight_pos_of_one_lt_le {n a k : ℝ} (hn : 0 < n) (ha : 1 < a)
    (hk : 0 < k) : ∃ M > 0, ∀ x ≥ 0,
      ∫ u in (0 : ℝ)..x, k * ((Real.exp (n * u) - 1) / n) ^ ((1 - a) / a) ≤ M := by
  let p : ℝ := (1 - a) / a; let h : ℝ → ℝ := fun u ↦ k * ((Real.exp (n * u) - 1) / n) ^ p
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hp_neg : p < 0 := div_neg_of_neg_of_pos (sub_neg.mpr ha) ha0
  have hp_gt : -1 < p := by
    have hp1 : p + 1 = 1 / a := by dsimp [p]; field_simp [ha0.ne']; ring
    linarith [div_pos one_pos ha0]
  have hp1_pos : 0 < p + 1 := by linarith
  have hnp_neg : n * p < 0 := mul_neg_of_pos_of_neg hn hp_neg
  let M₁ : ℝ := k / (p + 1); let δ : ℝ := (1 - Real.exp (-n)) / n
  have hδ_pos : 0 < δ := div_pos (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hn)]) hn
  let C : ℝ := k * δ ^ p; let M₂ : ℝ := C / (-(n * p))
  have hM₁_pos : 0 < M₁ := div_pos hk hp1_pos
  have hM₂_pos : 0 < M₂ :=
    div_pos (mul_pos hk (Real.rpow_pos_of_pos hδ_pos p)) (neg_pos.mpr hnp_neg)
  refine ⟨M₁ + M₂, add_pos hM₁_pos hM₂_pos, fun x hx ↦ ?_⟩
  have h01_int := intervalIntegrable_exp_weight_pos_of_one_lt (a := a) hn ha hk zero_le_one
  have hI01 : ∫ u in (0 : ℝ)..1, h u ≤ M₁ := by
    have hdom_int := (intervalIntegral.intervalIntegrable_rpow' hp_gt (a := 0) (b := 1)).const_mul k
    have hle : ∀ u ∈ Set.Icc (0 : ℝ) 1, h u ≤ k * u ^ p := fun u hu ↦ by
      rcases hu.1.eq_or_lt with rfl | hu_pos
      · simp [h, Real.zero_rpow hp_neg.ne]
      · have hu_le : u ≤ (Real.exp (n * u) - 1) / n := by
          rw [le_div_iff₀ hn]; linarith [Real.add_one_le_exp (n * u)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu_pos hu_le hp_neg.le) hk.le
    calc ∫ u in (0 : ℝ)..1, h u ≤ ∫ u in (0 : ℝ)..1, k * u ^ p :=
          intervalIntegral.integral_mono_on zero_le_one h01_int hdom_int hle
      _ = M₁ := by
        rw [intervalIntegral.integral_const_mul, _root_.integral_rpow (Or.inl hp_gt),
          Real.one_rpow, Real.zero_rpow hp1_pos.ne', sub_zero]; dsimp only [M₁]; ring
  rcases le_or_gt x 1 with hx1 | h1x
  · obtain ⟨_, hh_pos⟩ := exp_weight_pos_continuousOn_and_pos (a := a) hn hk
    have hmono : ∫ u in (0 : ℝ)..x, h u ≤ ∫ u in (0 : ℝ)..1, h u := by
      rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set h01_int.1
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ (hh_pos u hu.1).le))
        (Eventually.of_forall fun u hu ↦ ⟨hu.1, hu.2.trans hx1⟩)
    exact (hmono.trans hI01).trans (le_add_of_nonneg_right hM₂_pos.le)
  · have h1x_int : IntervalIntegrable h volume 1 x :=
      h01_int.symm.trans (intervalIntegrable_exp_weight_pos_of_one_lt (a := a) hn ha hk hx)
    have hexp_int : IntervalIntegrable (fun u ↦ C * Real.exp (n * p * u)) volume 1 x :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 1 x
    have hle_tail : ∀ u ∈ Set.Icc (1 : ℝ) x, h u ≤ C * Real.exp (n * p * u) := fun u hu ↦ by
      have hexp1 : 1 ≤ Real.exp (n * u) * Real.exp (-n) := by
        have hmul := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hu.1] : -n * u ≤ -n)) (Real.exp_pos (n * u)).le
        rwa [← Real.exp_add, show n * u + -n * u = 0 by ring, Real.exp_zero] at hmul
      have hbase_le : δ * Real.exp (n * u) ≤ (Real.exp (n * u) - 1) / n := by
        rw [le_div_iff₀ hn, mul_right_comm]; dsimp only [δ]
        rw [div_mul_cancel₀ _ hn.ne']; linarith
      have hrpow_le := Real.rpow_le_rpow_of_nonpos
        (mul_pos hδ_pos (Real.exp_pos (n * u))) hbase_le hp_neg.le
      have hrpow_eq : (δ * Real.exp (n * u)) ^ p = δ ^ p * Real.exp (n * p * u) := by
        rw [Real.mul_rpow hδ_pos.le (Real.exp_pos (n * u)).le, ← Real.exp_mul]; congr 2; ring
      dsimp only [h, C]
      calc k * ((Real.exp (n * u) - 1) / n) ^ p ≤ k * (δ * Real.exp (n * u)) ^ p :=
            mul_le_mul_of_nonneg_left hrpow_le hk.le
        _ = k * δ ^ p * Real.exp (n * p * u) := by rw [hrpow_eq]; ring
    have hI1x : ∫ u in (1 : ℝ)..x, h u ≤ M₂ := by
      have hder : ∀ u ∈ Set.uIcc (1 : ℝ) x,
          HasDerivAt (fun t ↦ (C / (n * p)) * Real.exp (n * p * t))
            (C * Real.exp (n * p * u)) u := fun u _ ↦ by
        refine (((hasDerivAt_id u).const_mul (n * p)).exp.const_mul (C / (n * p))).congr_deriv ?_
        simp only [id_eq, mul_one]; field_simp [hn.ne', hp_neg.ne]
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hexp_int
      have hdiff : (C / (n * p)) * Real.exp (n * p * x) -
          (C / (n * p)) * Real.exp (n * p * 1) =
          M₂ * (Real.exp (n * p) - Real.exp (n * p * x)) := by
        dsimp only [M₂]; rw [mul_one, div_neg]; ring
      have hexp_sub : Real.exp (n * p) - Real.exp (n * p * x) ≤ 1 := by
        linarith [Real.exp_le_one_iff.mpr hnp_neg.le, Real.exp_pos (n * p * x)]
      exact (intervalIntegral.integral_mono_on h1x.le h1x_int hexp_int hle_tail).trans
        (by rw [heval, hdiff]; nlinarith [hM₂_pos])
    rw [← intervalIntegral.integral_add_adjacent_intervals h01_int h1x_int]
    exact add_le_add hI01 hI1x

/-- Boundary failure case for `w(x) = exp (n * x)` with `n > 0` and proportionality constant
`a > 1`: `h(u) = k * ((exp (n * u) - 1) / n) ^ ((1 - a) / a)` has uniformly bounded cumulative
integral on `[0, ∞)` and does not yield a probability measure via `weightedSurvivalMeasure`. -/
theorem not_tendsto_integral_exp_weight_pos_of_one_lt {n a k : ℝ} (hn : 0 < n) (ha : 1 < a)
    (hk : 0 < k) :
    let h : ℝ → ℝ := fun u ↦ k * ((Real.exp (n * u) - 1) / n) ^ ((1 - a) / a)
    ¬ Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, h u) atTop atTop ∧
      ¬ IsProbabilityMeasure (weightedSurvivalMeasure (fun _ ↦ 1) h) := by
  intro h; obtain ⟨M, _, hM⟩ := integral_exp_weight_pos_of_one_lt_le hn ha hk
  refine ⟨fun htop ↦ ?_, fun hprob ↦ ?_⟩
  · obtain ⟨x, hx0, hxM⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (htop.eventually (eventually_ge_atTop (M + 1)))).exists
    linarith [hM x hx0]
  · set μ : Measure ℝ := weightedSurvivalMeasure (fun _ ↦ 1) h
    obtain ⟨hh_cont, hh_pos⟩ := exp_weight_pos_continuousOn_and_pos (a := a) hn hk
    have hIic : μ (Set.Iic 0) = 0 := by
      dsimp only [μ]; rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Iic]
      exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦
        by simp [not_lt.mpr (Set.mem_Iic.mp hx)]
    have huniv_eq : μ Set.univ = μ (Set.Ioi 0) := by
      rw [← Set.Iic_union_Ioi (a := (0 : ℝ)), measure_union (Set.Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi, hIic, zero_add]
    have hIoi_union : Set.Ioi (0 : ℝ) = ⋃ N : ℕ, Set.Ioc (0 : ℝ) (N : ℝ) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      exact ⟨fun hx ↦ let ⟨N, hN⟩ := exists_nat_ge x; ⟨N, hx, hN⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hlim_meas : Tendsto (fun N : ℕ ↦ μ (Set.Ioc (0 : ℝ) (N : ℝ)))
        atTop (𝓝 (μ (Set.Ioi 0))) := hIoi_union ▸ tendsto_measure_iUnion_atTop fun _ _ hmn ↦
      Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)
    have hmeas_le : ∀ N : ℕ, μ (Set.Ioc (0 : ℝ) (N : ℝ)) ≤ ENNReal.ofReal (1 - Real.exp (-M)) :=
      fun N ↦ by
        set x : ℝ := (N : ℝ); have hx : 0 ≤ x := Nat.cast_nonneg N
        have hint_h := intervalIntegrable_exp_weight_pos_of_one_lt hn ha hk hx
        have hint_1h : IntervalIntegrable (fun u ↦ (1 : ℝ) * h u) volume 0 x := by
          simpa only [one_mul] using hint_h
        have hF_cont : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, (1 : ℝ) * h u) (Set.Icc 0 x) :=
          Set.uIcc_of_le hx ▸
            intervalIntegral.continuousOn_primitive_interval' hint_1h left_mem_uIcc
        have hS_cont : ContinuousOn (weightedSurvivalFun (fun _ ↦ 1) h) (Set.Icc 0 x) :=
          ContinuousOn.congr (Real.continuous_exp.comp_continuousOn hF_cont.neg)
            fun t _ ↦ weightedSurvivalFun_def (fun _ ↦ 1) h t
        have hint_dens : IntervalIntegrable (weightedDensityFun (fun _ ↦ 1) h) volume 0 x := by
          have hdens_cont : ContinuousOn (weightedDensityFun (fun _ ↦ 1) h) (Set.Ioc 0 x) :=
            ContinuousOn.congr ((continuousOn_const.mul (hh_cont.mono Set.Ioc_subset_Ioi_self)).mul
              (hS_cont.mono Set.Ioc_subset_Icc_self)) fun t _ ↦
              weightedDensityFun_def (fun _ ↦ 1) h t
          have hdom := hint_h; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hdom ⊢
          refine hdom.mono' (hdens_cont.aestronglyMeasurable measurableSet_Ioc)
            ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_))
          have hFt_nn : 0 ≤ ∫ u in (0 : ℝ)..t, (1 : ℝ) * h u := by
            rw [intervalIntegral.integral_of_le ht.1.le]
            exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
              mul_nonneg zero_le_one (hh_pos u hu.1).le
          have hd_nn : 0 ≤ weightedDensityFun (fun _ ↦ 1) h t := by
            rw [weightedDensityFun_def, weightedSurvivalFun_def]
            exact mul_nonneg (mul_nonneg zero_le_one (hh_pos t ht.1).le) (Real.exp_pos _).le
          rw [Real.norm_of_nonneg hd_nn, weightedDensityFun_def, one_mul]
          exact mul_le_of_le_one_right (hh_pos t ht.1).le (weightedSurvivalFun_def (fun _ ↦ 1) h t ▸
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr hFt_nn))
        have hS_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt (fun s ↦ -weightedSurvivalFun (fun _ ↦ 1) h s)
            (weightedDensityFun (fun _ ↦ 1) h t) t := fun t ht ↦ by
          have hd := hasDerivAt_integral_right_Ioi (f := fun u ↦ (1 : ℝ) * h u)
            (continuousOn_const.mul hh_cont) (fun u hu ↦ by
              simpa only [one_mul] using
                intervalIntegrable_exp_weight_pos_of_one_lt hn ha hk hu.le) ht.1
          exact ((hd.neg.exp.neg).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            simp [weightedSurvivalFun_def])).congr_deriv
            (by simp [weightedDensityFun_def, weightedSurvivalFun_def]; ring)
        have hint_dens_eq : ∫ t in (0 : ℝ)..x, weightedDensityFun (fun _ ↦ 1) h t =
            1 - weightedSurvivalFun (fun _ ↦ 1) h x := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hS_cont.neg
            hS_deriv hint_dens
          change _ = (-weightedSurvivalFun (fun _ ↦ 1) h x) -
            (-weightedSurvivalFun (fun _ ↦ 1) h 0) at hftc
          rw [hftc, show weightedSurvivalFun (fun _ ↦ 1) h 0 = 1 by simp [weightedSurvivalFun_def]]
          ring
        have hcongr : ∫⁻ t in Set.Ioc 0 x, ENNReal.ofReal
            (if 0 < t then weightedDensityFun (fun _ ↦ 1) h t else 0) =
            ∫⁻ t in Set.Ioc 0 x, ENNReal.ofReal (weightedDensityFun (fun _ ↦ 1) h t) :=
          setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [ht.1]
        rw [show μ (Set.Ioc 0 x) = ENNReal.ofReal (1 - weightedSurvivalFun (fun _ ↦ 1) h x) by
          dsimp only [μ]; rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Ioc,
            hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_dens.1
              ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ by
                rw [weightedDensityFun_def, weightedSurvivalFun_def]
                exact mul_nonneg (mul_nonneg zero_le_one (hh_pos t ht.1).le) (Real.exp_pos _).le)),
            ← intervalIntegral.integral_of_le hx, hint_dens_eq]]
        refine ENNReal.ofReal_le_ofReal <| by
          rw [weightedSurvivalFun_def]; exact sub_le_sub_left
            (Real.exp_le_exp.mpr (neg_le_neg (by simpa only [one_mul] using hM x hx))) 1
    exact ((huniv_eq ▸ (le_of_tendsto hlim_meas (Eventually.of_forall hmeas_le)).trans_lt
      (ENNReal.ofReal_lt_one.mpr (by linarith [Real.exp_pos (-M)])))).ne hprob.measure_univ

end WeibullAndMonotonicity

end Papers.arxiv_2404_06909
