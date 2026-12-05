module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05369.Defs

import PaperLib.Analysis.Asymptotics.LogIntegralComparison
import PaperLib.Probability.Martingale.ContinuousStrongLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2411_05369.DiseaseFreeAndVaccination
import Papers.arxiv_2411_05369.EndemicPersistence

/-!
# Stochastic Fluctuation Boundaries and Conservation Asymptotics (`arXiv:2411.05369`)

This module formalizes Appendix Proposition `\ref{prop1}` and Theorem `\ref{thm24}` from Balogh
and Oraby (`arXiv:2411.05369`, `main_2.tex`, Section 3.1.1 and Appendix):

1. **Conservation `liminf`/`limsup` inequality (`\eqref{liminfsup_inequality}`,
   `main_2.tex:1075-1094`)**:
   - `ae_S_add_I_eq_exp_integral`: exact exponentially discounted variation-of-constants identity
     for `S(t) + I(t)` almost surely.
   - `prop1_liminf_limsup_inequality`: asymptotic `liminf`/`limsup` bounds relating
     `S_* + I_*`, `S^* + I^*`, `x_*`, `x^*`, `I_*`, and `I^*` almost surely via
     `Asymptotics.liminf_exp_neg_mul_integral_ge_real` and
     `Asymptotics.limsup_exp_neg_mul_integral_le_real`.
2. **Threshold `s_d` and stochastic herd immunity threshold `HIT^s = 1 - s_d`
   (`main_2.tex:592, 599-600, 641-643`)**:
   - `one_div_R₀_le_s_d`, `s_d_eq_one_div_R₀_of_sigma1_zero`, `s_d_le_one_div_R₀s`,
     `s_d_lt_one_div_R₀s`, `s_d_lt_one`, `hitS_le_deterministic`, and `quadratic_phi_s_d`.
3. **Stochastic fluctuation bounds (`main_2.tex:585-644`, Theorem `\ref{thm24}`)**:
   - `thm24_liminf_S_le_sd`: unconditional upper bound `liminf_{t → ∞} S(t) ≤ s_d` a.s. when
     `R₀^s > 1`, `σ₁² / β < R₀ / 2`, and `0 < I(t)` a.s.
   - `thm24_sd_le_limsup_S`: lower bound `s_d ≤ limsup_{t → ∞} S(t)` a.s. under the endemic
     persistence regime `∃ x₀ < 1 - 1 / R₀^s, timeAvg x → x₀` a.s.
   - `thm24_part1`, `thm24_part2`, `thm24_part3_sharp`, `thm24_part3_of_S_liminf_eq_limsup`, and
     `thm24`.

## Main declarations

* `Papers.arxiv_2411_05369.ae_S_add_I_eq_exp_integral`,
  `Papers.arxiv_2411_05369.prop1_liminf_limsup_inequality`: Appendix Proposition `\ref{prop1}`.
* `Papers.arxiv_2411_05369.one_div_R₀_le_s_d`,
  `Papers.arxiv_2411_05369.s_d_eq_one_div_R₀_of_sigma1_zero`,
  `Papers.arxiv_2411_05369.s_d_le_one_div_R₀s`,
  `Papers.arxiv_2411_05369.s_d_lt_one_div_R₀s`,
  `Papers.arxiv_2411_05369.s_d_lt_one`,
  `Papers.arxiv_2411_05369.hitS_le_deterministic`,
  `Papers.arxiv_2411_05369.quadratic_phi_s_d`: algebraic and quadratic properties of `s_d` and
  `HIT^s`.
* `Papers.arxiv_2411_05369.thm24_liminf_S_le_sd`,
  `Papers.arxiv_2411_05369.thm24_sd_le_limsup_S`,
  `Papers.arxiv_2411_05369.thm24_part1`,
  `Papers.arxiv_2411_05369.thm24_part2`,
  `Papers.arxiv_2411_05369.thm24_part3_sharp`,
  `Papers.arxiv_2411_05369.thm24_part3_of_S_liminf_eq_limsup`,
  `Papers.arxiv_2411_05369.thm24`: Theorem `\ref{thm24}` Parts 1–3.

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`):
  * Proposition `\ref{prop1}` (`main_2.tex:1075-1094`): `ae_S_add_I_eq_exp_integral`,
    `prop1_liminf_limsup_inequality`.
  * Theorem `\ref{thm24}` (`main_2.tex:585-644`): `one_div_R₀_le_s_d`,
    `s_d_eq_one_div_R₀_of_sigma1_zero`, `s_d_le_one_div_R₀s`, `s_d_lt_one_div_R₀s`, `s_d_lt_one`,
    `hitS_le_deterministic`, `quadratic_phi_s_d`, `thm24_liminf_S_le_sd`,
    `thm24_sd_le_limsup_S`, `thm24_part1`, `thm24_part2`, `thm24_part3_sharp`,
    `thm24_part3_of_S_liminf_eq_limsup`, `thm24`.

## Formalization Notes

* In `main_2.tex:588-589` (Theorem `\ref{thm24}` Parts 1–2), `s_d ≤ limsup_{t → ∞} S(t)`
  requires the endemic persistence regime (`∃ x₀ < 1 - 1 / R₀^s, timeAvg x → x₀` a.s.), since
  at the full-vaccination boundary equilibrium `E₁ = (0, 0, 1)` one has `limsup S = 0 < s_d`
  (see `counterexample_thm24_parts1_2_full_vaccination` in `Errata.lean`).
* In `main_2.tex:590` (Theorem `\ref{thm24}` Part 3), `S(t) + I(t) ≤ 1` yields the sharp upper
  bound `limsup_{t → ∞} I(t) ≤ 1 - liminf_{t → ∞} S(t)` (`thm24_part3_sharp`), which specializes
  to `1 - s_d` whenever `liminf_{t → ∞} S(t) = limsup_{t → ∞} S(t)` a.s.
  (`thm24_part3_of_S_liminf_eq_limsup`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2411_05369

/-! ### Private Calculus, Integral, and `ℝ`-Valued Limit Inferior / Superior Helpers -/

section Helpers

private lemma tendsto_nnreal_coe_atTop : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

private lemma tendsto_real_toNNReal_atTop : Tendsto Real.toNNReal atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ ht ↦ by simpa using Real.toNNReal_le_toNNReal ht⟩

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 t)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg] at h1
  exact (MeasureTheory.integral_congr_ae (.of_forall fun s ↦ by simp)).trans h1.symm

private lemma integrableOn_Ioc_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) : IntegrableOn f (Ioc 0 t) nnvolume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma tendsto_timeAvg_toNNReal_of_tendsto {g : ℝ≥0 → ℝ} (hg : Continuous g) {L : ℝ}
    (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ g s.toNNReal) (t : ℝ)) atTop (𝓝 L) := by
  let f : ℝ → ℝ := fun s ↦ g s.toNNReal - L
  have hf : Continuous f := (hg.comp continuous_real_toNNReal).sub continuous_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((hlim.comp tendsto_real_toNNReal_atTop).eventually (Metric.ball_mem_nhds L (half_pos hε)))
  let T₁ : ℝ := max T₀ 1
  have hT₁_pos : 0 < T₁ := by positivity
  let C : ℝ := |∫ s in (0 : ℝ)..T₁, f s|
  refine (eventually_ge_atTop ⟨max T₁ (2 * (C + 1) / ε), by positivity⟩).mono fun t ht ↦ ?_
  have ht_ge : max T₁ (2 * (C + 1) / ε) ≤ (t : ℝ) := ht
  have hT₁_le : T₁ ≤ (t : ℝ) := (le_max_left _ _).trans ht_ge
  have ht_pos : (0 : ℝ) < (t : ℝ) := hT₁_pos.trans_le hT₁_le
  have h_int := (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 T₁) (hf.intervalIntegrable (μ := volume) T₁ t)).symm
  have h_tail : |∫ s in T₁..(t : ℝ), f s| ≤ (ε / 2) * ((t : ℝ) - T₁) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := T₁)
      (b := (t : ℝ)) (C := ε / 2) fun s hs ↦ by
      rw [uIoc_of_le hT₁_le] at hs
      simpa only [f, Real.norm_eq_abs, ← Real.dist_eq, Function.comp_apply] using
        (hT₀ s ((le_max_left _ _).trans hs.1.le)).le
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT₁_le), mul_comm] using hnorm
  have h_eq : timeAvg (fun s ↦ g s.toNNReal) (t : ℝ) - L =
      (∫ s in (0 : ℝ)..(t : ℝ), f s) / (t : ℝ) := by
    have hint_g : IntervalIntegrable (fun s : ℝ ↦ g s.toNNReal) volume 0 (t : ℝ) :=
      (hg.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 t
    rw [timeAvg_def, show f = fun s ↦ g s.toNNReal - L from rfl,
      intervalIntegral.integral_sub hint_g (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ht_pos.ne']
  have h_diff : |timeAvg (fun s ↦ g s.toNNReal) (t : ℝ) - L| ≤
      C / (t : ℝ) + ((ε / 2) * ((t : ℝ) - T₁)) / (t : ℝ) := by
    rw [h_eq, abs_div, abs_of_pos ht_pos, h_int, ← add_div]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl h_tail)) ht_pos.le
  have hC_lt : C / (t : ℝ) < ε / 2 := by
    have h1 : 2 * (C + 1) / ε ≤ (t : ℝ) := (le_max_right _ _).trans ht_ge
    have h2 : (C + 1) / (t : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ ht_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (half_pos hε).le
      have heq : (ε / 2) * (2 * (C + 1) / ε) = C + 1 := by field_simp [hε.ne']
      linarith
    exact (div_lt_div_of_pos_right (lt_add_one C) ht_pos).trans_le h2
  have htail_le : ((ε / 2) * ((t : ℝ) - T₁)) / (t : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ ht_pos]; nlinarith [hT₁_pos]
  rw [Real.dist_eq]; linarith

private lemma isBoundedUnder_of_eventually_Icc {α : Type*} {l : Filter α} {u : α → ℝ} {a b : ℝ}
    (h : ∀ᶠ x in l, u x ∈ Set.Icc a b) :
    l.IsBoundedUnder (· ≥ ·) u ∧ l.IsBoundedUnder (· ≤ ·) u :=
  ⟨⟨a, h.mono fun _ hx ↦ hx.1⟩, ⟨b, h.mono fun _ hx ↦ hx.2⟩⟩

private lemma isBoundedUnder_add_ge {α : Type*} {l : Filter α} {u v : α → ℝ}
    (hu : l.IsBoundedUnder (· ≥ ·) u) (hv : l.IsBoundedUnder (· ≥ ·) v) :
    l.IsBoundedUnder (· ≥ ·) (fun x ↦ u x + v x) :=
  ⟨hu.choose + hv.choose,
    ((Filter.eventually_map.mp hu.choose_spec).and (Filter.eventually_map.mp hv.choose_spec)).mono
      fun _ h ↦ add_le_add h.1 h.2⟩

private lemma isBoundedUnder_add_le {α : Type*} {l : Filter α} {u v : α → ℝ}
    (hu : l.IsBoundedUnder (· ≤ ·) u) (hv : l.IsBoundedUnder (· ≤ ·) v) :
    l.IsBoundedUnder (· ≤ ·) (fun x ↦ u x + v x) :=
  ⟨hu.choose + hv.choose,
    ((Filter.eventually_map.mp hu.choose_spec).and (Filter.eventually_map.mp hv.choose_spec)).mono
      fun _ h ↦ add_le_add h.1 h.2⟩

private lemma isBoundedUnder_neg_ge {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : l.IsBoundedUnder (· ≤ ·) u) :
    l.IsBoundedUnder (· ≥ ·) (fun x ↦ -u x) :=
  ⟨-hu.choose, (Filter.eventually_map.mp hu.choose_spec).mono fun _ h ↦ neg_le_neg h⟩

private lemma isBoundedUnder_neg_le {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : l.IsBoundedUnder (· ≥ ·) u) :
    l.IsBoundedUnder (· ≤ ·) (fun x ↦ -u x) :=
  ⟨-hu.choose, (Filter.eventually_map.mp hu.choose_spec).mono fun _ h ↦ neg_le_neg h⟩

private lemma isBoundedUnder_const_mul_ge {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : l.IsBoundedUnder (· ≥ ·) u) {c : ℝ} (hc : 0 ≤ c) :
    l.IsBoundedUnder (· ≥ ·) (fun x ↦ c * u x) :=
  ⟨c * hu.choose,
    (Filter.eventually_map.mp hu.choose_spec).mono fun _ h ↦ mul_le_mul_of_nonneg_left h hc⟩

private lemma isBoundedUnder_const_mul_le {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : l.IsBoundedUnder (· ≤ ·) u) {c : ℝ} (hc : 0 ≤ c) :
    l.IsBoundedUnder (· ≤ ·) (fun x ↦ c * u x) :=
  ⟨c * hu.choose,
    (Filter.eventually_map.mp hu.choose_spec).mono fun _ h ↦ mul_le_mul_of_nonneg_left h hc⟩

private lemma liminf_real_le_liminf_real {α : Type*} {l : Filter α} [l.NeBot] {u v : α → ℝ}
    (hu : l.IsBoundedUnder (· ≥ ·) u) (hv : l.IsBoundedUnder (· ≤ ·) v)
    (hle : ∀ᶠ x in l, u x ≤ v x) :
    Filter.liminf u l ≤ Filter.liminf v l :=
  Filter.liminf_le_liminf hle hu hv.isCoboundedUnder_ge

private lemma limsup_real_le_limsup_real {α : Type*} {l : Filter α} [l.NeBot] {u v : α → ℝ}
    (hu : l.IsBoundedUnder (· ≥ ·) u) (hv : l.IsBoundedUnder (· ≤ ·) v)
    (hle : ∀ᶠ x in l, u x ≤ v x) :
    Filter.limsup u l ≤ Filter.limsup v l :=
  Filter.limsup_le_limsup hle hu.isCoboundedUnder_le hv

private lemma liminf_real_le_limsup_real {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u) :
    Filter.liminf u l ≤ Filter.limsup u l :=
  Filter.liminf_le_limsup hu_hi hu_lo

private lemma liminf_add_le_liminf_add_limsup_real {α : Type*} {l : Filter α} [l.NeBot]
    {u v : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u)
    (hv_lo : l.IsBoundedUnder (· ≥ ·) v) (hv_hi : l.IsBoundedUnder (· ≤ ·) v) :
    Filter.liminf (fun x ↦ u x + v x) l ≤ Filter.liminf u l + Filter.limsup v l := by
  refine le_of_forall_lt fun r hr ↦ ?_
  set L : ℝ := Filter.liminf (fun x ↦ u x + v x) l
  set r' : ℝ := (r + L) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'L : r' < L := by dsimp [r']; linarith
  set ε : ℝ := (r' - r) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hrr')
  have hu_freq : ∃ᶠ x in l, u x < Filter.liminf u l + ε :=
    Filter.frequently_lt_of_liminf_lt hu_hi.isCoboundedUnder_ge (lt_add_of_pos_right _ hε)
  have hv_ev : ∀ᶠ x in l, v x < Filter.limsup v l + ε :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hv_hi
  have h_freq : ∃ᶠ x in l, u x + v x < Filter.liminf u l + Filter.limsup v l + 2 * ε :=
    (hu_freq.and_eventually hv_ev).mono fun x ⟨hux, hvx⟩ ↦ by linarith
  have hlim_le : L ≤ Filter.liminf u l + Filter.limsup v l + 2 * ε :=
    Filter.liminf_le_of_frequently_le (h_freq.mono fun _ h ↦ h.le)
      (isBoundedUnder_add_ge hu_lo hv_lo)
  have h2ε : 2 * ε = r' - r := by dsimp [ε]; ring
  rw [h2ε] at hlim_le
  linarith

private lemma limsup_add_le_limsup_add_limsup_real {α : Type*} {l : Filter α} [l.NeBot]
    {u v : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u)
    (hv_lo : l.IsBoundedUnder (· ≥ ·) v) (hv_hi : l.IsBoundedUnder (· ≤ ·) v) :
    Filter.limsup (fun x ↦ u x + v x) l ≤ Filter.limsup u l + Filter.limsup v l := by
  refine le_of_forall_lt fun r hr ↦ ?_
  set L : ℝ := Filter.limsup (fun x ↦ u x + v x) l
  set r' : ℝ := (r + L) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'L : r' < L := by dsimp [r']; linarith
  set ε : ℝ := (r' - r) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hrr')
  have hu_ev : ∀ᶠ x in l, u x < Filter.limsup u l + ε :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hu_hi
  have hv_ev : ∀ᶠ x in l, v x < Filter.limsup v l + ε :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hv_hi
  have h_ev : ∀ᶠ x in l, u x + v x ≤ Filter.limsup u l + Filter.limsup v l + 2 * ε :=
    (hu_ev.and hv_ev).mono fun x ⟨hux, hvx⟩ ↦ by linarith
  have hlim_le : L ≤ Filter.limsup u l + Filter.limsup v l + 2 * ε :=
    Filter.limsup_le_of_le (isBoundedUnder_add_ge hu_lo hv_lo).isCoboundedUnder_le h_ev
  have h2ε : 2 * ε = r' - r := by dsimp [ε]; ring
  rw [h2ε] at hlim_le
  linarith

private lemma neg_limsup_le_liminf_neg_real {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u) :
    -Filter.limsup u l ≤ Filter.liminf (fun x ↦ -u x) l := by
  refine le_of_forall_lt fun r hr ↦ ?_
  set r' : ℝ := (r + -Filter.limsup u l) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr' : Filter.limsup u l < -r' := by dsimp [r']; linarith
  have hev : ∀ᶠ x in l, r' ≤ -u x :=
    (Filter.eventually_lt_of_limsup_lt hr' hu_hi).mono fun x hx ↦ by linarith
  exact hrr'.trans_le (Filter.le_liminf_of_le (isBoundedUnder_neg_le hu_lo).isCoboundedUnder_ge hev)

private lemma liminf_neg_eq_neg_limsup_real {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u) :
    Filter.liminf (fun x ↦ -u x) l = -Filter.limsup u l := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    have hev : ∀ᶠ x in l, u x ≤ -r :=
      (Filter.eventually_lt_of_lt_liminf hr2 (isBoundedUnder_neg_ge hu_hi)).mono
        fun x hx ↦ by linarith
    have hsup := Filter.limsup_le_of_le hu_lo.isCoboundedUnder_le hev
    linarith
  · exact neg_limsup_le_liminf_neg_real hu_lo hu_hi

private lemma limsup_neg_eq_neg_liminf_real {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u) :
    Filter.limsup (fun x ↦ -u x) l = -Filter.liminf u l := by
  have h := liminf_neg_eq_neg_limsup_real
    (isBoundedUnder_neg_ge hu_hi) (isBoundedUnder_neg_le hu_lo)
  have hneg : (fun x ↦ - -u x) = u := by ext x; ring
  rw [hneg] at h; linarith

private lemma liminf_add_ge_liminf_add_liminf_real {α : Type*} {l : Filter α} [l.NeBot]
    {u v : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u)
    (hv_lo : l.IsBoundedUnder (· ≥ ·) v) (hv_hi : l.IsBoundedUnder (· ≤ ·) v) :
    Filter.liminf u l + Filter.liminf v l ≤ Filter.liminf (fun x ↦ u x + v x) l := by
  have h := liminf_add_le_liminf_add_limsup_real
    (isBoundedUnder_add_ge hu_lo hv_lo) (isBoundedUnder_add_le hu_hi hv_hi)
    (isBoundedUnder_neg_ge hv_hi) (isBoundedUnder_neg_le hv_lo)
  have heq : (fun x ↦ u x + v x + -v x) = u := by ext x; ring
  rw [heq, limsup_neg_eq_neg_liminf_real hv_lo hv_hi] at h; linarith

private lemma liminf_const_mul_of_nonneg_real {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u)
    {c : ℝ} (hc : 0 ≤ c) :
    Filter.liminf (fun x ↦ c * u x) l = c * Filter.liminf u l := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · apply le_antisymm
    · refine le_of_forall_lt fun r hr ↦ ?_
      set ε : ℝ := (Filter.liminf (fun x ↦ c * u x) l - r) / (2 * c)
      have hε : 0 < ε := div_pos (sub_pos.mpr hr) (by positivity)
      have h_freq : ∃ᶠ x in l, c * u x < c * Filter.liminf u l + c * ε :=
        (Filter.frequently_lt_of_liminf_lt hu_hi.isCoboundedUnder_ge
          (lt_add_of_pos_right _ hε)).mono fun x hx ↦ by nlinarith
      have h_le := Filter.liminf_le_of_frequently_le (h_freq.mono fun _ h ↦ h.le)
        (isBoundedUnder_const_mul_ge hu_lo hc)
      have hce : c * ε = (Filter.liminf (fun x ↦ c * u x) l - r) / 2 := by
        dsimp [ε]; field_simp [hc_pos.ne']
      linarith
    · refine le_of_forall_lt fun r hr ↦ ?_
      set r' : ℝ := (r + c * Filter.liminf u l) / 2
      have hrr' : r < r' := by dsimp [r']; linarith
      have hr' : r' / c < Filter.liminf u l := (div_lt_iff₀' hc_pos).mpr (by dsimp [r']; linarith)
      have hev : ∀ᶠ x in l, r' ≤ c * u x :=
        (Filter.eventually_lt_of_lt_liminf hr' hu_lo).mono fun x hx ↦ by
          have := (div_lt_iff₀' hc_pos).mp hx; linarith
      exact hrr'.trans_le (Filter.le_liminf_of_le
        (isBoundedUnder_const_mul_le hu_hi hc).isCoboundedUnder_ge hev)

private lemma limsup_const_mul_of_nonneg_real {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hu_lo : l.IsBoundedUnder (· ≥ ·) u) (hu_hi : l.IsBoundedUnder (· ≤ ·) u)
    {c : ℝ} (hc : 0 ≤ c) :
    Filter.limsup (fun x ↦ c * u x) l = c * Filter.limsup u l := by
  have h := liminf_const_mul_of_nonneg_real
    (isBoundedUnder_neg_ge hu_hi) (isBoundedUnder_neg_le hu_lo) hc
  have heq : (fun x ↦ c * -u x) = fun x ↦ -(c * u x) := by ext x; ring
  rw [heq, liminf_neg_eq_neg_limsup_real (isBoundedUnder_const_mul_ge hu_lo hc)
    (isBoundedUnder_const_mul_le hu_hi hc), liminf_neg_eq_neg_limsup_real hu_lo hu_hi] at h
  linarith

private lemma liminf_toNNReal_eq_liminf_nnreal {g : ℝ≥0 → ℝ}
    (hg_lo : atTop.IsBoundedUnder (· ≥ ·) g) (hg_hi : atTop.IsBoundedUnder (· ≤ ·) g) :
    Filter.liminf (fun t : ℝ ↦ g t.toNNReal) atTop = Filter.liminf g atTop := by
  have h_lo' : atTop.IsBoundedUnder (· ≥ ·) (fun t : ℝ ↦ g t.toNNReal) :=
    ⟨hg_lo.choose, tendsto_real_toNNReal_atTop.eventually hg_lo.choose_spec⟩
  have h_hi' : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ g t.toNNReal) :=
    ⟨hg_hi.choose, tendsto_real_toNNReal_atTop.eventually hg_hi.choose_spec⟩
  apply le_antisymm
  · refine le_of_forall_lt fun r hr ↦ ?_
    set r' : ℝ := (r + Filter.liminf (fun t : ℝ ↦ g t.toNNReal) atTop) / 2
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr' : r' < Filter.liminf (fun t : ℝ ↦ g t.toNNReal) atTop := by dsimp [r']; linarith
    have hev : ∀ᶠ t : ℝ≥0 in atTop, r' ≤ g t :=
      (tendsto_nnreal_coe_atTop.eventually
        (Filter.eventually_lt_of_lt_liminf hr' h_lo')).mono fun t ht ↦ by
        simpa only [Real.toNNReal_coe] using ht.le
    exact hrr'.trans_le (Filter.le_liminf_of_le hg_hi.isCoboundedUnder_ge hev)
  · refine le_of_forall_lt fun r hr ↦ ?_
    set r' : ℝ := (r + Filter.liminf g atTop) / 2
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr' : r' < Filter.liminf g atTop := by dsimp [r']; linarith
    have hev : ∀ᶠ t : ℝ in atTop, r' ≤ g t.toNNReal :=
      (tendsto_real_toNNReal_atTop.eventually
        (Filter.eventually_lt_of_lt_liminf hr' hg_lo)).mono fun _ ht ↦ ht.le
    exact hrr'.trans_le (Filter.le_liminf_of_le h_hi'.isCoboundedUnder_ge hev)

private lemma limsup_toNNReal_eq_limsup_nnreal {g : ℝ≥0 → ℝ}
    (hg_lo : atTop.IsBoundedUnder (· ≥ ·) g) (hg_hi : atTop.IsBoundedUnder (· ≤ ·) g) :
    Filter.limsup (fun t : ℝ ↦ g t.toNNReal) atTop = Filter.limsup g atTop := by
  have h_lo' : atTop.IsBoundedUnder (· ≥ ·) (fun t : ℝ ↦ g t.toNNReal) :=
    ⟨hg_lo.choose, tendsto_real_toNNReal_atTop.eventually hg_lo.choose_spec⟩
  have h_hi' : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ ↦ g t.toNNReal) :=
    ⟨hg_hi.choose, tendsto_real_toNNReal_atTop.eventually hg_hi.choose_spec⟩
  have h := liminf_toNNReal_eq_liminf_nnreal
    (isBoundedUnder_neg_ge hg_hi) (isBoundedUnder_neg_le hg_lo)
  rw [liminf_neg_eq_neg_limsup_real h_lo' h_hi',
    liminf_neg_eq_neg_limsup_real hg_lo hg_hi] at h
  linarith

private lemma mem_Icc_of_mem_invariantSimplex_S {s i x : ℝ}
    (h : (s, i, x) ∈ invariantSimplex) : s ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := mem_invariantSimplex_iff.mp h
  exact ⟨hm.1, by linarith [hm.2.1, hm.2.2.1]⟩

private lemma mem_Icc_of_mem_invariantSimplex_I {s i x : ℝ}
    (h : (s, i, x) ∈ invariantSimplex) : i ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := mem_invariantSimplex_iff.mp h
  exact ⟨hm.2.1, by linarith [hm.1, hm.2.2.1]⟩

private lemma mem_Icc_of_mem_invariantSimplex_x {s i x : ℝ}
    (h : (s, i, x) ∈ invariantSimplex) : x ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := mem_invariantSimplex_iff.mp h
  exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩

private lemma mem_Icc_of_mem_invariantSimplex_SI {s i x : ℝ}
    (h : (s, i, x) ∈ invariantSimplex) : s + i ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := mem_invariantSimplex_iff.mp h
  exact ⟨by linarith [hm.1, hm.2.1], hm.2.2.1⟩

private lemma ae_sum_S_I_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, S t ω + I t ω = S 0 ω + I 0 ω +
      ∫ s in (0 : ℝ)..(t : ℝ),
        (p.μ * (1 - x s.toNNReal ω) - p.μ * (S s.toNNReal ω + I s.toNNReal ω) -
          p.γ * I s.toNNReal ω) := by
  have hSI := hsol.hS_ito.add hsol.hI_ito
  have hdiff0 : ((fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) +
      fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) = 0 := by
    ext t ω; simp [ModelParams.sirDiffS_def, ModelParams.sirDiffI_def]
  filter_upwards [hSI.eq_indist, hSI.isFilteredPreBrownian.localItoIntegral_zero_indist
    hsol.hW₁_cont] with ω hω hz t
  have ht := hω t
  simp only [Pi.add_apply] at ht
  have hzt : hSI.isFilteredPreBrownian.localItoIntegral
      ((fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) +
        fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) t ω = 0 := by
    have h1 := congrArg (fun g ↦ hSI.isFilteredPreBrownian.localItoIntegral g t ω) hdiff0
    simpa using h1.trans (hz t)
  rw [hzt, add_zero] at ht
  have hInt : ∫ s in Ioc 0 t,
      (p.sirDriftS (S s ω) (I s ω) (x s ω) +
        p.sirDriftI (S s ω) (I s ω) (x s ω)) ∂nnvolume =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (p.μ * (1 - x s.toNNReal ω) - p.μ * (S s.toNNReal ω + I s.toNNReal ω) -
          p.γ * I s.toNNReal ω) := by
    rw [integral_Ioc_nnvolume_eq_intervalIntegral]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [ModelParams.sirDriftS_def, ModelParams.sirDriftI_def]; ring
  rwa [hInt] at ht

private lemma exp_avg_liminf_limsup_bounds {g : ℝ≥0 → ℝ} (hg_cont : Continuous g)
    (hg01 : ∀ t : ℝ≥0, g t ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : 0 < μ) :
    Filter.liminf g atTop ≤
      Filter.liminf (fun t : ℝ≥0 ↦
        Real.exp (-μ * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), μ * Real.exp (μ * s) * g s.toNNReal)
        atTop ∧
    Filter.limsup (fun t : ℝ≥0 ↦
        Real.exp (-μ * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), μ * Real.exp (μ * s) * g s.toNNReal)
        atTop ≤
      Filter.limsup g atTop := by
  let h : ℝ → ℝ := fun s ↦ g s.toNNReal
  have hh_cont : Continuous h := hg_cont.comp continuous_real_toNNReal
  have hh01 : ∀ s : ℝ, h s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ hg01 s.toNNReal
  let J : ℝ → ℝ := fun t ↦ Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s
  have hJ_bounds : ∀ t : ℝ, 0 ≤ t → J t ∈ Set.Icc (0 : ℝ) (1 / μ) := by
    intro t ht
    have hint_hi : ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * h s ≤
        ∫ s in (0 : ℝ)..t, Real.exp (μ * s) := by
      refine intervalIntegral.integral_mono_on ht
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hh_cont
          |>.intervalIntegrable 0 t)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
        fun s _ ↦ mul_le_of_le_one_right (Real.exp_pos _).le (hh01 s).2
    have hint_exp : ∫ s in (0 : ℝ)..t, Real.exp (μ * s) = (Real.exp (μ * t) - 1) / μ := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ ↦ Real.exp (μ * u) / μ) (Real.exp (μ * s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (μ * u)) (μ * Real.exp (μ * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul μ).exp
        convert h1.div_const μ using 1
        field_simp [hμ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
      simp [sub_div]
    have h_lo : 0 ≤ J t := mul_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg ht fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (hh01 s).1)
    have h_hi : J t ≤ 1 / μ := by
      dsimp only [J]
      have hmul := mul_le_mul_of_nonneg_left (hint_hi.trans_eq hint_exp) (Real.exp_pos (-μ * t)).le
      have hprod : Real.exp (-μ * t) * ((Real.exp (μ * t) - 1) / μ) =
          (1 - Real.exp (-μ * t)) / μ := by
        rw [← mul_div_assoc, mul_sub, ← Real.exp_add,
          show -μ * t + μ * t = 0 by ring, Real.exp_zero, mul_one]
      rw [hprod] at hmul
      exact hmul.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-μ * t)]) hμ.le)
    exact ⟨h_lo, h_hi⟩
  obtain ⟨hh_lo, hh_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hh01)
  obtain ⟨hJ_lo, hJ_hi⟩ := isBoundedUnder_of_eventually_Icc
    ((eventually_ge_atTop (0 : ℝ)).mono hJ_bounds)
  have h1 := Asymptotics.liminf_exp_neg_mul_integral_ge_real hh_cont hμ hh_lo hJ_hi
  have h2 := Asymptotics.limsup_exp_neg_mul_integral_le_real hh_cont hμ hJ_lo hh_hi
  let K : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-μ * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), μ * Real.exp (μ * s) * g s.toNNReal
  have hKJ : ∀ t : ℝ≥0, K t = μ * J t := fun t ↦ by
    dsimp only [K, J, h]
    have hpull : (fun s : ℝ ↦ μ * Real.exp (μ * s) * g s.toNNReal) =
        fun s ↦ μ * (Real.exp (μ * s) * g s.toNNReal) := by ext s; ring
    rw [hpull, intervalIntegral.integral_const_mul]; ring
  have hJ_nn : ∀ t : ℝ≥0, J t ∈ Set.Icc (0 : ℝ) (1 / μ) := fun t ↦ hJ_bounds t t.coe_nonneg
  obtain ⟨hJ_nn_lo, hJ_nn_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hJ_nn)
  obtain ⟨hg_lo, hg_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hg01)
  have hK_eq : (fun t : ℝ≥0 ↦
      Real.exp (-μ * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), μ * Real.exp (μ * s) * g s.toNNReal) =
      fun t : ℝ≥0 ↦ μ * J t := funext hKJ
  refine ⟨?_, ?_⟩
  · rw [hK_eq, liminf_const_mul_of_nonneg_real hJ_nn_lo hJ_nn_hi hμ.le,
      ← liminf_toNNReal_eq_liminf_nnreal hJ_nn_lo hJ_nn_hi,
      ← liminf_toNNReal_eq_liminf_nnreal hg_lo hg_hi]
    have hcongr : (fun t : ℝ ↦ J ((t.toNNReal : ℝ≥0) : ℝ)) =ᶠ[atTop] J :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; rw [Real.coe_toNNReal t ht]
    rw [Filter.liminf_congr hcongr]
    exact (div_le_iff₀' hμ).mp h1
  · rw [hK_eq, limsup_const_mul_of_nonneg_real hJ_nn_lo hJ_nn_hi hμ.le,
      ← limsup_toNNReal_eq_limsup_nnreal hJ_nn_lo hJ_nn_hi,
      ← limsup_toNNReal_eq_limsup_nnreal hg_lo hg_hi]
    have hcongr : (fun t : ℝ ↦ J ((t.toNNReal : ℝ≥0) : ℝ)) =ᶠ[atTop] J :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; rw [Real.coe_toNNReal t ht]
    rw [Filter.limsup_congr hcongr]
    exact (le_div_iff₀' hμ).mp h2

end Helpers

/-! ### 1. Appendix Proposition `\ref{prop1}` (`main_2.tex:1075-1094`) -/

section ConservationBounds

/-- **Variation-of-constants identity for `S + I` (`main_2.tex:1088-1090`)**:
for any coupled SIR-replicator solution `(S, I, x)`, almost surely for all `t : ℝ≥0`,
$$S(t) + I(t) = e^{-\mu t}(S(0) + I(0) - 1) + 1 - e^{-\mu t}\int_0^t \mu e^{\mu s} x(s)\,ds -
  \frac{\gamma}{\mu} e^{-\mu t}\int_0^t \mu e^{\mu s} I(s)\,ds$$
(restoring the `-e^{-\mu t}` from $\int_0^t \mu e^{\mu s}\,ds = e^{\mu t} - 1$ omitted in
`main_2.tex:1089`, which decays exponentially to `0`). -/
theorem ae_S_add_I_eq_exp_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      S t ω + I t ω =
        Real.exp (-p.μ * (t : ℝ)) * (S 0 ω + I 0 ω - 1) + 1 -
          Real.exp (-p.μ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * x s.toNNReal ω) -
          (p.γ / p.μ) * Real.exp (-p.μ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * I s.toNNReal ω) := by
  filter_upwards [ae_sum_S_I_eq hsol, hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X,
    hsol.hx_ito.ae_continuous_X] with ω hSI hcS hcI hcx t
  let y : ℝ → ℝ := fun u ↦ S u.toNNReal ω + I u.toNNReal ω
  let g : ℝ → ℝ := fun u ↦ p.μ * (1 - x u.toNNReal ω) - p.γ * I u.toNNReal ω
  let z : ℝ → ℝ := fun u ↦ y 0 + ∫ s in (0 : ℝ)..u, (g s - p.μ * y s)
  have hy_cont : Continuous y :=
    (hcS.comp continuous_real_toNNReal).add (hcI.comp continuous_real_toNNReal)
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_const.sub (hcx.comp continuous_real_toNNReal))).sub
      (continuous_const.mul (hcI.comp continuous_real_toNNReal))
  have hz_deriv : ∀ u : ℝ, HasDerivAt z (g u - p.μ * y u) u := fun u ↦ by
    have hcont : Continuous (fun s ↦ g s - p.μ * y s) := hg_cont.sub (continuous_const.mul hy_cont)
    simpa [z] using (integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (y 0)
  let H : ℝ → ℝ := fun u ↦
    Real.exp (p.μ * u) * z u - ∫ s in (0 : ℝ)..u, Real.exp (p.μ * s) * g s
  have hH_deriv : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), HasDerivAt H 0 u := fun u hu ↦ by
    have he : HasDerivAt (fun v : ℝ ↦ Real.exp (p.μ * v)) (p.μ * Real.exp (p.μ * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul p.μ).exp
    have hi : HasDerivAt (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, Real.exp (p.μ * s) * g s)
        (Real.exp (p.μ * u) * g u) u := by
      have hcont : Continuous (fun s ↦ Real.exp (p.μ * s) * g s) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
      exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hyz : y u = z u := by
      have h1 := hSI u.toNNReal
      dsimp only [y, z, g]
      rw [Real.coe_toNNReal u hu.1] at h1
      have hint : (∫ s in (0 : ℝ)..u,
          p.μ * (1 - x s.toNNReal ω) - p.γ * I s.toNNReal ω -
            p.μ * (S s.toNNReal ω + I s.toNNReal ω)) =
          ∫ s in (0 : ℝ)..u,
            p.μ * (1 - x s.toNNReal ω) - p.μ * (S s.toNNReal ω + I s.toNNReal ω) -
              p.γ * I s.toNNReal ω :=
        intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hint, Real.toNNReal_zero, ← h1]
    convert (he.mul (hz_deriv u)).sub hi using 1
    rw [hyz]; ring
  have hH_const : H (t : ℝ) = H 0 := by
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · rw [← ht0]
    · have hH_cont : ContinuousOn H (Icc (0 : ℝ) (t : ℝ)) := fun u hu ↦
        (hH_deriv u hu).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) ht_pos hH_cont
        fun u hu ↦ hH_deriv u (Ioo_subset_Icc_self hu)
      have hsub0 : H (t : ℝ) - H 0 = 0 := by
        have hne : (t : ℝ) - 0 ≠ 0 := by linarith
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  have hzt : z (t : ℝ) = S t ω + I t ω := by
    have h1 := hSI t
    dsimp only [y, z, g]
    have hint : (∫ s in (0 : ℝ)..(t : ℝ),
        p.μ * (1 - x s.toNNReal ω) - p.γ * I s.toNNReal ω -
          p.μ * (S s.toNNReal ω + I s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          p.μ * (1 - x s.toNNReal ω) - p.μ * (S s.toNNReal ω + I s.toNNReal ω) -
            p.γ * I s.toNNReal ω :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hint, Real.toNNReal_zero, ← h1]
  have hHt : Real.exp (p.μ * (t : ℝ)) * (S t ω + I t ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (p.μ * s) * g s = S 0 ω + I 0 ω := by
    have h1 := hH_const
    dsimp only [H] at h1
    rw [hzt] at h1
    simpa [y, z] using h1
  have h1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (p.μ * s) * p.μ) volume 0 (t : ℝ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 t
  have h2 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (p.μ * s) * (p.μ * x s.toNNReal ω)) volume 0 (t : ℝ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hcx.comp continuous_real_toNNReal))).intervalIntegrable 0 t
  have h3 : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (p.μ * s) * (p.γ * I s.toNNReal ω)) volume 0 (t : ℝ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hcI.comp continuous_real_toNNReal))).intervalIntegrable 0 t
  have hg_split : (fun s : ℝ ↦ Real.exp (p.μ * s) * g s) =
      fun s ↦ (Real.exp (p.μ * s) * p.μ - Real.exp (p.μ * s) * (p.μ * x s.toNNReal ω)) -
        Real.exp (p.μ * s) * (p.γ * I s.toNNReal ω) := by
    ext s; dsimp only [g]; ring
  have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (p.μ * s) * p.μ =
      Real.exp (p.μ * (t : ℝ)) - 1 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun u : ℝ ↦ Real.exp (p.μ * u)) (Real.exp (p.μ * s) * p.μ) s := fun s _ ↦ by
      simpa using ((hasDerivAt_id s).const_mul p.μ).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h1]
    simp
  rw [hg_split, intervalIntegral.integral_sub (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2, hexp_int] at hHt
  have hmul := congrArg (fun w ↦ Real.exp (-p.μ * (t : ℝ)) * w) hHt
  have hexp_cancel : Real.exp (-p.μ * (t : ℝ)) * Real.exp (p.μ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hint_x : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (p.μ * s) * (p.μ * x s.toNNReal ω) =
      ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * x s.toNNReal ω :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  have hint_I : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (p.μ * s) * (p.γ * I s.toNNReal ω) =
      (p.γ / p.μ) * ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * I s.toNNReal ω := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    field_simp [p.hμ.ne']
  rw [hint_x, hint_I] at hmul
  simp only [mul_sub, mul_add, ← mul_assoc, hexp_cancel, one_mul] at hmul
  linear_combination hmul

/-- **Appendix Proposition `\ref{prop1}` (`\eqref{liminfsup_inequality}`, `main_2.tex:1075-1081`)**:
for any coupled SIR-replicator solution `(S, I, x)`, almost surely
$$1 - x^* - \frac{\gamma}{\mu} I^* \le S_* + I_* \le S^* + I^* \le
  1 - x_* - \frac{\gamma}{\mu} I_*.$$ -/
theorem prop1_liminf_limsup_inequality {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    ∀ᵐ ω ∂P,
      1 - Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop -
          (p.γ / p.μ) * Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ≤
        Filter.liminf (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop ∧
      Filter.liminf (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop ≤
        Filter.limsup (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop ∧
      Filter.limsup (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop ≤
        1 - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop -
          (p.γ / p.μ) * Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop := by
  filter_upwards [ae_S_add_I_eq_exp_integral hsol, hsol.ae_in_simplex,
    hsol.hI_ito.ae_continuous_X, hsol.hx_ito.ae_continuous_X] with ω hSI hsim hcI hcx
  have hx01 : ∀ t : ℝ≥0, x t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_x (hsim t)
  have hI01 : ∀ t : ℝ≥0, I t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_I (hsim t)
  have hSI01 : ∀ t : ℝ≥0, S t ω + I t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_SI (hsim t)
  obtain ⟨hJx_lo, hJx_hi⟩ := exp_avg_liminf_limsup_bounds hcx hx01 p.hμ
  obtain ⟨hJI_lo, hJI_hi⟩ := exp_avg_liminf_limsup_bounds hcI hI01 p.hμ
  let Jx : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-p.μ * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * x s.toNNReal ω
  let JI : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-p.μ * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * I s.toNNReal ω
  let init : ℝ≥0 → ℝ := fun t ↦ Real.exp (-p.μ * (t : ℝ)) * (S 0 ω + I 0 ω - 1)
  have hinit_zero : Tendsto init atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-p.μ * (t : ℝ))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ≥0 ↦ -p.μ * (t : ℝ)) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr p.hμ) tendsto_nnreal_coe_atTop
      exact Real.tendsto_exp_atBot.comp hneg
    simpa [init] using hexp0.mul_const (S 0 ω + I 0 ω - 1)
  have hJx01 : ∀ t : ℝ≥0, Jx t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    have h1 : 0 ≤ Jx t := mul_nonneg (Real.exp_pos (-p.μ * (t : ℝ))).le
      (intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦
        mul_nonneg (mul_nonneg p.hμ.le (Real.exp_pos (p.μ * s)).le) (hx01 s.toNNReal).1)
    have h2 : ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * x s.toNNReal ω ≤
        ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) := by
      refine intervalIntegral.integral_mono_on t.coe_nonneg
        (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (hcx.comp continuous_real_toNNReal)).intervalIntegrable 0 t)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
        fun s _ ↦ mul_le_of_le_one_right (mul_nonneg p.hμ.le (Real.exp_pos (p.μ * s)).le)
          (hx01 s.toNNReal).2
    have h3 : ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) = Real.exp (p.μ * (t : ℝ)) - 1 := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun u : ℝ ↦ Real.exp (p.μ * u)) (p.μ * Real.exp (p.μ * s)) s := fun s _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.μ).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)]
      simp
    have h4 : Jx t ≤ 1 := by
      dsimp only [Jx]
      have hmul := mul_le_mul_of_nonneg_left (h2.trans_eq h3) (Real.exp_pos (-p.μ * (t : ℝ))).le
      have hexp : Real.exp (-p.μ * (t : ℝ)) * (Real.exp (p.μ * (t : ℝ)) - 1) =
          1 - Real.exp (-p.μ * (t : ℝ)) := by
        rw [mul_sub, ← Real.exp_add, show -p.μ * (t : ℝ) + p.μ * (t : ℝ) = 0 by ring,
          Real.exp_zero, mul_one]
      rw [hexp] at hmul
      linarith [Real.exp_pos (-p.μ * (t : ℝ))]
    exact Set.mem_Icc.mpr ⟨h1, h4⟩
  have hJI01 : ∀ t : ℝ≥0, JI t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    have h1 : 0 ≤ JI t := mul_nonneg (Real.exp_pos (-p.μ * (t : ℝ))).le
      (intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦
        mul_nonneg (mul_nonneg p.hμ.le (Real.exp_pos (p.μ * s)).le) (hI01 s.toNNReal).1)
    have h2 : ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) * I s.toNNReal ω ≤
        ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) := by
      refine intervalIntegral.integral_mono_on t.coe_nonneg
        (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (hcI.comp continuous_real_toNNReal)).intervalIntegrable 0 t)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
        fun s _ ↦ mul_le_of_le_one_right (mul_nonneg p.hμ.le (Real.exp_pos (p.μ * s)).le)
          (hI01 s.toNNReal).2
    have h3 : ∫ s in (0 : ℝ)..(t : ℝ), p.μ * Real.exp (p.μ * s) = Real.exp (p.μ * (t : ℝ)) - 1 := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun u : ℝ ↦ Real.exp (p.μ * u)) (p.μ * Real.exp (p.μ * s)) s := fun s _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.μ).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)]
      simp
    have h4 : JI t ≤ 1 := by
      dsimp only [JI]
      have hmul := mul_le_mul_of_nonneg_left (h2.trans_eq h3) (Real.exp_pos (-p.μ * (t : ℝ))).le
      have hexp : Real.exp (-p.μ * (t : ℝ)) * (Real.exp (p.μ * (t : ℝ)) - 1) =
          1 - Real.exp (-p.μ * (t : ℝ)) := by
        rw [mul_sub, ← Real.exp_add, show -p.μ * (t : ℝ) + p.μ * (t : ℝ) = 0 by ring,
          Real.exp_zero, mul_one]
      rw [hexp] at hmul
      linarith [Real.exp_pos (-p.μ * (t : ℝ))]
    exact Set.mem_Icc.mpr ⟨h1, h4⟩
  obtain ⟨hJx_b_lo, hJx_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hJx01)
  obtain ⟨hJI_b_lo, hJI_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hJI01)
  obtain ⟨hSI_lo, hSI_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hSI01)
  have hγμ_nn : 0 ≤ p.γ / p.μ := div_nonneg p.hγ p.hμ.le
  have h_decomp : (fun t : ℝ≥0 ↦ S t ω + I t ω) =
      fun t : ℝ≥0 ↦ (init t + 1) + (-Jx t + -((p.γ / p.μ) * JI t)) := by
    ext t
    have h1 := hSI t
    dsimp only [init, Jx, JI]
    rw [h1]
    simp only [sub_eq_add_neg]
    ac_rfl
  have hinit1_lim : Tendsto (fun t : ℝ≥0 ↦ init t + 1) atTop (𝓝 1) := by
    simpa using hinit_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
  have h_tail_lo : atTop.IsBoundedUnder (· ≥ ·) (fun t : ℝ≥0 ↦ -Jx t + -((p.γ / p.μ) * JI t)) :=
    isBoundedUnder_add_ge (isBoundedUnder_neg_ge hJx_b_hi)
      (isBoundedUnder_neg_ge (isBoundedUnder_const_mul_le hJI_b_hi hγμ_nn))
  have h_tail_hi : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ≥0 ↦ -Jx t + -((p.γ / p.μ) * JI t)) :=
    isBoundedUnder_add_le (isBoundedUnder_neg_le hJx_b_lo)
      (isBoundedUnder_neg_le (isBoundedUnder_const_mul_ge hJI_b_lo hγμ_nn))
  have h_lo_bound : 1 - Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop -
      (p.γ / p.μ) * Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ≤
      Filter.liminf (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop := by
    rw [h_decomp]
    have h1 := liminf_add_ge_liminf_add_liminf_real (l := atTop)
      hinit1_lim.isBoundedUnder_ge hinit1_lim.isBoundedUnder_le h_tail_lo h_tail_hi
    have h2 := liminf_add_ge_liminf_add_liminf_real (l := atTop)
      (isBoundedUnder_neg_ge hJx_b_hi) (isBoundedUnder_neg_le hJx_b_lo)
      (isBoundedUnder_neg_ge (isBoundedUnder_const_mul_le hJI_b_hi hγμ_nn))
      (isBoundedUnder_neg_le (isBoundedUnder_const_mul_ge hJI_b_lo hγμ_nn))
    rw [hinit1_lim.liminf_eq] at h1
    rw [liminf_neg_eq_neg_limsup_real hJx_b_lo hJx_b_hi,
      liminf_neg_eq_neg_limsup_real (isBoundedUnder_const_mul_ge hJI_b_lo hγμ_nn)
        (isBoundedUnder_const_mul_le hJI_b_hi hγμ_nn),
      limsup_const_mul_of_nonneg_real hJI_b_lo hJI_b_hi hγμ_nn] at h2
    have hJx_hi' : Filter.limsup Jx atTop ≤ Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop := hJx_hi
    have hJI_hi' : Filter.limsup JI atTop ≤ Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop := hJI_hi
    nlinarith
  have h_hi_bound : Filter.limsup (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop ≤
      1 - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop -
        (p.γ / p.μ) * Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop := by
    rw [h_decomp]
    have h1 := limsup_add_le_limsup_add_limsup_real (l := atTop)
      hinit1_lim.isBoundedUnder_ge hinit1_lim.isBoundedUnder_le h_tail_lo h_tail_hi
    have h2 := limsup_add_le_limsup_add_limsup_real (l := atTop)
      (isBoundedUnder_neg_ge hJx_b_hi) (isBoundedUnder_neg_le hJx_b_lo)
      (isBoundedUnder_neg_ge (isBoundedUnder_const_mul_le hJI_b_hi hγμ_nn))
      (isBoundedUnder_neg_le (isBoundedUnder_const_mul_ge hJI_b_lo hγμ_nn))
    rw [hinit1_lim.limsup_eq] at h1
    rw [limsup_neg_eq_neg_liminf_real hJx_b_lo hJx_b_hi,
      limsup_neg_eq_neg_liminf_real (isBoundedUnder_const_mul_ge hJI_b_lo hγμ_nn)
        (isBoundedUnder_const_mul_le hJI_b_hi hγμ_nn),
      liminf_const_mul_of_nonneg_real hJI_b_lo hJI_b_hi hγμ_nn] at h2
    have hJx_lo' : Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop ≤ Filter.liminf Jx atTop := hJx_lo
    have hJI_lo' : Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop ≤ Filter.liminf JI atTop := hJI_lo
    nlinarith
  exact ⟨h_lo_bound, liminf_real_le_limsup_real hSI_lo hSI_hi, h_hi_bound⟩

end ConservationBounds

/-! ### 2. Threshold `s_d`, `HIT^s`, and Quadratic Characteristic `φ` -/

section ThresholdAlgebra

/-- **Lower bound on stochastic susceptible threshold (`main_2.tex:592`)**:
`1 / R₀ ≤ s_d` for all model parameters. -/
theorem one_div_R₀_le_s_d (p : ModelParams) : 1 / p.R₀ ≤ p.s_d := by
  rw [ModelParams.s_d_def]
  have hD_le : 1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀) ≤ 1 := by
    have : 0 ≤ 2 * p.σ₁ ^ 2 / (p.β * p.R₀) := by
      have := p.hβ; have := p.R₀_pos; positivity
    linarith
  have hsqrt_le : Real.sqrt (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hD_le
  have hden_pos : 0 < 1 + Real.sqrt (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀)) := by
    linarith [Real.sqrt_nonneg (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀))]
  have hfac : 1 ≤ 2 / (1 + Real.sqrt (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀))) := by
    rw [le_div_iff₀ hden_pos]; linarith
  have hR0_inv_pos : 0 < 1 / p.R₀ := one_div_pos.mpr p.R₀_pos
  nlinarith

/-- **Zero-noise limit (`main_2.tex:641-643`)**: when `σ₁ = 0`, `s_d = 1 / R₀`. -/
theorem s_d_eq_one_div_R₀_of_sigma1_zero (p : ModelParams) (hσ₁ : p.σ₁ = 0) :
    p.s_d = 1 / p.R₀ := by
  rw [ModelParams.s_d_def, hσ₁]
  norm_num

/-- **Stochastic herd immunity threshold bound (`main_2.tex:643`)**:
`HIT^s = 1 - s_d ≤ 1 - 1 / R₀`. -/
theorem hitS_le_deterministic (p : ModelParams) : p.hitS ≤ 1 - 1 / p.R₀ := by
  rw [ModelParams.hitS_def]
  linarith [one_div_R₀_le_s_d p]

/-- **Sub-unity bound `s_d < 1` (`main_2.tex:599`)**: when `R₀^s > 1` and `σ₁² / β < R₀ / 2`,
the stochastic susceptible threshold satisfies `s_d < 1`. -/
theorem s_d_lt_one (p : ModelParams) (hR₀s : 1 < p.R₀s)
    (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2) : p.s_d < 1 := by
  have hD_pos : 0 < 1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀) := by
    have h1 : 2 * p.σ₁ ^ 2 / (p.β * p.R₀) < 1 := by
      rw [div_lt_one (mul_pos p.hβ p.R₀_pos)]
      have h2 := (div_lt_div_iff₀ p.hβ zero_lt_two).mp hcond
      linarith
    linarith
  set r : ℝ := Real.sqrt (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
  have hr_sq : r ^ 2 = 1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀) := Real.sq_sqrt hD_pos.le
  rw [ModelParams.s_d_def]
  have hden_pos : 0 < p.R₀ * (1 + r) := mul_pos p.R₀_pos (by linarith)
  have h_eq : (1 / p.R₀) * (2 / (1 + r)) = 2 / (p.R₀ * (1 + r)) := by
    field_simp [p.R₀_pos.ne', (show (1 + r) ≠ 0 by linarith)]
  rw [h_eq, div_lt_one hden_pos]
  by_cases hR0_gt : 2 < p.R₀
  · nlinarith
  · push Not at hR0_gt
    have hdiff_nn : 0 ≤ 2 - p.R₀ := by linarith
    have hden_s_pos : 0 < p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2 := by
      have := p.hμ; have := p.hγ; positivity
    have hR0s_lt : p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2 < p.β := by
      rw [ModelParams.R₀s_def, one_lt_div hden_s_pos] at hR₀s
      exact hR₀s
    have hR0_inv : 1 / p.R₀ = (p.μ + p.γ) / p.β := by
      rw [ModelParams.R₀_def, one_div_div]
    have hquad_lt : ((2 - p.R₀) / p.R₀) ^ 2 < r ^ 2 := by
      rw [hr_sq]
      have h1 : 1 / p.R₀ + (1 / 2 : ℝ) * p.σ₁ ^ 2 / p.β < 1 := by
        rw [hR0_inv, ← add_div, div_lt_one p.hβ]; linarith
      have h2 : 2 * p.σ₁ ^ 2 / (p.β * p.R₀) < 4 * (1 - 1 / p.R₀) / p.R₀ := by
        have hmul := mul_lt_mul_of_pos_left h1 (div_pos (by norm_num : (0 : ℝ) < 4) p.R₀_pos)
        have hl : (4 / p.R₀) * (1 / p.R₀ + (1 / 2 : ℝ) * p.σ₁ ^ 2 / p.β) =
            4 / (p.R₀ ^ 2) + 2 * p.σ₁ ^ 2 / (p.β * p.R₀) := by
          field_simp [p.hβ.ne', p.R₀_pos.ne']; ring
        have hr' : (4 / p.R₀) * (1 - 1 / p.R₀) = 4 * (1 - 1 / p.R₀) / p.R₀ := by ring
        have hsum : 4 * (1 - 1 / p.R₀) / p.R₀ + 4 / (p.R₀ ^ 2) = 4 / p.R₀ := by
          field_simp [p.R₀_pos.ne']; ring
        linarith
      have hsq_id : ((2 - p.R₀) / p.R₀) ^ 2 = 1 - 4 * (1 - 1 / p.R₀) / p.R₀ := by
        field_simp [p.R₀_pos.ne']; ring
      linarith
    have hlin_lt : (2 - p.R₀) / p.R₀ < r := by
      nlinarith [div_nonneg hdiff_nn p.R₀_pos.le]
    have hmul := (div_lt_iff₀ p.R₀_pos).mp hlin_lt
    linarith

private lemma phi_one_pos_of_one_lt_R₀s (p : ModelParams) (hR₀s : 1 < p.R₀s) :
    0 < -(1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 : ℝ) ^ 2 + p.β * 1 - (p.μ + p.γ) := by
  have hden_s_pos : 0 < p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2 := by
    have := p.hμ; have := p.hγ; positivity
  rw [ModelParams.R₀s_def, one_lt_div hden_s_pos] at hR₀s
  linarith

/-- **Quadratic characteristic `φ(z) = -½ σ₁² z² + β z - (μ + γ)` at `s_d` (`main_2.tex:599-600`)**:
when `R₀^s > 1` and `σ₁² / β < R₀ / 2`, `φ(s_d) = 0`, `φ(z) < 0` on `[0, s_d)`, and `φ(z) > 0`
on `(s_d, 1]`. -/
theorem quadratic_phi_s_d (p : ModelParams) (hR₀s : 1 < p.R₀s)
    (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2) :
    let φ : ℝ → ℝ := fun z ↦ -(1 / 2) * p.σ₁ ^ 2 * z ^ 2 + p.β * z - (p.μ + p.γ)
    φ p.s_d = 0 ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1, z < p.s_d → φ z < 0) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1, p.s_d < z → 0 < φ z) := by
  intro φ
  have hD_pos : 0 < 1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀) := by
    have h1 : 2 * p.σ₁ ^ 2 / (p.β * p.R₀) < 1 := by
      rw [div_lt_one (mul_pos p.hβ p.R₀_pos)]
      have h2 := (div_lt_div_iff₀ p.hβ zero_lt_two).mp hcond
      linarith
    linarith
  set r : ℝ := Real.sqrt (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
  have hr_sq : r ^ 2 = 1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀) := Real.sq_sqrt hD_pos.le
  have hμγ_eq : p.μ + p.γ = p.β / p.R₀ := by
    rw [ModelParams.R₀_def]; field_simp [p.hβ.ne', (add_pos_of_pos_of_nonneg p.hμ p.hγ).ne']
  have hφ_sd : φ p.s_d = 0 := by
    dsimp only [φ]
    rw [ModelParams.s_d_def, hμγ_eq]
    have h1r : (1 + r) ≠ 0 := by linarith
    have hR0 : p.R₀ ≠ 0 := p.R₀_pos.ne'
    have hβ : p.β ≠ 0 := p.hβ.ne'
    have h_alg : -(1 / 2 : ℝ) * p.σ₁ ^ 2 * ((1 / p.R₀) * (2 / (1 + r))) ^ 2 +
        p.β * ((1 / p.R₀) * (2 / (1 + r))) - p.β / p.R₀ =
        p.β * ((1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀)) - r ^ 2) / (p.R₀ * (1 + r) ^ 2) := by
      field_simp [h1r, hR0, hβ]; ring
    rw [h_alg, hr_sq, sub_self, mul_zero, zero_div]
  have hφ_one_pos : 0 < φ 1 := phi_one_pos_of_one_lt_R₀s p hR₀s
  have hsd_lt_one : p.s_d < 1 := s_d_lt_one p hR₀s hcond
  have hL_one_pos : 0 < p.β - (1 / 2) * p.σ₁ ^ 2 * (1 + p.s_d) := by
    have hfact : φ 1 - φ p.s_d =
        (1 - p.s_d) * (p.β - (1 / 2) * p.σ₁ ^ 2 * (1 + p.s_d)) := by
      dsimp only [φ]; ring
    rw [hφ_sd, sub_zero] at hfact
    exact pos_of_mul_pos_right (hfact ▸ hφ_one_pos) (sub_nonneg.mpr hsd_lt_one.le)
  have hL_pos : ∀ z ≤ (1 : ℝ), 0 < p.β - (1 / 2) * p.σ₁ ^ 2 * (z + p.s_d) := fun z hz ↦ by
    nlinarith [sq_nonneg p.σ₁]
  refine ⟨hφ_sd, fun z hz hz_lt ↦ ?_, fun z hz hz_gt ↦ ?_⟩
  · have hfact : φ z - φ p.s_d =
        (z - p.s_d) * (p.β - (1 / 2) * p.σ₁ ^ 2 * (z + p.s_d)) := by
      dsimp only [φ]; ring
    rw [hφ_sd, sub_zero] at hfact
    rw [hfact]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hz_lt) (hL_pos z hz.2)
  · have hfact : φ z - φ p.s_d =
        (z - p.s_d) * (p.β - (1 / 2) * p.σ₁ ^ 2 * (z + p.s_d)) := by
      dsimp only [φ]; ring
    rw [hφ_sd, sub_zero] at hfact
    rw [hfact]
    exact mul_pos (sub_pos.mpr hz_gt) (hL_pos z hz.2)

/-- **Comparison with `1 / R₀^s` (`main_2.tex:592, 643`)**: when `R₀^s > 1` and
`σ₁² / β < R₀ / 2`, we have `s_d ≤ 1 / R₀^s`. -/
theorem s_d_le_one_div_R₀s (p : ModelParams) (hR₀s : 1 < p.R₀s)
    (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2) : p.s_d ≤ 1 / p.R₀s := by
  by_contra hlt
  push Not at hlt
  have hmem : 1 / p.R₀s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(one_div_pos.mpr p.R₀s_pos).le,
      (one_div_lt p.R₀s_pos zero_lt_one |>.mpr (by simpa using hR₀s)).le⟩
  have hφ_neg := (quadratic_phi_s_d p hR₀s hcond).2.1 (1 / p.R₀s) hmem hlt
  have hR0s_inv : 1 / p.R₀s = (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2) / p.β := by
    rw [ModelParams.R₀s_def, one_div_div]
  have hφ_nonneg : 0 ≤ -(1 / 2) * p.σ₁ ^ 2 * (1 / p.R₀s) ^ 2 +
      p.β * (1 / p.R₀s) - (p.μ + p.γ) := by
    have hid : -(1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 / p.R₀s) ^ 2 + p.β * (1 / p.R₀s) - (p.μ + p.γ) =
        (1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 - (1 / p.R₀s) ^ 2) := by
      rw [hR0s_inv]; field_simp [p.hβ.ne']; ring
    rw [hid]
    have hsq_le : (1 / p.R₀s) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq_le)
  linarith

/-- **Strict comparison `s_d < 1 / R₀^s` under positive transmission volatility**:
when `R₀^s > 1`, `σ₁² / β < R₀ / 2`, and `0 < σ₁`, we have `s_d < 1 / R₀^s`. -/
theorem s_d_lt_one_div_R₀s (p : ModelParams) (hR₀s : 1 < p.R₀s)
    (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2) (hσ₁ : 0 < p.σ₁) : p.s_d < 1 / p.R₀s := by
  by_contra hle
  push Not at hle
  have hR0s_inv_lt : 1 / p.R₀s < 1 :=
    (one_div_lt p.R₀s_pos zero_lt_one).mpr (by simpa using hR₀s)
  have hmem : 1 / p.R₀s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(one_div_pos.mpr p.R₀s_pos).le, hR0s_inv_lt.le⟩
  have hR0s_inv : 1 / p.R₀s = (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2) / p.β := by
    rw [ModelParams.R₀s_def, one_div_div]
  have hφ_pos : 0 < -(1 / 2) * p.σ₁ ^ 2 * (1 / p.R₀s) ^ 2 +
      p.β * (1 / p.R₀s) - (p.μ + p.γ) := by
    have hid : -(1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 / p.R₀s) ^ 2 + p.β * (1 / p.R₀s) - (p.μ + p.γ) =
        (1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 - (1 / p.R₀s) ^ 2) := by
      rw [hR0s_inv]; field_simp [p.hβ.ne']; ring
    rw [hid]
    have hsq_lt : (1 / p.R₀s) ^ 2 < 1 := by nlinarith [hmem.1, hR0s_inv_lt]
    exact mul_pos (by positivity) (sub_pos.mpr hsq_lt)
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hφ0 := (quadratic_phi_s_d p hR₀s hcond).1
    beta_reduce at hφ0
    rw [← heq] at hφ0
    linarith
  · have hφ_neg := (quadratic_phi_s_d p hR₀s hcond).2.1 (1 / p.R₀s) hmem hlt
    linarith

end ThresholdAlgebra

/-! ### 3. Theorem `\ref{thm24}` (`main_2.tex:585-644`) -/

section FluctuationBoundsThm

/-- **Theorem `\ref{thm24}`, Part 1 lower-limit bound (`main_2.tex:588, 604`)**:
unconditionally when `R₀^s > 1`, `σ₁² / β < R₀ / 2`, and `0 < I(t)` almost surely,
$$\liminf_{t \to \infty} S(t) \le s_d \quad \text{a.s.}$$ -/
theorem thm24_liminf_S_le_sd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR₀s : 1 < p.R₀s) (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2) :
    ∀ᵐ ω ∂P, Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop ≤ p.s_d := by
  obtain ⟨hlog_eq, hM_zero⟩ := ae_log_I_eq hsol hI_pos
  have hsd_lt_one : p.s_d < 1 := s_d_lt_one p hR₀s hcond
  obtain ⟨hφ_sd, _, hφ_pos⟩ := quadratic_phi_s_d p hR₀s hcond
  let φ : ℝ → ℝ := fun z ↦ -(1 / 2) * p.σ₁ ^ 2 * z ^ 2 + p.β * z - (p.μ + p.γ)
  have hφ_one_pos : 0 < φ 1 := phi_one_pos_of_one_lt_R₀s p hR₀s
  filter_upwards [hlog_eq, hM_zero, hI_pos, hsol.ae_in_simplex,
    hsol.hS_ito.ae_continuous_X] with ω hlog hM hpos hsim hcS
  by_contra hlt
  push Not at hlt
  have hS01 : ∀ t : ℝ≥0, S t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_S (hsim t)
  obtain ⟨hS_lo, _⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hS01)
  let z₀ : ℝ := (p.s_d + min (Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop) 1) / 2
  have hz₀_gt : p.s_d < z₀ := by
    dsimp only [z₀]; linarith [lt_min hlt hsd_lt_one]
  have hz₀_lt_one : z₀ < 1 := by
    dsimp only [z₀]; linarith [min_le_right (Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop) 1]
  have hz₀_lt_liminf : z₀ < Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop := by
    dsimp only [z₀]; linarith [min_le_left (Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop) 1]
  have hz₀_mem : z₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(lt_trans (one_div_pos.mpr p.R₀_pos)
      ((one_div_R₀_le_s_d p).trans_lt hz₀_gt)).le, hz₀_lt_one.le⟩
  let c₀ : ℝ := min (φ z₀) (φ 1)
  have hc₀_pos : 0 < c₀ := lt_min (hφ_pos z₀ hz₀_mem hz₀_gt) hφ_one_pos
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    (Filter.eventually_lt_of_lt_liminf hz₀_lt_liminf hS_lo)
  have hφ_ge : ∀ u : ℝ≥0, t₀ ≤ u → c₀ ≤ φ (S u ω) := by
    intro u hu
    have hsu_lo : z₀ ≤ S u ω := (ht₀ u hu).le
    have hsu_hi : S u ω ≤ 1 := (hS01 u).2
    have h1z_pos : 0 < 1 - z₀ := sub_pos.mpr hz₀_lt_one
    let θ : ℝ := (S u ω - z₀) / (1 - z₀)
    have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsu_lo) h1z_pos.le
    have hθ_le : θ ≤ 1 := (div_le_one h1z_pos).mpr (by linarith)
    have hsu_eq : S u ω = (1 - θ) * z₀ + θ * 1 := by
      dsimp only [θ]; field_simp [h1z_pos.ne']; ring
    have hconc : φ (S u ω) = (1 - θ) * φ z₀ + θ * φ 1 +
        (1 / 2) * p.σ₁ ^ 2 * θ * (1 - θ) * (1 - z₀) ^ 2 := by
      rw [hsu_eq]; dsimp only [φ]; ring
    have hrem_nn : 0 ≤ (1 / 2) * p.σ₁ ^ 2 * θ * (1 - θ) * (1 - z₀) ^ 2 := by
      have : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le
      positivity
    have hconv : c₀ ≤ (1 - θ) * φ z₀ + θ * φ 1 := by
      nlinarith [min_le_left (φ z₀) (φ 1), min_le_right (φ z₀) (φ 1)]
    linarith
  let M : ℝ≥0 → ℝ := fun t ↦ hsol.hW₁.localItoIntegral (fun s ω' ↦ p.σ₁ * S s ω') t ω
  let C₀ : ℝ := Real.log (I 0 ω) + ∫ s in Ioc 0 t₀, φ (S s ω) ∂nnvolume - c₀ * (t₀ : ℝ)
  have hlog_ge : ∀ t : ℝ≥0, t₀ ≤ t → C₀ + c₀ * (t : ℝ) + M t ≤ Real.log (I t ω) := by
    intro t ht
    have hsub : Ioc 0 t = Ioc 0 t₀ ∪ Ioc t₀ t := (Ioc_union_Ioc_eq_Ioc bot_le ht).symm
    have hdisj : Disjoint (Ioc 0 t₀) (Ioc t₀ t) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hc_int : Continuous (fun s : ℝ≥0 ↦ φ (S s ω)) :=
      ((continuous_const.mul (hcS.pow 2)).add (continuous_const.mul hcS)).sub continuous_const
    have hint1 : IntegrableOn (fun s : ℝ≥0 ↦ φ (S s ω)) (Ioc 0 t₀) nnvolume :=
      integrableOn_Ioc_nnvolume_of_continuous hc_int t₀
    have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ φ (S s ω)) (Ioc t₀ t) nnvolume :=
      (integrableOn_Ioc_nnvolume_of_continuous hc_int t).mono_set (Ioc_subset_Ioc_left bot_le)
    have hsplit : ∫ s in Ioc 0 t, φ (S s ω) ∂nnvolume =
        (∫ s in Ioc 0 t₀, φ (S s ω) ∂nnvolume) + ∫ s in Ioc t₀ t, φ (S s ω) ∂nnvolume := by
      rw [hsub, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have htail : c₀ * ((t : ℝ) - (t₀ : ℝ)) ≤ ∫ s in Ioc t₀ t, φ (S s ω) ∂nnvolume := by
      have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ c₀) (Ioc t₀ t) nnvolume :=
        (integrableOn_Ioc_nnvolume_of_continuous continuous_const t).mono_set
          (Ioc_subset_Ioc_left bot_le)
      have hm := setIntegral_mono_on hconst_int
        hint2 measurableSet_Ioc fun s hs ↦ hφ_ge s hs.1.le
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
        ENNReal.coe_toReal, NNReal.coe_sub ht] at hm
      simpa [mul_comm] using hm
    have h1 := hlog t
    have hint_eq : (∫ s in Ioc 0 t,
        p.β * S s ω - (p.μ + p.γ) - 1 / 2 * p.σ₁ ^ 2 * S s ω ^ 2 ∂nnvolume) =
        ∫ s in Ioc 0 t,
          -(1 / 2) * p.σ₁ ^ 2 * S s ω ^ 2 + p.β * S s ω - (p.μ + p.γ) ∂nnvolume := by
      congr 1; ext s; ring
    rw [hint_eq] at h1
    dsimp only [C₀, M, φ] at hsplit htail ⊢
    linarith
  have hM_small : ∀ᶠ t : ℝ≥0 in atTop, -(c₀ / 4) ≤ M t / (t : ℝ) :=
    hM.eventually (Ici_mem_nhds (by linarith))
  have hC_small : ∀ᶠ t : ℝ≥0 in atTop, -(c₀ / 4) ≤ C₀ / (t : ℝ) :=
    (tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop).eventually
      (Ici_mem_nhds (by linarith))
  obtain ⟨t, ht₀t, hMt, hCt, ht1⟩ :=
    ((eventually_ge_atTop t₀).and
      (hM_small.and (hC_small.and (eventually_ge_atTop (1 : ℝ≥0))))).exists
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht1)
  have hdiv := div_le_div_of_nonneg_right (hlog_ge t ht₀t) ht_pos.le
  have h_eq : (C₀ + c₀ * (t : ℝ) + M t) / (t : ℝ) = C₀ / (t : ℝ) + c₀ + M t / (t : ℝ) := by
    field_simp [ht_pos.ne']
  rw [h_eq] at hdiv
  have hlog_pos : 0 < Real.log (I t ω) := (div_pos_iff_of_pos_right ht_pos).mp (by linarith)
  have hI_gt_one : 1 < I t ω := (Real.log_pos_iff (hpos t).le).mp hlog_pos
  have hm := mem_invariantSimplex_iff.mp (hsim t)
  linarith [hm.1, hm.2.2.1]

/-- **Theorem `\ref{thm24}`, Part 1 upper-limit bound (`main_2.tex:588, 602`)**:
under the endemic persistence regime `∃ x₀ < 1 - 1 / R₀^s, timeAvg x → x₀` a.s., when
`R₀^s > 1`, `σ₁² / β < R₀ / 2`, and `0 < I(t)` a.s.,
$$s_d \le \limsup_{t \to \infty} S(t) \quad \text{a.s.}$$ -/
theorem thm24_sd_le_limsup_S {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR₀s : 1 < p.R₀s) (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2)
    (hx_endemic : ∃ x₀ < 1 - 1 / p.R₀s,
      ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
        atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P, p.s_d ≤ Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop := by
  obtain ⟨x₀, hx₀, hx_avg⟩ := hx_endemic
  have h23 := thm23_part2 hsol hI_pos hx_avg hx₀
  obtain ⟨hlog_eq, hM_zero⟩ := ae_log_I_eq hsol hI_pos
  have hsd_lt_one : p.s_d < 1 := s_d_lt_one p hR₀s hcond
  obtain ⟨hφ_sd, hφ_neg, _⟩ := quadratic_phi_s_d p hR₀s hcond
  let φ : ℝ → ℝ := fun z ↦ -(1 / 2) * p.σ₁ ^ 2 * z ^ 2 + p.β * z - (p.μ + p.γ)
  have hφ_one_pos : 0 < φ 1 := phi_one_pos_of_one_lt_R₀s p hR₀s
  have hL_one_pos : 0 < p.β - (1 / 2) * p.σ₁ ^ 2 * (1 + p.s_d) := by
    have hfact : φ 1 - φ p.s_d =
        (1 - p.s_d) * (p.β - (1 / 2) * p.σ₁ ^ 2 * (1 + p.s_d)) := by
      dsimp only [φ]; ring
    dsimp only [φ] at hfact
    dsimp only at hφ_sd
    rw [hφ_sd, sub_zero] at hfact
    exact pos_of_mul_pos_right (hfact ▸ hφ_one_pos) (sub_nonneg.mpr hsd_lt_one.le)
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hLI_pos : 0 < (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀s - x₀) :=
    mul_pos (div_pos p.hμ hμγ_pos) (sub_pos.mpr hx₀)
  filter_upwards [hlog_eq, hM_zero, hI_pos, hsol.ae_in_simplex,
    hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X, h23]
    with ω hlog hM hpos hsim hcS hcI ⟨hI_liminf, _⟩
  by_contra hlt
  push Not at hlt
  have hS01 : ∀ t : ℝ≥0, S t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    have hm := mem_invariantSimplex_iff.mp (hsim t)
    exact ⟨hm.1, by linarith [hm.2.1, hm.2.2.1]⟩
  obtain ⟨hS_lo, hS_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hS01)
  have hlimsup_nn : 0 ≤ Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop :=
    Filter.le_limsup_of_frequently_le
      ((Eventually.of_forall fun t ↦ (hS01 t).1).frequently) hS_hi
  let z₀ : ℝ := (Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop + p.s_d) / 2
  have hz₀_nonneg : 0 ≤ z₀ := by
    dsimp only [z₀]; linarith [one_div_pos.mpr p.R₀_pos, one_div_R₀_le_s_d p]
  have hz₀_lt_sd : z₀ < p.s_d := by dsimp only [z₀]; linarith
  have hz₀_gt_limsup : Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop < z₀ := by
    dsimp only [z₀]; linarith
  have hz₀_mem : z₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₀_nonneg, (hz₀_lt_sd.trans hsd_lt_one).le⟩
  have hφ_z₀_neg : φ z₀ < 0 := hφ_neg z₀ hz₀_mem hz₀_lt_sd
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hz₀_gt_limsup hS_hi)
  have hφ_le : ∀ u : ℝ≥0, t₀ ≤ u → φ (S u ω) ≤ φ z₀ := by
    intro u hu
    have hsu_lo : 0 ≤ S u ω := (hS01 u).1
    have hsu_hi : S u ω ≤ z₀ := (ht₀ u hu).le
    have hL_mid : 0 ≤ p.β - (1 / 2) * p.σ₁ ^ 2 * (z₀ + S u ω) := by
      have hsum_le : z₀ + S u ω ≤ 1 + p.s_d := by linarith [hsd_lt_one]
      nlinarith [sq_nonneg p.σ₁]
    have hfact : φ z₀ - φ (S u ω) =
        (z₀ - S u ω) * (p.β - (1 / 2) * p.σ₁ ^ 2 * (z₀ + S u ω)) := by
      dsimp only [φ]; ring
    nlinarith [sub_nonneg.mpr hsu_hi]
  let M : ℝ≥0 → ℝ := fun t ↦ hsol.hW₁.localItoIntegral (fun s ω' ↦ p.σ₁ * S s ω') t ω
  let C₀ : ℝ := Real.log (I 0 ω) + ∫ s in Ioc 0 t₀, φ (S s ω) ∂nnvolume - φ z₀ * (t₀ : ℝ)
  have hlog_le : ∀ t : ℝ≥0, t₀ ≤ t → Real.log (I t ω) ≤ C₀ + φ z₀ * (t : ℝ) + M t := by
    intro t ht
    have hsub : Ioc 0 t = Ioc 0 t₀ ∪ Ioc t₀ t := (Ioc_union_Ioc_eq_Ioc bot_le ht).symm
    have hdisj : Disjoint (Ioc 0 t₀) (Ioc t₀ t) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hc_int : Continuous (fun s : ℝ≥0 ↦ φ (S s ω)) :=
      ((continuous_const.mul (hcS.pow 2)).add (continuous_const.mul hcS)).sub continuous_const
    have hint1 : IntegrableOn (fun s : ℝ≥0 ↦ φ (S s ω)) (Ioc 0 t₀) nnvolume :=
      integrableOn_Ioc_nnvolume_of_continuous hc_int t₀
    have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ φ (S s ω)) (Ioc t₀ t) nnvolume :=
      (integrableOn_Ioc_nnvolume_of_continuous hc_int t).mono_set (Ioc_subset_Ioc_left bot_le)
    have hsplit : ∫ s in Ioc 0 t, φ (S s ω) ∂nnvolume =
        (∫ s in Ioc 0 t₀, φ (S s ω) ∂nnvolume) + ∫ s in Ioc t₀ t, φ (S s ω) ∂nnvolume := by
      rw [hsub, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have htail : ∫ s in Ioc t₀ t, φ (S s ω) ∂nnvolume ≤ φ z₀ * ((t : ℝ) - (t₀ : ℝ)) := by
      have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ φ z₀) (Ioc t₀ t) nnvolume :=
        (integrableOn_Ioc_nnvolume_of_continuous continuous_const t).mono_set
          (Ioc_subset_Ioc_left bot_le)
      have hm := setIntegral_mono_on hint2 hconst_int
        measurableSet_Ioc fun s hs ↦ hφ_le s hs.1.le
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
        ENNReal.coe_toReal, NNReal.coe_sub ht] at hm
      simpa [mul_comm] using hm
    have h1 := hlog t
    have hint_eq : (∫ s in Ioc 0 t,
        p.β * S s ω - (p.μ + p.γ) - 1 / 2 * p.σ₁ ^ 2 * S s ω ^ 2 ∂nnvolume) =
        ∫ s in Ioc 0 t,
          -(1 / 2) * p.σ₁ ^ 2 * S s ω ^ 2 + p.β * S s ω - (p.μ + p.γ) ∂nnvolume := by
      congr 1; ext s; ring
    rw [hint_eq] at h1
    dsimp only [C₀, M, φ] at hsplit htail ⊢
    linarith
  have hM_small : ∀ᶠ t : ℝ≥0 in atTop, M t / (t : ℝ) ≤ -(φ z₀ / 4) :=
    hM.eventually (Iic_mem_nhds (by linarith))
  have hC_small : ∀ᶠ t : ℝ≥0 in atTop, C₀ / (t : ℝ) ≤ -(φ z₀ / 4) :=
    (tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop).eventually
      (Iic_mem_nhds (by linarith))
  have hI_exp_le : ∀ᶠ t : ℝ≥0 in atTop, I t ω ≤ Real.exp ((φ z₀ / 2) * (t : ℝ)) := by
    refine ((eventually_ge_atTop t₀).and
      (hM_small.and (hC_small.and (eventually_ge_atTop (1 : ℝ≥0))))).mono
      fun t ⟨ht₀t, hMt, hCt, ht1⟩ ↦ ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht1)
    have hdiv := div_le_div_of_nonneg_right (hlog_le t ht₀t) ht_pos.le
    have h_eq : (C₀ + φ z₀ * (t : ℝ) + M t) / (t : ℝ) =
        C₀ / (t : ℝ) + φ z₀ + M t / (t : ℝ) := by
      field_simp [ht_pos.ne']
    rw [h_eq] at hdiv
    have hlog_bound : Real.log (I t ω) ≤ (φ z₀ / 2) * (t : ℝ) :=
      (div_le_iff₀ ht_pos).mp (by linarith)
    simpa [Real.exp_log (hpos t)] using Real.exp_le_exp.mpr hlog_bound
  have hI_tendsto_zero : Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ≥0 ↦ Real.exp ((φ z₀ / 2) * (t : ℝ))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ≥0 ↦ (φ z₀ / 2) * (t : ℝ)) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_nnreal_coe_atTop
      exact Real.tendsto_exp_atBot.comp hneg
    exact squeeze_zero' (.of_forall fun t ↦ (hpos t).le) hI_exp_le hexp0
  have hI_avg_zero : Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ))
      atTop (𝓝 0) :=
    tendsto_timeAvg_toNNReal_of_tendsto hcI hI_tendsto_zero
  rw [hI_avg_zero.liminf_eq] at hI_liminf
  linarith

/-- **Theorem `\ref{thm24}`, Part 1 (`main_2.tex:588, 592`)**:
under the endemic persistence regime, when `R₀^s > 1`, `σ₁² / β < R₀ / 2`, and `0 < I(t)` a.s.,
$$\liminf_{t \to \infty} S(t) \le s_d \le \limsup_{t \to \infty} S(t) \le 1 - x_*
  \quad\text{and}\quad x_* \le 1 - s_d \quad \text{a.s.}$$ -/
theorem thm24_part1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR₀s : 1 < p.R₀s) (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2)
    (hx_endemic : ∃ x₀ < 1 - 1 / p.R₀s,
      ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
        atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop ≤ p.s_d ∧
      p.s_d ≤ Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop ∧
      Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop ≤
        1 - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop ∧
      Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop ≤ 1 - p.s_d := by
  filter_upwards [thm24_liminf_S_le_sd hsol hI_pos hR₀s hcond,
    thm24_sd_le_limsup_S hsol hI_pos hR₀s hcond hx_endemic,
    prop1_liminf_limsup_inequality hsol, hsol.ae_in_simplex]
    with ω hS_lo hS_hi ⟨_, _, hSI_hi⟩ hsim
  have hS01 : ∀ t : ℝ≥0, S t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_S (hsim t)
  have hI01 : ∀ t : ℝ≥0, I t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_I (hsim t)
  have hSI01 : ∀ t : ℝ≥0, S t ω + I t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_SI (hsim t)
  obtain ⟨hS_b_lo, hS_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hS01)
  obtain ⟨hI_b_lo, hI_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hI01)
  obtain ⟨_, hSI_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hSI01)
  have hS_le_SI : Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop ≤
      Filter.limsup (fun t : ℝ≥0 ↦ S t ω + I t ω) atTop :=
    limsup_real_le_limsup_real hS_b_lo hSI_b_hi
      (.of_forall fun t ↦ by linarith [(hI01 t).1])
  have hI_nn : 0 ≤ Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop :=
    Filter.le_liminf_of_le hI_b_hi.isCoboundedUnder_ge (.of_forall fun t ↦ (hI01 t).1)
  have hγμ_nn : 0 ≤ p.γ / p.μ := div_nonneg p.hγ p.hμ.le
  have hS_up : Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop ≤
      1 - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop := by
    nlinarith
  exact ⟨hS_lo, hS_hi, hS_up, by linarith⟩

/-- **Theorem `\ref{thm24}`, Part 2 (`main_2.tex:589, 617-621`)**:
under the hypotheses of `thm24_part1`,
$$\liminf_{t \to \infty} I(t) \le (1 - s_d - x_*)\frac{\mu}{\mu + \gamma} \quad \text{a.s.}$$ -/
theorem thm24_part2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR₀s : 1 < p.R₀s) (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2)
    (hx_endemic : ∃ x₀ < 1 - 1 / p.R₀s,
      ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
        atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop ≤
        (1 - p.s_d - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop) * (p.μ / (p.μ + p.γ)) := by
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  filter_upwards [thm24_sd_le_limsup_S hsol hI_pos hR₀s hcond hx_endemic,
    prop1_liminf_limsup_inequality hsol, hsol.ae_in_simplex]
    with ω hS_hi ⟨_, _, hSI_hi⟩ hsim
  have hI01 : ∀ t : ℝ≥0, I t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_I (hsim t)
  have hSI01 : ∀ t : ℝ≥0, S t ω + I t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_SI (hsim t)
  obtain ⟨hI_b_lo, hI_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hI01)
  obtain ⟨hSI_b_lo, hSI_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hSI01)
  have hS_eq : (fun t : ℝ≥0 ↦ S t ω) = fun t : ℝ≥0 ↦ (S t ω + I t ω) + (-I t ω) := by
    ext t; ring
  have hS_sub := limsup_add_le_limsup_add_limsup_real (l := atTop) hSI_b_lo hSI_b_hi
    (isBoundedUnder_neg_ge hI_b_hi) (isBoundedUnder_neg_le hI_b_lo)
  rw [← hS_eq, limsup_neg_eq_neg_liminf_real hI_b_lo hI_b_hi] at hS_sub
  have h1 : p.s_d + (1 + p.γ / p.μ) * Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop ≤
      1 - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop := by
    linarith
  have h2 : (1 + p.γ / p.μ) * Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop ≤
      1 - p.s_d - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop := by
    linarith
  have hpos_fac : 0 < 1 + p.γ / p.μ := by
    have := p.hμ; have := p.hγ; positivity
  have hdiv := (le_div_iff₀' hpos_fac).mpr h2
  have h_id : (1 - p.s_d - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop) / (1 + p.γ / p.μ) =
      (1 - p.s_d - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop) * (p.μ / (p.μ + p.γ)) := by
    field_simp [p.hμ.ne', hμγ_pos.ne']
  rwa [h_id] at hdiv

/-- **Theorem `\ref{thm24}`, Sharp Part 3 (`main_2.tex:590, 625-638`)**:
when `R₀^s > 1`, `σ₁² / β < R₀ / 2`, and `0 < I(t)` a.s.,
$$(1 - s_d - x^*)\frac{\mu}{\mu + \gamma} \le \limsup_{t \to \infty} I(t) \le 1 - S_*
  \quad \text{a.s.}$$ -/
theorem thm24_part3_sharp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR₀s : 1 < p.R₀s) (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2) :
    ∀ᵐ ω ∂P,
      (1 - p.s_d - Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop) * (p.μ / (p.μ + p.γ)) ≤
        Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ∧
      Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ≤
        1 - Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop := by
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  filter_upwards [thm24_liminf_S_le_sd hsol hI_pos hR₀s hcond,
    prop1_liminf_limsup_inequality hsol, hsol.ae_in_simplex]
    with ω hS_lo ⟨hSI_lo, _, _⟩ hsim
  have hS01 : ∀ t : ℝ≥0, S t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_S (hsim t)
  have hI01 : ∀ t : ℝ≥0, I t ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ mem_Icc_of_mem_invariantSimplex_I (hsim t)
  obtain ⟨hS_b_lo, hS_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hS01)
  obtain ⟨hI_b_lo, hI_b_hi⟩ := isBoundedUnder_of_eventually_Icc (.of_forall hI01)
  have hSI_sub := liminf_add_le_liminf_add_limsup_real (l := atTop) hS_b_lo hS_b_hi hI_b_lo hI_b_hi
  have h1 : 1 - p.s_d - Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop ≤
      (1 + p.γ / p.μ) * Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop := by
    linarith
  have hpos_fac : 0 < 1 + p.γ / p.μ := by
    have := p.hμ; have := p.hγ; positivity
  have hdiv := (div_le_iff₀' hpos_fac).mpr h1
  have h_id : (1 - p.s_d - Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop) / (1 + p.γ / p.μ) =
      (1 - p.s_d - Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop) * (p.μ / (p.μ + p.γ)) := by
    field_simp [p.hμ.ne', hμγ_pos.ne']
  rw [h_id] at hdiv
  have hI_le_1mS : Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ≤
      Filter.limsup (fun t : ℝ≥0 ↦ 1 + (-S t ω)) atTop :=
    limsup_real_le_limsup_real hI_b_lo
      (isBoundedUnder_add_le (tendsto_const_nhds (x := (1 : ℝ))).isBoundedUnder_le
        (isBoundedUnder_neg_le hS_b_lo))
      (.of_forall fun t ↦ by
        have hm := mem_invariantSimplex_iff.mp (hsim t)
        linarith [hm.2.2.1])
  have h1mS_bound := limsup_add_le_limsup_add_limsup_real (l := atTop)
    (tendsto_const_nhds (x := (1 : ℝ))).isBoundedUnder_ge
    (tendsto_const_nhds (x := (1 : ℝ))).isBoundedUnder_le
    (isBoundedUnder_neg_ge hS_b_hi) (isBoundedUnder_neg_le hS_b_lo)
  rw [(tendsto_const_nhds (x := (1 : ℝ))).limsup_eq,
    limsup_neg_eq_neg_liminf_real hS_b_lo hS_b_hi] at h1mS_bound
  exact ⟨hdiv, by linarith⟩

/-- **Theorem `\ref{thm24}`, Part 3 upper bound when `S_* = S^*` a.s. (`main_2.tex:590`)**:
when `liminf_{t → ∞} S(t) = limsup_{t → ∞} S(t)` almost surely (e.g. when `σ₁ = 0` and
`S(t) → 1 / R₀ = s_d`), `limsup_{t → ∞} I(t) ≤ 1 - s_d` almost surely. -/
theorem thm24_part3_of_S_liminf_eq_limsup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR₀s : 1 < p.R₀s) (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2)
    (hx_endemic : ∃ x₀ < 1 - 1 / p.R₀s,
      ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
        atTop (𝓝 x₀))
    (hS_eq : ∀ᵐ ω ∂P,
      Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop =
        Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop) :
    ∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ≤ 1 - p.s_d := by
  filter_upwards [thm24_sd_le_limsup_S hsol hI_pos hR₀s hcond hx_endemic,
    thm24_part3_sharp hsol hI_pos hR₀s hcond, hS_eq] with ω hsd ⟨_, hI_hi⟩ hEq
  linarith

/-- **Combined Theorem `\ref{thm24}` (`main_2.tex:585-592`)**:
under the endemic persistence regime, when `R₀^s > 1`, `σ₁² / β < R₀ / 2`, and `0 < I(t)` a.s.,
all three fluctuation-boundary assertions hold almost surely. -/
theorem thm24 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω)
    (hR₀s : 1 < p.R₀s) (hcond : p.σ₁ ^ 2 / p.β < p.R₀ / 2)
    (hx_endemic : ∃ x₀ < 1 - 1 / p.R₀s,
      ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
        atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P,
      (Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop ≤ p.s_d ∧
        p.s_d ≤ Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop ∧
        Filter.limsup (fun t : ℝ≥0 ↦ S t ω) atTop ≤
          1 - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop ∧
        Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop ≤ 1 - p.s_d) ∧
      Filter.liminf (fun t : ℝ≥0 ↦ I t ω) atTop ≤
        (1 - p.s_d - Filter.liminf (fun t : ℝ≥0 ↦ x t ω) atTop) * (p.μ / (p.μ + p.γ)) ∧
      ((1 - p.s_d - Filter.limsup (fun t : ℝ≥0 ↦ x t ω) atTop) * (p.μ / (p.μ + p.γ)) ≤
        Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ∧
        Filter.limsup (fun t : ℝ≥0 ↦ I t ω) atTop ≤
          1 - Filter.liminf (fun t : ℝ≥0 ↦ S t ω) atTop) := by
  filter_upwards [thm24_part1 hsol hI_pos hR₀s hcond hx_endemic,
    thm24_part2 hsol hI_pos hR₀s hcond hx_endemic,
    thm24_part3_sharp hsol hI_pos hR₀s hcond] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

end FluctuationBoundsThm

end Papers.arxiv_2411_05369

end
end
