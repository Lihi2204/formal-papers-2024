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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2411_05369.DiseaseFreeAndVaccination

/-!
# Endemic Persistence in Temporal Mean (`arXiv:2411.05369`)

This module formalizes the temporal-mean conservation identity and Theorem `\ref{thm23}` from Balogh
and Oraby (`arXiv:2411.05369`, `main_2.tex`, Section 3.1.1):

1. **Temporal-mean conservation identity (`\eqref{bareq}`, `main_2.tex:491-493`)**:
   - `ae_timeAvg_S_add_eq` relates `timeAvg S`, `timeAvg x`, and `timeAvg I` almost surely.
2. **Theorem `\ref{thm23}` (`main_2.tex:465-580`)**:
   - Part 1 (`\eqref{endemic1}`, `thm23_part1`): `μ(1 - x₀)/(μ + β) ≤ liminf timeAvg S ≤
     limsup timeAvg S ≤ 1 - x₀` almost surely whenever `timeAvg x → x₀` almost surely.
   - Part 2 (`\eqref{endemic2}` and `\eqref{upS}`, `thm23_part2` and `thm23_upS_all`): when
     `x₀ < 1 - 1 / R₀^s`, `liminf timeAvg I ≥ (μ/(μ + γ))(1 - 1 / R₀^s - x₀)` and
     `limsup timeAvg S ≤ 1 / R₀^s` almost surely (and `limsup timeAvg S ≤ 1 / R₀^s` holds for
     all `x₀`).
   - Part 3 (`\eqref{endemic3}`, `thm23_part3`, `thm23_liminf_S`, `thm23_endemic4`, and
     `thm23_endemic5`): when `σ₁² < β` and `x₀ < (β / (β - σ₁²))(1 - 1 / R₀^s)`,
     `limsup timeAvg I ≤ (μ/(μ + γ))((β / (β - σ₁²))(1 - 1 / R₀^s) - x₀)` and
     `liminf timeAvg S ≥ 1 - (β / (β - σ₁²))(1 - 1 / R₀^s)` almost surely, collapsing to an
     exact limit when `σ₁ = 0`.

Threshold `s_d`, Proposition `\ref{prop1}`, and Theorem `\ref{thm24}` are formalized in
`Papers.arxiv_2411_05369.FluctuationBounds`.

## Main declarations

* `Papers.arxiv_2411_05369.ae_timeAvg_S_add_eq`: temporal-mean conservation identity
  `\eqref{bareq}`.
* `Papers.arxiv_2411_05369.thm23_part1`, `thm23_part2`, `thm23_upS_all`, `thm23_part3`,
  `thm23_liminf_S`, `thm23_endemic4`, `thm23_endemic5`: Theorem `\ref{thm23}` Parts 1–3 and
  corollaries `\eqref{endemic4}`–`\eqref{endemic5}`.

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`):
  * Theorem `\ref{thm23}` (`main_2.tex:465-580`): `ae_timeAvg_S_add_eq`, `thm23_part1`,
    `thm23_part2`, `thm23_upS_all`, `thm23_part3`, `thm23_liminf_S`, `thm23_endemic4`,
    `thm23_endemic5`.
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

private lemma timeAvg_mem_Icc_of_mem_Icc {g : ℝ → ℝ} (hg : Continuous g)
    (h01 : ∀ s : ℝ, 0 ≤ s → g s ∈ Set.Icc (0 : ℝ) 1) {T : ℝ} (hT : 0 < T) :
    timeAvg g T ∈ Set.Icc (0 : ℝ) 1 := by
  rw [timeAvg_def]
  have h_lo : 0 ≤ ∫ s in (0 : ℝ)..T, g s :=
    intervalIntegral.integral_nonneg hT.le fun s hs ↦ (h01 s hs.1).1
  have h_hi : ∫ s in (0 : ℝ)..T, g s ≤ T := by
    have hm := intervalIntegral.integral_mono_on hT.le
      (hg.intervalIntegrable (μ := volume) 0 T)
      intervalIntegrable_const fun s hs ↦ (h01 s hs.1).2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hm
  refine ⟨mul_nonneg (one_div_nonneg.mpr hT.le) h_lo, ?_⟩
  rw [one_div, inv_mul_le_one₀ hT]; exact h_hi

private lemma sq_integral_le_mul_integral_sq {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ}
    (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, f s) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · set I₁ : ℝ := ∫ s in (0 : ℝ)..T, f s
    set I₂ : ℝ := ∫ s in (0 : ℝ)..T, (f s) ^ 2
    set c : ℝ := I₁ / T
    have h1 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 T :=
      (hf.pow 2).intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun s ↦ 2 * c * f s) volume 0 T :=
      (continuous_const.mul hf).intervalIntegrable 0 T
    have h3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume 0 T := intervalIntegrable_const
    have hquad_nn : 0 ≤ ∫ s in (0 : ℝ)..T, (f s - c) ^ 2 :=
      intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ sq_nonneg _
    have hexp : (fun s : ℝ ↦ (f s - c) ^ 2) = fun s ↦ ((f s) ^ 2 - 2 * c * f s) + c ^ 2 := by
      ext s; ring
    rw [hexp, intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hquad_nn
    have hcT : c * T = I₁ := div_mul_cancel₀ I₁ hT_pos.ne'
    have hmul := mul_nonneg hquad_nn hT_pos.le
    nlinarith [sq I₁]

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

private lemma liminf_timeAvg_toNNReal_eq_liminf_nnreal {f : ℝ → ℝ}
    (hf_lo : atTop.IsBoundedUnder (· ≥ ·) (fun T : ℝ≥0 ↦ timeAvg f (T : ℝ)))
    (hf_hi : atTop.IsBoundedUnder (· ≤ ·) (fun T : ℝ≥0 ↦ timeAvg f (T : ℝ))) :
    Filter.liminf (fun T : ℝ ↦ timeAvg f T) atTop =
      Filter.liminf (fun T : ℝ≥0 ↦ timeAvg f (T : ℝ)) atTop := by
  have heq : ∀ᶠ T : ℝ in atTop, timeAvg f T = timeAvg f ((T.toNNReal : ℝ≥0) : ℝ) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by rw [Real.coe_toNNReal T hT]
  rw [Filter.liminf_congr heq]
  exact liminf_toNNReal_eq_liminf_nnreal hf_lo hf_hi

private lemma limsup_timeAvg_toNNReal_eq_limsup_nnreal {f : ℝ → ℝ}
    (hf_lo : atTop.IsBoundedUnder (· ≥ ·) (fun T : ℝ≥0 ↦ timeAvg f (T : ℝ)))
    (hf_hi : atTop.IsBoundedUnder (· ≤ ·) (fun T : ℝ≥0 ↦ timeAvg f (T : ℝ))) :
    Filter.limsup (fun T : ℝ ↦ timeAvg f T) atTop =
      Filter.limsup (fun T : ℝ≥0 ↦ timeAvg f (T : ℝ)) atTop := by
  have heq : ∀ᶠ T : ℝ in atTop, timeAvg f T = timeAvg f ((T.toNNReal : ℝ≥0) : ℝ) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by rw [Real.coe_toNNReal T hT]
  rw [Filter.limsup_congr heq]
  exact limsup_toNNReal_eq_limsup_nnreal hf_lo hf_hi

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

private lemma ae_timeAvg_Icc_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    ∀ᵐ ω ∂P,
      (∀ᶠ T : ℝ≥0 in atTop,
        timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ T : ℝ≥0 in atTop,
        timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ T : ℝ≥0 in atTop,
        timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ) ∈ Set.Icc (0 : ℝ) 1) := by
  filter_upwards [hsol.ae_in_simplex, hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X,
    hsol.hx_ito.ae_continuous_X] with ω hsim hcS hcI hcx
  have hev : ∀ᶠ T : ℝ≥0 in atTop, (0 : ℝ) < (T : ℝ) :=
    (eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦
      lt_of_lt_of_le zero_lt_one (by exact_mod_cast hT)
  refine ⟨hev.mono fun T hT ↦ timeAvg_mem_Icc_of_mem_Icc (hcS.comp continuous_real_toNNReal)
      (fun s _ ↦ by
        dsimp only [Function.comp_apply]
        have hm := mem_invariantSimplex_iff.mp (hsim s.toNNReal)
        exact ⟨hm.1, by linarith [hm.2.1, hm.2.2.1]⟩) hT,
    hev.mono fun T hT ↦ timeAvg_mem_Icc_of_mem_Icc (hcI.comp continuous_real_toNNReal)
      (fun s _ ↦ by
        dsimp only [Function.comp_apply]
        have hm := mem_invariantSimplex_iff.mp (hsim s.toNNReal)
        exact ⟨hm.2.1, by linarith [hm.1, hm.2.2.1]⟩) hT,
    hev.mono fun T hT ↦ timeAvg_mem_Icc_of_mem_Icc (hcx.comp continuous_real_toNNReal)
      (fun s _ ↦ by
        dsimp only [Function.comp_apply]
        have hm := mem_invariantSimplex_iff.mp (hsim s.toNNReal)
        exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩) hT⟩

end Helpers

/-! ### 1. Temporal-Mean Conservation and Theorem `\ref{thm23}` (`main_2.tex:465-580`) -/

section EndemicTemporalMean

/-- **Temporal-mean conservation identity (`\eqref{bareq}`, `main_2.tex:491-493`)**:
for any coupled SIR-replicator solution `(S, I, x)`, almost surely for all `T > 0`,
$$\bar{S}(T) = 1 - \phi(T) - \bar{x}(T) - \left(1 + \frac{\gamma}{\mu}\right)\bar{I}(T),$$
where $\phi(T) = (S(T) + I(T) - S(0) - I(0)) / (\mu T) \to 0$ almost surely as $T \to \infty$. -/
theorem ae_timeAvg_S_add_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) :
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, 0 < T →
      timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ) =
        1 - (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ)) -
          timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ) -
          (1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦
      (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ))) atTop (𝓝 0)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_sum_S_I_eq hsol, hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X,
      hsol.hx_ito.ae_continuous_X] with ω hSI hcS hcI hcx T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    have hμ_ne : p.μ ≠ 0 := p.hμ.ne'
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ p.μ) volume 0 (T : ℝ) := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ ↦ p.μ * x s.toNNReal ω) volume 0 (T : ℝ) :=
      (continuous_const.mul (hcx.comp continuous_real_toNNReal)).intervalIntegrable 0 T
    have h3 : IntervalIntegrable (fun s : ℝ ↦ p.μ * S s.toNNReal ω) volume 0 (T : ℝ) :=
      (continuous_const.mul (hcS.comp continuous_real_toNNReal)).intervalIntegrable 0 T
    have h4 : IntervalIntegrable (fun s : ℝ ↦ (p.μ + p.γ) * I s.toNNReal ω) volume 0 (T : ℝ) :=
      (continuous_const.mul (hcI.comp continuous_real_toNNReal)).intervalIntegrable 0 T
    have hid : (fun s : ℝ ↦
        p.μ * (1 - x s.toNNReal ω) - p.μ * (S s.toNNReal ω + I s.toNNReal ω) -
          p.γ * I s.toNNReal ω) =
        fun s ↦ ((p.μ - p.μ * x s.toNNReal ω) - p.μ * S s.toNNReal ω) -
          (p.μ + p.γ) * I s.toNNReal ω := by
      ext s; ring
    have h_eq := hSI T
    rw [hid, intervalIntegral.integral_sub ((h1.sub h2).sub h3) h4,
      intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h_eq
    rw [timeAvg_def, timeAvg_def, timeAvg_def]
    field_simp [hT_pos.ne', hμ_ne] at h_eq ⊢
    linarith
  · filter_upwards [hsol.ae_in_simplex] with ω hsim
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_zero : Tendsto (fun T : ℝ≥0 ↦ (2 : ℝ) / (p.μ * (T : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_nnreal_coe_atTop.const_mul_atTop p.hμ)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦ ?_) h_zero
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hT)
    have hmT := mem_invariantSimplex_iff.mp (hsim T)
    have hm0 := mem_invariantSimplex_iff.mp (hsim 0)
    have habs : |S T ω + I T ω - S 0 ω - I 0 ω| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hmT.1, hmT.2.1, hm0.2.2.1], by linarith [hmT.2.2.1, hm0.1, hm0.2.1]⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos p.hμ hT_pos)]
    exact div_le_div_of_nonneg_right habs (mul_pos p.hμ hT_pos).le

/-- **Theorem `\ref{thm23}`, Part 1 (`\eqref{endemic1}`, `main_2.tex:468-471`)**:
if `timeAvg x → x₀` almost surely, then almost surely
$$\frac{\mu (1 - x_0)}{\mu + \beta} \le \liminf_{t \to \infty} \bar{S}(t) \le
  \limsup_{t \to \infty} \bar{S}(t) \le 1 - x_0.$$ -/
theorem thm23_part1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x) {x₀ : ℝ}
    (hx_avg : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P,
      p.μ * (1 - x₀) / (p.μ + p.β) ≤
        Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop ∧
      Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop ≤
        Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop ∧
      Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop ≤ 1 - x₀ := by
  have := (hsol.hW₁.hasLaw_eval 0).isProbabilityMeasure
  let H_bdd : ℝ≥0 → Ω → ℝ := fun s ω ↦ -p.σ₁ * max 0 (min 1 (S s ω)) * max 0 (min 1 (I s ω))
  let H_orig : ℝ≥0 → Ω → ℝ := fun s ω ↦ p.sirDiffS (S s ω) (I s ω) (x s ω)
  have hHbdd_pred : IsStronglyPredictable ℱ H_bdd :=
    ((continuous_const.mul
      (continuous_const.max (continuous_const.min continuous_id))).comp_stronglyMeasurable
      hsol.hS_ito.isStronglyPredictable_X).mul
      ((continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
        hsol.hI_ito.isStronglyPredictable_X)
  have hHbdd_bd : ∀ t ω, |H_bdd t ω| ≤ p.σ₁ := fun t ω ↦ by
    have hS01 : 0 ≤ max 0 (min 1 (S t ω)) ∧ max 0 (min 1 (S t ω)) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hI01 : 0 ≤ max 0 (min 1 (I t ω)) ∧ max 0 (min 1 (I t ω)) ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    dsimp only [H_bdd]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg p.hσ₁, abs_of_nonneg hS01.1, abs_of_nonneg hI01.1]
    have h1 : p.σ₁ * max 0 (min 1 (S t ω)) ≤ p.σ₁ :=
      mul_le_of_le_one_right p.hσ₁ hS01.2
    exact (mul_le_mul_of_nonneg_right h1 hI01.1).trans (mul_le_of_le_one_right p.hσ₁ hI01.2)
  have hHbdd_loc : LocallyBrownianIntegrable ℱ P H_bdd := by
    refine ⟨hHbdd_pred, ?_⟩
    filter_upwards with ω T
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact MemLp.of_bound
      ((hHbdd_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      p.σ₁ (.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hHbdd_bd s ω)
  have heq_M₃ : hsol.hW₁.localItoIntegral H_bdd ≡ᵐ[P] hsol.hW₁.localItoIntegral H_orig := by
    refine hsol.hW₁.localItoIntegral_congr_indist hsol.hW₁_cont hHbdd_loc
      hsol.hS_ito.locallyBrownianIntegrable_diff.isStronglyPredictable fun T ↦ ?_
    filter_upwards [hsol.ae_in_simplex] with ω hsim
    refine .of_forall fun s ↦ ?_
    have hm := mem_invariantSimplex_iff.mp (hsim s)
    dsimp only [H_bdd, H_orig]
    rw [min_eq_right (by linarith [hm.2.1, hm.2.2.1]), max_eq_right hm.1,
      min_eq_right (by linarith [hm.1, hm.2.2.1]), max_eq_right hm.2.1, ModelParams.sirDiffS_def]
  have hM₃_zero : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦
      hsol.hW₁.localItoIntegral H_orig T ω / (T : ℝ)) atTop (𝓝 0) :=
    ((ae_tendsto_localItoIntegral_div_id_zero_of_bdd hsol.hW₁ hsol.hW₁_cont hHbdd_pred
      ⟨p.σ₁, hHbdd_bd⟩).and heq_M₃).mono fun ω ⟨hlim, hc⟩ ↦
      hlim.congr fun T ↦ by rw [hc T]
  obtain ⟨hbareq, hφ_zero⟩ := ae_timeAvg_S_add_eq hsol
  filter_upwards [hbareq, hφ_zero, hx_avg, hsol.hS_ito.eq_indist, hM₃_zero,
    hsol.ae_in_simplex, hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X,
    hsol.hx_ito.ae_continuous_X, ae_timeAvg_Icc_bounds hsol]
    with ω hbar hφ hxω hSeq hM₃ hsim hcS hcI hcx ⟨hS_bd, hI_bd, _⟩
  obtain ⟨hS_lo, hS_hi⟩ := isBoundedUnder_of_eventually_Icc hS_bd
  have h_up : Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop ≤
      1 - x₀ := by
    let ub : ℝ≥0 → ℝ := fun T ↦
      1 - (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ)) -
        timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ)
    have hub_lim : Tendsto ub atTop (𝓝 (1 - x₀)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hφ).sub hxω
      rwa [sub_zero] at h1
    have h_ev : ∀ᶠ T : ℝ≥0 in atTop,
        timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ) ≤ ub T := by
      refine ((eventually_ge_atTop (1 : ℝ≥0)).and hI_bd).mono fun T ⟨hT, hIT⟩ ↦ ?_
      have hT_pos : (0 : ℝ≥0) < T := lt_of_lt_of_le zero_lt_one hT
      have hc_nn : 0 ≤ 1 + p.γ / p.μ := by have := p.hμ; have := p.hγ; positivity
      have hmul_nn : 0 ≤ (1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ) :=
        mul_nonneg hc_nn hIT.1
      rw [hbar T hT_pos]; dsimp only [ub]; linarith
    exact (limsup_real_le_limsup_real hS_lo (hub_lim.isBoundedUnder_le) h_ev).trans_eq
      hub_lim.limsup_eq
  let lb : ℝ≥0 → ℝ := fun T ↦
    (p.μ * (1 - timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ)) +
      hsol.hW₁.localItoIntegral H_orig T ω / (T : ℝ) -
      (S T ω - S 0 ω) / (T : ℝ)) / (p.μ + p.β)
  have hμβ_pos : 0 < p.μ + p.β := add_pos p.hμ p.hβ
  have hS_diff_zero : Tendsto (fun T : ℝ≥0 ↦ (S T ω - S 0 ω) / (T : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun T : ℝ≥0 ↦ (1 : ℝ) / (T : ℝ))
      (.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦ ?_)
      (tendsto_const_nhds.div_atTop tendsto_nnreal_coe_atTop)
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hT)
    have hmT := mem_invariantSimplex_iff.mp (hsim T)
    have hm0 := mem_invariantSimplex_iff.mp (hsim 0)
    have habs : |S T ω - S 0 ω| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hmT.1, hm0.1, hm0.2.2.1], by linarith [hmT.1, hmT.2.2.1, hm0.1]⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT_pos]
    exact div_le_div_of_nonneg_right habs hT_pos.le
  have hlb_lim : Tendsto lb atTop (𝓝 (p.μ * (1 - x₀) / (p.μ + p.β))) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ)).sub hxω).const_mul p.μ).add hM₃).sub
      hS_diff_zero
    rw [add_zero, sub_zero] at h1
    exact h1.div_const (p.μ + p.β)
  have h_ev_lb : ∀ᶠ T : ℝ≥0 in atTop,
      lb T ≤ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ) := by
    refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦ ?_
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hT)
    have hc_drift : Continuous (fun s : ℝ ↦
        p.sirDriftS (S s.toNNReal ω) (I s.toNNReal ω) (x s.toNNReal ω)) := by
      have hid : (fun s : ℝ ↦ p.sirDriftS (S s.toNNReal ω) (I s.toNNReal ω) (x s.toNNReal ω)) =
          fun s ↦ p.μ * (1 - x s.toNNReal ω) -
            p.β * S s.toNNReal ω * I s.toNNReal ω - p.μ * S s.toNNReal ω := by
        ext s; exact ModelParams.sirDriftS_def p _ _ _
      rw [hid]
      exact ((continuous_const.mul (continuous_const.sub (hcx.comp continuous_real_toNNReal))).sub
        ((continuous_const.mul (hcS.comp continuous_real_toNNReal)).mul
          (hcI.comp continuous_real_toNNReal))).sub
        (continuous_const.mul (hcS.comp continuous_real_toNNReal))
    have hc_rhs : Continuous (fun s : ℝ ↦
        p.μ * (1 - x s.toNNReal ω) - (p.β + p.μ) * S s.toNNReal ω) :=
      (continuous_const.mul (continuous_const.sub (hcx.comp continuous_real_toNNReal))).sub
        (continuous_const.mul (hcS.comp continuous_real_toNNReal))
    have hmono : ∫ s in (0 : ℝ)..(T : ℝ),
        (p.μ * (1 - x s.toNNReal ω) - (p.β + p.μ) * S s.toNNReal ω) ≤
        ∫ s in (0 : ℝ)..(T : ℝ),
          p.sirDriftS (S s.toNNReal ω) (I s.toNNReal ω) (x s.toNNReal ω) := by
      refine intervalIntegral.integral_mono_on hT_pos.le (hc_rhs.intervalIntegrable 0 T)
        (hc_drift.intervalIntegrable 0 T) fun s _ ↦ ?_
      have hm := mem_invariantSimplex_iff.mp (hsim s.toNNReal)
      have hI1 : I s.toNNReal ω ≤ 1 := by linarith [hm.1, hm.2.2.1]
      have hprod : p.β * S s.toNNReal ω * I s.toNNReal ω ≤ p.β * S s.toNNReal ω * 1 :=
        mul_le_mul_of_nonneg_left hI1 (mul_nonneg p.hβ.le hm.1)
      rw [ModelParams.sirDriftS_def]
      linarith
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ p.μ) volume 0 (T : ℝ) := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ ↦ p.μ * x s.toNNReal ω) volume 0 (T : ℝ) :=
      (continuous_const.mul (hcx.comp continuous_real_toNNReal)).intervalIntegrable 0 T
    have h3 : IntervalIntegrable (fun s : ℝ ↦ (p.β + p.μ) * S s.toNNReal ω) volume 0 (T : ℝ) :=
      (continuous_const.mul (hcS.comp continuous_real_toNNReal)).intervalIntegrable 0 T
    have h12 : (fun s : ℝ ↦ p.μ * (1 - x s.toNNReal ω) - (p.β + p.μ) * S s.toNNReal ω) =
        fun s ↦ (p.μ - p.μ * x s.toNNReal ω) - (p.β + p.μ) * S s.toNNReal ω := by
      ext s; ring
    rw [h12, intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hST := hSeq T
    rw [integral_Ioc_nnvolume_eq_intervalIntegral] at hST
    dsimp only [lb, H_orig]; rw [timeAvg_def, timeAvg_def, div_le_iff₀ hμβ_pos]
    have hmulT : (S T ω - S 0 ω) / (T : ℝ) * (T : ℝ) = S T ω - S 0 ω :=
      div_mul_cancel₀ _ hT_pos.ne'
    have hMT : hsol.hW₁.localItoIntegral (fun t ω' ↦ p.sirDiffS (S t ω') (I t ω') (x t ω')) T ω /
        (T : ℝ) * (T : ℝ) =
        hsol.hW₁.localItoIntegral (fun t ω' ↦ p.sirDiffS (S t ω') (I t ω') (x t ω')) T ω :=
      div_mul_cancel₀ _ hT_pos.ne'
    have h_scaled : p.μ * (1 - (1 / (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), x s.toNNReal ω) +
        hsol.hW₁.localItoIntegral (fun t ω' ↦ p.sirDiffS (S t ω') (I t ω') (x t ω')) T ω /
          (T : ℝ) -
        (S T ω - S 0 ω) / (T : ℝ) ≤
        ((1 / (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), S s.toNNReal ω) * (p.μ + p.β) := by
      rw [← mul_le_mul_iff_of_pos_right hT_pos]
      have h1_mul : p.μ * (1 - (1 / (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), x s.toNNReal ω) * (T : ℝ) =
          p.μ * (T : ℝ) - p.μ * ∫ s in (0 : ℝ)..(T : ℝ), x s.toNNReal ω := by
        have hinv : (1 / (T : ℝ)) * (T : ℝ) = 1 := one_div_mul_cancel hT_pos.ne'
        calc p.μ * (1 - (1 / (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), x s.toNNReal ω) * (T : ℝ)
            = p.μ * (T : ℝ) - p.μ * ((1 / (T : ℝ)) * (T : ℝ)) *
                ∫ s in (0 : ℝ)..(T : ℝ), x s.toNNReal ω := by ring
          _ = p.μ * (T : ℝ) - p.μ * ∫ s in (0 : ℝ)..(T : ℝ), x s.toNNReal ω := by
                rw [hinv, mul_one]
      have h2_mul : ((1 / (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), S s.toNNReal ω) * (p.μ + p.β) *
          (T : ℝ) = (p.β + p.μ) * ∫ s in (0 : ℝ)..(T : ℝ), S s.toNNReal ω := by
        have hinv : (1 / (T : ℝ)) * (T : ℝ) = 1 := one_div_mul_cancel hT_pos.ne'
        calc ((1 / (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), S s.toNNReal ω) * (p.μ + p.β) * (T : ℝ)
            = (p.β + p.μ) * ((1 / (T : ℝ)) * (T : ℝ)) *
                ∫ s in (0 : ℝ)..(T : ℝ), S s.toNNReal ω := by ring
          _ = (p.β + p.μ) * ∫ s in (0 : ℝ)..(T : ℝ), S s.toNNReal ω := by
                rw [hinv, mul_one]
      rw [sub_mul, add_mul, h1_mul, hMT, hmulT, h2_mul]
      linarith
    exact h_scaled
  have h_lo : p.μ * (1 - x₀) / (p.μ + p.β) ≤
      Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop :=
    hlb_lim.liminf_eq.symm.trans_le
      (liminf_real_le_liminf_real (hlb_lim.isBoundedUnder_ge) hS_hi h_ev_lb)
  exact ⟨h_lo, liminf_real_le_limsup_real hS_lo hS_hi, h_up⟩

/-- **Theorem `\ref{thm23}`, Part 2 (`\eqref{endemic2}` and `\eqref{upS}`, `main_2.tex:472-477`)**:
if `0 < I(t)` almost surely for all `t`, `timeAvg x → x₀` almost surely, and `x₀ < 1 - 1 / R₀^s`,
then almost surely
$$\liminf_{t \to \infty} \bar{I}(t) \ge
  \frac{\mu}{\mu + \gamma}\left(1 - \frac{1}{R_0^s} - x_0\right)
  \quad\text{and}\quad \limsup_{t \to \infty} \bar{S}(t) \le \frac{1}{R_0^s}.$$ -/
theorem thm23_part2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) {x₀ : ℝ}
    (hx_avg : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 x₀))
    (hx₀ : x₀ < 1 - 1 / p.R₀s) :
    ∀ᵐ ω ∂P,
      (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀s - x₀) ≤
        Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop ∧
      Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop ≤
        1 / p.R₀s := by
  obtain ⟨hlog_eq, hM_zero⟩ := ae_log_I_eq hsol hI_pos
  obtain ⟨hbareq, hφ_zero⟩ := ae_timeAvg_S_add_eq hsol
  have hden_pos : 0 < p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2 := by
    have := p.hμ; have := p.hγ; positivity
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hR0s_inv : 1 / p.R₀s = (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2) / p.β := by
    rw [ModelParams.R₀s_def, one_div_div]
  let L : ℝ := p.β * (1 - x₀) - (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2)
  have hL_eq : L = p.β * (1 - 1 / p.R₀s - x₀) := by
    dsimp only [L]; rw [hR0s_inv]; field_simp [p.hβ.ne']; ring
  have hL_pos : 0 < L := by rw [hL_eq]; exact mul_pos p.hβ (sub_pos.mpr hx₀)
  let b : ℝ := p.β * (1 + p.γ / p.μ)
  have hb_pos : 0 < b := by
    have := p.hβ; have := p.hμ; have := p.hγ; dsimp only [b]; positivity
  have hLb : L / b = (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀s - x₀) := by
    rw [hL_eq]; dsimp only [b]; field_simp [p.hβ.ne', p.hμ.ne', hμγ_pos.ne']
  filter_upwards [hlog_eq, hM_zero, hbareq, hφ_zero, hx_avg, hI_pos, hsol.ae_in_simplex,
    hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X, ae_timeAvg_Icc_bounds hsol]
    with ω hlog hM hbar hφ hxω hpos hsim hcS hcI ⟨hS_bd, hI_bd, hX_bd⟩
  obtain ⟨hS_lo, hS_hi⟩ := isBoundedUnder_of_eventually_Icc hS_bd
  obtain ⟨hI_lo, hI_hi⟩ := isBoundedUnder_of_eventually_Icc hI_bd
  obtain ⟨hX_lo, hX_hi⟩ := isBoundedUnder_of_eventually_Icc hX_bd
  let M : ℝ≥0 → ℝ := fun t ↦ hsol.hW₁.localItoIntegral (fun s ω' ↦ p.σ₁ * S s ω') t ω
  let φ : ℝ≥0 → ℝ := fun T ↦ (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ))
  let f : ℝ → ℝ := fun u ↦ I u.toNNReal ω
  let a : ℝ → ℝ := fun u ↦
    Real.log (I 0 ω) + p.β * u * (1 - φ u.toNNReal - timeAvg (fun s ↦ x s.toNNReal ω) u) -
      (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2) * u + M u.toNNReal
  have ha_lim : Tendsto (fun u : ℝ ↦ a u / u) atTop (𝓝 L) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log (I 0 ω) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hφ_r : Tendsto (fun u : ℝ ↦ φ u.toNNReal) atTop (𝓝 0) :=
      hφ.comp tendsto_real_toNNReal_atTop
    have hx_r : Tendsto (fun u : ℝ ↦ timeAvg (fun s ↦ x s.toNNReal ω) u) atTop (𝓝 x₀) := by
      refine (hxω.comp tendsto_real_toNNReal_atTop).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
      rw [Function.comp_apply, Real.coe_toNNReal u hu]
    have hM_r : Tendsto (fun u : ℝ ↦ M u.toNNReal / u) atTop (𝓝 0) := by
      refine (hM.comp tendsto_real_toNNReal_atTop).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
      rw [Function.comp_apply, Real.coe_toNNReal u hu.le]
    have hmid : Tendsto (fun u : ℝ ↦
        p.β * (1 - φ u.toNNReal - timeAvg (fun s ↦ x s.toNNReal ω) u) -
          (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2)) atTop (𝓝 L) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ)).sub hφ_r).sub hx_r).const_mul p.β).sub_const
        (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2)
      rwa [sub_zero] at h1
    have hsum := (h0.add hmid).add hM_r
    rw [zero_add, add_zero] at hsum
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only [a]; field_simp [hu.ne']; ring
  have hineq : ∀ u ≥ 0, a u - b * ∫ s in (0 : ℝ)..u, f s ≤ Real.log (f u) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hM0 : M 0 = 0 := by
        have h0 := hlog 0
        rw [Ioc_self, setIntegral_empty] at h0; linarith
      simp [a, f, hM0]
    · set t : ℝ≥0 := u.toNNReal
      have ht_coe : (t : ℝ) = u := Real.coe_toNNReal u hu
      have ht_pos : 0 < t := NNReal.coe_pos.mp (ht_coe.symm ▸ hu_pos)
      have hc_int1 : Continuous (fun s : ℝ ↦
          p.β * S s.toNNReal ω - (p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2)) :=
        (continuous_const.mul (hcS.comp continuous_real_toNNReal)).sub continuous_const
      have hc_int2 : Continuous (fun s : ℝ ↦
          p.β * S s.toNNReal ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s.toNNReal ω) ^ 2) :=
        ((continuous_const.mul (hcS.comp continuous_real_toNNReal)).sub continuous_const).sub
          (continuous_const.mul ((hcS.comp continuous_real_toNNReal).pow 2))
      have hmono : ∫ s in (0 : ℝ)..u, (p.β * S s.toNNReal ω - (p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2)) ≤
          ∫ s in (0 : ℝ)..u,
            (p.β * S s.toNNReal ω - (p.μ + p.γ) - (1 / 2) * p.σ₁ ^ 2 * (S s.toNNReal ω) ^ 2) := by
        refine intervalIntegral.integral_mono_on hu (hc_int1.intervalIntegrable 0 u)
          (hc_int2.intervalIntegrable 0 u) fun s _ ↦ ?_
        have hm := mem_invariantSimplex_iff.mp (hsim s.toNNReal)
        have hS_sq : (S s.toNNReal ω) ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2.1, hm.2.2.1]
        nlinarith [sq_nonneg p.σ₁]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ p.β * S s.toNNReal ω) volume 0 u :=
        (continuous_const.mul (hcS.comp continuous_real_toNNReal)).intervalIntegrable 0 u
      have h2 : IntervalIntegrable (fun _ : ℝ ↦ p.μ + p.γ + (1 / 2) * p.σ₁ ^ 2) volume 0 u :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hlogt := hlog t
      rw [integral_Ioc_nnvolume_eq_intervalIntegral, ht_coe] at hlogt
      have hbart := hbar t ht_pos
      rw [ht_coe] at hbart
      have hS_int : ∫ s in (0 : ℝ)..u, S s.toNNReal ω =
          u * (1 - φ t - timeAvg (fun s ↦ x s.toNNReal ω) u) -
            (1 + p.γ / p.μ) * ∫ s in (0 : ℝ)..u, f s := by
        have hmul := congrArg (fun z ↦ u * z) hbart
        rw [timeAvg_def, timeAvg_def, timeAvg_def] at hmul
        have h1 : u * ((1 / u) * ∫ s in (0 : ℝ)..u, S s.toNNReal ω) =
            ∫ s in (0 : ℝ)..u, S s.toNNReal ω := by field_simp [hu_pos.ne']
        have h2 : u * ((1 + p.γ / p.μ) * ((1 / u) * ∫ s in (0 : ℝ)..u, I s.toNNReal ω)) =
            (1 + p.γ / p.μ) * ∫ s in (0 : ℝ)..u, I s.toNNReal ω := by field_simp [hu_pos.ne']
        dsimp only [φ, f]
        rw [ht_coe, timeAvg_def]
        linarith
      dsimp only [a, b, f]
      rw [hS_int] at hmono
      linarith
  have hI_above : atTop.IsBoundedUnder (· ≤ ·)
      (fun u : ℝ ↦ (1 / u) * ∫ s in (0 : ℝ)..u, f s) := by
    refine ⟨1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [tendsto_real_toNNReal_atTop.eventually hI_bd,
      eventually_ge_atTop (0 : ℝ)] with u hu hu0
    change timeAvg (fun s ↦ I s.toNNReal ω) u ≤ 1
    rw [← Real.coe_toNNReal u hu0]; exact hu.2
  have hI_liminf_r := Asymptotics.liminf_avg_integral_ge_of_log_le_real
    (hcI.comp continuous_real_toNNReal).continuousOn (fun u _ ↦ hpos u.toNNReal)
    hL_pos hb_pos ha_lim hineq hI_above
  change L / b ≤ Filter.liminf (fun u : ℝ ↦ timeAvg (fun s ↦ I s.toNNReal ω) u) atTop at hI_liminf_r
  rw [hLb, liminf_timeAvg_toNNReal_eq_liminf_nnreal hI_lo hI_hi] at hI_liminf_r
  refine ⟨hI_liminf_r, ?_⟩
  let g : ℝ≥0 → ℝ := fun T ↦
    (1 - φ T - timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ)) +
      (-(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ))
  have h_congr : ∀ᶠ T : ℝ≥0 in atTop,
      timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ) = g T := by
    refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦ ?_
    rw [hbar T (lt_of_lt_of_le zero_lt_one hT)]
    dsimp only [g, φ]; ring
  have hc_nn : 0 ≤ 1 + p.γ / p.μ := by have := p.hμ; have := p.hγ; positivity
  have h1_lim : Tendsto (fun T : ℝ≥0 ↦ 1 - φ T - timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 (1 - x₀)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hφ).sub hxω
    rwa [sub_zero] at h1
  have h2_lo : atTop.IsBoundedUnder (· ≥ ·)
      (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
    have heq : (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) =
        fun T : ℝ≥0 ↦ -((1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
      ext T; ring
    rw [heq]; exact isBoundedUnder_neg_ge (isBoundedUnder_const_mul_le hI_hi hc_nn)
  have h2_hi : atTop.IsBoundedUnder (· ≤ ·)
      (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
    have heq : (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) =
        fun T : ℝ≥0 ↦ -((1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
      ext T; ring
    rw [heq]; exact isBoundedUnder_neg_le (isBoundedUnder_const_mul_ge hI_lo hc_nn)
  have h2_limsup : Filter.limsup
      (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop =
      -(1 + p.γ / p.μ) *
        Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop := by
    have heq : (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) =
        fun T : ℝ≥0 ↦ -((1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
      ext T; ring
    rw [heq, limsup_neg_eq_neg_liminf_real (isBoundedUnder_const_mul_ge hI_lo hc_nn)
      (isBoundedUnder_const_mul_le hI_hi hc_nn),
      liminf_const_mul_of_nonneg_real hI_lo hI_hi hc_nn]
    ring
  rw [Filter.limsup_congr h_congr]
  have hsub := (limsup_add_le_limsup_add_limsup_real
    h1_lim.isBoundedUnder_ge h1_lim.isBoundedUnder_le h2_lo h2_hi).trans_eq
    (by rw [h1_lim.limsup_eq, h2_limsup])
  have hprod : (1 + p.γ / p.μ) * ((p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀s - x₀)) =
      1 - 1 / p.R₀s - x₀ := by
    field_simp [p.hμ.ne', hμγ_pos.ne']
  nlinarith

/-- **Unconditional temporal-mean susceptible upper bound (`\eqref{upS}`, `main_2.tex:478`)**:
for any `x₀ : ℝ` with `timeAvg x → x₀` almost surely and `0 < I(t)` almost surely,
`limsup_{t → ∞} timeAvg S(t) ≤ 1 / R₀^s` almost surely. -/
theorem thm23_upS_all {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) {x₀ : ℝ}
    (hx_avg : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop ≤
        1 / p.R₀s := by
  by_cases hx₀ : x₀ < 1 - 1 / p.R₀s
  · exact (thm23_part2 hsol hI_pos hx_avg hx₀).mono fun _ h ↦ h.2
  · exact (thm23_part1 hsol hx_avg).mono fun _ h ↦ h.2.2.trans (by linarith)

/-- **Theorem `\ref{thm23}`, Part 3 (`\eqref{endemic3}`, `main_2.tex:479-481`)**:
if `0 < I(t)` almost surely, `timeAvg x → x₀` almost surely, `σ₁² < β`, and
`x₀ < (β / (β - σ₁²)) (1 - 1 / R₀^s)`, then almost surely
$$\limsup_{t \to \infty} \bar{I}(t) \le \frac{\mu}{\mu + \gamma}
  \left(\frac{\beta}{\beta - \sigma_1^2}\left(1 - \frac{1}{R_0^s}\right) - x_0\right).$$ -/
theorem thm23_part3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) {x₀ : ℝ}
    (hx_avg : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 x₀))
    (hσ₁ : p.σ₁ ^ 2 < p.β)
    (hx₀ : x₀ < (p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s)) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop ≤
        (p.μ / (p.μ + p.γ)) * ((p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) - x₀) := by
  obtain ⟨hlog_eq, hM_zero⟩ := ae_log_I_eq hsol hI_pos
  obtain ⟨hbareq, hφ_zero⟩ := ae_timeAvg_S_add_eq hsol
  have hβσ_pos : 0 < p.β - p.σ₁ ^ 2 := sub_pos.mpr hσ₁
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hR0s_inv : 1 / p.R₀s = (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2) / p.β := by
    rw [ModelParams.R₀s_def, one_div_div]
  let L₃ : ℝ := p.β - (p.μ + p.γ) - (1 / 2 : ℝ) * p.σ₁ ^ 2 - (p.β - p.σ₁ ^ 2) * x₀
  have hL₃_eq : L₃ = (p.β - p.σ₁ ^ 2) * ((p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) - x₀) := by
    dsimp only [L₃]; rw [hR0s_inv]; field_simp [p.hβ.ne', hβσ_pos.ne']; ring
  have hL₃_pos : 0 < L₃ := by rw [hL₃_eq]; exact mul_pos hβσ_pos (sub_pos.mpr hx₀)
  let c : ℝ := 1 + p.γ / p.μ
  have hc_pos : 0 < c := by have := p.hμ; have := p.hγ; dsimp only [c]; positivity
  let b₃ : ℝ := (p.β - p.σ₁ ^ 2) * c
  have hb₃_pos : 0 < b₃ := mul_pos hβσ_pos hc_pos
  have hLb₃ : L₃ / b₃ =
      (p.μ / (p.μ + p.γ)) * ((p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) - x₀) := by
    rw [hL₃_eq]; dsimp only [b₃, c]; field_simp [p.hμ.ne', hμγ_pos.ne', hβσ_pos.ne']
  filter_upwards [hlog_eq, hM_zero, hbareq, hφ_zero, hx_avg, hI_pos, hsol.ae_in_simplex,
    hsol.hS_ito.ae_continuous_X, hsol.hI_ito.ae_continuous_X, ae_timeAvg_Icc_bounds hsol]
    with ω hlog hM hbar hφ hxω hpos _ hcS hcI ⟨_, hI_bd, _⟩
  obtain ⟨hI_lo, hI_hi⟩ := isBoundedUnder_of_eventually_Icc hI_bd
  let M : ℝ≥0 → ℝ := fun t ↦ hsol.hW₁.localItoIntegral (fun s ω' ↦ p.σ₁ * S s ω') t ω
  let φ : ℝ≥0 → ℝ := fun T ↦ (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ))
  let f : ℝ → ℝ := fun u ↦ I u.toNNReal ω
  let Ξ : ℝ → ℝ := fun u ↦
    p.β * (1 - φ u.toNNReal) - (p.μ + p.γ) - (1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 - φ u.toNNReal) ^ 2 -
      (p.β - p.σ₁ ^ 2 * (1 - φ u.toNNReal)) * timeAvg (fun s ↦ x s.toNNReal ω) u -
      p.σ₁ ^ 2 * φ u.toNNReal * c * timeAvg f u
  let a : ℝ → ℝ := fun u ↦ Real.log (I 0 ω) + u * Ξ u + M u.toNNReal
  have hφ_r : Tendsto (fun u : ℝ ↦ φ u.toNNReal) atTop (𝓝 0) :=
    hφ.comp tendsto_real_toNNReal_atTop
  have hx_r : Tendsto (fun u : ℝ ↦ timeAvg (fun s ↦ x s.toNNReal ω) u) atTop (𝓝 x₀) := by
    refine (hxω.comp tendsto_real_toNNReal_atTop).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    rw [Function.comp_apply, Real.coe_toNNReal u hu]
  have hφI_zero : Tendsto (fun u : ℝ ↦ p.σ₁ ^ 2 * φ u.toNNReal * c * timeAvg f u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun u : ℝ ↦ p.σ₁ ^ 2 * c * |φ u.toNNReal|) atTop (𝓝 0) := by
      simpa using hφ_r.norm.const_mul (p.σ₁ ^ 2 * c)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
    filter_upwards [tendsto_real_toNNReal_atTop.eventually hI_bd,
      eventually_ge_atTop (0 : ℝ)] with u hu hu0
    have hfu : timeAvg f u ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [f]; rwa [← Real.coe_toNNReal u hu0]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.σ₁),
      abs_of_nonneg hc_pos.le, abs_of_nonneg hfu.1]
    calc p.σ₁ ^ 2 * |φ u.toNNReal| * c * timeAvg f u
        ≤ p.σ₁ ^ 2 * |φ u.toNNReal| * c * 1 :=
          mul_le_mul_of_nonneg_left hfu.2 (by positivity)
      _ = p.σ₁ ^ 2 * c * |φ u.toNNReal| := by ring
  have hΞ_lim : Tendsto Ξ atTop (𝓝 L₃) := by
    have h1 : Tendsto (fun u : ℝ ↦ p.β * (1 - φ u.toNNReal) - (p.μ + p.γ) -
        (1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 - φ u.toNNReal) ^ 2) atTop
        (𝓝 (p.β - (p.μ + p.γ) - (1 / 2 : ℝ) * p.σ₁ ^ 2)) := by
      have ha1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub hφ_r).const_mul p.β).sub_const
        (p.μ + p.γ)
      have ha2 := ((tendsto_const_nhds (x := (1 : ℝ)).sub hφ_r).pow 2).const_mul
        ((1 / 2 : ℝ) * p.σ₁ ^ 2)
      simpa using ha1.sub ha2
    have h2 : Tendsto (fun u : ℝ ↦
        (p.β - p.σ₁ ^ 2 * (1 - φ u.toNNReal)) * timeAvg (fun s ↦ x s.toNNReal ω) u) atTop
        (𝓝 ((p.β - p.σ₁ ^ 2) * x₀)) := by
      have hb1 := tendsto_const_nhds (x := p.β).sub
        ((tendsto_const_nhds (x := (1 : ℝ)).sub hφ_r).const_mul (p.σ₁ ^ 2))
      simpa using hb1.mul hx_r
    have h3 := (h1.sub h2).sub hφI_zero
    simpa [Ξ, L₃] using h3
  have ha_lim : Tendsto (fun u : ℝ ↦ a u / u) atTop (𝓝 L₃) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log (I 0 ω) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hM_r : Tendsto (fun u : ℝ ↦ M u.toNNReal / u) atTop (𝓝 0) := by
      refine (hM.comp tendsto_real_toNNReal_atTop).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
      rw [Function.comp_apply, Real.coe_toNNReal u hu.le]
    have hsum := (h0.add hΞ_lim).add hM_r
    rw [zero_add, add_zero] at hsum
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only [a]; field_simp [hu.ne']
  have hineq : ∀ u ≥ 0, Real.log (f u) ≤ a u - b₃ * ∫ s in (0 : ℝ)..u, f s := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hM0 : M 0 = 0 := by
        have h0 := hlog 0
        rw [Ioc_self, setIntegral_empty] at h0; linarith
      simp [a, f, hM0]
    · set t : ℝ≥0 := u.toNNReal
      have ht_coe : (t : ℝ) = u := Real.coe_toNNReal u hu
      have ht_pos : 0 < t := NNReal.coe_pos.mp (ht_coe.symm ▸ hu_pos)
      have hlogt := hlog t
      rw [integral_Ioc_nnvolume_eq_intervalIntegral, ht_coe] at hlogt
      have h1 : IntervalIntegrable (fun s : ℝ ↦ p.β * S s.toNNReal ω - (p.μ + p.γ)) volume 0 u :=
        ((continuous_const.mul (hcS.comp continuous_real_toNNReal)).sub
          continuous_const).intervalIntegrable 0 u
      have h2 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * p.σ₁ ^ 2 * (S s.toNNReal ω) ^ 2)
          volume 0 u :=
        (continuous_const.mul ((hcS.comp continuous_real_toNNReal).pow 2)).intervalIntegrable 0 u
      have h3 : IntervalIntegrable (fun s : ℝ ↦ p.β * S s.toNNReal ω) volume 0 u :=
        (continuous_const.mul (hcS.comp continuous_real_toNNReal)).intervalIntegrable 0 u
      have h4 : IntervalIntegrable (fun _ : ℝ ↦ p.μ + p.γ) volume 0 u := intervalIntegrable_const
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h3 h4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlogt
      have hcs := sq_integral_le_mul_integral_sq (hcS.comp continuous_real_toNNReal) hu
      have hSbar_sq : u * (timeAvg (fun s ↦ S s.toNNReal ω) u) ^ 2 ≤
          ∫ s in (0 : ℝ)..u, (S s.toNNReal ω) ^ 2 := by
        rw [timeAvg_def]
        have hmul : u * ((1 / u) * ∫ s in (0 : ℝ)..u, S s.toNNReal ω) ^ 2 =
            ((∫ s in (0 : ℝ)..u, S s.toNNReal ω) ^ 2) / u := by field_simp [hu_pos.ne']
        rw [hmul, div_le_iff₀ hu_pos]
        simpa [mul_comm] using hcs
      have hbart := hbar t ht_pos
      rw [ht_coe] at hbart
      set Sbar : ℝ := timeAvg (fun s ↦ S s.toNNReal ω) u
      set xbar : ℝ := timeAvg (fun s ↦ x s.toNNReal ω) u
      set Ibar : ℝ := timeAvg f u
      have hSbar_eq : Sbar = (1 - φ t) - (xbar + c * Ibar) := by
        dsimp only [Sbar, xbar, Ibar, φ, f, c]
        rw [ht_coe]
        linarith
      have hquad : p.β * Sbar - (p.μ + p.γ) - (1 / 2 : ℝ) * p.σ₁ ^ 2 * Sbar ^ 2 ≤
          Ξ u - b₃ * Ibar := by
        rw [hSbar_eq]
        have hsq_nn : 0 ≤ (1 / 2 : ℝ) * p.σ₁ ^ 2 * (xbar + c * Ibar) ^ 2 := by positivity
        dsimp only [Ξ, b₃, xbar, Ibar, f]
        linarith [show p.β * ((1 - φ t) - (xbar + c * Ibar)) - (p.μ + p.γ) -
            (1 / 2 : ℝ) * p.σ₁ ^ 2 * ((1 - φ t) - (xbar + c * Ibar)) ^ 2 =
            (p.β * (1 - φ t) - (p.μ + p.γ) - (1 / 2 : ℝ) * p.σ₁ ^ 2 * (1 - φ t) ^ 2 -
              (p.β - p.σ₁ ^ 2 * (1 - φ t)) * xbar - p.σ₁ ^ 2 * φ t * c * Ibar) -
              (p.β - p.σ₁ ^ 2) * c * Ibar - (1 / 2 : ℝ) * p.σ₁ ^ 2 * (xbar + c * Ibar) ^ 2 by
            ring]
      have hInt_I : b₃ * ∫ s in (0 : ℝ)..u, f s = u * (b₃ * Ibar) := by
        dsimp only [Ibar]; rw [timeAvg_def]; field_simp [hu_pos.ne']
      have hS_int : ∫ s in (0 : ℝ)..u, S s.toNNReal ω = u * Sbar := by
        dsimp only [Sbar]; rw [timeAvg_def]; field_simp [hu_pos.ne']
      have hσ_term : (1 / 2 : ℝ) * p.σ₁ ^ 2 * (u * Sbar ^ 2) ≤
          (1 / 2 : ℝ) * p.σ₁ ^ 2 * ∫ s in (0 : ℝ)..u, (S s.toNNReal ω) ^ 2 :=
        mul_le_mul_of_nonneg_left hSbar_sq (by positivity)
      dsimp only [a, f]
      rw [hInt_I]
      have hmul_u := mul_le_mul_of_nonneg_left hquad hu
      rw [hS_int] at hlogt
      linarith
  have hI_limsup_r := Asymptotics.limsup_avg_integral_le_of_log_le_real
    (hcI.comp continuous_real_toNNReal).continuousOn (fun u _ ↦ hpos u.toNNReal)
    hL₃_pos hb₃_pos ha_lim hineq
  change Filter.limsup (fun u : ℝ ↦ timeAvg (fun s ↦ I s.toNNReal ω) u) atTop ≤
    L₃ / b₃ at hI_limsup_r
  rwa [hLb₃, limsup_timeAvg_toNNReal_eq_limsup_nnreal hI_lo hI_hi] at hI_limsup_r

/-- **Theorem `\ref{thm23}` susceptible lower bound (`main_2.tex:535-538`)**:
under the hypotheses of `thm23_part3`, almost surely
$$\liminf_{t \to \infty} \bar{S}(t) \ge
  1 - \frac{\beta}{\beta - \sigma_1^2}\left(1 - \frac{1}{R_0^s}\right).$$ -/
theorem thm23_liminf_S {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) {x₀ : ℝ}
    (hx_avg : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 x₀))
    (hσ₁ : p.σ₁ ^ 2 < p.β)
    (hx₀ : x₀ < (p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s)) :
    ∀ᵐ ω ∂P,
      1 - (p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) ≤
        Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ)) atTop := by
  obtain ⟨hbareq, hφ_zero⟩ := ae_timeAvg_S_add_eq hsol
  have hI_up := thm23_part3 hsol hI_pos hx_avg hσ₁ hx₀
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hc_nn : 0 ≤ 1 + p.γ / p.μ := by have := p.hμ; have := p.hγ; positivity
  filter_upwards [hbareq, hφ_zero, hx_avg, hI_up, ae_timeAvg_Icc_bounds hsol]
    with ω hbar hφ hxω hI ⟨_, hI_bd, _⟩
  obtain ⟨hI_lo, hI_hi⟩ := isBoundedUnder_of_eventually_Icc hI_bd
  let g : ℝ≥0 → ℝ := fun T ↦
    (1 - (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ)) -
      timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ)) +
      (-(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ))
  have h_congr : ∀ᶠ T : ℝ≥0 in atTop,
      timeAvg (fun s ↦ S s.toNNReal ω) (T : ℝ) = g T := by
    refine (eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦ ?_
    rw [hbar T (lt_of_lt_of_le zero_lt_one hT)]
    dsimp only [g]; ring
  have h1_lim : Tendsto (fun T : ℝ≥0 ↦
      1 - (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ)) -
        timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ)) atTop (𝓝 (1 - x₀)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hφ).sub hxω
    rwa [sub_zero] at h1
  have h2_lo : atTop.IsBoundedUnder (· ≥ ·)
      (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
    have heq : (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) =
        fun T : ℝ≥0 ↦ -((1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
      ext T; ring
    rw [heq]; exact isBoundedUnder_neg_ge (isBoundedUnder_const_mul_le hI_hi hc_nn)
  have h2_hi : atTop.IsBoundedUnder (· ≤ ·)
      (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
    have heq : (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) =
        fun T : ℝ≥0 ↦ -((1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
      ext T; ring
    rw [heq]; exact isBoundedUnder_neg_le (isBoundedUnder_const_mul_ge hI_lo hc_nn)
  have h2_liminf : Filter.liminf
      (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop =
      -(1 + p.γ / p.μ) *
        Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop := by
    have heq : (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) =
        fun T : ℝ≥0 ↦ -((1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) := by
      ext T; ring
    rw [heq, liminf_neg_eq_neg_limsup_real (isBoundedUnder_const_mul_ge hI_lo hc_nn)
      (isBoundedUnder_const_mul_le hI_hi hc_nn),
      limsup_const_mul_of_nonneg_real hI_lo hI_hi hc_nn]
    ring
  rw [Filter.liminf_congr h_congr]
  have hsum : (1 - x₀) + -(1 + p.γ / p.μ) *
      Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop ≤
      Filter.liminf g atTop :=
    (by rw [h1_lim.liminf_eq, h2_liminf] :
      Filter.liminf (fun T : ℝ≥0 ↦
        1 - (S T ω + I T ω - S 0 ω - I 0 ω) / (p.μ * (T : ℝ)) -
          timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ)) atTop +
      Filter.liminf
        (fun T : ℝ≥0 ↦ -(1 + p.γ / p.μ) * timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop =
      _).symm.trans_le
      (liminf_add_ge_liminf_add_liminf_real
        h1_lim.isBoundedUnder_ge h1_lim.isBoundedUnder_le h2_lo h2_hi)
  have hprod : (1 + p.γ / p.μ) *
      ((p.μ / (p.μ + p.γ)) * ((p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) - x₀)) =
      (p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) - x₀ := by
    field_simp [p.hμ.ne', hμγ_pos.ne']
  nlinarith

/-- **Two-sided endemic temporal-mean persistence (`\eqref{endemic4}`, `main_2.tex:575-577`)**:
combining Parts 2 and 3 of Theorem `\ref{thm23}` when `x₀ < 1 - 1 / R₀^s` and `σ₁² < β`. -/
theorem thm23_endemic4 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) {x₀ : ℝ}
    (hx_avg : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 x₀))
    (hx₀ : x₀ < 1 - 1 / p.R₀s) (hσ₁ : p.σ₁ ^ 2 < p.β) :
    0 < (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀s - x₀) ∧
    ∀ᵐ ω ∂P,
      (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀s - x₀) ≤
        Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop ∧
      Filter.liminf (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop ≤
        Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop ∧
      Filter.limsup (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop ≤
        (p.μ / (p.μ + p.γ)) * ((p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) - x₀) := by
  have hμγ_pos : 0 < p.μ + p.γ := add_pos_of_pos_of_nonneg p.hμ p.hγ
  have hpos_lo : 0 < (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀s - x₀) :=
    mul_pos (div_pos p.hμ hμγ_pos) (sub_pos.mpr hx₀)
  have hβσ_pos : 0 < p.β - p.σ₁ ^ 2 := sub_pos.mpr hσ₁
  have hratio_ge : 1 ≤ p.β / (p.β - p.σ₁ ^ 2) := by
    rw [le_div_iff₀ hβσ_pos]; linarith [sq_nonneg p.σ₁]
  have hx₀' : x₀ < (p.β / (p.β - p.σ₁ ^ 2)) * (1 - 1 / p.R₀s) := by
    have h1 : 0 < 1 - 1 / p.R₀s := by
      have := (hsol.hW₁.hasLaw_eval 0).isProbabilityMeasure
      obtain ⟨ω, hxω, hsim, hcx⟩ :=
        (hx_avg.and (hsol.ae_in_simplex.and hsol.hx_ito.ae_continuous_X)).exists
      have hx₀_nn : 0 ≤ x₀ := ge_of_tendsto hxω ((eventually_ge_atTop (1 : ℝ≥0)).mono fun T hT ↦
        (timeAvg_mem_Icc_of_mem_Icc (hcx.comp continuous_real_toNNReal) (fun s _ ↦ by
          have hm := mem_invariantSimplex_iff.mp (hsim s.toNNReal)
          exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩)
          (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hT))).1)
      linarith
    nlinarith
  refine ⟨hpos_lo, ?_⟩
  filter_upwards [thm23_part2 hsol hI_pos hx_avg hx₀, thm23_part3 hsol hI_pos hx_avg hσ₁ hx₀',
    ae_timeAvg_Icc_bounds hsol] with ω h2 h3 ⟨_, hI_bd, _⟩
  obtain ⟨hI_lo, hI_hi⟩ := isBoundedUnder_of_eventually_Icc hI_bd
  exact ⟨h2.1, liminf_real_le_limsup_real hI_lo hI_hi, h3⟩

/-- **Zero-transmission-noise endemic temporal-mean limit
(`\eqref{endemic5}`, `main_2.tex:578-580`)**:
when `σ₁ = 0` and `x₀ < 1 - 1 / R₀`, `timeAvg I(t) → (μ / (μ + γ)) (1 - 1 / R₀ - x₀)` almost
surely as `t → ∞`. -/
theorem thm23_endemic5 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ}
    (hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) {x₀ : ℝ}
    (hx_avg : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ x s.toNNReal ω) (T : ℝ))
      atTop (𝓝 x₀))
    (hσ₁ : p.σ₁ = 0) (hx₀ : x₀ < 1 - 1 / p.R₀) :
    ∀ᵐ ω ∂P,
      Tendsto (fun T : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (T : ℝ)) atTop
        (𝓝 ((p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₀))) := by
  have hR0s_eq : p.R₀s = p.R₀ := by
    rw [ModelParams.R₀s_def, ModelParams.R₀_def, hσ₁]; ring
  have hσ₁_lt : p.σ₁ ^ 2 < p.β := by rw [hσ₁]; simpa using p.hβ
  obtain ⟨-, hbounds⟩ := thm23_endemic4 hsol hI_pos hx_avg (hR0s_eq ▸ hx₀) hσ₁_lt
  filter_upwards [hbounds, ae_timeAvg_Icc_bounds hsol] with ω ⟨hlo, hmid, hhi⟩ ⟨_, hI_bd, _⟩
  obtain ⟨hI_lo, hI_hi⟩ := isBoundedUnder_of_eventually_Icc hI_bd
  rw [hR0s_eq] at hlo hhi
  rw [hσ₁] at hhi
  have hdiv : p.β / (p.β - (0 : ℝ) ^ 2) = 1 := by
    simp [div_self p.hβ.ne']
  rw [hdiv, one_mul] at hhi
  exact tendsto_of_liminf_eq_limsup (le_antisymm (hmid.trans hhi) hlo)
    (le_antisymm hhi (hlo.trans hmid)) hI_hi hI_lo

end EndemicTemporalMean

end Papers.arxiv_2411_05369

end
end
