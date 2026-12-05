/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SubexponentialWeight
public import Papers.arxiv_2410_16421.Decomposition
public import Papers.arxiv_2410_16421.ScalarBigO
public import Papers.arxiv_2410_16421.ScalarExact

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Null-Set Lag Characterisations and Exponential-Growth Empty Zero Set

Lag-independence and Lebesgue null-set characterisations of exact $\limsup \in (0, \infty)$ rates
for scalar linear ODEs $y'(t) = -y(t) + f(t)$ on $[0, \infty)$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».fthetay_monotone_exact_nullset`,
  `Papers.«arxiv-2410.16421».fthetay_subexponential_exact_nullset`,
  `Papers.«arxiv-2410.16421».intro_fthetay_monotone_exact_nullset`.
- `Papers.«arxiv-2410.16421».z_is_empty_literal_Icc_counterexample`,
  `Papers.«arxiv-2410.16421».fthetay_exp_growth_zero_set_empty`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- Section 2 Theorem (`main.tex`, lines 317–344): `intro_fthetay_monotone_exact_nullset`,
  `intro_fthetay_monotone_exact_nullset_iff`.
- `\label{lemma.fthetaymonotoneexactbettercondition}`: `fthetay_monotone_exact_nullset`,
  `fthetay_monotone_exact_nullset_iff`, `fthetay_subexponential_exact_nullset`,
  `fthetay_subexponential_exact_nullset_iff`.
- `\label{thm.Zisempty}`: `z_is_empty_literal_Icc_counterexample`,
  `fthetay_exp_growth_zero_set_empty`, `fthetay_exp_growth_zero_set_empty_iff`.

## Formalization notes

Condition `(C')` in Theorem 14 (`\label{thm.Zisempty}`) literally quantifies over $\theta \in
[0, \Delta]$,
where $\theta = 0$ gives $\int_t^t f(s)\,ds = 0$; `z_is_empty_literal_Icc_counterexample` refutes
the literal `[0, Δ]` statement and `fthetay_exp_growth_zero_set_empty` proves the intended
$\theta \in (0, \Delta]$ equivalence (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics Pointwise

namespace Papers.arxiv_2410_16421

/-! ### 1. Measurability and Steinhaus Null-Set Infrastructure -/

private lemma isCoboundedUnder_le_of_eventually_nonneg {u : ℝ → ℝ}
    (hnn : ∀ᶠ t in atTop, 0 ≤ u t) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
  ⟨0, fun _ ha ↦ let ⟨_, h1, h2⟩ := (hnn.and ha).exists; h1.trans h2⟩

private lemma isBoundedUnder_movingAvg_div {f γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    {θ K : ℝ} (hbd : ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |movingAvg f θ t| / γ t) :=
  ⟨K, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    (div_le_iff₀ (hγ_pos t ht)).mpr (hbd t ht)⟩

private lemma measurableSet_limsup_zero {f γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) {Δ K : ℝ} (hΔ : 0 < Δ)
    (hbd : ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) :
    MeasurableSet {θ ∈ Icc 0 Δ |
      Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} := by
  let clamp : ℝ → ℝ := fun θ ↦ max 0 (min θ Δ)
  have hclamp_mem : ∀ θ : ℝ, clamp θ ∈ Icc 0 Δ := fun θ ↦
    ⟨le_max_left _ _, max_le hΔ.le (min_le_right _ _)⟩
  have hclamp_eq : ∀ θ ∈ Icc 0 Δ, clamp θ = θ := fun θ hθ ↦ by
    dsimp only [clamp]; rw [min_eq_left hθ.2, max_eq_right hθ.1]
  let S : ℕ → ℝ → ℝ := fun N θ ↦
    sSup ((fun t : ℝ ↦ |movingAvg f (clamp θ) t| / γ t) '' Ici (N : ℝ))
  have hS_ne : ∀ (N : ℕ) (θ : ℝ),
      ((fun t : ℝ ↦ |movingAvg f (clamp θ) t| / γ t) '' Ici (N : ℝ)).Nonempty :=
    fun N _ ↦ ⟨_, (N : ℝ), le_rfl, rfl⟩
  have hS_bdd : ∀ (N : ℕ) (θ : ℝ),
      BddAbove ((fun t : ℝ ↦ |movingAvg f (clamp θ) t| / γ t) '' Ici (N : ℝ)) :=
    fun N θ ↦ ⟨K, by rintro _ ⟨t, ht, rfl⟩; exact (div_le_iff₀ (hγ_pos t
      ((Nat.cast_nonneg N).trans ht))).mpr (hbd _ (hclamp_mem θ) t ((Nat.cast_nonneg N).trans ht))⟩
  have hS_nn : ∀ (N : ℕ) (θ : ℝ), 0 ≤ S N θ := fun N θ ↦ le_csSup_of_le (hS_bdd N θ)
    ⟨(N : ℝ), le_rfl, rfl⟩ (div_nonneg (abs_nonneg _) (hγ_pos _ (Nat.cast_nonneg N)).le)
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N ↦ measurable_of_Ioi fun c ↦ by
    have hpre : S N ⁻¹' Ioi c =
        ⋃ t ∈ Ici (N : ℝ), (fun θ ↦ |movingAvg f (clamp θ) t| / γ t) ⁻¹' Ioi c := by
      ext θ; simp only [S, mem_preimage, mem_Ioi, mem_iUnion, exists_prop]
      exact ⟨fun h ↦ let ⟨_, ⟨t, ht, rfl⟩, hct⟩ := exists_lt_of_lt_csSup (hS_ne N θ) h
        ⟨t, ht, hct⟩, fun ⟨t, ht, hct⟩ ↦ lt_csSup_of_lt (hS_bdd N θ) ⟨t, ht, rfl⟩ hct⟩
    rw [hpre]
    exact (isOpen_biUnion fun t ht ↦ isOpen_Ioi.preimage (((continuousOn_movingAvg_left hf
      ((Nat.cast_nonneg N).trans ht)).comp_continuous (continuous_const.max
      (continuous_id.min continuous_const)) fun θ ↦ (hclamp_mem θ).1).abs.div_const
      (γ t))).measurableSet
  let Lstar : ℝ → ℝ := fun θ ↦ ⨅ N : ℕ, S N θ
  have hLstar_meas : Measurable Lstar := measurable_of_Ici fun c ↦ by
    have hpre : Lstar ⁻¹' Ici c = ⋂ N : ℕ, S N ⁻¹' Ici c := by
      ext θ; simp only [Lstar, mem_preimage, mem_Ici, mem_iInter]
      exact le_ciInf_iff ⟨0, by rintro _ ⟨N, rfl⟩; exact hS_nn N θ⟩
    rw [hpre]; exact MeasurableSet.iInter fun N ↦ (hS_meas N) measurableSet_Ici
  have hLstar_eq : ∀ θ ∈ Icc 0 Δ,
      Lstar θ = Filter.limsup (fun t ↦ |movingAvg f θ t| / γ t) atTop := fun θ hθ ↦ by
    let u : ℝ → ℝ := fun t ↦ |movingAvg f θ t| / γ t
    have hu_nn : ∀ᶠ t in atTop, 0 ≤ u t :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (abs_nonneg _) (hγ_pos t ht).le
    have hu_bdd := isBoundedUnder_movingAvg_div hγ_pos (hbd θ hθ)
    refine le_antisymm ?_ (le_ciInf fun N ↦ Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_nonneg hu_nn) ((eventually_ge_atTop (N : ℝ)).mono
        fun t ht ↦ by simpa only [u, S, hclamp_eq θ hθ] using le_csSup (hS_bdd N θ) ⟨t, ht, rfl⟩))
    by_contra! hlt
    obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
      (show Filter.limsup u atTop < (Filter.limsup u atTop + Lstar θ) / 2 by linarith) hu_bdd)
    have hSN : S (Nat.ceil (max T 0)) θ ≤ (Filter.limsup u atTop + Lstar θ) / 2 :=
      csSup_le (hS_ne _ θ) fun _ ⟨t, ht, heq⟩ ↦ heq ▸ by
        rw [hclamp_eq θ hθ]; exact (hT t (((le_max_left T 0).trans (Nat.le_ceil _)).trans ht)).le
    linarith [ciInf_le ⟨(0 : ℝ), by rintro _ ⟨M, rfl⟩; exact hS_nn M θ⟩ (Nat.ceil (max T 0))]
  rw [show {θ ∈ Icc 0 Δ |
      Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} =
      Icc 0 Δ ∩ Lstar ⁻¹' {0} by
    ext θ; simp only [mem_sep_iff, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨hθ, h⟩ ↦ ⟨hθ, by
        rwa [hLstar_eq θ hθ, ← limsup_abs_integral_sub_div_eq_movingAvg]⟩,
      fun ⟨hθ, h⟩ ↦ ⟨hθ, by
        rwa [limsup_abs_integral_sub_div_eq_movingAvg, ← hLstar_eq θ hθ]⟩⟩]
  exact measurableSet_Icc.inter (hLstar_meas (measurableSet_singleton 0))

private lemma tendsto_abs_movingAvg_div_zero_of_limsup_eq_zero {f γ : ℝ → ℝ}
    (hγ_pos : ∀ t ≥ 0, 0 < γ t) {θ : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |movingAvg f θ t| / γ t))
    (hzero : Filter.limsup (fun t ↦ |movingAvg f θ t| / γ t) atTop = 0) :
    Tendsto (fun t ↦ |movingAvg f θ t| / γ t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and (eventually_lt_of_limsup_lt (hzero.symm ▸ hε) hbdd))
  exact ⟨T, fun t ht ↦ by
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (abs_nonneg _) (hγ_pos t (hT t ht).1).le)]
    exact (hT t ht).2⟩

private lemma tendsto_abs_movingAvg_div_comb {f γ : ℝ → ℝ} (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hγ_lim : ∀ ϑ ≥ 0,
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ γ (t - ϑ) / γ t) ∧
      Filter.limsup (fun t ↦ γ (t - ϑ) / γ t) atTop ≤ 1)
    {θ a b d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ᶠ t in atTop, |movingAvg f θ t| ≤ |movingAvg f a t| + |movingAvg f b (t - d)|)
    (ha : Tendsto (fun t ↦ |movingAvg f a t| / γ t) atTop (𝓝 0))
    (hb : Tendsto (fun t ↦ |movingAvg f b t| / γ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ |movingAvg f θ t| / γ t) atTop (𝓝 0) := by
  have hshift : Tendsto (fun t ↦ |movingAvg f b (t - d)| / γ (t - d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
      hb.comp (tendsto_atTop_add_const_right atTop (-d) tendsto_id)
  have hratio : ∀ᶠ t in atTop, γ (t - d) / γ t < 2 :=
    eventually_lt_of_limsup_lt ((hγ_lim d hd).2.trans_lt (by norm_num)) (hγ_lim d hd).1
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    div_nonneg (abs_nonneg _) (hγ_pos t ht).le) ?_
    (by simpa only [mul_zero, add_zero] using ha.add (hshift.const_mul 2))
  filter_upwards [eventually_ge_atTop d, hle, hratio] with t ht hbd hr
  have ht0 : 0 ≤ t := hd.trans ht
  have hsub0 : 0 ≤ t - d := sub_nonneg.mpr ht
  calc |movingAvg f θ t| / γ t
    _ ≤ (|movingAvg f a t| + |movingAvg f b (t - d)|) / γ t :=
        div_le_div_of_nonneg_right hbd (hγ_pos t ht0).le
    _ = |movingAvg f a t| / γ t + (γ (t - d) / γ t) * (|movingAvg f b (t - d)| / γ (t - d)) := by
        rw [add_div]; congr 1; field_simp [(hγ_pos t ht0).ne', (hγ_pos (t - d) hsub0).ne']
    _ ≤ |movingAvg f a t| / γ t + 2 * (|movingAvg f b (t - d)| / γ (t - d)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.le
          (div_nonneg (abs_nonneg _) (hγ_pos (t - d) hsub0).le))

private lemma volume_limsup_zero_eq_zero {f γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hγ_lim : ∀ ϑ ≥ 0,
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ γ (t - ϑ) / γ t) ∧
      Filter.limsup (fun t ↦ γ (t - ϑ) / γ t) atTop ≤ 1)
    {Δ θ' K : ℝ} (hΔ : 0 < Δ) (hθ' : θ' ∈ Ioc 0 Δ)
    (hθ'_pos : 0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop)
    (hbd : ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) :
    volume {θ ∈ Icc 0 Δ |
      Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0 := by
  let Z : Set ℝ := {θ ∈ Icc 0 Δ |
    Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0}
  by_contra hZ_ne
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume Z
      (measurableSet_limsup_zero hf hγ_pos hΔ hbd) (pos_iff_ne_zero.mpr hZ_ne)
      (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono fun _ h ↦ h.1)))
  let η : ℝ := r / 2
  have hη : 0 < η := half_pos hr
  have hlim_of : ∀ θ ∈ Z, Tendsto (fun t ↦ |movingAvg f θ t| / γ t) atTop (𝓝 0) := fun θ hθZ ↦
    tendsto_abs_movingAvg_div_zero_of_limsup_eq_zero hγ_pos (isBoundedUnder_movingAvg_div hγ_pos
      (hbd θ hθZ.1)) (by rw [← limsup_abs_integral_sub_div_eq_movingAvg]; exact hθZ.2)
  have hsmall : ∀ ϑ ∈ Icc 0 η, Tendsto (fun t ↦ |movingAvg f ϑ t| / γ t) atTop (𝓝 0) := by
    intro ϑ hϑ
    rcases hϑ.1.eq_or_lt with rfl | hϑ_pos
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        simp [movingAvg_zero f ht])
    · obtain ⟨θ₂, hθ₂, θ₁, hθ₁, hsub⟩ := Set.mem_sub.mp (hr_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hϑ_pos]
        exact hϑ.2.trans_lt (half_lt_self hr)))
      refine tendsto_abs_movingAvg_div_comb hγ_pos hγ_lim hϑ.1 ?_ (hlim_of θ₂ hθ₂) (hlim_of θ₁ hθ₁)
      filter_upwards [eventually_ge_atTop θ₂] with t ht
      have hadd := movingAvg_add hf hϑ.1 hθ₁.1.1 (by linarith : ϑ + θ₁ ≤ t)
      rw [show ϑ + θ₁ = θ₂ by linarith] at hadd
      rw [show movingAvg f ϑ t = movingAvg f θ₂ t - movingAvg f θ₁ (t - ϑ) by linarith]
      exact abs_sub _ _
  have hind : ∀ n : ℕ, ∀ θ ∈ Icc 0 ((n : ℝ) * η),
      Tendsto (fun t ↦ |movingAvg f θ t| / γ t) atTop (𝓝 0) := fun n ↦ by
    induction n with
    | zero =>
      intro θ hθ; rw [Nat.cast_zero, zero_mul] at hθ
      exact (le_antisymm hθ.2 hθ.1) ▸ hsmall 0 ⟨le_rfl, hη.le⟩
    | succ n ih =>
      intro θ hθ
      rcases le_or_gt θ ((n : ℝ) * η) with hle | hgt
      · exact ih θ ⟨hθ.1, hle⟩
      · have hrem : θ - (n : ℝ) * η ∈ Icc 0 η := by
          have hstep : ((n + 1 : ℕ) : ℝ) * η = (n : ℝ) * η + η := by push_cast; ring
          exact ⟨sub_nonneg.mpr hgt.le, by linarith [hθ.2]⟩
        refine tendsto_abs_movingAvg_div_comb hγ_pos hγ_lim (mul_nonneg (Nat.cast_nonneg n) hη.le)
          ?_ (ih ((n : ℝ) * η) ⟨mul_nonneg (Nat.cast_nonneg n) hη.le, le_rfl⟩)
          (hsmall (θ - (n : ℝ) * η) hrem)
        filter_upwards [eventually_ge_atTop θ] with t ht
        have hadd := movingAvg_add hf (mul_nonneg (Nat.cast_nonneg n) hη.le) hrem.1
          (by linarith : (n : ℝ) * η + (θ - (n : ℝ) * η) ≤ t)
        rw [show (n : ℝ) * η + (θ - (n : ℝ) * η) = θ by ring] at hadd
        rw [hadd]; exact abs_add_le _ _
  obtain ⟨n, hn⟩ := exists_nat_ge (Δ / η)
  have hθ'_lim := hind n θ' ⟨hθ'.1.le, hθ'.2.trans ((div_le_iff₀ hη).mp hn)⟩
  have hzero : Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop = 0 := by
    rw [limsup_abs_integral_sub_div_eq_movingAvg]; exact hθ'_lim.limsup_eq
  linarith

private lemma exact_nullset_tfae_of_exact {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hγ_lim : ∀ ϑ ≥ 0,
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ γ (t - ϑ) / γ t) ∧
      Filter.limsup (fun t ↦ γ (t - ϑ) / γ t) atTop ≤ 1)
    (hA_iff_D : (∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
      0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
      ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t))
    (hB_iff_D : (∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
      0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
      ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t)) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0,
         (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
         volume {θ ∈ Icc 0 Δ |
           Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0,
       HasExactLimsup (fun t ↦ |y t| / γ t)] := by
  refine List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun hA ↦ hB_iff_D.mpr (hA_iff_D.mp hA),
      List.isChain_cons_cons.mpr ⟨fun hB Δ hΔ ↦ ?_,
      List.isChain_cons_cons.mpr ⟨fun hC ↦ hB_iff_D.mp fun Δ hΔ ↦ ?_, .singleton _⟩⟩⟩)
    hA_iff_D.mpr
  · obtain ⟨θ', hθ', K, hK, hpos, hbd⟩ := hB Δ hΔ
    have hθ'_pos := pos_of_pos_limsup_abs_movingAvg_div hθ'.1
      (by rwa [← limsup_abs_integral_sub_div_eq_movingAvg])
    exact ⟨⟨K, hK, hbd⟩, volume_limsup_zero_eq_zero hf hγ_pos hγ_lim hΔ ⟨hθ'_pos, hθ'.2⟩ hpos hbd⟩
  · obtain ⟨⟨K, hK, hbd⟩, hvol⟩ := hC Δ hΔ
    obtain ⟨θ', hθ'_mem, hθ'_not⟩ := not_subset.mp fun hsub ↦ by
      have hle : volume (Icc (0 : ℝ) Δ) ≤ 0 := hvol ▸ measure_mono hsub
      rw [Real.volume_Icc, sub_zero] at hle; exact (ENNReal.ofReal_pos.mpr hΔ).not_ge hle
    have hne0 : Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ≠ 0 := by
      simpa only [mem_sep_iff, hθ'_mem, true_and] using hθ'_not
    have hnn : 0 ≤ Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop := by
      rw [limsup_abs_integral_sub_div_eq_movingAvg]
      exact le_limsup_of_frequently_le ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        div_nonneg (abs_nonneg _) (hγ_pos t ht).le).frequently
        (isBoundedUnder_movingAvg_div hγ_pos (hbd θ' hθ'_mem))
    exact ⟨θ', hθ'_mem, K, hK, lt_of_le_of_ne hnn hne0.symm, hbd⟩

/-! ### 2. Null-Set Characterisations (`lemma.fthetaymonotoneexactbettercondition` & §2) -/

private lemma nondec_limsup_div_sub_le_one {γ : ℝ → ℝ} (hγ : IsNondecWeight γ)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ γ (t - ϑ) / γ t) ∧
      Filter.limsup (fun t ↦ γ (t - ϑ) / γ t) atTop ≤ 1 := by
  have hle1 : ∀ᶠ t in atTop, γ (t - ϑ) / γ t ≤ 1 := (eventually_ge_atTop ϑ).mono fun t ht ↦
    (div_le_one (hγ.pos (hϑ.trans ht))).mpr
      (hγ.mono (sub_nonneg.mpr ht) (hϑ.trans ht) (sub_le_self t hϑ))
  have hnn : ∀ᶠ t in atTop, 0 ≤ γ (t - ϑ) / γ t := (eventually_ge_atTop ϑ).mono fun t ht ↦
    div_nonneg (hγ.pos (sub_nonneg.mpr ht)).le (hγ.pos (hϑ.trans ht)).le
  exact ⟨⟨1, hle1⟩, Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_nonneg hnn) hle1⟩

/-- Null-set exact $\limsup \in (0, \infty)$ characterisation for positive non-decreasing
weights $\gamma$. -/
theorem fthetay_monotone_exact_nullset {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0,
         (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
         volume {θ ∈ Icc 0 Δ |
           Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0,
       HasExactLimsup (fun t ↦ |y t| / γ t)] :=
  exact_nullset_tfae_of_exact hf (fun _ ht ↦ hγ.pos ht)
    (fun _ hϑ ↦ nondec_limsup_div_sub_le_one hγ hϑ)
    (fthetay_monotone_exact_iff hf hy hγ)
    (fthetay_monotone_exact_forall_Icc_iff hf hy hγ)

/-- Equivalence between the null-set lag condition and exact $\limsup \in (0, \infty)$ for
non-decreasing weights. -/
lemma fthetay_monotone_exact_nullset_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∀ Δ > 0,
      (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
      volume {θ ∈ Icc 0 Δ |
        Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (fthetay_monotone_exact_nullset hf hy hγ).out 3 4

/-- Null-set exact $\limsup \in (0, \infty)$ characterisation for finite-lag subexponential
weights $\gamma$. -/
theorem fthetay_subexponential_exact_nullset {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0,
         (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
         volume {θ ∈ Icc 0 Δ |
           Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0,
       HasExactLimsup (fun t ↦ |y t| / γ t)] :=
  exact_nullset_tfae_of_exact hf (fun _ ht ↦ hγ.pos ht)
    (fun _ hϑ ↦ ⟨(hγ.tendsto_div_sub_nonneg hϑ).isBoundedUnder_le,
      hγ.limsup_div_sub_le_one hϑ⟩)
    (fthetay_subexponential_exact_iff hf hy hγ)
    (fthetay_subexponential_exact_forall_Icc_iff hf hy hγ)

/-- Equivalence between the null-set lag condition and exact $\limsup \in (0, \infty)$ for
finite-lag subexponential weights. -/
lemma fthetay_subexponential_exact_nullset_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∀ Δ > 0,
      (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
      volume {θ ∈ Icc 0 Δ |
        Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (fthetay_subexponential_exact_nullset hf hy hγ).out 3 4

private lemma hasExactLimsup_iff_of_tendsto_abs_sub {u v : ℝ → ℝ}
    (hu_nn : ∀ᶠ t in atTop, 0 ≤ u t) (hv_nn : ∀ᶠ t in atTop, 0 ≤ v t)
    (hdiff : Tendsto (fun t ↦ |u t - v t|) atTop (𝓝 0)) :
    HasExactLimsup u ↔ HasExactLimsup v := by
  have h1 : Filter.IsBoundedUnder (· ≤ ·) atTop u ↔
      Filter.IsBoundedUnder (· ≤ ·) atTop v := by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hdiff 1 one_pos
    have hev : ∀ᶠ t in atTop, |u t - v t| < 1 := (eventually_ge_atTop T).mono fun t ht ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_abs] using hT t ht
    have hbd : ∀ {p q : ℝ → ℝ}, (∀ᶠ t in atTop, |p t - q t| < 1) →
        Filter.IsBoundedUnder (· ≤ ·) atTop p → Filter.IsBoundedUnder (· ≤ ·) atTop q := by
      rintro p q hpq ⟨M, hM⟩
      refine ⟨M + 1, eventually_map.mpr
        (((eventually_map.mp hM).and hpq).mono fun t ⟨hm, hd⟩ ↦ ?_)⟩
      dsimp only at hm ⊢; linarith [(abs_lt.mp hd).1]
    exact ⟨hbd hev, hbd (hev.mono fun _ h ↦ by rwa [abs_sub_comm])⟩
  have hlimsup_le : ∀ {p q : ℝ → ℝ},
      (∀ᶠ t in atTop, 0 ≤ p t) → Filter.IsBoundedUnder (· ≤ ·) atTop q →
      Tendsto (fun t ↦ |p t - q t|) atTop (𝓝 0) →
      Filter.limsup p atTop ≤ Filter.limsup q atTop := by
    intro p q hp_nn hq_bdd hpq
    by_contra! hlt
    let ε : ℝ := (Filter.limsup p atTop - Filter.limsup q atTop) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hq_ev := eventually_lt_of_limsup_lt
      (show Filter.limsup q atTop < Filter.limsup q atTop + ε by linarith) hq_bdd
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hpq ε hε
    have hpq_ev : ∀ᶠ t in atTop, |p t - q t| < ε := (eventually_ge_atTop T).mono fun t ht ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_abs] using hT t ht
    have hp_ev : ∀ᶠ t in atTop, p t ≤ Filter.limsup q atTop + 2 * ε :=
      (hq_ev.and hpq_ev).mono fun _ ⟨hq, hd⟩ ↦ by linarith [(abs_lt.mp hd).2]
    have hle := Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_nonneg hp_nn) hp_ev
    dsimp only [ε] at hle; linarith
  have hdiff' : Tendsto (fun t ↦ |v t - u t|) atTop (𝓝 0) :=
    hdiff.congr fun t ↦ abs_sub_comm _ _
  refine ⟨fun hu ↦ ⟨h1.mp hu.1, ?_⟩, fun hv ↦ ⟨h1.mpr hv.1, ?_⟩⟩
  · exact (le_antisymm (hlimsup_le hu_nn (h1.mp hu.1) hdiff)
      (hlimsup_le hv_nn hu.1 hdiff')) ▸ hu.2
  · exact (le_antisymm (hlimsup_le hu_nn hv.1 hdiff)
      (hlimsup_le hv_nn (h1.mpr hv.1) hdiff')).symm ▸ hv.2

/-- Null-set exact $\limsup \in (0, \infty)$ characterisation for general solutions
`IsScalarSol 1 f y` (without assuming $y(0) = 0$) with positive non-decreasing weights $\gamma$. -/
theorem intro_fthetay_monotone_exact_nullset {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarSol 1 f y) (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0,
         (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
         volume {θ ∈ Icc 0 Δ |
           Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0,
       HasExactLimsup (fun t ↦ |y t| / γ t)] := by
  obtain ⟨y₀, hy₀_0, hy₀_sol, hy₀_voc⟩ :=
    IsScalarSol.exists_eq_variationOfConstants (α := 1) hf 0
  have hy₀ : IsScalarUnitSol f y₀ := ⟨hy₀_0, hy₀_sol⟩
  have hdiff_lim : Tendsto (fun t ↦ abs (|y t| / γ t - |y₀ t| / γ t)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (|y 0| / γ 0))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hvoc := hy.eq_variationOfConstants ht
    have hvoc0 := hy₀_voc t ht
    simp only [neg_one_mul] at hvoc hvoc0
    have h1 : abs (|y t| - |y₀ t|) ≤ |Real.exp (-t) * y 0| := by
      rw [← show y t - y₀ t = Real.exp (-t) * y 0 by rw [hvoc, hvoc0]; ring]
      exact abs_abs_sub_abs_le_abs_sub _ _
    have hγt : 0 < γ t := hγ.pos ht
    calc abs (|y t| / γ t - |y₀ t| / γ t)
      _ = abs (|y t| - |y₀ t|) / γ t := by rw [← sub_div, abs_div, abs_of_pos hγt]
      _ ≤ |Real.exp (-t) * y 0| / γ t := div_le_div_of_nonneg_right h1 hγt.le
      _ = (|y 0| / γ t) * Real.exp (-t) := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring
      _ ≤ (|y 0| / γ 0) * Real.exp (-t) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (abs_nonneg _) hγ.pos_zero (hγ.zero_le ht))
          (Real.exp_pos _).le
  have hex_iff := hasExactLimsup_iff_of_tendsto_abs_sub
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (abs_nonneg _) (hγ.pos ht).le)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (abs_nonneg _) (hγ.pos ht).le)
    hdiff_lim
  have hAD := (fthetay_monotone_exact_iff hf hy₀ hγ).trans hex_iff.symm
  have hBD := (fthetay_monotone_exact_forall_iff hf hy₀ hγ).trans hex_iff.symm
  have hCD := (fthetay_monotone_exact_nullset_iff hf hy₀ hγ).trans hex_iff.symm
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun hA ↦ hBD.mpr (hAD.mp hA),
      List.isChain_cons_cons.mpr ⟨fun hB ↦ hCD.mpr (hBD.mp hB),
      List.isChain_cons_cons.mpr ⟨hCD.mp, .singleton _⟩⟩⟩) hAD.mpr

/-- Equivalence between the null-set lag condition and exact $\limsup \in (0, \infty)$ for
general solutions `IsScalarSol 1 f y`. -/
lemma intro_fthetay_monotone_exact_nullset_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarSol 1 f y) (hγ : IsNondecWeight γ) :
    (∀ Δ > 0,
      (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
      volume {θ ∈ Icc 0 Δ |
        Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop = 0} = 0) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (intro_fthetay_monotone_exact_nullset hf hy hγ).out 3 4

/-! ### 3. Exponential-Growth Empty Zero Set and Counterexample -/

/-- Counterexample showing that universal positivity of
$\limsup_{t \to \infty} |\int_{t-\theta}^t f(s)\,ds| / \gamma(t)$ on the closed interval
$[0, \Delta]$ fails at $\theta = 0$ even for $\gamma(t) = e^t$, $f(t) = 2 e^t$,
$y(t) = e^t - e^{-t}$. -/
theorem z_is_empty_literal_Icc_counterexample :
    ∃ (f y γ : ℝ → ℝ),
      ContinuousOn f (Ici 0) ∧
      IsScalarUnitSol f y ∧
      IsNondecWeight γ ∧
      ContinuousOn γ (Ici 0) ∧
      (∀ t ≥ 0, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) ∧
      HasExactLimsup (fun t ↦ |y t| / γ t) ∧
      ∀ Δ > 0, ¬ (∀ θ ∈ Icc 0 Δ,
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop) := by
  let f : ℝ → ℝ := fun t ↦ 2 * Real.exp t
  let y : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t)
  let γ : ℝ → ℝ := fun t ↦ Real.exp t
  have hf : ContinuousOn f (Ici 0) := (continuous_const.mul Real.continuous_exp).continuousOn
  have hy : IsScalarUnitSol f y := by
    refine ⟨by simp [y], ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t _ ↦ ?_)
      fun T hT ↦ intervalIntegrable_of_continuousOn_Ici hf le_rfl hT.le⟩
    refine ((Real.hasDerivAt_exp t).sub
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).congr_deriv ?_
    dsimp only [y, f]; simp only [neg_apply, ContinuousLinearMap.id_apply, one_smul]; ring
  have hγ : IsNondecWeight γ := by
    simpa only [one_mul] using isNondecWeight_exp_of_nonneg (a := 1) zero_le_one
  have hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
    have heq : (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) = fun _ ↦ (1 : EReal) := by
      ext t; dsimp only [γ]
      rw [(Real.hasDerivAt_exp t).deriv, div_self (Real.exp_pos t).ne', EReal.coe_one]
    rw [heq]; exact tendsto_const_nhds
  have hy_ex : HasExactLimsup (fun t ↦ |y t| / γ t) := by
    have heq : (fun t ↦ |y t| / γ t) =ᶠ[atTop] fun t ↦ 1 - Real.exp (-2 * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hnn : 0 ≤ y t := by
        have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
        have := Real.one_le_exp ht; dsimp only [y]; linarith
      rw [abs_of_nonneg hnn, show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by
        rw [← Real.exp_add]; congr 1; ring]
      dsimp only [y, γ]; rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']
    have hlim : Tendsto (fun t ↦ |y t| / γ t) atTop (𝓝 1) := by
      have hlim0 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub (by
          simpa only [Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)))
      rw [sub_zero] at hlim0
      exact Tendsto.congr' heq.symm hlim0
    exact ⟨hlim.isBoundedUnder_le, by rw [hlim.limsup_eq]; exact one_pos⟩
  refine ⟨f, y, γ, hf, hy, hγ, Real.continuous_exp.continuousOn,
    fun _ _ ↦ Real.differentiableAt_exp, hβ_lim, hy_ex, fun Δ hΔ h ↦ ?_⟩
  have h0 := h 0 ⟨le_rfl, hΔ.le⟩
  rw [show (fun t ↦ |∫ s in (t - 0)..t, f s| / γ t) = fun _ ↦ (0 : ℝ) by ext t; simp,
    Filter.limsup_const] at h0
  exact lt_irrefl 0 h0

private lemma tendsto_integral_exp_sub_div_nondec {g γ : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hγ : IsNondecWeight γ)
    (hg : Tendsto (fun t ↦ g t / γ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s) / γ t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  let T : ℝ := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  let C₀ : ℝ := ∫ s in (0 : ℝ)..T, Real.exp s * g s
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun t ↦ Real.exp (-t) * (|C₀| / γ 0))
    atTop (𝓝 0) from by simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (|C₀| / γ 0))
    (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := hT0.trans htT
  have hγt : 0 < γ t := hγ.pos ht0
  have hce : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg)
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * g s) volume 0 t :=
    ((hce.continuousOn.mul hg_cont).mono fun _ (h : _ ∈ uIcc 0 t) ↦
      (uIcc_of_le ht0 ▸ h).1).intervalIntegrable
  have h1 := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hT0 htT))
  have h2 := hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hT0 htT) right_mem_uIcc)
  have hsplit : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * g s =
      Real.exp (-t) * C₀ + ∫ s in T..t, Real.exp (-(t - s)) * g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; congr 1
    simp_rw [show ∀ s, Real.exp (-(t - s)) * g s = Real.exp (-t) * (Real.exp s * g s) from
      fun s ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring,
      intervalIntegral.integral_const_mul]; rfl
  have hhead_lt : |Real.exp (-t) * C₀| / γ t < ε / 2 := by
    have h0 := hT₁ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (abs_nonneg _) hγ.pos_zero.le))] at h0
    have hle : |Real.exp (-t) * C₀| / γ t ≤ Real.exp (-t) * (|C₀| / γ 0) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _)
        hγ.pos_zero (hγ.zero_le ht0)) (Real.exp_pos _).le
    exact hle.trans_lt h0
  have htail_le : |∫ s in T..t, Real.exp (-(t - s)) * g s| / γ t ≤ ε / 2 := by
    have hbound := (intervalIntegral.abs_integral_le_integral_abs htT).trans
      (intervalIntegral.integral_mono_on htT h2.abs
        ((hce.intervalIntegrable T t).const_mul ((ε / 2) * γ t)) fun s hs ↦ by
          have hs0 : 0 ≤ s := hT0.trans hs.1
          have hgs := hT₀ s ((le_max_left T₀ 0).trans hs.1)
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hγ.pos hs0),
            div_lt_iff₀ (hγ.pos hs0)] at hgs
          rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ((ε / 2) * γ t)]
          exact (mul_le_mul_of_nonneg_left hgs.le (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hγ.mono hs0 ht0 hs.2) (by positivity)) (Real.exp_pos _).le))
    rw [intervalIntegral.integral_const_mul] at hbound
    have hint_le : ∫ s in T..t, Real.exp (-(t - s)) ≤ 1 := by
      have hd : ∀ s ∈ uIcc T t,
          HasDerivAt (fun r ↦ Real.exp (-(t - r))) (Real.exp (-(t - s))) s := fun s _ ↦
        ((((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).fun_neg).congr_deriv
          (by ring)).exp.congr_deriv (mul_one _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hce.intervalIntegrable T t)]
      simp only [sub_self, neg_zero, Real.exp_zero]; linarith [Real.exp_pos (-(t - T))]
    exact (div_le_iff₀ hγt).mpr (hbound.trans (mul_le_of_le_one_right (by positivity) hint_le))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hγt, hsplit]
  exact ((div_le_div_of_nonneg_right (abs_add_le _ _) hγt.le).trans_eq (add_div _ _ _)).trans_lt
    (by linarith [hhead_lt, htail_le])

private lemma movingAvg_isScalarUnitSol {f y : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsScalarUnitSol (fun t ↦ movingAvg f θ t) (fun t ↦ movingAvg y θ t) := by
  have hzero0 : movingAvg y θ 0 = 0 := by
    rw [movingAvg_eq_zero_left y hθ, intervalIntegral.integral_same]
  refine ⟨hzero0, ?_⟩
  rw [isScalarSol_def, ODE.isLinearCaratheodorySolFrom_iff]
  refine ⟨continuousOn_movingAvg_right hy.2.continuousOn hθ, fun T hT ↦
    ⟨intervalIntegrable_of_continuousOn_Ici (continuousOn_movingAvg_right hf hθ) le_rfl hT.le,
      fun t ht ↦ ?_⟩⟩
  have ht0 : 0 ≤ t := ht.1
  rw [hzero0, zero_add]
  refine Eq.trans (b := ∫ s in (0 : ℝ)..t, (y s - y (max (s - θ) 0))) ?_
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  · have hy_cont : ContinuousOn y (Ici 0) := hy.2.continuousOn
    have hmax_cont : ContinuousOn (fun s ↦ y (max (s - θ) 0)) (Ici 0) :=
      hy_cont.comp ((continuous_id.sub continuous_const).max continuous_const).continuousOn
        fun _ _ ↦ le_max_right _ _
    rw [intervalIntegral.integral_sub (intervalIntegrable_of_continuousOn_Ici hy_cont le_rfl ht0)
      (intervalIntegrable_of_continuousOn_Ici hmax_cont le_rfl ht0)]
    rcases le_total t θ with htθ | hθt
    · have hz : ∫ s in (0 : ℝ)..t, y (max (s - θ) 0) = 0 :=
        (intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht0] at hs
          rw [max_eq_right (sub_nonpos.mpr (hs.2.trans htθ)), hy.1]).trans
          intervalIntegral.integral_zero
      rw [movingAvg_eq_zero_left y htθ, hz, sub_zero]
    · have h0θ : ∫ s in (0 : ℝ)..θ, y (max (s - θ) 0) = 0 :=
        (intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hθ] at hs; rw [max_eq_right (sub_nonpos.mpr hs.2), hy.1]).trans
          intervalIntegral.integral_zero
      have hθt' : ∫ s in θ..t, y (max (s - θ) 0) = ∫ u in (0 : ℝ)..(t - θ), y u := by
        calc ∫ s in θ..t, y (max (s - θ) 0)
          _ = ∫ s in θ..t, y (s - θ) := intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le hθt] at hs; rw [max_eq_left (sub_nonneg.mpr hs.1)]
          _ = ∫ u in (0 : ℝ)..(t - θ), y u := by
              rw [intervalIntegral.integral_comp_sub_right y θ, sub_self]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_Ici hmax_cont le_rfl hθ)
        (intervalIntegrable_of_continuousOn_Ici hmax_cont hθ ht0)
      have hsp_y := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_Ici hy_cont le_rfl (sub_nonneg.mpr hθt))
        (intervalIntegrable_of_continuousOn_Ici hy_cont (sub_nonneg.mpr hθt) ht0)
      rw [movingAvg_eq_sub y hθt]; linarith
  · rw [uIcc_of_le ht0] at hs
    have havg := hy.movingAvg_eq hθ hs.1
    rw [movingAvg_def]; simp only [one_smul, neg_apply, ContinuousLinearMap.id_apply]; linarith

private lemma le_mul_exp_neg_of_deriv_div_ge {γ : ℝ → ℝ} {T₁ a s₁ s₂ : ℝ}
    (hγ : ∀ s ≥ T₁, DifferentiableAt ℝ γ s ∧ 0 < γ s ∧ a ≤ deriv γ s / γ s)
    (hs₁ : T₁ ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    γ s₁ ≤ γ s₂ * Real.exp (-a * (s₂ - s₁)) := by
  let φ : ℝ → ℝ := fun s ↦ Real.log (γ s) - a * s
  have hderiv : ∀ s ∈ Ici T₁, HasDerivAt φ (deriv γ s / γ s - a) s := fun s hs ↦ by
    obtain ⟨hd, hpos, _⟩ := hγ s hs
    exact ((hd.hasDerivAt.log hpos.ne').sub ((hasDerivAt_id s).const_mul a)).congr_deriv (by simp)
  have hmono : MonotoneOn φ (Ici T₁) := monotoneOn_of_deriv_nonneg (convex_Ici T₁)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by
      rw [(hderiv s (interior_subset hs)).deriv]
      exact sub_nonneg.mpr (hγ s (interior_subset hs)).2.2
  have hle := hmono hs₁ (hs₁.trans hs₁₂) hs₁₂
  have hpos₁ : 0 < γ s₁ := (hγ s₁ hs₁).2.1
  have hpos₂ : 0 < γ s₂ := (hγ s₂ (hs₁.trans hs₁₂)).2.1
  refine (Real.log_le_log_iff hpos₁ (mul_pos hpos₂ (Real.exp_pos _))).mp ?_
  rw [Real.log_mul hpos₂.ne' (Real.exp_pos _).ne', Real.log_exp]; dsimp only [φ] at hle; linarith

private lemma eventually_deriv_div_ge_of_tendsto {γ : ℝ → ℝ} (hγ : IsNondecWeight γ)
    {β : EReal} {a : ℝ} (haβ : (a : EReal) < β)
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β)) (ha : 0 < a) :
    ∃ T₁ ≥ 0, ∀ s ≥ T₁, DifferentiableAt ℝ γ s ∧ 0 < γ s ∧ a ≤ deriv γ s / γ s := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hβ_lim.eventually (Ioi_mem_nhds haβ))
  refine ⟨max T₀ 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have hlt : a < deriv γ s / γ s :=
    EReal.coe_lt_coe_iff.mp (hT₀ s ((le_max_left T₀ 0).trans hs))
  have hd : DifferentiableAt ℝ γ s := by
    by_contra hnd; rw [deriv_zero_of_not_differentiableAt hnd, zero_div] at hlt; linarith
  exact ⟨hd, hγ.pos ((le_max_right T₀ 0).trans hs), hlt.le⟩

private lemma tendsto_zero_of_exp_growth_of_limsup_zero {f y γ : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ)
    {β : EReal} (hβ_pos : 0 < β)
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β))
    (hyO : y =O[atTop] γ) {θ : ℝ} (hθ : 0 < θ)
    (hθ_lim : Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ |y t| / γ t) atTop (𝓝 0) := by
  let J : ℝ → ℝ := fun t ↦ movingAvg y θ t
  have hJ := movingAvg_isScalarUnitSol hf hy hθ.le
  have hJ_lim : Tendsto (fun t ↦ J t / γ t) atTop (𝓝 0) :=
    (tendsto_integral_exp_sub_div_nondec (continuousOn_movingAvg_right hf hθ.le) hγ
      hθ_lim).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [J]; rw [← hJ.eq_variationOfConstants ht])
  have hdiff0 : Tendsto (fun t ↦ movingAvg f θ t / γ t - J t / γ t) atTop (𝓝 0) := by
    simpa only [sub_zero] using hθ_lim.sub hJ_lim
  have hdiff : Tendsto (fun t ↦ (y t - y (t - θ)) / γ t) atTop (𝓝 0) :=
    hdiff0.congr' ((eventually_ge_atTop θ).mono fun t ht ↦ by
      have heq := hy.movingAvg_eq hθ.le (hθ.le.trans ht)
      rw [max_eq_left (sub_nonneg.mpr ht), ← movingAvg_eq_sub y ht] at heq
      rw [← sub_div]; dsimp only [J]; exact congrArg (· / γ t) (by linarith))
  obtain ⟨C, _, hy_bd⟩ := (isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn hγ).mp hyO
  induction β using EReal.rec with
  | bot => exact absurd hβ_pos (not_lt.mpr bot_le)
  | top =>
    have hγ_ratio : Tendsto (fun t ↦ γ (t - θ) / γ t) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let c : ℝ := min ε 1 / 2
      have hc_pos : 0 < c := by positivity
      let M : ℝ := max 1 ((-Real.log c) / θ)
      have hM_exp : Real.exp (-M * θ) < ε :=
        ((Real.le_log_iff_exp_le hc_pos).mp (by
          linarith [(div_le_iff₀ hθ).mp (le_max_right 1 ((-Real.log c) / θ))])).trans_lt
          ((half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _))
      obtain ⟨T₁, hT₁_nn, hT₁⟩ := eventually_deriv_div_ge_of_tendsto hγ
        (EReal.coe_lt_top M) hβ_lim (lt_of_lt_of_le one_pos (le_max_left _ _))
      refine ⟨T₁ + θ, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := hT₁_nn.trans (by linarith)
      have hle := le_mul_exp_neg_of_deriv_div_ge hT₁ (by linarith : T₁ ≤ t - θ)
        (sub_le_self t hθ.le)
      rw [show t - (t - θ) = θ by ring, mul_comm] at hle
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
        (hγ.pos (hT₁_nn.trans (by linarith))).le (hγ.pos ht0).le)]
      exact ((div_le_iff₀ (hγ.pos ht0)).mpr hle).trans_lt hM_exp
    have hdiff_abs : Tendsto (fun t ↦ |y t - y (t - θ)| / γ t) atTop (𝓝 0) := by
      simpa only [abs_zero] using hdiff.abs.congr' ((eventually_ge_atTop (0 : ℝ)).mono
        fun t ht ↦ by rw [abs_div, abs_of_pos (hγ.pos ht)])
    refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      div_nonneg (abs_nonneg _) (hγ.pos ht).le) ?_
      (by simpa only [mul_zero, add_zero] using hdiff_abs.add (hγ_ratio.const_mul C))
    filter_upwards [eventually_ge_atTop θ] with t ht
    have ht0 : 0 ≤ t := hθ.le.trans ht
    calc |y t| / γ t
      _ ≤ (|y t - y (t - θ)| + |y (t - θ)|) / γ t := div_le_div_of_nonneg_right
          (by simpa only [sub_add_cancel] using abs_add_le (y t - y (t - θ)) (y (t - θ)))
          (hγ.pos ht0).le
      _ = |y t - y (t - θ)| / γ t + |y (t - θ)| / γ t := add_div _ _ _
      _ ≤ |y t - y (t - θ)| / γ t + C * (γ (t - θ) / γ t) := add_le_add le_rfl (by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
            (hy_bd (t - θ) (sub_nonneg.mpr ht)) (hγ.pos ht0).le)
  | coe μ =>
    have hμ : 0 < μ := EReal.coe_pos.mp hβ_pos
    let a : ℝ := μ / 2
    have ha : 0 < a := half_pos hμ
    obtain ⟨T₁, hT₁_nn, hT₁⟩ := eventually_deriv_div_ge_of_tendsto hγ
      (EReal.coe_lt_coe_iff.mpr (half_lt_self hμ)) hβ_lim ha
    have hγ_top : Tendsto γ atTop atTop := by
      have hexp : Tendsto (fun t ↦ Real.exp (a * (t - T₁))) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (((tendsto_atTop_add_const_right atTop (-T₁) tendsto_id).const_mul_atTop ha).congr
            fun t ↦ by dsimp only [Function.comp_def, id_eq]; ring)
      refine tendsto_atTop_mono' atTop ((eventually_ge_atTop T₁).mono fun t ht ↦ ?_)
        (hexp.const_mul_atTop (hγ.pos hT₁_nn))
      have hmul := mul_le_mul_of_nonneg_right (le_mul_exp_neg_of_deriv_div_ge hT₁ le_rfl ht)
        (Real.exp_pos (a * (t - T₁))).le
      rw [mul_assoc, ← Real.exp_add] at hmul; dsimp only [a] at hmul ⊢
      simpa only [neg_mul, neg_add_cancel, Real.exp_zero, mul_one] using hmul
    rw [Metric.tendsto_atTop]; intro δ₀ hδ₀
    let r : ℝ := Real.exp (-a * θ)
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    let ε : ℝ := δ₀ * (1 - r) / 4
    have hε : 0 < ε := by positivity
    obtain ⟨T₂', hT₂'⟩ := Metric.tendsto_atTop.mp hdiff ε hε
    let T : ℝ := max T₁ (max T₂' θ)
    let N : ℕ := Nat.ceil (T / θ)
    have hTN : T ≤ (N : ℝ) * θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
    let B_N : ℝ := ((N : ℝ) + 1) * θ
    have hBN_pos : 0 < B_N := by positivity
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr hBN_pos.le⟩ (hy.2.continuousOn.abs.mono Icc_subset_Ici_self)
    let M_N : ℝ := |y s_max|
    obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp
      (tendsto_const_nhds.div_atTop hγ_top : Tendsto (fun t ↦ M_N / γ t) atTop (𝓝 0))
      (δ₀ / 2) (half_pos hδ₀)
    refine ⟨max T₃ B_N, fun t ht ↦ ?_⟩
    have htBN : B_N ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 ≤ t := hBN_pos.le.trans htBN
    have hγt : 0 < γ t := hγ.pos ht0
    let n : ℕ := Nat.floor (t / θ)
    let t₀ : ℝ := t - (n : ℝ) * θ
    have ht₀_nn : 0 ≤ t₀ := by
      have := (le_div_iff₀ hθ).mp (Nat.floor_le (div_nonneg ht0 hθ.le)); dsimp only [t₀]; linarith
    have ht₀_lt : t₀ < θ := by
      have := (div_lt_iff₀ hθ).mp (Nat.lt_floor_add_one (t / θ)); dsimp only [t₀]; linarith
    have hN1_le_n : N + 1 ≤ n :=
      Nat.le_floor (by rw [Nat.cast_add, Nat.cast_one]; exact (le_div_iff₀ hθ).mpr htBN)
    let m : ℕ := n - N
    let h_seq : ℕ → ℝ := fun i ↦ y (t₀ + ((N + i : ℕ) : ℝ) * θ)
    have htele : y t - y (t₀ + (N : ℝ) * θ) =
        ∑ i ∈ Finset.range m, (h_seq (i + 1) - h_seq i) := by
      have h1 := Finset.sum_range_sub h_seq m
      have ht_eq : t₀ + ((N + m : ℕ) : ℝ) * θ = t := by
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le hN1_le_n)]; dsimp only [t₀]; ring
      dsimp only [h_seq] at h1; rw [ht_eq, add_zero] at h1; exact h1.symm
    have hy_split : |y t| ≤ M_N + ∑ i ∈ Finset.range m, |h_seq (i + 1) - h_seq i| := by
      have hinit : |y (t₀ + (N : ℝ) * θ)| ≤ M_N :=
        hs_max ⟨by positivity, by dsimp only [B_N]; linarith⟩
      rw [show y t = y (t₀ + (N : ℝ) * θ) + (y t - y (t₀ + (N : ℝ) * θ)) by ring, htele]
      exact (abs_add_le _ _).trans (add_le_add hinit (Finset.abs_sum_le_sum_abs _ _))
    have hsum_le : ∑ i ∈ Finset.range m, |h_seq (i + 1) - h_seq i| ≤
        ε * γ t * ∑ i ∈ Finset.range m, r ^ (m - 1 - i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      let s_i : ℝ := t₀ + ((N + (i + 1) : ℕ) : ℝ) * θ
      have hs_prev : s_i - θ = t₀ + ((N + i : ℕ) : ℝ) * θ := by dsimp only [s_i]; push_cast; ring
      have hs_ge_T : T ≤ s_i := hTN.trans (by
        have : (N : ℝ) * θ ≤ ((N + (i + 1) : ℕ) : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) hθ.le
        dsimp only [s_i]; linarith)
      have hdiff_i := hT₂' s_i (((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge_T)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hγ.pos (by positivity)),
        div_lt_iff₀ (hγ.pos (by positivity))] at hdiff_i
      have hni : N + (i + 1) ≤ n := by omega
      have hts_eq : t - s_i = ((m - 1 - i : ℕ) : ℝ) * θ := by
        rw [show m - 1 - i = n - (N + (i + 1)) by omega, Nat.cast_sub hni]
        dsimp only [s_i, t₀]; ring
      have hγ_le := le_mul_exp_neg_of_deriv_div_ge (s₂ := t) hT₁
        ((le_max_left _ _).trans hs_ge_T)
        (by have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hni) hθ.le
            dsimp only [s_i, t₀]; linarith)
      rw [hts_eq, show Real.exp (-a * (((m - 1 - i : ℕ) : ℝ) * θ)) = r ^ (m - 1 - i) by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring] at hγ_le
      calc |h_seq (i + 1) - h_seq i| = |y s_i - y (s_i - θ)| := by
            dsimp only [h_seq]; rw [← hs_prev]
        _ ≤ ε * γ s_i := hdiff_i.le
        _ ≤ ε * γ t * r ^ (m - 1 - i) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hγ_le hε.le
    have hgeom : ∑ i ∈ Finset.range m, r ^ (m - 1 - i) ≤ (1 - r)⁻¹ := by
      rw [Finset.sum_range_reflect (fun j ↦ r ^ j) m, geom_sum_eq hr_lt.ne,
        ← neg_sub 1 (r ^ m), ← neg_sub 1 r, neg_div_neg_eq, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-a * θ)).le m])
        h1r_pos.le
    have hMN_lt : M_N / γ t < δ₀ / 2 := by
      have h0 := hT₃ t ((le_max_left _ _).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hγt.le)] at h0
    have hdiv_le : |y t| / γ t ≤ M_N / γ t + ε * (1 - r)⁻¹ := by
      have hnum : |y t| ≤ M_N + ε * γ t * (1 - r)⁻¹ := hy_split.trans (add_le_add le_rfl
        (hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hε.le hγt.le))))
      calc |y t| / γ t
        _ ≤ (M_N + ε * γ t * (1 - r)⁻¹) / γ t := div_le_div_of_nonneg_right hnum hγt.le
        _ = M_N / γ t + ε * (1 - r)⁻¹ := by rw [add_div]; congr 1; field_simp [hγt.ne']
    have hε_eq : ε * (1 - r)⁻¹ = δ₀ / 4 := by dsimp only [ε]; field_simp [h1r_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hγt.le)]; linarith

/-- When $\gamma$ is positive and non-decreasing on $[0, \infty)$ with
$\lim_{t \to \infty} \gamma'(t) / \gamma(t) = \beta \in (0, \infty]$, exact rate behaviour
$\limsup_{t \to \infty} |y(t)| / \gamma(t) \in (0, \infty)$ is equivalent to moving-average
boundedness together with $\limsup_{t \to \infty} |\int_{t-\theta}^t f(s)\,ds| / \gamma(t) > 0$
for every positive lag $\theta \in (0, \Delta]$. -/
theorem fthetay_exp_growth_zero_set_empty {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) {β : EReal} (hβ_pos : 0 < β)
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β)) :
    List.TFAE
      [∃ Δ > 0, ∃ θ' ∈ Ioc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0, ∃ θ' ∈ Icc 0 Δ, ∃ K > 0,
         0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, f s| / γ t) atTop ∧
         ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t,
       ∀ Δ > 0,
         (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
         ∀ θ ∈ Ioc 0 Δ, 0 < Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop,
       HasExactLimsup (fun t ↦ |y t| / γ t)] := by
  refine List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun hA ↦ (fthetay_monotone_exact_forall_Icc_iff hf hy hγ).mpr
        ((fthetay_monotone_exact_iff hf hy hγ).mp hA),
      List.isChain_cons_cons.mpr ⟨fun hB Δ hΔ ↦ ?_,
      List.isChain_cons_cons.mpr ⟨fun hC ↦ (fthetay_monotone_exact_forall_Icc_iff hf hy hγ).mp
        fun Δ hΔ ↦ let ⟨⟨K, hK, hbd⟩, hpos⟩ := hC Δ hΔ
        ⟨Δ, ⟨hΔ.le, le_rfl⟩, K, hK, hpos Δ ⟨hΔ, le_rfl⟩, hbd⟩, .singleton _⟩⟩⟩)
    (fthetay_monotone_exact_iff hf hy hγ).mpr
  have hy_ex := (fthetay_monotone_exact_forall_Icc_iff hf hy hγ).mp hB
  obtain ⟨_, _, K₁, hK₁, _, hbd₁⟩ := hB 1 one_pos
  have hyO := (fthetay_monotone_of_pos_iff_isBigO hf hy hγ one_pos).mp ⟨K₁, hK₁, hbd₁⟩
  obtain ⟨K, hK, hbd⟩ := (fthetay_monotone_of_pos_iff_isBigO hf hy hγ hΔ).mpr hyO
  refine ⟨⟨K, hK, hbd⟩, fun θ hθ ↦ ?_⟩
  have hbdd_θ := isBoundedUnder_movingAvg_div (fun _ ht ↦ hγ.pos ht) (hbd θ ⟨hθ.1.le, hθ.2⟩)
  have hnn_θ : 0 ≤ Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop := by
    rw [limsup_abs_integral_sub_div_eq_movingAvg]
    exact le_limsup_of_frequently_le ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      div_nonneg (abs_nonneg _) (hγ.pos ht).le).frequently hbdd_θ
  by_contra! hle
  have hzero : Filter.limsup (fun t ↦ |movingAvg f θ t| / γ t) atTop = 0 := by
    rw [← limsup_abs_integral_sub_div_eq_movingAvg]; exact le_antisymm hle hnn_θ
  have hθ_lim : Tendsto (fun t ↦ movingAvg f θ t / γ t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine (tendsto_abs_movingAvg_div_zero_of_limsup_eq_zero (fun _ ht ↦ hγ.pos ht)
      hbdd_θ hzero).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only [Function.comp_apply]; rw [abs_div, abs_of_pos (hγ.pos ht)]
  exact not_tendsto_zero_of_pos_limsup hy_ex.2
    (tendsto_zero_of_exp_growth_of_limsup_zero hf hy hγ hβ_pos hβ_lim hyO hθ.1 hθ_lim)

/-- Equivalence between the positive-lag everywhere-positive condition `(C')` on $(0, \Delta]$
and exact $\limsup \in (0, \infty)$ under exponential or superexponential weight growth. -/
lemma fthetay_exp_growth_zero_set_empty_iff {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) {β : EReal} (hβ_pos : 0 < β)
    (hβ_lim : Tendsto (fun t ↦ ((deriv γ t / γ t : ℝ) : EReal)) atTop (𝓝 β)) :
    (∀ Δ > 0,
      (∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ K * γ t) ∧
      ∀ θ ∈ Ioc 0 Δ, 0 < Filter.limsup (fun t ↦ |∫ s in (t - θ)..t, f s| / γ t) atTop) ↔
      HasExactLimsup (fun t ↦ |y t| / γ t) :=
  (fthetay_exp_growth_zero_set_empty hf hy hγ hβ_pos hβ_lim).out 3 4

end Papers.arxiv_2410_16421
