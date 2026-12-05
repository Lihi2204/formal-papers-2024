module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Origin Slope Dichotomy for Singular First-Order ODEs

Proves under standard Lean axioms the origin slope dichotomy for singular first-order ODEs: if `z`
is continuous on `[0, b)`, `z(0) = 0`, `z(β) < 0` on `(0, b)`, and `ż(β) = -c - h(β) / z(β)` with
`h(β) / β² → K > 0` as `β → 0⁺`, then either `z(β) / β → 0` or `z(β) / β → -c` as `β → 0⁺`.

## Main declarations

* `Papers.«arxiv-2407.10218».tendsto_div_self_zero_or_neg_of_ode`: origin slope dichotomy for
  `ż(β) = -c - h(β) / z(β)`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`):
  Used in `l:beta'intau`, `p:sistw`, and `th-2` (citing Berti–Corli–Malaguti, Proposition 8.2,
  and Malaguti–Marcelli, Lemma 2.1).
-/

public section

namespace Papers.arxiv_2407_10218

open Filter Metric Set Topology

section OriginDichotomy

/-- Origin slope dichotomy for singular first-order ODEs: if `z` is continuous on `[0, b)`,
`z 0 = 0`, `z β < 0` on `(0, b)`, `HasDerivAt z (-c - h β / z β) β` on `(0, b)`, and
`h β / β ^ 2 → K > 0` as `β → 0⁺`, then `z β / β → 0` or `z β / β → -c` as `β → 0⁺`. -/
theorem tendsto_div_self_zero_or_neg_of_ode {c b K : ℝ} (hc : 0 < c) (hb : 0 < b) (hK : 0 < K)
    {z h : ℝ → ℝ} (hz_cont : ContinuousOn z (Ico 0 b)) (hz0 : z 0 = 0)
    (hz_neg : ∀ β ∈ Ioo 0 b, z β < 0)
    (hz_deriv : ∀ β ∈ Ioo 0 b, HasDerivAt z (-c - h β / z β) β)
    (hh_lim : Tendsto (fun β ↦ h β / β ^ 2) (𝓝[>] 0) (𝓝 K)) :
    Tendsto (fun β ↦ z β / β) (𝓝[>] 0) (𝓝 0) ∨
      Tendsto (fun β ↦ z β / β) (𝓝[>] 0) (𝓝 (-c)) := by
  have hh_pos_ev : ∀ᶠ β in 𝓝[>] 0, 0 < h β / β ^ 2 := hh_lim (Ioi_mem_nhds hK)
  obtain ⟨δ₀, hδ₀, hδ₀_mem⟩ := Metric.mem_nhdsWithin_iff.mp hh_pos_ev
  set b₀ : ℝ := min b δ₀
  have hb₀_pos : 0 < b₀ := lt_min hb hδ₀
  have hb₀_le : b₀ ≤ b := min_le_left _ _
  have hh_pos : ∀ β ∈ Ioo 0 b₀, 0 < h β := by
    intro β hβ
    have hmem : β ∈ ball (0 : ℝ) δ₀ ∩ Ioi 0 :=
      ⟨mem_ball_zero_iff.mpr (by
        rw [Real.norm_eq_abs, abs_of_pos hβ.1]; exact hβ.2.trans_le (min_le_right _ _)),
        hβ.1⟩
    have hdiv := hδ₀_mem hmem
    have hsq : 0 < β ^ 2 := sq_pos_of_pos hβ.1
    exact (div_pos_iff_of_pos_right hsq).mp hdiv
  let u : ℝ → ℝ := fun β ↦ -z β / β
  have hu_pos : ∀ β ∈ Ioo 0 b₀, 0 < u β := fun β hβ ↦
    div_pos (neg_pos.mpr (hz_neg β ⟨hβ.1, hβ.2.trans_le hb₀_le⟩)) hβ.1
  have hu_lt_c : ∀ β ∈ Ioo 0 b₀, u β < c := by
    intro β hβ
    have hsub : Icc 0 β ⊆ Ico 0 b := fun s hs ↦ ⟨hs.1, hs.2.trans_lt (hβ.2.trans_le hb₀_le)⟩
    have hderiv_Ioo : ∀ s ∈ Ioo 0 β, -c < -c - h s / z s := by
      intro s hs
      have hs0 : s ∈ Ioo 0 b₀ := ⟨hs.1, hs.2.trans hβ.2⟩
      have hterm : 0 < -(h s / z s) :=
        neg_pos.mpr (div_neg_of_pos_of_neg (hh_pos s hs0) (hz_neg s ⟨hs0.1, hs0.2.trans_le hb₀_le⟩))
      linarith
    obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope z (fun s ↦ -c - h s / z s) hβ.1
      (hz_cont.mono hsub) (fun s hs ↦ hz_deriv s ⟨hs.1, hs.2.trans (hβ.2.trans_le hb₀_le)⟩)
    have hslope : -c < (z β - z 0) / (β - 0) := by
      rw [← hMVT]
      exact hderiv_Ioo ξ hξ
    rw [hz0, sub_zero, sub_zero] at hslope
    have hneg_lt : -c * β < z β := by rwa [lt_div_iff₀ hβ.1] at hslope
    change -z β / β < c
    rw [div_lt_iff₀ hβ.1]
    linarith
  have hu_deriv : ∀ β ∈ Ioo 0 b₀,
      HasDerivAt u ((c - u β - (h β / β) / u β) / β) β := by
    intro β hβ
    have hzd := hz_deriv β ⟨hβ.1, hβ.2.trans_le hb₀_le⟩
    have hu_ne : u β ≠ 0 := (hu_pos β hβ).ne'
    have hz_ne : z β ≠ 0 := (hz_neg β ⟨hβ.1, hβ.2.trans_le hb₀_le⟩).ne
    have hβ_ne : β ≠ 0 := hβ.1.ne'
    have hd_raw := hzd.neg.div (hasDerivAt_id β) hβ_ne
    have hfn : (-z / id) = u := funext fun s ↦ rfl
    rw [hfn] at hd_raw
    refine hd_raw.congr_deriv ?_
    dsimp [u]
    field_simp [hu_ne, hz_ne, hβ_ne]
    ring
  have hh_div_zero : Tendsto (fun β ↦ h β / β) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hmul := hh_lim.mul hid
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ_ne : β ≠ 0 := (mem_Ioi.mp hβ).ne'
    field_simp
  have htrap : ∀ lam : ℝ, 0 < lam → lam < c →
      ∃ b₁ ∈ Ioo 0 b₀, ∀ β₀ ∈ Ioo 0 b₁, u β₀ ≤ lam → ∀ β ∈ Ioc 0 β₀, u β ≤ lam := by
    intro lam hlam0 hlamc
    have hbd : ∀ᶠ β in 𝓝[>] 0, h β / β < lam * (c - lam) / 2 :=
      hh_div_zero (Iio_mem_nhds (by positivity))
    obtain ⟨δ₁, hδ₁, hδ₁_mem⟩ := Metric.mem_nhdsWithin_iff.mp hbd
    refine ⟨min (b₀ / 2) δ₁, ⟨lt_min (half_pos hb₀_pos) hδ₁,
      (min_le_left _ _).trans_lt (half_lt_self hb₀_pos)⟩, fun β₀ hβ₀ huβ₀ β hβ ↦ ?_⟩
    by_contra! hgt
    have hu_cont : ContinuousOn u (Icc β β₀) := by
      refine ContinuousOn.div (ContinuousOn.neg ?_) continuousOn_id fun s hs ↦
        (hβ.1.trans_le hs.1).ne'
      exact hz_cont.mono fun s hs ↦ ⟨(hβ.1.trans_le hs.1).le,
        (hs.2.trans_lt hβ₀.2).trans_le
          (((min_le_left _ _).trans (half_le_self hb₀_pos.le)).trans hb₀_le)⟩
    let S : Set ℝ := Icc β β₀ ∩ u ⁻¹' Iic lam
    have hS_closed : IsClosed S :=
      hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨β₀, ⟨hβ.2, le_rfl⟩, huβ₀⟩
    have hS_bdd : BddBelow S := ⟨β, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_gt : β < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun heq ↦ by
      have : u β ≤ lam := heq ▸ hs₀_mem.2
      linarith
    have hs₀_eq : u s₀ = lam := by
      refine le_antisymm hs₀_mem.2 ?_
      by_contra! hlt
      obtain ⟨δ₂, hδ₂, hball⟩ := Metric.continuousOn_iff.mp hu_cont s₀ hs₀_mem.1
        (lam - u s₀) (sub_pos.mpr hlt)
      set s₁ : ℝ := max β (s₀ - δ₂ / 2)
      have hs₁_lt : s₁ < s₀ := max_lt hs₀_gt (by linarith)
      have hs₁_Icc : s₁ ∈ Icc β β₀ := ⟨le_max_left _ _, hs₁_lt.le.trans hs₀_mem.1.2⟩
      have hdist := hball s₁ hs₁_Icc (by
        rw [Real.dist_eq, abs_lt]
        have : s₀ - δ₂ / 2 ≤ s₁ := le_max_right _ _
        constructor <;> linarith)
      rw [Real.dist_eq] at hdist
      have hs₁_le : u s₁ ≤ lam := by linarith [(abs_lt.mp hdist).2]
      exact hs₁_lt.not_ge (csInf_le hS_bdd ⟨hs₁_Icc, hs₁_le⟩)
    have hs₀_Ioo : s₀ ∈ Ioo 0 b₀ :=
      ⟨hβ.1.trans hs₀_gt, (hs₀_mem.1.2.trans_lt hβ₀.2).trans_le
        ((min_le_left _ _).trans (half_le_self hb₀_pos.le))⟩
    have hs₀_small : h s₀ / s₀ < lam * (c - lam) / 2 := hδ₁_mem ⟨mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_pos hs₀_Ioo.1]
      exact (hs₀_mem.1.2.trans_lt hβ₀.2).trans_le (min_le_right _ _)), hs₀_Ioo.1⟩
    have hu_deriv_pos : 0 < deriv u s₀ := by
      rw [(hu_deriv s₀ hs₀_Ioo).deriv, hs₀_eq]
      refine div_pos ?_ hs₀_Ioo.1
      have : (h s₀ / s₀) / lam < (c - lam) / 2 := by
        rw [div_lt_iff₀ hlam0]
        linarith
      linarith
    have hslope_nonpos : ∀ᶠ s in 𝓝[<] s₀, (u s - u s₀) / (s - s₀) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hs₀_gt] with s hs
      have hs_not : s ∉ S := fun hmem ↦ hs.2.not_ge (csInf_le hS_bdd hmem)
      have hs_Icc : s ∈ Icc β β₀ := ⟨hs.1.le, hs.2.le.trans hs₀_mem.1.2⟩
      have hu_gt : lam < u s := by
        by_contra! hle
        exact hs_not ⟨hs_Icc, hle⟩
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hs.2])
    have hlim_slope := (hasDerivAt_iff_tendsto_slope.mp (hu_deriv s₀ hs₀_Ioo)).mono_left
      (nhdsWithin_mono _ fun _ h ↦ ne_of_lt (mem_Iio.mp h))
    have hderiv_nonpos : deriv u s₀ ≤ 0 := by
      rw [(hu_deriv s₀ hs₀_Ioo).deriv]
      refine le_of_tendsto hlim_slope ?_
      filter_upwards [hslope_nonpos] with s hs
      simpa [slope_def_field] using hs
    linarith
  by_cases hall : ∀ lam : ℝ, 0 < lam → lam < c → ∀ᶠ β in 𝓝[>] 0, lam < u β
  · refine Or.inr ?_
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set lam : ℝ := max (c / 2) (c - ε / 2)
    have hlam0 : 0 < lam := lt_of_lt_of_le (half_pos hc) (le_max_left _ _)
    have hlamc : lam < c := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hall lam hlam0 hlamc)
    refine ⟨min δ b₀, lt_min hδ hb₀_pos, fun β hβ hdist ↦ ?_⟩
    have hβ_pos : 0 < β := mem_Ioi.mp hβ
    have hβ_b₀ : β ∈ Ioo 0 b₀ := ⟨hβ_pos, by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ_pos] at hdist
      exact hdist.trans_le (min_le_right _ _)⟩
    have hβ_ball : β ∈ ball (0 : ℝ) δ ∩ Ioi 0 := ⟨mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_pos hβ_pos]
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ_pos] at hdist
      exact hdist.trans_le (min_le_left _ _)), hβ_pos⟩
    have h1 : lam < u β := hball hβ_ball
    have h2 : u β < c := hu_lt_c β hβ_b₀
    change |z β / β - -c| < ε
    have : z β / β - -c = c - u β := by dsimp [u]; ring
    rw [this, abs_of_pos (by linarith)]
    linarith [le_max_right (c / 2) (c - ε / 2)]
  · push Not at hall
    obtain ⟨lam, hlam0, hlamc, hnot⟩ := hall
    refine Or.inl ?_
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set lam' : ℝ := min lam (ε / 2)
    have hlam'0 : 0 < lam' := lt_min hlam0 (half_pos hε)
    have hlam'c : lam' < c := (min_le_left _ _).trans_lt hlamc
    obtain ⟨b₁, hb₁, htrap_lam⟩ := htrap lam hlam0 hlamc
    obtain ⟨b₂, hb₂, htrap_lam'⟩ := htrap lam' hlam'0 hlam'c
    have hfreq : ∃ β₀ ∈ Ioo 0 (min b₁ b₂), u β₀ ≤ lam := by
      have hmem : Ioo 0 (min b₁ b₂) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hb₁.1 hb₂.1)
      by_contra! hno
      exact hnot (Filter.mem_of_superset hmem fun β₀ hβ₀ ↦ not_le.mpr (hno β₀ hβ₀))
    obtain ⟨β₀, hβ₀_mem, huβ₀⟩ := hfreq
    have hu_le_lam : ∀ β ∈ Ioc 0 β₀, u β ≤ lam :=
      htrap_lam β₀ ⟨hβ₀_mem.1, hβ₀_mem.2.trans_le (min_le_left _ _)⟩ huβ₀
    have h_small : ∀ᶠ β in 𝓝[>] 0, h β / β < lam' * (c - lam) / 2 :=
      hh_div_zero (Iio_mem_nhds (by positivity))
    obtain ⟨δ₃, hδ₃, hδ₃_mem⟩ := Metric.mem_nhdsWithin_iff.mp h_small
    set β₁ : ℝ := min β₀ (δ₃ / 2)
    have hβ₁_pos : 0 < β₁ := lt_min hβ₀_mem.1 (half_pos hδ₃)
    have hex_le_lam' : ∃ β₂ ∈ Ioc 0 β₁, u β₂ ≤ lam' := by
      by_contra! hgt_all
      let f : ℝ → ℝ := fun β ↦ u β - ((c - lam) / 2) * Real.log β
      have hf_mono : MonotoneOn f (Ioc 0 β₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 β₁) ?_ ?_ ?_
        · refine ContinuousOn.sub ?_ (ContinuousOn.const_mul
            (Real.continuousOn_log.mono fun β (hβ : β ∈ Ioc 0 β₁) ↦ ne_of_gt hβ.1) _)
          refine ContinuousOn.div (ContinuousOn.neg ?_) continuousOn_id fun s hs ↦ hs.1.ne'
          exact hz_cont.mono fun s hs ↦ ⟨hs.1.le, (hs.2.trans (min_le_left _ _)).trans_lt
            (hβ₀_mem.2.trans_le ((min_le_left _ _).trans (hb₁.2.le.trans hb₀_le)))⟩
        · rw [interior_Ioc]
          intro β hβ
          have hβ_b₀ : β ∈ Ioo 0 b₀ := ⟨hβ.1, (hβ.2.trans_le (min_le_left _ _)).trans
            (hβ₀_mem.2.trans_le ((min_le_left _ _).trans hb₁.2.le))⟩
          have hdlog := (Real.hasDerivAt_log hβ.1.ne').const_mul ((c - lam) / 2)
          exact ((hu_deriv β hβ_b₀).differentiableAt.sub
            hdlog.differentiableAt).differentiableWithinAt
        · rw [interior_Ioc]
          intro β hβ
          have hβ_Ioc : β ∈ Ioc 0 β₁ := ⟨hβ.1, hβ.2.le⟩
          have hβ_b₀ : β ∈ Ioo 0 b₀ := ⟨hβ.1, (hβ.2.trans_le (min_le_left _ _)).trans
            (hβ₀_mem.2.trans_le ((min_le_left _ _).trans hb₁.2.le))⟩
          have h1 : u β ≤ lam := hu_le_lam β ⟨hβ.1, hβ.2.le.trans (min_le_left _ _)⟩
          have h2 : lam' < u β := hgt_all β hβ_Ioc
          have h3 : h β / β < lam' * (c - lam) / 2 := hδ₃_mem ⟨mem_ball_zero_iff.mpr (by
            rw [Real.norm_eq_abs, abs_of_pos hβ.1]
            exact hβ.2.trans_le ((min_le_right _ _).trans (half_le_self hδ₃.le))), hβ.1⟩
          have hdiv_lt : (h β / β) / u β < (c - lam) / 2 := by
            rw [div_lt_iff₀ (hlam'0.trans h2)]
            have hmul : (c - lam) / 2 * lam' < (c - lam) / 2 * u β := by
              gcongr
            linarith
          have hdu := hu_deriv β hβ_b₀
          have hdf : HasDerivAt (fun s ↦ ((c - lam) / 2) * Real.log s)
              ((c - lam) / 2 * β⁻¹) β :=
            (Real.hasDerivAt_log hβ.1.ne').const_mul _
          have hdf_sub : HasDerivAt f ((c - u β - (h β / β) / u β) / β - (c - lam) / 2 * β⁻¹) β :=
            hdu.sub hdf
          rw [hdf_sub.deriv]
          have hmain : (c - lam) / 2 * β⁻¹ ≤ (c - u β - (h β / β) / u β) / β := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hβ.1.le)
          linarith
      set ε₀ : ℝ := β₁ * Real.exp (-2 * (lam + 1) / (c - lam))
      have hexp_lt : Real.exp (-2 * (lam + 1) / (c - lam)) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hlamc))
      have hε₀_pos : 0 < ε₀ := mul_pos hβ₁_pos (Real.exp_pos _)
      have hε₀_lt : ε₀ < β₁ := mul_lt_of_lt_one_right hβ₁_pos hexp_lt
      have hmono := hf_mono ⟨hε₀_pos, hε₀_lt.le⟩ ⟨hβ₁_pos, le_rfl⟩ hε₀_lt.le
      have hlog_eq : Real.log ε₀ = Real.log β₁ - 2 * (lam + 1) / (c - lam) := by
        simp [ε₀, Real.log_mul hβ₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hdiff_log : ((c - lam) / 2) * (Real.log β₁ - Real.log ε₀) = lam + 1 := by
        rw [hlog_eq]
        have hcl : c - lam ≠ 0 := (sub_pos.mpr hlamc).ne'
        field_simp
        ring
      have hu_ε₀_pos : 0 < u ε₀ := hu_pos ε₀ ⟨hε₀_pos, hε₀_lt.trans_le
        ((min_le_left _ _).trans (hβ₀_mem.2.le.trans ((min_le_left _ _).trans hb₁.2.le)))⟩
      have hu_β₁_le : u β₁ ≤ lam := hu_le_lam β₁ ⟨hβ₁_pos, min_le_left _ _⟩
      dsimp [f] at hmono
      linarith
    obtain ⟨β₂, hβ₂_mem, huβ₂⟩ := hex_le_lam'
    have hu_le_lam' : ∀ β ∈ Ioc 0 β₂, u β ≤ lam' :=
      htrap_lam' β₂ ⟨hβ₂_mem.1, (le_trans hβ₂_mem.2 (min_le_left _ _)).trans_lt
        (hβ₀_mem.2.trans_le (min_le_right _ _))⟩ huβ₂
    refine ⟨β₂, hβ₂_mem.1, fun β hβ hdist ↦ ?_⟩
    have hβ_pos : 0 < β := mem_Ioi.mp hβ
    have hβ_le : β ≤ β₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ_pos] at hdist
      exact hdist.le
    have hβ_b₀ : β ∈ Ioo 0 b₀ := ⟨hβ_pos, hβ_le.trans_lt
      ((le_trans hβ₂_mem.2 ((min_le_left _ _).trans
        (hβ₀_mem.2.le.trans (min_le_left _ _)))).trans_lt hb₁.2)⟩
    have h1 : 0 < u β := hu_pos β hβ_b₀
    have h2 : u β ≤ lam' := hu_le_lam' β ⟨hβ_pos, hβ_le⟩
    change |z β / β - 0| < ε
    rw [sub_zero]
    have hpos_neg : 0 < -(z β / β) := by simpa [u, neg_div] using h1
    rw [← abs_neg, abs_of_pos hpos_neg]
    have heq_u : -(z β / β) = u β := by dsimp [u]; ring
    rw [heq_u]
    exact h2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))

end OriginDichotomy

end Papers.arxiv_2407_10218
