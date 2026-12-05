module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.GeneralAlpha

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Perturbation Stability of Main-Direction Travelling Waves

Perturbation theorem used for both the Hadeler side/main classification (`\ref{sm}`) and
continuity of `\delta \mapsto \epsilon_{\min}(\alpha, \delta)` (`\ref{cont}`): if a monotone
travelling wave at `(\alpha, \delta_0, \epsilon_0)` with `\epsilon_0 > \epsilon_0(\delta_0)`
approaches `(u_+, 0)` via the main direction, then monotone travelling waves persist throughout
a full parameter rectangle `[\delta_0 - r_\delta, \delta_0 + r_\delta] \times
[\epsilon_0 - r_\epsilon, \epsilon_0 + r_\epsilon]`.

## Main declarations

- `exists_monotoneTW_perturb_of_approachesMain`

## Source correspondence

- `MBCG.tex`, `\label{gen}` (`MBCG.tex:475-538`):
  openness of the main-direction travelling-wave region via glued linear and exponential-shifted
  barrier trapping.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

private lemma tendsto_negPhaseSlope_div_sub_uPlus_of_approachesMain {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u)
    {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus) (hδ : 0 < δ) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    (hmain : ApproachesMainDirection f uPlus uMinus δ ε v) :
    Tendsto (fun x ↦ negPhaseSlope v x / (x - uPlus)) (𝓝[>] uPlus)
      (𝓝 (-chiPlus f uPlus uMinus δ ε)) := by
  rw [approachesMainDirection_iff] at hmain
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hmain.eventually (Metric.ball_mem_nhds _ hη))
  refine ⟨v M - uPlus, sub_pos.mpr (wave_mem_Ioo hf hf_pos hu hδ hv M).1, fun x hx hdist ↦ ?_⟩
  have hx_mem : x ∈ Ioo uPlus uMinus := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
    exact ⟨hx, (wave_mem_Ioo hf hf_pos hu hδ hv M).2.trans' (by linarith)⟩
  obtain ⟨ζ, rfl⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx_mem
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
  have hζ_ge : M ≤ ζ := (hanti.lt_iff_gt.mp (by linarith)).le
  rw [negPhaseSlope_apply, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv, neg_div]
  simpa [Real.dist_eq, abs_neg, show -(deriv v ζ / (v ζ - uPlus)) - -chiPlus f uPlus uMinus δ ε =
    -(deriv v ζ / (v ζ - uPlus) - chiPlus f uPlus uMinus δ ε) by ring] using hM ζ hζ_ge

private lemma rosenauFlux_scale_diff_le {α z φ : ℝ} (hα : 0 ≤ α) (hz : 0 ≤ z)
    (hφ1 : 1 ≤ φ) (hφ2 : φ ≤ 2) :
    φ ^ 2 * rosenauFlux α z - rosenauFlux α (φ * z) ≤
      φ * (φ - 1) * z * (1 + 3 * α * (z ^ 2 / (1 + z ^ 2))) := by
  have hz1 : 0 < 1 + z ^ 2 := by positivity
  have hφz1 : 0 < 1 + (φ * z) ^ 2 := by positivity
  have heq : φ ^ 2 * rosenauFlux α z - rosenauFlux α (φ * z) =
      φ * z * ((φ - 1) / (1 + z ^ 2) ^ α +
        ((1 + z ^ 2) ^ (-α) - (1 + (φ * z) ^ 2) ^ (-α))) := by
    simp only [rosenauFlux_apply, Real.rpow_neg hz1.le, Real.rpow_neg hφz1.le, div_eq_mul_inv]
    ring
  rw [heq]
  have hterm1 : (φ - 1) / (1 + z ^ 2) ^ α ≤ φ - 1 :=
    div_le_self (sub_nonneg.mpr hφ1) (Real.one_le_rpow (by linarith [sq_nonneg z]) hα)
  have hterm2 : (1 + z ^ 2) ^ (-α) - (1 + (φ * z) ^ 2) ^ (-α) ≤
      3 * α * (z ^ 2 / (1 + z ^ 2)) * (φ - 1) := by
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · simp
    · rcases eq_or_lt_of_le hφ1 with rfl | hφ_gt
      · simp
      · have hlt_sq : z ^ 2 < (φ * z) ^ 2 := by
          calc z ^ 2 = 1 ^ 2 * z ^ 2 := by ring
            _ < φ ^ 2 * z ^ 2 := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ hφ_gt zero_le_one two_ne_zero) (sq_pos_of_pos hz_pos)
            _ = (φ * z) ^ 2 := by ring
        have hg_deriv : ∀ t ∈ Icc (z ^ 2) ((φ * z) ^ 2),
            HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-α)) (-α * (1 + t) ^ (-α - 1)) t := fun t ht ↦ by
          have ht_pos : 0 < 1 + t := by linarith [ht.1, sq_nonneg z]
          have h1 := ((hasDerivAt_id' t).const_add (1 : ℝ)).rpow_const (p := -α) (Or.inl ht_pos.ne')
          refine h1.congr_deriv ?_
          ring
        have hg_cont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-α)) (Icc (z ^ 2) ((φ * z) ^ 2)) :=
          fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (1 + s) ^ (-α))
          (fun t ↦ -α * (1 + t) ^ (-α - 1)) hlt_sq hg_cont
          fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩
        have hξ_ge : 1 + z ^ 2 ≤ 1 + ξ := by linarith [hξ.1]
        have hpow_le : (1 + ξ) ^ (-α - 1) ≤ (1 + z ^ 2) ^ (-1 : ℝ) := by
          have h1 : (1 + ξ) ^ (-α - 1) ≤ (1 + ξ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg z, hξ.1]) (by linarith)
          have h2 : (1 + ξ) ^ (-1 : ℝ) ≤ (1 + z ^ 2) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hz1 hξ_ge (by norm_num)
          exact h1.trans h2
        rw [Real.rpow_neg_one] at hpow_le
        have hneg_slope : ((1 + (φ * z) ^ 2) ^ (-α) - (1 + z ^ 2) ^ (-α)) /
            ((φ * z) ^ 2 - z ^ 2) = -α * (1 + ξ) ^ (-α - 1) := hξ_eq.symm
        have hdiff_sub : (1 + z ^ 2) ^ (-α) - (1 + (φ * z) ^ 2) ^ (-α) =
            α * (1 + ξ) ^ (-α - 1) * ((φ ^ 2 - 1) * z ^ 2) := by
          have hpos_d : 0 < (φ * z) ^ 2 - z ^ 2 := sub_pos.mpr hlt_sq
          have hmul := congrArg (fun u ↦ u * ((φ * z) ^ 2 - z ^ 2)) hneg_slope
          rw [div_mul_cancel₀ _ hpos_d.ne'] at hmul
          linarith [show (φ * z) ^ 2 - z ^ 2 = (φ ^ 2 - 1) * z ^ 2 by ring]
        rw [hdiff_sub]
        have hφsq : (φ ^ 2 - 1) * z ^ 2 ≤ 3 * (φ - 1) * z ^ 2 := by
          have : φ ^ 2 - 1 = (φ + 1) * (φ - 1) := by ring
          nlinarith [sq_nonneg z]
        have h1 : α * (1 + ξ) ^ (-α - 1) * ((φ ^ 2 - 1) * z ^ 2) ≤
            α * (1 + z ^ 2)⁻¹ * (3 * (φ - 1) * z ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hα) hφsq
            (mul_nonneg (by nlinarith) (sq_nonneg z)) (by positivity)
        have h2 : α * (1 + z ^ 2)⁻¹ * (3 * (φ - 1) * z ^ 2) =
            3 * α * (z ^ 2 / (1 + z ^ 2)) * (φ - 1) := by
          field_simp [hz1.ne']
        linarith
  have hsum : (φ - 1) / (1 + z ^ 2) ^ α + ((1 + z ^ 2) ^ (-α) - (1 + (φ * z) ^ 2) ^ (-α)) ≤
      (φ - 1) * (1 + 3 * α * (z ^ 2 / (1 + z ^ 2))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by linarith : 0 ≤ φ) hz)
  linarith

private lemma perturb_left_linear_barrier {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ₀ ε₀ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ₀ : 0 < δ₀)
    (hε₀ : linearThreshold f uPlus uMinus δ₀ < ε₀) {v₀ : ℝ → ℝ}
    (hv₀ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ₀ ε₀ v₀)
    (hmain : ApproachesMainDirection f uPlus uMinus δ₀ ε₀ v₀) :
    ∃ B v_L v_J r_δ r_ε : ℝ, 0 < B ∧ v_L ∈ Ioo uPlus uMinus ∧ v_J ∈ Ioo uPlus v_L ∧
      0 < r_δ ∧ 0 < r_ε ∧ negPhaseSlope v₀ v_J < B * (v_J - uPlus) ∧
      ∀ δ ε : ℝ, |δ - δ₀| ≤ r_δ → |ε - ε₀| ≤ r_ε →
        0 < δ ∧ 0 < ε ∧ ∀ x ∈ Ioo uPlus v_L,
          δ * B * (B * (x - uPlus)) - reactionG f uPlus uMinus x ≤
            ε * rosenauFlux α (B * (x - uPlus)) := by
  have hε₀_pos : 0 < ε₀ := (linearThreshold_pos hf hf_pos hu hδ₀).trans hε₀
  set h₀ := negPhaseSlope v₀
  set χm := chiMinus f uPlus uMinus δ₀ ε₀
  set χp := chiPlus f uPlus uMinus δ₀ ε₀
  have hχm_lt : χm < χp := chiMinus_lt_chiPlus hf hf_pos hu hδ₀ hε₀
  have hχp_neg : χp < 0 := chiPlus_lt_zero hf hf_pos hu hδ₀ hε₀.le
  set B : ℝ := -(χm + χp) / 2
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hB_gt : -χp < B := by dsimp only [B]; linarith
  have hB_lt : B < -χm := by dsimp only [B]; linarith
  have hpoly : (-B) ^ 2 + (ε₀ / δ₀) * (-B) - deriv (reactionG f uPlus uMinus) uPlus / δ₀ < 0 := by
    have heq : (-B) ^ 2 + (ε₀ / δ₀) * (-B) - deriv (reactionG f uPlus uMinus) uPlus / δ₀ =
        (-B - χm) * (-B - χp) := by
      have hsum : χm + χp = -ε₀ / δ₀ := chiMinus_add_chiPlus f uPlus uMinus δ₀ ε₀
      have hprod : χm * χp = -deriv (reactionG f uPlus uMinus) uPlus / δ₀ :=
        chiMinus_mul_chiPlus hf hf_pos hu hδ₀ hε₀.le
      calc (-B) ^ 2 + (ε₀ / δ₀) * (-B) - deriv (reactionG f uPlus uMinus) uPlus / δ₀
          = (-B) ^ 2 - (-ε₀ / δ₀) * (-B) + (-deriv (reactionG f uPlus uMinus) uPlus / δ₀) := by
            ring
        _ = (-B) ^ 2 - (χm + χp) * (-B) + χm * χp := by rw [← hsum, ← hprod]
        _ = (-B - χm) * (-B - χp) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hgapL : 0 < -(δ₀ * B ^ 2 - deriv (reactionG f uPlus uMinus) uPlus - ε₀ * B) := by
    have hm := mul_neg_of_pos_of_neg hδ₀ hpoly
    have heq : δ₀ * ((-B) ^ 2 + ε₀ / δ₀ * (-B) - deriv (reactionG f uPlus uMinus) uPlus / δ₀) =
        δ₀ * B ^ 2 - deriv (reactionG f uPlus uMinus) uPlus - ε₀ * B := by
      field_simp [hδ₀.ne']; ring
    linarith
  set gap_L : ℝ := -(δ₀ * B ^ 2 - deriv (reactionG f uPlus uMinus) uPlus - ε₀ * B)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_up : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uPlus) uPlus := by
    rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus uPlus
  have hslope_g_up : Tendsto (fun x ↦ reactionG f uPlus uMinus x / (x - uPlus)) (𝓝[>] uPlus)
      (𝓝 (deriv (reactionG f uPlus uMinus) uPlus)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hg_up).mono_left
      (nhdsWithin_mono (s := Ioi uPlus) (t := {uPlus}ᶜ) uPlus
        fun _ hx ↦ mem_compl_singleton_iff.mpr (ne_of_gt (mem_Ioi.mp hx)))
    refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun x _ ↦ ?_)
    rw [slope_def_field, reactionG_uPlus hu.ne, sub_zero]
  have hlin_lim : Tendsto (fun x ↦ δ₀ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus) -
      ε₀ * B / (1 + (B * (x - uPlus)) ^ 2) ^ α) (𝓝[>] uPlus) (𝓝 (-gap_L)) := by
    have hb : Tendsto (fun x ↦ (1 + (B * (x - uPlus)) ^ 2) ^ α) (𝓝[>] uPlus) (𝓝 (1 : ℝ)) := by
      have hsub : Tendsto (fun x : ℝ ↦ x - uPlus) (𝓝[>] uPlus) (𝓝 0) := by
        simpa using ((continuous_sub_right uPlus).tendsto uPlus).mono_left nhdsWithin_le_nhds
      have hbase : Tendsto (fun x : ℝ ↦ 1 + (B * (x - uPlus)) ^ 2) (𝓝[>] uPlus) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hsub.const_mul B).pow 2)
      simpa [Function.comp_def] using
        ((continuousAt_id (x := (1 : ℝ))).rpow_const (Or.inl one_ne_zero)).tendsto.comp hbase
    have h2 := (tendsto_const_nhds (x := δ₀ * B ^ 2)).sub hslope_g_up
    have h3 := (tendsto_const_nhds (x := ε₀ * B)).div hb one_ne_zero
    simpa [gap_L] using h2.sub h3
  have hh₀_up := tendsto_negPhaseSlope_div_sub_uPlus_of_approachesMain hf hf_pos hu hδ₀ hv₀ hmain
  have hev_L : ∀ᶠ x in 𝓝[>] uPlus,
      (δ₀ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus) -
        ε₀ * B / (1 + (B * (x - uPlus)) ^ 2) ^ α ≤ -gap_L / 2) ∧
      h₀ x / (x - uPlus) < B :=
    (hlin_lim.eventually (Iic_mem_nhds (by linarith : -gap_L < -gap_L / 2))).and
      (hh₀_up.eventually (Iio_mem_nhds hB_gt))
  obtain ⟨vL_raw, hvL_gt, hvL_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_L
  set v_L : ℝ := min ((uPlus + uMinus) / 2) ((uPlus + vL_raw) / 2)
  have hv_L : v_L ∈ Ioo uPlus uMinus := ⟨lt_min (by linarith) (by linarith [mem_Ioi.mp hvL_gt]),
    (min_le_left _ _).trans_lt (by linarith)⟩
  have hv_L_raw : v_L < vL_raw := (min_le_right _ _).trans_lt (by linarith [mem_Ioi.mp hvL_gt])
  set v_J : ℝ := (uPlus + v_L) / 2
  have hv_J_L : v_J ∈ Ioo uPlus v_L := by
    dsimp only [v_J]
    exact ⟨by linarith [hv_L.1], by linarith [hv_L.1]⟩
  have hh₀_J : h₀ v_J < B * (v_J - uPlus) := by
    have h1 := (hvL_sub ⟨hv_J_L.1, hv_J_L.2.trans hv_L_raw⟩).2
    exact (div_lt_iff₀ (sub_pos.mpr hv_J_L.1)).mp h1
  set r_δ : ℝ := min (δ₀ / 2) (gap_L / (4 * (B ^ 2 + 1)))
  set r_ε : ℝ := min (ε₀ / 2) (gap_L / (4 * (B + 1)))
  have hr_δ : 0 < r_δ := lt_min (half_pos hδ₀)
    (div_pos hgapL (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg B) one_pos)))
  have hr_ε : 0 < r_ε := lt_min (half_pos hε₀_pos)
    (div_pos hgapL (mul_pos (by norm_num) (add_pos hB_pos one_pos)))
  refine ⟨B, v_L, v_J, r_δ, r_ε, hB_pos, hv_L, hv_J_L, hr_δ, hr_ε, hh₀_J,
    fun δ ε hδ_bd hε_bd ↦ ?_⟩
  have hδ_pos : 0 < δ := by
    have : r_δ ≤ δ₀ / 2 := min_le_left _ _
    linarith [(abs_le.mp hδ_bd).1]
  have hε_pos : 0 < ε := by
    have : r_ε ≤ ε₀ / 2 := min_le_left _ _
    linarith [(abs_le.mp hε_bd).1]
  refine ⟨hδ_pos, hε_pos, fun x hx ↦ ?_⟩
  have hdx : 0 < x - uPlus := sub_pos.mpr hx.1
  have h0 := (hvL_sub ⟨hx.1, hx.2.trans hv_L_raw⟩).1
  have hden_ge : (1 : ℝ) ≤ (1 + (B * (x - uPlus)) ^ 2) ^ α :=
    Real.one_le_rpow (by linarith [sq_nonneg (B * (x - uPlus))]) hα
  have hinv_le : 1 / (1 + (B * (x - uPlus)) ^ 2) ^ α ≤ 1 :=
    div_le_one_of_le₀ hden_ge (by positivity)
  have hδ_le : |δ - δ₀| ≤ gap_L / (4 * (B ^ 2 + 1)) := hδ_bd.trans (min_le_right _ _)
  have hε_le : |ε - ε₀| ≤ gap_L / (4 * (B + 1)) := hε_bd.trans (min_le_right _ _)
  have hpert1 : (δ - δ₀) * B ^ 2 ≤ gap_L / 4 := by
    have ha : (δ - δ₀) * B ^ 2 ≤ |δ - δ₀| * B ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self (δ - δ₀)) (sq_nonneg B)
    have hb : |δ - δ₀| * B ^ 2 ≤ (gap_L / (4 * (B ^ 2 + 1))) * (B ^ 2 + 1) :=
      mul_le_mul hδ_le (by linarith) (sq_nonneg B) (by positivity)
    have heq : (gap_L / (4 * (B ^ 2 + 1))) * (B ^ 2 + 1) = gap_L / 4 := by
      field_simp [show B ^ 2 + 1 ≠ 0 by positivity]
    linarith only [ha, hb, heq]
  have hpert2 : -(ε - ε₀) * B / (1 + (B * (x - uPlus)) ^ 2) ^ α ≤ gap_L / 4 := by
    have ha : -(ε - ε₀) * B / (1 + (B * (x - uPlus)) ^ 2) ^ α ≤
        |ε - ε₀| * B * (1 / (1 + (B * (x - uPlus)) ^ 2) ^ α) := by
      have hpos_d : 0 < (1 + (B * (x - uPlus)) ^ 2) ^ α := by positivity
      have h1 : -(ε - ε₀) ≤ |ε - ε₀| := neg_le_abs (ε - ε₀)
      have h2 : -(ε - ε₀) * B ≤ |ε - ε₀| * B := mul_le_mul_of_nonneg_right h1 hB_pos.le
      simpa [div_eq_mul_inv, mul_assoc] using div_le_div_of_nonneg_right h2 hpos_d.le
    have hb : |ε - ε₀| * B * (1 / (1 + (B * (x - uPlus)) ^ 2) ^ α) ≤
        (gap_L / (4 * (B + 1))) * (B + 1) * 1 :=
      mul_le_mul (mul_le_mul hε_le (by linarith) hB_pos.le (by positivity)) hinv_le
        (by positivity) (by positivity)
    have heq : (gap_L / (4 * (B + 1))) * (B + 1) * 1 = gap_L / 4 := by
      field_simp [show B + 1 ≠ 0 by positivity]
    linarith only [ha, hb, heq]
  have hdiv_le : δ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus) -
      ε * B / (1 + (B * (x - uPlus)) ^ 2) ^ α ≤ 0 := by
    have heq : δ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus) -
        ε * B / (1 + (B * (x - uPlus)) ^ 2) ^ α =
        (δ₀ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus) -
          ε₀ * B / (1 + (B * (x - uPlus)) ^ 2) ^ α) +
          (δ - δ₀) * B ^ 2 + -(ε - ε₀) * B / (1 + (B * (x - uPlus)) ^ 2) ^ α := by
      ring
    linarith only [heq, h0, hpert1, hpert2, hgapL]
  have hmul := mul_le_mul_of_nonneg_right hdiv_le hdx.le
  rw [zero_mul] at hmul
  have hexp : (δ * B ^ 2 - reactionG f uPlus uMinus x / (x - uPlus) -
      ε * B / (1 + (B * (x - uPlus)) ^ 2) ^ α) * (x - uPlus) =
      δ * B * (B * (x - uPlus)) - reactionG f uPlus uMinus x -
        ε * rosenauFlux α (B * (x - uPlus)) := by
    rw [rosenauFlux_apply]; field_simp [hdx.ne']
  linarith only [hmul, hexp]

private lemma perturb_right_exponential_barrier {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ₀ ε₀ B v_J : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ₀ : 0 < δ₀) (hε₀_pos : 0 < ε₀)
    (hv_J_mem : v_J ∈ Ioo uPlus uMinus)
    {v₀ : ℝ → ℝ} (hv₀ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ₀ ε₀ v₀)
    (hh₀_J : negPhaseSlope v₀ v_J < B * (v_J - uPlus)) :
    ∃ (h_tilde h_tilde' : ℝ → ℝ) (r_δ r_ε M_ht c_φ v_R : ℝ),
      0 < r_δ ∧ 0 < r_ε ∧ 0 < M_ht ∧ 0 < c_φ ∧ v_R ∈ Ioo v_J uMinus ∧
      (∀ x ∈ Ioo v_J uMinus, HasDerivAt h_tilde (h_tilde' x) x) ∧
      (∀ x ∈ Ioo v_J uMinus, |h_tilde' x| ≤ M_ht) ∧
      h_tilde v_J < B * (v_J - uPlus) ∧
      ContinuousAt h_tilde v_J ∧
      Tendsto (fun x ↦ -h_tilde x / (x - uMinus)) (𝓝[<] uMinus)
        (𝓝 ((1 + c_φ) * thetaPlus f uPlus uMinus δ₀ ε₀)) ∧
      (∀ δ ε : ℝ, |δ - δ₀| ≤ r_δ → |ε - ε₀| ≤ r_ε →
        thetaPlus f uPlus uMinus δ ε < (1 + c_φ / 2) * thetaPlus f uPlus uMinus δ₀ ε₀ ∧
        ∀ x ∈ Ioo v_J uMinus,
          δ * h_tilde' x * h_tilde x - reactionG f uPlus uMinus x ≤
            ε * rosenauFlux α (h_tilde x)) := by
  set h₀ := negPhaseSlope v₀
  set θp := thetaPlus f uPlus uMinus δ₀ ε₀
  have hθ_pos : 0 < θp := thetaPlus_pos hf hf_pos hu hδ₀
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_um : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uMinus) uMinus := by
    rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus uMinus
  have hθ_lt_div : ε₀ * θp < deriv (reactionG f uPlus uMinus) uMinus := by
    have hlt := thetaPlus_lt_div hf hf_pos hu hδ₀ hε₀_pos
    exact (lt_div_iff₀' hε₀_pos).mp hlt
  set gap_R : ℝ := deriv (reactionG f uPlus uMinus) uMinus - ε₀ * θp
  have hgapR : 0 < gap_R := sub_pos.mpr hθ_lt_div
  have hslope_g_um : Tendsto (fun x ↦ -reactionG f uPlus uMinus x / (uMinus - x)) (𝓝[<] uMinus)
      (𝓝 (deriv (reactionG f uPlus uMinus) uMinus)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hg_um).mono_left
      (nhdsWithin_mono (s := Iio uMinus) (t := {uMinus}ᶜ) uMinus
        fun _ hx ↦ mem_compl_singleton_iff.mpr (ne_of_lt (mem_Iio.mp hx)))
    refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun x _ ↦ ?_)
    rw [slope_def_field, reactionG_uMinus, sub_zero, show x - uMinus = -(uMinus - x) by ring,
      div_neg]
    ring
  have hslope_F_um : Tendsto (fun x ↦ h₀ x / (uMinus - x)) (𝓝[<] uMinus) (𝓝 θp) := by
    have hlim := tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ₀ hε₀_pos.le hv₀
    refine hlim.congr fun x ↦ ?_
    dsimp only [h₀]
    rw [negPhaseSlope_apply, show uMinus - x = -(x - uMinus) by ring, div_neg, neg_div, neg_neg]
  have hlimF_um := tendsto_negPhaseSlope_uMinus hf hf_pos hu hα hδ₀ hε₀_pos.le hv₀
  have hcorr_lim : Tendsto (fun x ↦ ε₀ * (h₀ x / (uMinus - x)) *
      (1 + 3 * α * (h₀ x ^ 2 / (1 + h₀ x ^ 2)))) (𝓝[<] uMinus) (𝓝 (ε₀ * θp)) := by
    have hfrac : Tendsto (fun x ↦ h₀ x ^ 2 / (1 + h₀ x ^ 2)) (𝓝[<] uMinus) (𝓝 0) := by
      have h1 : Tendsto (fun x ↦ h₀ x ^ 2 / (1 + h₀ x ^ 2)) (𝓝[<] uMinus)
          (𝓝 ((0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2))) :=
        (hlimF_um.pow 2).div ((tendsto_const_nhds (x := (1 : ℝ))).add (hlimF_um.pow 2))
          (by norm_num)
      simpa [h₀] using h1
    have hbr : Tendsto (fun x ↦ 1 + 3 * α * (h₀ x ^ 2 / (1 + h₀ x ^ 2))) (𝓝[<] uMinus) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hfrac.const_mul (3 * α))
    simpa using ((hslope_F_um.const_mul ε₀).mul hbr)
  have hev_R : ∀ᶠ x in 𝓝[<] uMinus,
      (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8 ≤
        -reactionG f uPlus uMinus x / (uMinus - x)) ∧
      (ε₀ * (h₀ x / (uMinus - x)) * (1 + 3 * α * (h₀ x ^ 2 / (1 + h₀ x ^ 2))) ≤
        ε₀ * θp + gap_R / 8) ∧
      (h₀ x / (uMinus - x) ≤ θp + 1) :=
    (hslope_g_um.eventually (Ici_mem_nhds (by linarith))).and
      ((hcorr_lim.eventually (Iic_mem_nhds (by linarith))).and
        (hslope_F_um.eventually (Iic_mem_nhds (by linarith))))
  obtain ⟨vR_raw, hvR_lt, hvR_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_R
  set v_R : ℝ := max ((v_J + uMinus) / 2) ((vR_raw + uMinus) / 2)
  have hv_R : v_R ∈ Ioo v_J uMinus := ⟨lt_max_of_lt_left (by linarith [hv_J_mem.2]),
    max_lt (by linarith [hv_J_mem.2]) (by linarith [mem_Iio.mp hvR_lt])⟩
  have hv_R_raw : vR_raw < v_R :=
    lt_of_lt_of_le (by linarith [mem_Iio.mp hvR_lt]) (le_max_right _ _)
  have hIcc_sub : Icc v_J v_R ⊆ Ioo uPlus uMinus := fun x hx ↦
    ⟨hv_J_mem.1.trans_le hx.1, hx.2.trans_lt hv_R.2⟩
  have hh₀_cont_mid : ContinuousOn h₀ (Icc v_J v_R) := fun x hx ↦
    (hasDerivAt_negPhaseSlope hf hf_pos hu hδ₀ hv₀ (hIcc_sub hx)).continuousAt.continuousWithinAt
  obtain ⟨x_min, hx_min, hx_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨v_J, le_rfl, hv_R.1.le⟩ hh₀_cont_mid
  set c_min : ℝ := h₀ x_min
  have hc_min : 0 < c_min := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ (hIcc_sub hx_min)
  obtain ⟨M_d, hMd_pos, hMd_bd, -⟩ :=
    exists_bound_deriv_negPhaseSlope hf hf_pos hu hα hδ₀ hε₀_pos.le hv₀
  set M_val : ℝ := Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ₀) + 1
  have hM_val_pos : 0 < M_val := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  have hh₀_bd_all : ∀ x : ℝ, h₀ x ≤ M_val := fun x ↦
    (negPhaseSlope_le_sqrt hf hf_pos hu hα hδ₀ hε₀_pos.le hv₀ x).trans (by linarith)
  set M : ℝ := (2 * ε₀ * (1 + 3 * α) * M_val + 1) / (δ₀ * c_min ^ 2) + 1
  have hM_pos : 0 < M :=
    add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (by positivity)) one_pos
  set σ : ℝ := min 1 ((B * (v_J - uPlus) - h₀ v_J) / (2 * h₀ v_J))
  have hh₀_J_pos : 0 < h₀ v_J := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ hv_J_mem
  have hσ_pos : 0 < σ := lt_min one_pos (div_pos (by linarith [hh₀_J]) (by positivity))
  have hσ_le1 : σ ≤ 1 := min_le_left _ _
  have hσ_J : (1 + σ) * h₀ v_J < B * (v_J - uPlus) := by
    have h1 : σ ≤ (B * (v_J - uPlus) - h₀ v_J) / (2 * h₀ v_J) := min_le_right _ _
    have h2 : σ * h₀ v_J ≤ (B * (v_J - uPlus) - h₀ v_J) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hh₀_J_pos.le
      have heq : (B * (v_J - uPlus) - h₀ v_J) / (2 * h₀ v_J) * h₀ v_J =
          (B * (v_J - uPlus) - h₀ v_J) / 2 := by field_simp [hh₀_J_pos.ne']
      linarith
    rw [add_mul, one_mul]; linarith
  let φ : ℝ → ℝ := fun x ↦ 1 + σ * Real.exp (-M * (x - v_J))
  let h_tilde : ℝ → ℝ := fun x ↦ φ x * h₀ x
  let h_tilde' : ℝ → ℝ := fun x ↦ -M * σ * Real.exp (-M * (x - v_J)) * h₀ x +
    φ x * deriv h₀ x
  have hh_t_deriv : ∀ x ∈ Ioo v_J uMinus, HasDerivAt h_tilde (h_tilde' x) x := fun x hx ↦ by
    have hφ_d : HasDerivAt φ (-M * σ * Real.exp (-M * (x - v_J))) x := by
      dsimp only [φ]
      have h1 : HasDerivAt (fun s ↦ -M * (s - v_J)) (-M) x := by
        simpa using ((hasDerivAt_id x).sub_const v_J).const_mul (-M)
      refine ((h1.exp).const_mul σ).const_add (1 : ℝ) |>.congr_deriv ?_
      ring
    have hh₀_d := hasDerivAt_negPhaseSlope hf hf_pos hu hδ₀ hv₀ ⟨hv_J_mem.1.trans hx.1, hx.2⟩
    have hm : HasDerivAt (fun x ↦ φ x * h₀ x)
        ((-M * σ * Real.exp (-M * (x - v_J))) * h₀ x +
          φ x * ((ε₀ * rosenauFlux α (h₀ x) + reactionG f uPlus uMinus x) / (δ₀ * h₀ x))) x :=
      hφ_d.mul hh₀_d
    refine hm.congr_deriv ?_
    dsimp only [h_tilde']
    rw [hh₀_d.deriv]
  have hφ_bounds : ∀ x ∈ Ico v_J uMinus, 1 < φ x ∧ φ x ≤ 2 := fun x hx ↦ by
    have hexp_pos : 0 < Real.exp (-M * (x - v_J)) := Real.exp_pos _
    have hexp_le : Real.exp (-M * (x - v_J)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx.1))
    have hle2 : φ x ≤ 2 := by dsimp only [φ]; nlinarith only [hσ_le1, hexp_le, hσ_pos]
    exact ⟨by dsimp only [φ]; linarith [mul_pos hσ_pos hexp_pos], hle2⟩
  set c_φ : ℝ := σ * Real.exp (-M * (uMinus - v_J))
  have hc_φ_pos : 0 < c_φ := mul_pos hσ_pos (Real.exp_pos _)
  have hφ_sub_lb : ∀ x ∈ Ico v_J uMinus, c_φ ≤ φ x - 1 := fun x hx ↦ by
    have harg : -M * (uMinus - v_J) ≤ -M * (x - v_J) := by nlinarith only [hM_pos, hx.2]
    dsimp only [φ, c_φ]
    nlinarith only [Real.exp_le_exp.mpr harg, hσ_pos]
  have hres0 : ∀ x ∈ Ioo v_J uMinus,
      δ₀ * h_tilde' x * h_tilde x - reactionG f uPlus uMinus x -
        ε₀ * rosenauFlux α (h_tilde x) =
      -δ₀ * M * (φ x - 1) * φ x * h₀ x ^ 2 + (φ x ^ 2 - 1) * reactionG f uPlus uMinus x +
        ε₀ * (φ x ^ 2 * rosenauFlux α (h₀ x) - rosenauFlux α (φ x * h₀ x)) := fun x hx ↦ by
    have hx_mem : x ∈ Ioo uPlus uMinus := ⟨hv_J_mem.1.trans hx.1, hx.2⟩
    have hF_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ hx_mem
    have hF_ne : h₀ x ≠ 0 := hF_pos.ne'
    have hode₀ : δ₀ * deriv h₀ x * h₀ x =
        ε₀ * rosenauFlux α (h₀ x) + reactionG f uPlus uMinus x := by
      have hd := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ₀ hv₀ hx_mem).deriv
      change deriv h₀ x = _ at hd
      rw [hd]; field_simp [hδ₀.ne', hF_ne]; ring
    have hexp_eq : σ * Real.exp (-M * (x - v_J)) = φ x - 1 := by dsimp only [φ]; ring
    dsimp only [h_tilde, h_tilde']
    linear_combination φ x ^ 2 * hode₀ + (-δ₀ * M * φ x * h₀ x ^ 2) * hexp_eq
  have hres0_mid : ∀ x ∈ Ico v_J v_R, x ∈ Ioo v_J uMinus →
      δ₀ * h_tilde' x * h_tilde x - reactionG f uPlus uMinus x -
        ε₀ * rosenauFlux α (h_tilde x) ≤ -c_φ := fun x hx hx_Ioo ↦ by
    rw [hres0 x hx_Ioo]
    have hx_Ico : x ∈ Ico v_J uMinus := ⟨hx.1, hx.2.trans hv_R.2⟩
    have hx_Icc : x ∈ Icc v_J v_R := ⟨hx.1, hx.2.le⟩
    obtain ⟨hφ1, hφ2⟩ := hφ_bounds x hx_Ico
    have hh₀_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ (hIcc_sub hx_Icc)
    have hterm1 : -δ₀ * M * (φ x - 1) * φ x * h₀ x ^ 2 ≤
        -δ₀ * M * (φ x - 1) * c_min ^ 2 := by
      have hsq : c_min ^ 2 ≤ h₀ x ^ 2 := pow_le_pow_left₀ hc_min.le (hx_min_le hx_Icc) 2
      have h1 : c_min ^ 2 ≤ φ x * h₀ x ^ 2 :=
        hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hφ1.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hφ1.le)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ₀.le hM_pos.le)
      linarith
    have hterm2 : (φ x ^ 2 - 1) * reactionG f uPlus uMinus x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith only [hφ1])
        (reactionG_neg_on_Ioo hf hf_pos hu (hIcc_sub hx_Icc)).le
    have hterm3 : ε₀ * (φ x ^ 2 * rosenauFlux α (h₀ x) - rosenauFlux α (φ x * h₀ x)) ≤
        2 * ε₀ * (1 + 3 * α) * M_val * (φ x - 1) := by
      have hrf := rosenauFlux_scale_diff_le hα hh₀_pos.le hφ1.le hφ2
      have hfrac : h₀ x ^ 2 / (1 + h₀ x ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [sq_nonneg (h₀ x)]) (by positivity)
      have h1 : φ x ^ 2 * rosenauFlux α (h₀ x) - rosenauFlux α (φ x * h₀ x) ≤
          2 * (φ x - 1) * M_val * (1 + 3 * α) := by
        have h13 : 1 + 3 * α * (h₀ x ^ 2 / (1 + h₀ x ^ 2)) ≤ 1 + 3 * α :=
          add_le_add_right (mul_le_of_le_one_right (by positivity) hfrac) 1
        have hm := mul_le_mul_of_nonneg_left h13
          (mul_nonneg (mul_nonneg (by linarith : 0 ≤ φ x) (sub_nonneg.mpr hφ1.le)) hh₀_pos.le)
        have ha : φ x * h₀ x ≤ 2 * M_val :=
          mul_le_mul hφ2 (hh₀_bd_all x) hh₀_pos.le (by norm_num)
        have hle_a : φ x * (φ x - 1) * h₀ x ≤ 2 * (φ x - 1) * M_val := by
          have hm_a := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hφ1.le)
          linarith
        have hle2 := mul_le_mul_of_nonneg_right hle_a (by positivity : 0 ≤ 1 + 3 * α)
        linarith
      have h1_e := mul_le_mul_of_nonneg_left h1 hε₀_pos.le
      linarith
    have hM_ge : 2 * ε₀ * (1 + 3 * α) * M_val + 1 ≤ δ₀ * M * c_min ^ 2 := by
      have hden : 0 < δ₀ * c_min ^ 2 := by positivity
      have h1 : (2 * ε₀ * (1 + 3 * α) * M_val + 1) / (δ₀ * c_min ^ 2) ≤ M := by
        dsimp only [M]; linarith
      have h2 := (div_le_iff₀ hden).mp h1
      linarith only [h2]
    have hsum : -δ₀ * M * (φ x - 1) * c_min ^ 2 +
        2 * ε₀ * (1 + 3 * α) * M_val * (φ x - 1) ≤ -(φ x - 1) := by
      have hm := mul_le_mul_of_nonneg_right hM_ge (by linarith : 0 ≤ φ x - 1)
      linarith
    linarith [hφ_sub_lb x hx_Ico]
  have hres0_right : ∀ x ∈ Ico v_R uMinus,
      δ₀ * h_tilde' x * h_tilde x - reactionG f uPlus uMinus x -
        ε₀ * rosenauFlux α (h_tilde x) ≤ -(c_φ * gap_R / 2) * (uMinus - x) := fun x hx ↦ by
    have hx_Ioo : x ∈ Ioo v_J uMinus := ⟨hv_R.1.trans_le hx.1, hx.2⟩
    have hx_mem : x ∈ Ioo uPlus uMinus := ⟨hv_J_mem.1.trans hx_Ioo.1, hx.2⟩
    rw [hres0 x hx_Ioo]
    have hx_Ico : x ∈ Ico v_J uMinus := ⟨hv_R.1.le.trans hx.1, hx.2⟩
    obtain ⟨hφ1, hφ2⟩ := hφ_bounds x hx_Ico
    have hh₀_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ hx_mem
    have hterm1 : -δ₀ * M * (φ x - 1) * φ x * h₀ x ^ 2 ≤ 0 := by
      have : 0 ≤ φ x - 1 := by linarith
      have h1 : 0 ≤ δ₀ * M * (φ x - 1) * φ x * h₀ x ^ 2 := by positivity
      linarith
    obtain ⟨hg_lb, hcorr_ub, -⟩ := hvR_sub ⟨hv_R_raw.trans_le hx.1, hx.2⟩
    have hux_pos : 0 < uMinus - x := sub_pos.mpr hx.2
    have hterm2 : (φ x ^ 2 - 1) * reactionG f uPlus uMinus x ≤
        -(φ x - 1) * (φ x + 1) * (uMinus - x) *
          (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) := by
      have hg_le : -reactionG f uPlus uMinus x ≥
          (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) * (uMinus - x) :=
        (le_div_iff₀ hux_pos).mp hg_lb
      have hfac : 0 ≤ φ x ^ 2 - 1 := by nlinarith only [hφ1]
      have hmul := mul_le_mul_of_nonneg_left (show reactionG f uPlus uMinus x ≤
        -(deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) * (uMinus - x) by linarith) hfac
      linarith
    have hterm3 : ε₀ * (φ x ^ 2 * rosenauFlux α (h₀ x) - rosenauFlux α (φ x * h₀ x)) ≤
        (φ x - 1) * φ x * (uMinus - x) * (ε₀ * θp + gap_R / 8) := by
      have hrf := rosenauFlux_scale_diff_le hα hh₀_pos.le hφ1.le hφ2
      have hm := mul_le_mul_of_nonneg_left hrf hε₀_pos.le
      have heq1 : ε₀ * (φ x * (φ x - 1) * h₀ x * (1 + 3 * α * (h₀ x ^ 2 / (1 + h₀ x ^ 2)))) =
          (φ x - 1) * φ x * (uMinus - x) *
            (ε₀ * (h₀ x / (uMinus - x)) * (1 + 3 * α * (h₀ x ^ 2 / (1 + h₀ x ^ 2)))) := by
        field_simp [hux_pos.ne']
      rw [heq1] at hm
      have hc0 : 0 ≤ (φ x - 1) * φ x * (uMinus - x) := by
        have : 0 ≤ φ x - 1 := by linarith
        positivity
      exact hm.trans (mul_le_mul_of_nonneg_left hcorr_ub hc0)
    have hgap_in : gap_R / 2 ≤
        (φ x + 1) * (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) -
          φ x * (ε₀ * θp + gap_R / 8) := by
      have h1 : (φ x + 1) * (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) -
          φ x * (ε₀ * θp + gap_R / 8) =
          (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) + φ x * (3 * gap_R / 4) := by
        dsimp only [gap_R]; ring
      have hφg : 3 * gap_R / 4 ≤ φ x * (3 * gap_R / 4) :=
        le_mul_of_one_le_left (by positivity) hφ1.le
      have hdg : deriv (reactionG f uPlus uMinus) uMinus = gap_R + ε₀ * θp := by
        dsimp only [gap_R]; ring
      linarith [mul_pos hε₀_pos hθ_pos]
    have hcomb : -(φ x - 1) * (φ x + 1) * (uMinus - x) *
        (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) +
        (φ x - 1) * φ x * (uMinus - x) * (ε₀ * θp + gap_R / 8) ≤
        -((φ x - 1) * (gap_R / 2) * (uMinus - x)) := by
      have heq_comb : -(φ x - 1) * (φ x + 1) * (uMinus - x) *
          (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) +
          (φ x - 1) * φ x * (uMinus - x) * (ε₀ * θp + gap_R / 8) =
          -((φ x - 1) * (uMinus - x) *
            ((φ x + 1) * (deriv (reactionG f uPlus uMinus) uMinus - gap_R / 8) -
              φ x * (ε₀ * θp + gap_R / 8))) := by
        ring
      rw [heq_comb]
      have hfac : 0 ≤ (φ x - 1) * (uMinus - x) := mul_nonneg (by linarith) hux_pos.le
      have hm := mul_le_mul_of_nonneg_left hgap_in hfac
      linarith
    have hlast : c_φ * (gap_R / 2) * (uMinus - x) ≤ (φ x - 1) * (gap_R / 2) * (uMinus - x) := by
      have hm := mul_le_mul_of_nonneg_right (hφ_sub_lb x hx_Ico)
        (by positivity : 0 ≤ (gap_R / 2) * (uMinus - x))
      linarith
    linarith
  have hht'_bd_all : ∀ x ∈ Ico v_J uMinus, |h_tilde' x| ≤ 2 * M * M_val + 2 * M_d := fun x hx ↦ by
    have hx_mem : x ∈ Ioo uPlus uMinus := ⟨hv_J_mem.1.trans_le hx.1, hx.2⟩
    obtain ⟨_, hφ2⟩ := hφ_bounds x hx
    have hh₀_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ hx_mem
    have hexp_le : Real.exp (-M * (x - v_J)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx.1))
    dsimp only [h_tilde']
    have h1 : |-M * σ * Real.exp (-M * (x - v_J)) * h₀ x| ≤ 2 * M * M_val := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hM_pos, abs_of_pos hσ_pos,
        abs_of_pos (Real.exp_pos _), abs_of_pos hh₀_pos]
      have hm0 : σ * Real.exp (-M * (x - v_J)) ≤ 1 := by
        calc σ * Real.exp (-M * (x - v_J)) ≤ 1 * 1 :=
              mul_le_mul hσ_le1 hexp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      have hm1 : M * σ * Real.exp (-M * (x - v_J)) ≤ 2 * M := by
        have hm' := mul_le_mul_of_nonneg_left hm0 hM_pos.le
        linarith
      exact mul_le_mul hm1 (hh₀_bd_all x) hh₀_pos.le (by positivity)
    have h2 : |φ x * deriv h₀ x| ≤ 2 * M_d := by
      rw [abs_mul, abs_of_pos (by linarith [(hφ_bounds x hx).1])]
      exact mul_le_mul hφ2 (hMd_bd x hx_mem) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  set C_mid : ℝ := max (2 * M_val * (2 * M * M_val + 2 * M_d)) (2 * M_val) + 1
  set C_right : ℝ := max (2 * (θp + 1) * (2 * M * M_val + 2 * M_d)) (2 * (θp + 1)) + 1
  have hC_mid : 0 < C_mid :=
    add_pos_of_nonneg_of_pos (le_max_of_le_right (mul_nonneg zero_le_two hM_val_pos.le)) one_pos
  have hC_right : 0 < C_right :=
    add_pos_of_nonneg_of_pos
      (le_max_of_le_right (mul_nonneg zero_le_two (by linarith [hθ_pos]))) one_pos
  have hpert_mid : ∀ x ∈ Ico v_J v_R,
      |h_tilde' x * h_tilde x| ≤ C_mid ∧ |rosenauFlux α (h_tilde x)| ≤ C_mid := fun x hx ↦ by
    have hx_Ico : x ∈ Ico v_J uMinus := ⟨hx.1, hx.2.trans hv_R.2⟩
    have hx_mem : x ∈ Ioo uPlus uMinus := ⟨hv_J_mem.1.trans_le hx.1, hx_Ico.2⟩
    obtain ⟨hφ1, hφ2⟩ := hφ_bounds x hx_Ico
    have hh₀_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ hx_mem
    have hht_bd : |h_tilde x| ≤ 2 * M_val := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) hh₀_pos.le)]
      exact mul_le_mul hφ2 (hh₀_bd_all x) hh₀_pos.le (by norm_num)
    have h1 : |h_tilde' x * h_tilde x| ≤ C_mid := by
      rw [abs_mul]
      have hm := mul_le_mul (hht'_bd_all x hx_Ico) hht_bd (abs_nonneg _) (by positivity)
      linarith [le_max_left (2 * M_val * (2 * M * M_val + 2 * M_d)) (2 * M_val)]
    have h2 : |rosenauFlux α (h_tilde x)| ≤ C_mid := by
      have hm := (abs_rosenauFlux_le_abs hα (h_tilde x)).trans hht_bd
      linarith [le_max_right (2 * M_val * (2 * M * M_val + 2 * M_d)) (2 * M_val)]
    exact ⟨h1, h2⟩
  have hpert_right : ∀ x ∈ Ico v_R uMinus,
      |h_tilde' x * h_tilde x| ≤ C_right * (uMinus - x) ∧
        |rosenauFlux α (h_tilde x)| ≤ C_right * (uMinus - x) := fun x hx ↦ by
    have hx_Ico : x ∈ Ico v_J uMinus := ⟨hv_R.1.le.trans hx.1, hx.2⟩
    have hx_mem : x ∈ Ioo uPlus uMinus := ⟨hv_J_mem.1.trans_le hx_Ico.1, hx.2⟩
    obtain ⟨hφ1, hφ2⟩ := hφ_bounds x hx_Ico
    have hh₀_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ₀ hv₀ hx_mem
    have hux_pos : 0 < uMinus - x := sub_pos.mpr hx.2
    have hht_bd : |h_tilde x| ≤ 2 * (θp + 1) * (uMinus - x) := by
      have hle := (div_le_iff₀ hux_pos).mp (hvR_sub ⟨hv_R_raw.trans_le hx.1, hx.2⟩).2.2
      rw [abs_of_nonneg (mul_nonneg (by linarith) hh₀_pos.le)]
      have hm := mul_le_mul hφ2 hle hh₀_pos.le (by norm_num)
      rwa [← mul_assoc] at hm
    have h1 : |h_tilde' x * h_tilde x| ≤ C_right * (uMinus - x) := by
      rw [abs_mul]
      have hm := mul_le_mul (hht'_bd_all x hx_Ico) hht_bd (abs_nonneg _) (by positivity)
      have hcm : 2 * (θp + 1) * (2 * M * M_val + 2 * M_d) ≤ C_right := by
        dsimp only [C_right]; linarith [le_max_left (2 * (θp + 1) * (2 * M * M_val + 2 * M_d))
          (2 * (θp + 1))]
      have hm' := mul_le_mul_of_nonneg_right hcm hux_pos.le
      linarith
    have h2 : |rosenauFlux α (h_tilde x)| ≤ C_right * (uMinus - x) := by
      have hm := (abs_rosenauFlux_le_abs hα (h_tilde x)).trans hht_bd
      have hcr : 2 * (θp + 1) ≤ C_right := by
        dsimp only [C_right]; linarith [le_max_right (2 * (θp + 1) * (2 * M * M_val + 2 * M_d))
          (2 * (θp + 1))]
      have hm' := mul_le_mul_of_nonneg_right hcr hux_pos.le
      linarith
    exact ⟨h1, h2⟩
  have hθ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ thetaPlus f uPlus uMinus p.1 p.2) (δ₀, ε₀) := by
    simp only [thetaPlus_def]
    refine ContinuousAt.mul continuousAt_const ?_
    refine ContinuousAt.add (continuousAt_snd.neg.div continuousAt_fst hδ₀.ne') ?_
    exact ContinuousAt.sqrt (((continuousAt_snd.div continuousAt_fst hδ₀.ne').pow 2).add
      (continuousAt_const.div continuousAt_fst hδ₀.ne'))
  obtain ⟨r_th, hr_th, hth_ball⟩ := Metric.continuousAt_iff.mp hθ_cont (c_φ * θp / 2)
    (mul_pos (mul_pos hc_φ_pos hθ_pos) (by norm_num))
  set r_δ : ℝ := min (r_th / 2) (min (c_φ / (4 * C_mid)) (c_φ * gap_R / (8 * C_right)))
  set r_ε : ℝ := min (r_th / 2) (min (c_φ / (4 * C_mid)) (c_φ * gap_R / (8 * C_right)))
  have h4Cm_pos : 0 < 4 * C_mid := mul_pos (by norm_num) hC_mid
  have h8Cr_pos : 0 < 8 * C_right := mul_pos (by norm_num) hC_right
  have hr_δ : 0 < r_δ := lt_min (half_pos hr_th)
    (lt_min (div_pos hc_φ_pos h4Cm_pos) (div_pos (mul_pos hc_φ_pos hgapR) h8Cr_pos))
  have hr_ε : 0 < r_ε := lt_min (half_pos hr_th)
    (lt_min (div_pos hc_φ_pos h4Cm_pos) (div_pos (mul_pos hc_φ_pos hgapR) h8Cr_pos))
  have hht_J : h_tilde v_J < B * (v_J - uPlus) := by
    dsimp only [h_tilde, φ]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    exact hσ_J
  have hht_cont : ContinuousAt h_tilde v_J := by
    have hφ_c : ContinuousAt φ v_J :=
      continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))))
    exact hφ_c.mul (hasDerivAt_negPhaseSlope hf hf_pos hu hδ₀ hv₀ hv_J_mem).continuousAt
  have hφ_lim : Tendsto φ (𝓝[<] uMinus) (𝓝 (1 + c_φ)) := by
    have hev : Tendsto (fun x : ℝ ↦ -M * (x - v_J)) (𝓝[<] uMinus) (𝓝 (-M * (uMinus - v_J))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto uMinus).mono_left
        nhdsWithin_le_nhds
    simpa [φ, c_φ] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.continuousAt.tendsto.comp hev).const_mul σ)
  have htilde_slope : Tendsto (fun x ↦ -h_tilde x / (x - uMinus)) (𝓝[<] uMinus)
      (𝓝 ((1 + c_φ) * θp)) := by
    have hW := tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ₀ hε₀_pos.le hv₀
    refine (hφ_lim.mul hW).congr fun x ↦ ?_
    simp only [h_tilde, h₀, negPhaseSlope_apply]; ring
  refine ⟨h_tilde, h_tilde', r_δ, r_ε, 2 * M * M_val + 2 * M_d, c_φ, v_R,
    hr_δ, hr_ε, by positivity, hc_φ_pos, hv_R, hh_t_deriv,
    (fun x hx ↦ hht'_bd_all x ⟨hx.1.le, hx.2⟩), hht_J, hht_cont, htilde_slope,
    fun δ ε hδ_bd hε_bd ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · have hdist : dist (δ, ε) (δ₀, ε₀) < r_th := by
      have hd1 : |δ - δ₀| < r_th := hδ_bd.trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr_th))
      have hd2 : |ε - ε₀| < r_th := hε_bd.trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr_th))
      simpa [Prod.dist_eq, Real.dist_eq] using max_lt hd1 hd2
    have hb := hth_ball hdist
    rw [Real.dist_eq, abs_lt] at hb
    dsimp only at hb
    linarith
  · have hsplit : δ * h_tilde' x * h_tilde x - reactionG f uPlus uMinus x -
        ε * rosenauFlux α (h_tilde x) =
        (δ₀ * h_tilde' x * h_tilde x - reactionG f uPlus uMinus x -
          ε₀ * rosenauFlux α (h_tilde x)) +
          ((δ - δ₀) * (h_tilde' x * h_tilde x) - (ε - ε₀) * rosenauFlux α (h_tilde x)) := by
      ring
    suffices hle0 : δ * h_tilde' x * h_tilde x - reactionG f uPlus uMinus x -
        ε * rosenauFlux α (h_tilde x) ≤ 0 by linarith only [hle0]
    rw [hsplit]
    rcases lt_or_ge x v_R with hxv | hvx
    · have h0 := hres0_mid x ⟨hx.1.le, hxv⟩ hx
      obtain ⟨hp1, hp2⟩ := hpert_mid x ⟨hx.1.le, hxv⟩
      have hδ_le : |δ - δ₀| ≤ c_φ / (4 * C_mid) :=
        hδ_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hε_le : |ε - ε₀| ≤ c_φ / (4 * C_mid) :=
        hε_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
      have ha1 : (δ - δ₀) * (h_tilde' x * h_tilde x) ≤ |δ - δ₀| * |h_tilde' x * h_tilde x| :=
        le_abs_self _ |>.trans (abs_mul _ _).le
      have ha2 : -(ε - ε₀) * rosenauFlux α (h_tilde x) ≤
          |ε - ε₀| * |rosenauFlux α (h_tilde x)| := by
        calc -(ε - ε₀) * rosenauFlux α (h_tilde x)
            ≤ |-(ε - ε₀) * rosenauFlux α (h_tilde x)| := le_abs_self _
          _ = |ε - ε₀| * |rosenauFlux α (h_tilde x)| := by rw [abs_mul, abs_neg]
      have hm1 : |δ - δ₀| * |h_tilde' x * h_tilde x| ≤ c_φ / 4 := by
        calc |δ - δ₀| * |h_tilde' x * h_tilde x| ≤ (c_φ / (4 * C_mid)) * C_mid :=
              mul_le_mul hδ_le hp1 (abs_nonneg _) (by positivity)
          _ = c_φ / 4 := by field_simp [hC_mid.ne']
      have hm2 : |ε - ε₀| * |rosenauFlux α (h_tilde x)| ≤ c_φ / 4 := by
        calc |ε - ε₀| * |rosenauFlux α (h_tilde x)| ≤ (c_φ / (4 * C_mid)) * C_mid :=
              mul_le_mul hε_le hp2 (abs_nonneg _) (by positivity)
          _ = c_φ / 4 := by field_simp [hC_mid.ne']
      linarith only [h0, ha1, ha2, hm1, hm2, hc_φ_pos]
    · have h0 := hres0_right x ⟨hvx, hx.2⟩
      obtain ⟨hp1, hp2⟩ := hpert_right x ⟨hvx, hx.2⟩
      have hux_nn : 0 ≤ uMinus - x := (sub_pos.mpr hx.2).le
      have hδ_le : |δ - δ₀| ≤ c_φ * gap_R / (8 * C_right) :=
        hδ_bd.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hε_le : |ε - ε₀| ≤ c_φ * gap_R / (8 * C_right) :=
        hε_bd.trans ((min_le_right _ _).trans (min_le_right _ _))
      have ha1 : (δ - δ₀) * (h_tilde' x * h_tilde x) ≤ |δ - δ₀| * |h_tilde' x * h_tilde x| :=
        le_abs_self _ |>.trans (abs_mul _ _).le
      have ha2 : -(ε - ε₀) * rosenauFlux α (h_tilde x) ≤
          |ε - ε₀| * |rosenauFlux α (h_tilde x)| := by
        calc -(ε - ε₀) * rosenauFlux α (h_tilde x)
            ≤ |-(ε - ε₀) * rosenauFlux α (h_tilde x)| := le_abs_self _
          _ = |ε - ε₀| * |rosenauFlux α (h_tilde x)| := by rw [abs_mul, abs_neg]
      have hm1 : |δ - δ₀| * |h_tilde' x * h_tilde x| ≤ (c_φ * gap_R / 8) * (uMinus - x) := by
        calc |δ - δ₀| * |h_tilde' x * h_tilde x| ≤
              (c_φ * gap_R / (8 * C_right)) * (C_right * (uMinus - x)) :=
            mul_le_mul hδ_le hp1 (abs_nonneg _) (by positivity)
          _ = (c_φ * gap_R / 8) * (uMinus - x) := by field_simp [hC_right.ne']
      have hm2 : |ε - ε₀| * |rosenauFlux α (h_tilde x)| ≤ (c_φ * gap_R / 8) * (uMinus - x) := by
        calc |ε - ε₀| * |rosenauFlux α (h_tilde x)| ≤
              (c_φ * gap_R / (8 * C_right)) * (C_right * (uMinus - x)) :=
            mul_le_mul hε_le hp2 (abs_nonneg _) (by positivity)
          _ = (c_φ * gap_R / 8) * (uMinus - x) := by field_simp [hC_right.ne']
      have hrem : (c_φ * gap_R / 8) * (uMinus - x) + (c_φ * gap_R / 8) * (uMinus - x) ≤
          (c_φ * gap_R / 2) * (uMinus - x) := by
        have hm := mul_le_mul_of_nonneg_right (by linarith [mul_pos hc_φ_pos hgapR] :
          c_φ * gap_R / 4 ≤ c_φ * gap_R / 2) hux_nn
        linarith
      linarith only [h0, ha1, ha2, hm1, hm2, hrem]

/-- Perturbation stability of main-direction travelling waves: if a monotone travelling wave
at `(\alpha, \delta_0, \epsilon_0)` with `\epsilon_0 > \epsilon_0(\delta_0)` approaches
`(u_+, 0)` via the main direction, then monotone travelling waves exist on a full rectangle
`[\delta_0 - r_\delta, \delta_0 + r_\delta] \times [\epsilon_0 - r_\epsilon,
\epsilon_0 + r_\epsilon]`. -/
theorem exists_monotoneTW_perturb_of_approachesMain {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ₀ ε₀ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ₀ : 0 < δ₀)
    (hε₀ : linearThreshold f uPlus uMinus δ₀ < ε₀) {v₀ : ℝ → ℝ}
    (hv₀ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ₀ ε₀ v₀)
    (hmain : ApproachesMainDirection f uPlus uMinus δ₀ ε₀ v₀) :
    ∃ r_δ > 0, ∃ r_ε > 0, ∀ δ ε : ℝ, |δ - δ₀| ≤ r_δ → |ε - ε₀| ≤ r_ε →
      IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
  have hε₀_pos : 0 < ε₀ := (linearThreshold_pos hf hf_pos hu hδ₀).trans hε₀
  obtain ⟨B, v_L, v_J, r_δ₁, r_ε₁, hB_pos, hv_L, hv_J_L, hr_δ₁, hr_ε₁, hh₀_J, hleft_ok⟩ :=
    perturb_left_linear_barrier hf hf_pos hu hα hδ₀ hε₀ hv₀ hmain
  have hv_J_mem : v_J ∈ Ioo uPlus uMinus := ⟨hv_J_L.1, hv_J_L.2.trans hv_L.2⟩
  obtain ⟨h_tilde, h_tilde', r_δ₂, r_ε₂, M_ht, c_φ, v_R, hr_δ₂, hr_ε₂, _, hc_φ_pos, hv_R,
    hh_t_deriv, hM_ht_bd, hht_J, hht_cont, htilde_slope, hright_ok⟩ :=
    perturb_right_exponential_barrier hf hf_pos hu hα hδ₀ hε₀_pos hv_J_mem hv₀ hh₀_J
  have hθ_pos : 0 < thetaPlus f uPlus uMinus δ₀ ε₀ := thetaPlus_pos hf hf_pos hu hδ₀
  refine ⟨min r_δ₁ r_δ₂, lt_min hr_δ₁ hr_δ₂, min r_ε₁ r_ε₂, lt_min hr_ε₁ hr_ε₂,
    fun δ ε hδ_bd hε_bd ↦ ?_⟩
  obtain ⟨hδ_pos, hε_pos, hbar_lin⟩ :=
    hleft_ok δ ε (hδ_bd.trans (min_le_left _ _)) (hε_bd.trans (min_le_left _ _))
  obtain ⟨hθ_lt, hbar_tilde⟩ :=
    hright_ok δ ε (hδ_bd.trans (min_le_right _ _)) (hε_bd.trans (min_le_right _ _))
  obtain ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, hγ₀_slope⟩ :=
    exists_unstableTail_uMinus hf hf_pos hu hα hδ_pos hε_pos.le
  have h1_nhds : Tendsto (fun t ↦ (γ₀ t).1) atBot (𝓝[<] uMinus) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousAt.tendsto.comp hγ₀_lim)
      (eventually_atBot.mpr ⟨0, fun t ht ↦ (hγ₀_mem t ht).1.2⟩)
  set θ_mid : ℝ := (1 + 3 * c_φ / 4) * thetaPlus f uPlus uMinus δ₀ ε₀
  have hθ_lt_mid : thetaPlus f uPlus uMinus δ ε < θ_mid := by
    dsimp only [θ_mid]; linarith [mul_pos hc_φ_pos hθ_pos]
  have hmid_lt_lim : θ_mid < (1 + c_φ) * thetaPlus f uPlus uMinus δ₀ ε₀ := by
    dsimp only [θ_mid]; linarith [mul_pos hc_φ_pos hθ_pos]
  have hev_init : ∀ᶠ t in atBot,
      v_R < (γ₀ t).1 ∧ (γ₀ t).2 / ((γ₀ t).1 - uMinus) < θ_mid ∧
        θ_mid < -h_tilde (γ₀ t).1 / ((γ₀ t).1 - uMinus) :=
    ((continuous_fst.continuousAt.tendsto.comp hγ₀_lim).eventually (Ioi_mem_nhds hv_R.2)).and
      ((hγ₀_slope.eventually (Iio_mem_nhds hθ_lt_mid)).and
        ((htilde_slope.comp h1_nhds).eventually (Ioi_mem_nhds hmid_lt_lim)))
  obtain ⟨T, hT_prop⟩ := (hev_init.and (eventually_le_atBot 0)).exists
  obtain ⟨hγ₀_s_d, hγ₀_s_lim, hγ₀_s_mem⟩ :=
    unstableTail_shift hT_prop.2 hγ₀_d hγ₀_lim hγ₀_mem
  have hγ₀_0_gt : v_J < (γ₀ (0 + T)).1 := by rw [zero_add]; exact hv_R.1.trans hT_prop.1.1
  have hγ₀_0_trap : -h_tilde (γ₀ (0 + T)).1 ≤ (γ₀ (0 + T)).2 := by
    rw [zero_add]
    have hx_neg : (γ₀ T).1 - uMinus < 0 := sub_neg.mpr (hγ₀_mem T hT_prop.2).1.2
    have hm := mul_lt_mul_of_neg_right (hT_prop.1.2.1.trans hT_prop.1.2.2) hx_neg
    rw [div_mul_cancel₀ _ hx_neg.ne, div_mul_cancel₀ _ hx_neg.ne] at hm
    exact hm.le
  refine exists_monotoneTW_of_compact_trapping hf hf_pos hu hα hδ_pos hε_pos.le
    hγ₀_s_d hγ₀_s_lim hγ₀_s_mem ?_
  intro T_end γ hT_end hγ_0 hγ_d hγ_mem hlim1
  have hγ_cont : ContinuousOn γ (Ico 0 T_end) := fun t ht ↦
    ((hγ_d t ht).continuousWithinAt).mono fun s hs ↦ hs.1
  have hanti_γ : StrictAntiOn (fun t ↦ (γ t).1) (Ico 0 T_end) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 T_end)
      (continuous_fst.comp_continuousOn hγ_cont) fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have hd_at := (hγ_d t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
    have hd1 : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
      have hc := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t hd_at
      change HasDerivAt (fun s ↦ (γ s).1) (twSysField f uPlus uMinus α δ ε (γ t)).1 t at hc
      simpa only [twSysField_apply] using hc
    rw [hd1.deriv]
    exact (hγ_mem t ⟨ht.1.le, ht.2⟩).2
  obtain ⟨t_near, ht_near, ht_near_lt⟩ := ((hlim1.eventually (Iio_mem_nhds hv_J_L.1)).and
    (Ioo_mem_nhdsLT hT_end)).exists
  obtain ⟨t_J, ht_J_mem, ht_J_eq⟩ := intermediate_value_Icc' ht_near_lt.1.le
    (continuous_fst.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_near_lt.2)))
    ⟨ht_near.le, show v_J ≤ (Prod.fst ∘ γ) 0 by simpa [hγ_0] using hγ₀_0_gt.le⟩
  change (γ t_J).1 = v_J at ht_J_eq
  have ht_J_pos : 0 < t_J := lt_of_le_of_ne ht_J_mem.1 fun heq ↦ by
    rw [← heq, hγ_0] at ht_J_eq; linarith [hγ₀_0_gt]
  have ht_J_lt : t_J < T_end := ht_J_mem.2.trans_lt ht_near_lt.2
  have hv_mem_left : ∀ t ∈ Ico 0 t_J, (γ t).1 ∈ Ioo v_J uMinus := fun t ht ↦ by
    have hlt := hanti_γ ⟨ht.1, ht.2.trans ht_J_lt⟩ ⟨ht_J_pos.le, ht_J_lt⟩ ht.2
    dsimp only at hlt
    rw [ht_J_eq] at hlt
    exact ⟨hlt, (hγ_mem t ⟨ht.1, ht.2.trans ht_J_lt⟩).1.2⟩
  have htrap_1 := trap_above_barrier hα hδ_pos hε_pos.le ht_J_pos hh_t_deriv hM_ht_bd
    hbar_tilde (fun t ht ↦ hγ_d t ⟨ht.1, ht.2.trans ht_J_lt⟩) hv_mem_left
    (by simpa [hγ_0] using hγ₀_0_trap)
  have ht_J_trap : -h_tilde v_J ≤ (γ t_J).2 := by
    have hcont2 := (continuous_snd.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_J_lt)))
      t_J ⟨ht_J_pos.le, le_rfl⟩
    have hcont1 := (continuous_fst.comp_continuousOn (hγ_cont.mono (Icc_subset_Ico_right ht_J_lt)))
      t_J ⟨ht_J_pos.le, le_rfl⟩
    have hlim_ht : Tendsto (fun t ↦ -h_tilde (γ t).1) (𝓝[<] t_J) (𝓝 (-h_tilde v_J)) := by
      have h1 : Tendsto (fun t ↦ (γ t).1) (𝓝[<] t_J) (𝓝 v_J) := by
        rw [← ht_J_eq]
        exact hcont1.tendsto.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht_J_pos)
            fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))
      exact (hht_cont.tendsto.comp h1).neg
    have hlim_snd : Tendsto (fun t ↦ (γ t).2) (𝓝[<] t_J) (𝓝 (γ t_J).2) :=
      hcont2.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht_J_pos)
        fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))
    exact le_of_tendsto_of_tendsto hlim_ht hlim_snd
      (eventually_of_mem (Ioo_mem_nhdsLT ht_J_pos) fun t ht ↦ htrap_1 t ⟨ht.1.le, ht.2⟩)
  have ht_J_lin_init : -(B * ((γ (t_J + 0)).1 - uPlus)) ≤ (γ (t_J + 0)).2 := by
    rw [add_zero, ht_J_eq]
    linarith [ht_J_trap, hht_J]
  set T_rem : ℝ := T_end - t_J
  have hT_rem : 0 < T_rem := sub_pos.mpr ht_J_lt
  let γ_rem : ℝ → ℝ × ℝ := fun s ↦ γ (t_J + s)
  have hγ_rem_d : ∀ s ∈ Ico 0 T_rem,
      HasDerivWithinAt γ_rem (twSysField f uPlus uMinus α δ ε (γ_rem s)) (Ici 0) s :=
    fun s hs ↦ by
      have hsub : MapsTo (fun r : ℝ ↦ t_J + r) (Ici 0) (Ici 0) := fun r hr ↦ by
        have : 0 ≤ r := hr; exact add_nonneg ht_J_pos.le this
      have hlin : HasDerivWithinAt (fun r : ℝ ↦ t_J + r) 1 (Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_add t_J).hasDerivWithinAt
      have hd := (hγ_d (t_J + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).scomp s hlin hsub
      simpa [γ_rem, Function.comp_def, one_smul] using hd
  have hγ_rem_mem : ∀ s ∈ Ico 0 T_rem, (γ_rem s).1 ∈ Ioo uPlus v_L := fun s hs ↦ by
    have hlo := (hγ_mem (t_J + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.1
    have hhi : (γ (t_J + s)).1 ≤ v_J := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [add_zero, ht_J_eq]
      · have hlt := hanti_γ (a := t_J) (b := t_J + s) ⟨ht_J_pos.le, ht_J_lt⟩
          ⟨by linarith [hs.1, ht_J_pos], by dsimp only [T_rem] at hs; linarith [hs.2]⟩
          (by linarith [hs_pos])
        linarith [ht_J_eq]
    exact ⟨hlo, hhi.trans_lt hv_J_L.2⟩
  have htrap_2 := trap_above_barrier hα hδ_pos hε_pos.le hT_rem
    (h := fun x ↦ B * (x - uPlus)) (h' := fun _ ↦ B) (M_h := B)
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).sub_const uPlus).const_mul B)
    (fun _ _ ↦ (abs_of_pos hB_pos).le) hbar_lin hγ_rem_d hγ_rem_mem ht_J_lin_init
  have hlow_lim : Tendsto (fun t ↦ -(B * ((γ t).1 - uPlus))) (𝓝[<] T_end) (𝓝 0) := by
    simpa using ((hlim1.sub_const uPlus).const_mul B).neg
  have hev_sand : ∀ᶠ t in 𝓝[<] T_end, -(B * ((γ t).1 - uPlus)) ≤ (γ t).2 ∧ (γ t).2 ≤ 0 := by
    refine eventually_of_mem (Ioo_mem_nhdsLT ht_J_lt) fun t ht ↦ ?_
    have hs_mem : t - t_J ∈ Ico 0 T_rem :=
      ⟨by linarith [ht.1], by dsimp only [T_rem]; linarith [ht.2]⟩
    have h2 := htrap_2 (t - t_J) hs_mem
    have heq : t_J + (t - t_J) = t := by ring
    dsimp only [γ_rem] at h2
    rw [heq] at h2
    exact ⟨h2, (hγ_mem t ⟨(ht_J_pos.trans ht.1).le, ht.2⟩).2.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (hev_sand.mono fun _ h ↦ h.1) (hev_sand.mono fun _ h ↦ h.2)

end Papers.arxiv_2408_14631

end
