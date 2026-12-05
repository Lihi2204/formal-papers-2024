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

public import Papers.arxiv_2408_14631.SideMainContinuity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linear Determinacy for Large `\delta` and Flux Peak Identities (`\alpha \ge 0`)

First half of the completion of Section `\ref{gen}` of `MBCG.tex` (`\label{theolin}` and the
`\alpha = 0` remark), together with `ampMaxA` / `hadelerRotheH` flux-maximum identities:

- Linear determinacy for all `\delta > 0` when `\alpha = 0` (`epsMin_eq_linearThreshold_at_zero`,
  `deltaAlpha_at_zero`);
- Large-`\delta` linear determinacy `\epsilon_{\min}(\alpha, \delta) = \epsilon_0(\delta)` for
  `\delta \ge \delta_\alpha` and monotonicity of `\alpha \mapsto \delta_\alpha`
  (`exists_linearlyDetermined_large_delta`, `isLinearlyDetermined_of_ge_deltaAlpha`,
  `deltaAlpha_mono`, Theorem `\ref{theolin}`);
- Hadeler-Rothe flux maximum `ampMaxA` and `hadelerRotheH` identities (`ampMaxA_pos`,
  `hadelerRotheH_pos`, `ampMaxA_mul_hadelerRotheH`, `rosenauFlux_at_peak`,
  `strictMonoOn_rosenauFlux_of_half_lt`, `strictAntiOn_rosenauFlux_of_half_lt`,
  `rosenauFlux_le_ampMaxA`).

## Main declarations

- `epsMin_eq_linearThreshold_at_zero`, `deltaAlpha_at_zero`
- `exists_linearlyDetermined_large_delta`, `isLinearlyDetermined_of_gt_deltaAlpha`,
  `isLinearlyDetermined_of_ge_deltaAlpha`, `deltaAlpha_mono`
- `ampMaxA_pos`, `hadelerRotheH_pos`, `ampMaxA_mul_hadelerRotheH`, `rosenauFlux_at_peak`,
  `strictMonoOn_rosenauFlux_of_half_lt`, `strictAntiOn_rosenauFlux_of_half_lt`,
  `rosenauFlux_le_ampMaxA`

## Source correspondence

- `MBCG.tex`, `\label{gen}` (`arXiv:2408.14631`):
  - Theorem `\ref{theolin}` and Remark (`\alpha = 0`): `epsMin_eq_linearThreshold_at_zero`,
    `exists_linearlyDetermined_large_delta`, `isLinearlyDetermined_of_ge_deltaAlpha`,
    `deltaAlpha_mono`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section LinearDeterminacy

private lemma rpow_one_add_le_linear {α u : ℝ} (hα : 0 ≤ α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ α ≤ 1 + (α * max 1 (2 ^ α)) * u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · have hderiv : ∀ t ∈ Icc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ ↦ (1 + s) ^ α) (α * (1 + t) ^ (α - 1)) t := fun t ht ↦ by
      have ht_pos : 0 < 1 + t := by linarith [ht.1]
      have hd := ((hasDerivAt_id' t).const_add (1 : ℝ)).rpow_const (p := α) (Or.inl ht_pos.ne')
      refine hd.congr_deriv ?_
      ring
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ α) (Icc 0 u) := fun t ht ↦
      (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (1 + s) ^ α)
      (fun t ↦ α * (1 + t) ^ (α - 1)) hu_pos hcont fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩
    have hξ_ge : (1 : ℝ) ≤ 1 + ξ := by linarith [hξ.1]
    have hξ_le : 1 + ξ ≤ 2 := by linarith [hξ.2]
    have hpow_bd : (1 + ξ) ^ (α - 1) ≤ max 1 (2 ^ α) := by
      rcases le_or_gt α 1 with hα1 | hα1
      · have h1 : (1 + ξ) ^ (α - 1) ≤ (1 : ℝ) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one hξ_ge (by linarith)
        rw [Real.one_rpow] at h1
        exact h1.trans (le_max_left _ _)
      · have h1 : (1 + ξ) ^ (α - 1) ≤ 2 ^ (α - 1) :=
          Real.rpow_le_rpow (by positivity) hξ_le (by linarith)
        have h2 : (2 : ℝ) ^ (α - 1) ≤ 2 ^ α :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact (h1.trans h2).trans (le_max_right _ _)
    have hsl : ((1 + u) ^ α - (1 + 0) ^ α) / (u - 0) = α * (1 + ξ) ^ (α - 1) := hξ_eq.symm
    rw [add_zero, Real.one_rpow, sub_zero] at hsl
    have hmul := congrArg (fun x ↦ x * u) hsl
    rw [div_mul_cancel₀ _ hu_pos.ne'] at hmul
    have hbd : α * (1 + ξ) ^ (α - 1) * u ≤ α * max 1 (2 ^ α) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_bd hα) hu_pos.le
    linarith

theorem reactionG_barrier_of_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε_ge : linearThreshold f uPlus uMinus δ ≤ ε)
    (hK_le : ∀ x ∈ Ioo uPlus uMinus,
      (-deriv (reactionG f uPlus uMinus) x /
        Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus) +
        Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) *
        (1 + reactionG f uPlus uMinus x ^ 2 /
          (δ * (-deriv (reactionG f uPlus uMinus) uPlus))) ^ α ≤
      2 * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus)) :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
  set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have ha : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  have hε_pos : 0 < ε := (linearThreshold_pos hf hf_pos hu hδ).trans_le hε_ge
  set D : ℝ := Real.sqrt δ * Real.sqrt a
  have hD : 0 < D := mul_pos (Real.sqrt_pos.mpr hδ) (Real.sqrt_pos.mpr ha)
  have hD2 : D ^ 2 = δ * a := by
    calc D ^ 2 = Real.sqrt δ ^ 2 * Real.sqrt a ^ 2 := by dsimp only [D]; ring
      _ = δ * a := by rw [Real.sq_sqrt hδ.le, Real.sq_sqrt ha.le]
  let h : ℝ → ℝ := fun x ↦ -reactionG f uPlus uMinus x / D
  let h' : ℝ → ℝ := fun x ↦ -deriv (reactionG f uPlus uMinus) x / D
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).differentiable (by norm_num)
  have hh_deriv : ∀ x ∈ Ioo uPlus uMinus, HasDerivAt h (h' x) x := fun x _ ↦ by
    have hd : HasDerivAt (reactionG f uPlus uMinus) (deriv (reactionG f uPlus uMinus) x) x := by
      rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus x
    exact hd.neg.div_const D
  have hh'_cont : Continuous (fun x ↦ |h' x|) :=
    (((contDiff_reactionG hf uPlus uMinus).continuous_deriv (by norm_num)).neg.div_const D).abs
  obtain ⟨M_h_raw, hMh⟩ := isCompact_Icc.bddAbove_image hh'_cont.continuousOn
  set M_h : ℝ := max M_h_raw 1
  have hMh_bd : ∀ x ∈ Ioo uPlus uMinus, |h' x| ≤ M_h := fun x hx ↦
    (hMh ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩).trans (le_max_left _ _)
  have hθ_lt_h' : thetaPlus f uPlus uMinus δ ε < -h' uMinus := by
    have hθ_lt := thetaPlus_lt_div hf hf_pos hu hδ hε_pos
    have hε_gt_D : 2 * D ≤ ε := by
      rw [linearThreshold_def] at hε_ge
      dsimp only [a, D]
      linarith
    have hdiv_le : deriv (reactionG f uPlus uMinus) uMinus / ε ≤
        deriv (reactionG f uPlus uMinus) uMinus / (2 * D) :=
      div_le_div_of_nonneg_left (deriv_reactionG_uMinus_pos hf hf_pos hu).le
        (by positivity) hε_gt_D
    have hlt_half : deriv (reactionG f uPlus uMinus) uMinus / (2 * D) <
        deriv (reactionG f uPlus uMinus) uMinus / D := by
      have hg_pos := deriv_reactionG_uMinus_pos hf hf_pos hu
      rw [div_lt_div_iff_of_pos_left hg_pos (by positivity) hD]
      linarith
    have heq : -h' uMinus = deriv (reactionG f uPlus uMinus) uMinus / D := by
      dsimp only [h']; ring
    linarith
  obtain ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, hγ₀_slope⟩ :=
    exists_unstableTail_uMinus hf hf_pos hu hα hδ hε_pos.le
  have hh_lim : Tendsto (fun x ↦ -h x / (x - uMinus)) (𝓝[<] uMinus) (𝓝 (-h' uMinus)) := by
    have hh_um : HasDerivAt h (h' uMinus) uMinus := by
      have hd : HasDerivAt (reactionG f uPlus uMinus)
          (deriv (reactionG f uPlus uMinus) uMinus) uMinus := by
        rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus uMinus
      exact hd.neg.div_const D
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hh_um).mono_left
      (nhdsWithin_mono (s := Iio uMinus) (t := {uMinus}ᶜ) uMinus
        fun _ hx ↦ mem_compl_singleton_iff.mpr (ne_of_lt (mem_Iio.mp hx)))
    have h2 : Tendsto (fun x ↦ h x / (x - uMinus)) (𝓝[<] uMinus) (𝓝 (h' uMinus)) := by
      refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun x _ ↦ ?_)
      have h0 : h uMinus = 0 := by simp [h]
      rw [slope_def_field, h0, sub_zero]
    exact h2.neg.congr fun x ↦ by rw [neg_div]
  have h1_nhds : Tendsto (fun t ↦ (γ₀ t).1) atBot (𝓝[<] uMinus) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousAt.tendsto.comp hγ₀_lim)
      (eventually_atBot.mpr ⟨0, fun t ht ↦ (hγ₀_mem t ht).1.2⟩)
  set θ_mid : ℝ := (thetaPlus f uPlus uMinus δ ε + (-h' uMinus)) / 2
  have hev : ∀ᶠ t in atBot,
      (γ₀ t).2 / ((γ₀ t).1 - uMinus) < θ_mid ∧
        θ_mid < -h (γ₀ t).1 / ((γ₀ t).1 - uMinus) :=
    (hγ₀_slope.eventually (Iio_mem_nhds (by dsimp only [θ_mid]; linarith))).and
      ((hh_lim.comp h1_nhds).eventually (Ioi_mem_nhds (by dsimp only [θ_mid]; linarith)))
  obtain ⟨T, hT_prop⟩ := (hev.and (eventually_le_atBot 0)).exists
  obtain ⟨hγ₀_s_d, hγ₀_s_lim, hγ₀_s_mem⟩ :=
    unstableTail_shift hT_prop.2 hγ₀_d hγ₀_lim hγ₀_mem
  have hinit : -h (γ₀ (0 + T)).1 ≤ (γ₀ (0 + T)).2 := by
    rw [zero_add]
    have hx_neg : (γ₀ T).1 - uMinus < 0 := sub_neg.mpr (hγ₀_mem T hT_prop.2).1.2
    have hmul := mul_lt_mul_of_neg_right (hT_prop.1.1.trans hT_prop.1.2) hx_neg
    rw [div_mul_cancel₀ _ hx_neg.ne, div_mul_cancel₀ _ hx_neg.ne] at hmul
    exact hmul.le
  have hh_up : h uPlus = 0 := by
    change -reactionG f uPlus uMinus uPlus / D = 0
    rw [reactionG_uPlus hu.ne, neg_zero, zero_div]
  refine exists_monotoneTW_of_barrier hf hf_pos hu hα hδ hε_pos.le hγ₀_s_d hγ₀_s_lim hγ₀_s_mem
    ⟨(hγ₀_s_mem 0 le_rfl).1.2, le_rfl⟩ (h := h) (h' := h') (M_h := M_h) hh_deriv
    (hg1.continuous.neg.div_const D).continuousAt.continuousWithinAt
    hh_up hMh_bd (fun x hx ↦ ?_) hinit
  have hg_neg := reactionG_neg_on_Ioo hf hf_pos hu hx
  have hhx_pos : 0 < h x := div_pos (neg_pos.mpr hg_neg) hD
  have hpow_pos : 0 < (1 + h x ^ 2) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hK_x := hK_le x hx
  have hsq_eq : h x ^ 2 = reactionG f uPlus uMinus x ^ 2 / (δ * a) := by
    dsimp only [h]; rw [div_pow, neg_sq, hD2]
  have hdiv_ge : 2 * Real.sqrt a ≤ ε / Real.sqrt δ := by
    have hlin : 2 * Real.sqrt δ * Real.sqrt a ≤ ε := by simpa [linearThreshold_def, a] using hε_ge
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hδ)).mpr (by linarith)
  have hcomb : (-deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a) *
      (1 + h x ^ 2) ^ α ≤ ε / Real.sqrt δ := by
    rw [hsq_eq]; exact hK_x.trans hdiv_ge
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (mul_nonneg (hhx_pos.le) (div_nonneg (Real.sqrt_pos.mpr hδ).le hpow_pos.le))
  have hlhs : (-deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a) *
      (1 + h x ^ 2) ^ α * (h x * (Real.sqrt δ / (1 + h x ^ 2) ^ α)) =
      δ * h' x * h x - reactionG f uPlus uMinus x := by
    have heq1 : (1 + h x ^ 2) ^ α * (h x * (Real.sqrt δ / (1 + h x ^ 2) ^ α)) =
        h x * Real.sqrt δ := by field_simp [hpow_pos.ne']
    rw [mul_assoc, heq1]
    have ha_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hδ_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    have h1 : (-deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a) *
        (h x * Real.sqrt δ) =
        (-deriv (reactionG f uPlus uMinus) x * (-reactionG f uPlus uMinus x) / a -
          reactionG f uPlus uMinus x) := by
      dsimp only [h, D]
      have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      field_simp [ha_ne, hδ_ne]
      rw [hsqa]
      ring
    have h2 : δ * h' x * h x - reactionG f uPlus uMinus x =
        (-deriv (reactionG f uPlus uMinus) x * (-reactionG f uPlus uMinus x) / a -
          reactionG f uPlus uMinus x) := by
      dsimp only [h, h', D]
      have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      have hsqd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      field_simp [ha_ne, hδ_ne]
      rw [hsqa, hsqd]
      ring
    rw [h1, h2]
  have hrhs : (ε / Real.sqrt δ) * (h x * (Real.sqrt δ / (1 + h x ^ 2) ^ α)) =
      ε * rosenauFlux α (h x) := by
    rw [rosenauFlux_apply]
    have hδ_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    field_simp [hδ_ne, hpow_pos.ne']
  linarith

/-- Remark (`MBCG.tex:712-715`): when `\alpha = 0` (the KPP case), `\epsilon_{\min}(0, \delta) =
\epsilon_0(\delta)` for every `\delta > 0`. -/
theorem epsMin_eq_linearThreshold_at_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus δ : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) : epsMin f uPlus uMinus 0 δ = linearThreshold f uPlus uMinus δ := by
  refine le_antisymm ?_ (epsMin_ge_linearThreshold hf hf_pos hu le_rfl hδ)
  have hex : IsMonotoneTravellingWave f uPlus uMinus 0 δ (linearThreshold f uPlus uMinus δ) := by
    refine reactionG_barrier_of_bound hf hf_pos hu le_rfl hδ le_rfl fun x hx ↦ ?_
    rw [Real.rpow_zero, mul_one]
    have hg'_mono : StrictMono (deriv (reactionG f uPlus uMinus)) :=
      strictMono_of_deriv_pos fun u ↦ by
        have h2 : iteratedDeriv 2 (reactionG f uPlus uMinus) u =
            deriv (deriv (reactionG f uPlus uMinus)) u := by
          rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
        rw [← h2, iteratedDeriv_two_reactionG hf uPlus uMinus u]
        exact hf_pos u
    have hgt : deriv (reactionG f uPlus uMinus) uPlus < deriv (reactionG f uPlus uMinus) x :=
      hg'_mono hx.1
    set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
    have ha : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
    have hdiv : -deriv (reactionG f uPlus uMinus) x / Real.sqrt a ≤ a / Real.sqrt a :=
      div_le_div_of_nonneg_right (by dsimp only [a]; linarith) (Real.sqrt_nonneg a)
    have hsq : a / Real.sqrt a = Real.sqrt a := by
      rw [div_eq_iff (Real.sqrt_pos.mpr ha).ne', Real.mul_self_sqrt ha.le]
    linarith
  exact (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu le_rfl hδ
    (linearThreshold_pos hf hf_pos hu hδ).le).mp hex

theorem deltaAlpha_at_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    deltaAlpha f uPlus uMinus 0 = 0 := by
  rw [deltaAlpha_def]
  let S : Set ℝ := {d : ℝ | 0 < d ∧
    ∀ δ ≥ d, epsMin f uPlus uMinus 0 δ = linearThreshold f uPlus uMinus δ}
  have hmem : ∀ {d : ℝ}, 0 < d → d ∈ S := fun hd ↦
    ⟨hd, fun δ hδ_ge ↦ epsMin_eq_linearThreshold_at_zero hf hf_pos hu (hd.trans_le hδ_ge)⟩
  have hlb : ∀ d ∈ S, (0 : ℝ) ≤ d := fun _ h ↦ h.1.le
  change sInf S = 0
  refine le_antisymm (le_of_forall_pos_le_add fun d hd ↦ ?_)
    (le_csInf ⟨1, hmem one_pos⟩ hlb)
  have hle : sInf S ≤ d := csInf_le ⟨0, hlb⟩ (hmem hd)
  linarith

/-- Theorem `\ref{theolin}` (`MBCG.tex:632-705`, part 1): for any `\alpha \ge 0`, there exists
`d > 0` such that `\epsilon_{\min}(\alpha, \delta) = \epsilon_0(\delta)` for all `\delta \ge d`. -/
theorem exists_linearlyDetermined_large_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) :
    ∃ d > 0, ∀ δ ≥ d, IsLinearlyDetermined f uPlus uMinus α δ := by
  set a : ℝ := -deriv (reactionG f uPlus uMinus) uPlus
  have ha : 0 < a := neg_pos.mpr (deriv_reactionG_uPlus_neg hf hf_pos hu)
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h2f_cont : Continuous (iteratedDeriv 2 f) :=
    hf.continuous_iteratedDeriv (m := 2) le_rfl
  obtain ⟨x_c, _, hx_c_min⟩ := isCompact_Icc.exists_isMinOn ⟨uPlus, le_rfl, hu.le⟩
    h2f_cont.continuousOn
  set C : ℝ := iteratedDeriv 2 f x_c
  have hC_pos : 0 < C := hf_pos x_c
  have hg'_cont : Continuous (fun x ↦ |deriv (reactionG f uPlus uMinus) x|) :=
    ((contDiff_reactionG hf uPlus uMinus).continuous_deriv (by norm_num)).abs
  obtain ⟨M_1_raw, hM1⟩ := isCompact_Icc.bddAbove_image hg'_cont.continuousOn
  set M_1 : ℝ := max M_1_raw 1
  have hM1_pos : 0 < M_1 := by positivity
  set S : ℝ := maxNegG f uPlus uMinus
  have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
  obtain ⟨uBar, ⟨-, -, -, -, hmin, hS_eq⟩, -⟩ :=
    exists_unique_minimizer_reactionG hf hf_pos hu
  set K_c : ℝ := α * max 1 (2 ^ α) * M_1 * S / a
  have hKc_nn : 0 ≤ K_c := by positivity
  set d : ℝ := max (max 1 (S ^ 2 / a)) (2 * a * K_c / C + 1)
  have hd_pos : 0 < d := by positivity
  refine ⟨d, hd_pos, fun δ hδ_ge ↦ ?_⟩
  have hδ_pos : 0 < δ := hd_pos.trans_le hδ_ge
  rw [isLinearlyDetermined_iff]
  refine le_antisymm ?_ (epsMin_ge_linearThreshold hf hf_pos hu hα hδ_pos)
  have hex : IsMonotoneTravellingWave f uPlus uMinus α δ (linearThreshold f uPlus uMinus δ) := by
    refine reactionG_barrier_of_bound hf hf_pos hu hα hδ_pos le_rfl fun x hx ↦ ?_
    have hdx : 0 < x - uPlus := sub_pos.mpr hx.1
    by_cases hsign : -deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a ≤ 0
    · have hpow_nn : 0 ≤ (1 + reactionG f uPlus uMinus x ^ 2 / (δ * a)) ^ α := by positivity
      exact (mul_nonpos_of_nonpos_of_nonneg hsign hpow_nn).trans (by positivity)
    · have hsign_pos : 0 < -deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a :=
        not_le.mp hsign
      have hg'_deriv : ∀ t ∈ Icc uPlus x,
          HasDerivAt (deriv (reactionG f uPlus uMinus)) (iteratedDeriv 2 f t) t := fun t _ ↦
        hasDerivAt_deriv_reactionG hf uPlus uMinus t
      have hg'_c : ContinuousOn (deriv (reactionG f uPlus uMinus)) (Icc uPlus x) := fun t _ ↦
        (hasDerivAt_deriv_reactionG hf uPlus uMinus t).continuousAt.continuousWithinAt
      obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope (deriv (reactionG f uPlus uMinus))
        (iteratedDeriv 2 f) hx.1 hg'_c fun t ht ↦ hg'_deriv t ⟨ht.1.le, ht.2.le⟩
      have hC_le : C ≤ iteratedDeriv 2 f ξ₁ :=
        hx_c_min ⟨hξ₁.1.le, hξ₁.2.le.trans hx.2.le⟩
      have hmul1 : C * (x - uPlus) ≤ deriv (reactionG f uPlus uMinus) x + a := by
        have h1 : deriv (reactionG f uPlus uMinus) x - deriv (reactionG f uPlus uMinus) uPlus =
            iteratedDeriv 2 f ξ₁ * (x - uPlus) := by
          have := congrArg (fun u ↦ u * (x - uPlus)) hξ₁_eq.symm
          rwa [div_mul_cancel₀ _ hdx.ne'] at this
        have h2 : deriv (reactionG f uPlus uMinus) uPlus = -a := by dsimp only [a]; ring
        nlinarith
      have hlin_bd : -deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a ≤
          2 * Real.sqrt a - (C / Real.sqrt a) * (x - uPlus) := by
        have ha_eq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        have heq : -deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a =
            2 * Real.sqrt a - (deriv (reactionG f uPlus uMinus) x + a) / Real.sqrt a := by
          field_simp [hsqa_pos.ne']; rw [ha_eq]; ring
        rw [heq]
        have hdiv : (C / Real.sqrt a) * (x - uPlus) ≤
            (deriv (reactionG f uPlus uMinus) x + a) / Real.sqrt a := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hmul1 hsqa_pos.le
        linarith
      have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
      have hg_c : ContinuousOn (reactionG f uPlus uMinus) (Icc uPlus x) :=
        (contDiff_reactionG hf uPlus uMinus).continuous.continuousOn
      obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope (reactionG f uPlus uMinus)
        (deriv (reactionG f uPlus uMinus)) hx.1 hg_c fun t _ ↦ by
          rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus t
      have hg_abs_x : -reactionG f uPlus uMinus x ≤ M_1 * (x - uPlus) := by
        have h1 : reactionG f uPlus uMinus x - reactionG f uPlus uMinus uPlus =
            deriv (reactionG f uPlus uMinus) ξ₂ * (x - uPlus) := by
          have := congrArg (fun u ↦ u * (x - uPlus)) hξ₂_eq.symm
          rwa [div_mul_cancel₀ _ hdx.ne'] at this
        rw [reactionG_uPlus hu.ne, sub_zero] at h1
        have h2 : |deriv (reactionG f uPlus uMinus) ξ₂| ≤ M_1 :=
          (hM1 ⟨ξ₂, ⟨hξ₂.1.le, hξ₂.2.le.trans hx.2.le⟩, rfl⟩).trans (le_max_left _ _)
        have h3 := abs_le.mp h2
        nlinarith
      have hg_S_x : -reactionG f uPlus uMinus x ≤ S := by
        have hm := hmin x ⟨hx.1.le, hx.2.le⟩
        linarith [hS_eq]
      have hg_sq_bd : reactionG f uPlus uMinus x ^ 2 ≤ M_1 * S * (x - uPlus) := by
        have hg_pos : 0 ≤ -reactionG f uPlus uMinus x :=
          (neg_pos.mpr (reactionG_neg_on_Ioo hf hf_pos hu hx)).le
        calc reactionG f uPlus uMinus x ^ 2
            = (-reactionG f uPlus uMinus x) * (-reactionG f uPlus uMinus x) := by ring
          _ ≤ (M_1 * (x - uPlus)) * S := mul_le_mul hg_abs_x hg_S_x hg_pos (by positivity)
          _ = M_1 * S * (x - uPlus) := by ring
      have hu_le1 : reactionG f uPlus uMinus x ^ 2 / (δ * a) ≤ 1 := by
        have hd_ge1 : S ^ 2 / a ≤ δ :=
          ((le_max_right (1 : ℝ) (S ^ 2 / a)).trans (le_max_left _ _)).trans hδ_ge
        have hS2 : S ^ 2 ≤ δ * a := (div_le_iff₀ ha).mp hd_ge1
        have hsq_le_S2 : reactionG f uPlus uMinus x ^ 2 ≤ S ^ 2 := by
          have hg_pos : 0 ≤ -reactionG f uPlus uMinus x :=
            (neg_pos.mpr (reactionG_neg_on_Ioo hf hf_pos hu hx)).le
          calc reactionG f uPlus uMinus x ^ 2
              = (-reactionG f uPlus uMinus x) ^ 2 := by ring
            _ ≤ S ^ 2 := pow_le_pow_left₀ hg_pos hg_S_x 2
        exact (div_le_one (by positivity)).mpr (hsq_le_S2.trans hS2)
      have hrpow_bd := rpow_one_add_le_linear hα (by positivity) hu_le1
      have hpow_le_dx : (1 + reactionG f uPlus uMinus x ^ 2 / (δ * a)) ^ α ≤
          1 + (K_c / δ) * (x - uPlus) := by
        have h1 : α * max 1 (2 ^ α) * (reactionG f uPlus uMinus x ^ 2 / (δ * a)) ≤
            (K_c / δ) * (x - uPlus) := by
          have hm := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hg_sq_bd (by positivity : 0 ≤ δ * a))
            (by positivity : 0 ≤ α * max 1 (2 ^ α))
          have heq : α * max 1 (2 ^ α) * (M_1 * S * (x - uPlus) / (δ * a)) =
              (K_c / δ) * (x - uPlus) := by
            dsimp only [K_c]; field_simp [ha.ne', hδ_pos.ne']
          linarith
        linarith
      have hd_ge2 : 2 * a * K_c / C ≤ δ :=
        (by linarith [le_max_right (max 1 (S ^ 2 / a)) (2 * a * K_c / C + 1)] :
          2 * a * K_c / C ≤ d).trans hδ_ge
      have hslope_le : 2 * Real.sqrt a * (K_c / δ) ≤ C / Real.sqrt a := by
        have h1 : 2 * a * K_c ≤ δ * C := (div_le_iff₀ hC_pos).mp hd_ge2
        have h2 : 2 * (Real.sqrt a * Real.sqrt a) * K_c ≤ C * δ := by
          rw [Real.mul_self_sqrt ha.le]; linarith
        rw [mul_div_assoc', div_le_div_iff₀ hδ_pos hsqa_pos]
        linarith
      have hprod1 : (-deriv (reactionG f uPlus uMinus) x / Real.sqrt a + Real.sqrt a) *
          (1 + reactionG f uPlus uMinus x ^ 2 / (δ * a)) ^ α ≤
          (2 * Real.sqrt a - (C / Real.sqrt a) * (x - uPlus)) *
            (1 + (K_c / δ) * (x - uPlus)) :=
        mul_le_mul hlin_bd hpow_le_dx (by positivity) (by linarith)
      have hprod2 : (2 * Real.sqrt a - (C / Real.sqrt a) * (x - uPlus)) *
          (1 + (K_c / δ) * (x - uPlus)) ≤ 2 * Real.sqrt a := by
        have hlin_diff : (2 * Real.sqrt a * (K_c / δ) - C / Real.sqrt a) * (x - uPlus) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hdx.le
        have hquad_nn : 0 ≤ (C / Real.sqrt a) * (K_c / δ) * (x - uPlus) ^ 2 := by positivity
        nlinarith
      exact hprod1.trans hprod2
  exact (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα hδ_pos
    (linearThreshold_pos hf hf_pos hu hδ_pos).le).mp hex

theorem isLinearlyDetermined_of_gt_deltaAlpha {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : deltaAlpha f uPlus uMinus α < δ) :
    IsLinearlyDetermined f uPlus uMinus α δ := by
  obtain ⟨d, hd_pos, hd⟩ := exists_linearlyDetermined_large_delta hf hf_pos hu hα
  have hS_ne : {d : ℝ | 0 < d ∧
      ∀ δ ≥ d, epsMin f uPlus uMinus α δ = linearThreshold f uPlus uMinus δ}.Nonempty :=
    ⟨d, hd_pos, fun δ' hδ' ↦ isLinearlyDetermined_iff.mp (hd δ' hδ')⟩
  obtain ⟨d₀, hd₀, hd₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (by simpa [deltaAlpha_def] using hδ)
  rw [isLinearlyDetermined_iff]
  exact hd₀.2 δ hd₀_lt.le

/-- Theorem `\ref{theolin}` (`MBCG.tex:632-705`, closed endpoint): for `\alpha \ge 0` and
`\delta \ge \delta_\alpha` with `\delta > 0`, `\epsilon_{\min}(\alpha, \delta) =
\epsilon_0(\delta)`. -/
theorem isLinearlyDetermined_of_ge_deltaAlpha {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hge : deltaAlpha f uPlus uMinus α ≤ δ) :
    IsLinearlyDetermined f uPlus uMinus α δ := by
  rw [isLinearlyDetermined_iff]
  have heps_cont : ContinuousAt (fun t ↦ epsMin f uPlus uMinus α t) δ :=
    (continuousOn_epsMin_delta hf hf_pos hu hα).continuousAt (Ioi_mem_nhds hδ)
  have hlin_cont : ContinuousAt (linearThreshold f uPlus uMinus) δ := by
    have hlin_eq : linearThreshold f uPlus uMinus =
        fun t ↦ 2 * Real.sqrt t * Real.sqrt (-deriv (reactionG f uPlus uMinus) uPlus) :=
      funext fun t ↦ linearThreshold_def f uPlus uMinus t
    rw [hlin_eq]
    exact (Real.continuous_sqrt.continuousAt.const_mul 2).mul continuousAt_const
  have ht_lim : Tendsto (fun n : ℕ ↦ δ + 1 / ((n : ℝ) + 1)) atTop (𝓝 δ) := by
    simpa using (tendsto_const_nhds (x := δ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have heq_seq : ∀ n : ℕ,
      epsMin f uPlus uMinus α (δ + 1 / ((n : ℝ) + 1)) =
        linearThreshold f uPlus uMinus (δ + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hgt : deltaAlpha f uPlus uMinus α < δ + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact isLinearlyDetermined_iff.mp (isLinearlyDetermined_of_gt_deltaAlpha hf hf_pos hu hα hgt)
  exact tendsto_nhds_unique (heps_cont.tendsto.comp ht_lim)
    ((hlin_cont.tendsto.comp ht_lim).congr fun n ↦ (heq_seq n).symm)

/-- Theorem `\ref{theolin}` (`MBCG.tex:638`, part 2): `\alpha \mapsto \delta_\alpha` is monotone
increasing on `[0, \infty)`. -/
theorem deltaAlpha_mono {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus : ℝ} (hu : uPlus < uMinus) :
    MonotoneOn (deltaAlpha f uPlus uMinus) (Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hα_le
  rw [deltaAlpha_def, deltaAlpha_def]
  obtain ⟨d, hd_pos, hd⟩ := exists_linearlyDetermined_large_delta hf hf_pos hu (mem_Ici.mp hα₂)
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩
    ⟨d, hd_pos, fun δ hδ ↦ isLinearlyDetermined_iff.mp (hd δ hδ)⟩ ?_
  intro x hx
  refine ⟨hx.1, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hx.1.trans_le hδ
  have hge := epsMin_ge_linearThreshold hf hf_pos hu (mem_Ici.mp hα₁) hδ_pos
  have hmono := epsMin_mono_alpha hf hf_pos hu (mem_Ici.mp hα₁) hα_le hδ_pos
  have heq := hx.2 δ hδ
  linarith

end LinearDeterminacy

section HadelerRotheHelpers

theorem ampMaxA_pos {α : ℝ} (hα : 1 / 2 < α) : 0 < ampMaxA α := by
  rw [ampMaxA_def]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

theorem hadelerRotheH_pos {S α : ℝ} (hS : 0 < S) (hα : 1 / 2 < α) : 0 < hadelerRotheH S α := by
  rw [hadelerRotheH_def]
  have h1 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have h2 : (0 : ℝ) < (α / (2 * α - 1)) ^ α :=
    Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) α
  have h3 : 0 < Real.sqrt (2 * α - 1) := Real.sqrt_pos.mpr (by linarith)
  positivity

theorem ampMaxA_mul_hadelerRotheH {S α : ℝ} (hα : 1 / 2 < α) :
    ampMaxA α * hadelerRotheH S α = S := by
  rw [ampMaxA_def, hadelerRotheH_def, Real.sqrt_eq_rpow]
  have h2a_pos : 0 < 2 * α := by linarith
  have h2am1_pos : 0 < 2 * α - 1 := by linarith
  have hα_pos : 0 < α := by linarith
  have h1 : (2 * α) ^ (-α) = (2 : ℝ) ^ (-α) * α ^ (-α) := Real.mul_rpow (by norm_num) hα_pos.le
  have h2 : (α / (2 * α - 1)) ^ α = α ^ α * (2 * α - 1) ^ (-α) := by
    rw [Real.div_rpow hα_pos.le h2am1_pos.le, div_eq_mul_inv, ← Real.rpow_neg h2am1_pos.le]
  rw [h1, h2]
  calc (2 : ℝ) ^ (-α) * α ^ (-α) * (2 * α - 1) ^ (α - 1 / 2) *
        (2 ^ α * S * (α ^ α * (2 * α - 1) ^ (-α)) * (2 * α - 1) ^ (1 / 2 : ℝ))
      = S * ((2 : ℝ) ^ (-α) * 2 ^ α) * (α ^ (-α) * α ^ α) *
          ((2 * α - 1) ^ (α - 1 / 2) * (2 * α - 1) ^ (-α) * (2 * α - 1) ^ (1 / 2 : ℝ)) := by ring
    _ = S * (2 : ℝ) ^ (-α + α) * α ^ (-α + α) *
          (2 * α - 1) ^ (α - 1 / 2 + -α + 1 / 2) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hα_pos,
          ← Real.rpow_add h2am1_pos, ← Real.rpow_add h2am1_pos]
    _ = S := by
        have hzero : α - 1 / 2 + -α + 1 / 2 = 0 := by ring
        rw [neg_add_cancel, Real.rpow_zero, Real.rpow_zero, hzero, Real.rpow_zero]
        ring

theorem rosenauFlux_at_peak {α : ℝ} (hα : 1 / 2 < α) :
    rosenauFlux α (1 / Real.sqrt (2 * α - 1)) = ampMaxA α := by
  have h2a_pos : 0 < 2 * α := by linarith
  have h2am1_pos : 0 < 2 * α - 1 := by linarith
  rw [rosenauFlux_apply, ampMaxA_def]
  have hsq : (1 / Real.sqrt (2 * α - 1)) ^ 2 = 1 / (2 * α - 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt h2am1_pos.le]
  have hadd : 1 + (1 / Real.sqrt (2 * α - 1)) ^ 2 = (2 * α) / (2 * α - 1) := by
    rw [hsq]; field_simp [h2am1_pos.ne']; ring
  rw [hadd, Real.div_rpow h2a_pos.le h2am1_pos.le, Real.sqrt_eq_rpow]
  have h1 : (1 / (2 * α - 1) ^ (1 / 2 : ℝ)) / ((2 * α) ^ α / (2 * α - 1) ^ α) =
      (2 * α) ^ (-α) * ((2 * α - 1) ^ α * (2 * α - 1) ^ (-(1 / 2 : ℝ))) := by
    rw [Real.rpow_neg h2a_pos.le, Real.rpow_neg h2am1_pos.le]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [h1, ← Real.rpow_add h2am1_pos, show α + -(1 / 2 : ℝ) = α - 1 / 2 by ring]

theorem strictMonoOn_rosenauFlux_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    StrictMonoOn (rosenauFlux α) (Icc 0 (1 / Real.sqrt (2 * α - 1))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (differentiable_rosenauFlux α).continuous.continuousOn fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [deriv_rosenauFlux]
  have h2am1_pos : 0 < 2 * α - 1 := by linarith
  have hsq : s ^ 2 < 1 / (2 * α - 1) := by
    have hm := pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt h2am1_pos.le] at hm
  have hnum : 0 < 1 + (1 - 2 * α) * s ^ 2 := by
    have hm := mul_lt_mul_of_pos_left hsq h2am1_pos
    rw [mul_one_div_cancel h2am1_pos.ne'] at hm
    linarith
  exact div_pos hnum (Real.rpow_pos_of_pos (by positivity) _)

theorem strictAntiOn_rosenauFlux_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    StrictAntiOn (rosenauFlux α) (Ici (1 / Real.sqrt (2 * α - 1))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (differentiable_rosenauFlux α).continuous.continuousOn fun s hs ↦ ?_
  rw [interior_Ici] at hs
  rw [deriv_rosenauFlux]
  have h2am1_pos : 0 < 2 * α - 1 := by linarith
  have hsq : 1 / (2 * α - 1) < s ^ 2 := by
    have h0 : 0 ≤ 1 / Real.sqrt (2 * α - 1) := by positivity
    have hm := pow_lt_pow_left₀ hs h0 two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt h2am1_pos.le] at hm
  have hnum : 1 + (1 - 2 * α) * s ^ 2 < 0 := by
    have hm := mul_lt_mul_of_pos_left hsq h2am1_pos
    rw [mul_one_div_cancel h2am1_pos.ne'] at hm
    linarith
  exact div_neg_of_neg_of_pos hnum (Real.rpow_pos_of_pos (by positivity) _)

theorem rosenauFlux_le_ampMaxA {α z : ℝ} (hα : 1 / 2 < α) (hz : 0 ≤ z) :
    rosenauFlux α z ≤ ampMaxA α := by
  set zPeak : ℝ := 1 / Real.sqrt (2 * α - 1)
  have hzPeak : 0 ≤ zPeak := by positivity
  rw [← rosenauFlux_at_peak hα]
  rcases le_or_gt z zPeak with hle | hgt
  · exact (strictMonoOn_rosenauFlux_of_half_lt hα).monotoneOn ⟨hz, hle⟩ ⟨hzPeak, le_rfl⟩ hle
  · exact (strictAntiOn_rosenauFlux_of_half_lt hα).antitoneOn
      (show zPeak ∈ Ici (1 / Real.sqrt (2 * α - 1)) from le_rfl)
      (show z ∈ Ici (1 / Real.sqrt (2 * α - 1)) from hgt.le) hgt.le

end HadelerRotheHelpers

end Papers.arxiv_2408_14631

end
