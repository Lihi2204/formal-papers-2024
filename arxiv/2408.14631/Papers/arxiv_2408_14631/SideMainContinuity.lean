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

public import Papers.arxiv_2408_14631.PerturbMain

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Side/Main Direction Classification, Continuity in `\delta`, and Monotonicity in `\alpha`

Core structural results for `\epsilon_{\min}(\alpha, \delta)` valid for all `\alpha \ge 0`:

- Hadeler side/main classification (`approachesSide_at_epsMin`, `approachesMain_of_gt_epsMin`,
  Lemma `\ref{sm}`);
- Continuity of `\delta \mapsto \epsilon_{\min}(\alpha, \delta)` on `(0, \infty)`
  (`continuousOn_epsMin_delta`, Theorem `\ref{cont}`);
- Monotonicity in `\alpha` (`epsMin_mono_alpha`, Theorem `\ref{theoMonAlpha}`).

## Main declarations

- `approachesSide_at_epsMin`, `approachesMain_of_gt_epsMin`
- `continuousOn_epsMin_delta`, `epsMin_mono_alpha`

## Source correspondence

- `MBCG.tex`, `\label{gen}` (`arXiv:2408.14631`):
  - Lemma `\ref{sm}`: `approachesSide_at_epsMin`, `approachesMain_of_gt_epsMin`.
  - Theorem `\ref{cont}`: `continuousOn_epsMin_delta`.
  - Theorem `\ref{theoMonAlpha}`: `epsMin_mono_alpha`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

/-- Lemma `\ref{sm}` (`MBCG.tex:475-481`, part 1): at `\epsilon = \epsilon_{\min}(\alpha, \delta)`,
every monotone travelling wave approaches `(u_+, 0)` via the side direction `\chi_-`. -/
theorem approachesSide_at_epsMin {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ (epsMin f uPlus uMinus α δ) v) :
    ApproachesSideDirection f uPlus uMinus δ (epsMin f uPlus uMinus α δ) v := by
  set ε₀ := epsMin f uPlus uMinus α δ
  have hge := epsMin_ge_linearThreshold hf hf_pos hu hα hδ
  rcases eq_or_lt_of_le hge with heq | hlt
  · dsimp only [ε₀] at hv ⊢
    rw [← heq] at hv ⊢
    exact (approaches_at_linearThreshold hf hf_pos hu hα hδ hv).2
  · rcases approaches_main_or_side_of_gt_linearThreshold hf hf_pos hu hα hδ hlt hv with
      hmain | hside
    · obtain ⟨r_δ, hr_δ, r_ε, hr_ε, hpert⟩ :=
        exists_monotoneTW_perturb_of_approachesMain hf hf_pos hu hα hδ hlt hv hmain
      set ε₁ : ℝ := max (ε₀ / 2) (ε₀ - r_ε / 2)
      have hε₁_pos : 0 < ε₁ := lt_max_of_lt_left (half_pos (epsMin_pos hf hf_pos hu hα hδ))
      have hε₁_lt : ε₁ < ε₀ := max_lt (half_lt_self (epsMin_pos hf hf_pos hu hα hδ)) (by linarith)
      have hε₁_bd : |ε₁ - ε₀| ≤ r_ε := by
        rw [abs_of_neg (sub_neg.mpr hε₁_lt)]
        have : ε₀ - r_ε / 2 ≤ ε₁ := le_max_right _ _
        linarith
      have hex := hpert δ ε₁ (by rw [sub_self, abs_zero]; exact hr_δ.le) hε₁_bd
      exfalso
      have hle := (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα hδ hε₁_pos.le).mp hex
      linarith
    · exact hside

/-- Lemma `\ref{sm}` (`MBCG.tex:475-481`, part 2): for `\epsilon > \epsilon_{\min}(\alpha, \delta)`,
every monotone travelling wave approaches `(u_+, 0)` via the main direction `\chi_+`. -/
theorem approachesMain_of_gt_epsMin {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hlt : epsMin f uPlus uMinus α δ < ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    ApproachesMainDirection f uPlus uMinus δ ε v := by
  have hε_lin : linearThreshold f uPlus uMinus δ < ε :=
    (epsMin_ge_linearThreshold hf hf_pos hu hα hδ).trans_lt hlt
  refine (approaches_main_or_side_of_gt_linearThreshold hf hf_pos hu hα hδ hε_lin
    hv).resolve_right ?_
  intro hside
  obtain ⟨v_min, hv_min⟩ := isMonotoneTravellingWave_iff.mp
    (exists_monotoneTW_at_epsMin hf hf_pos hu hα hδ)
  have hε_min_pos : 0 < epsMin f uPlus uMinus α δ := epsMin_pos hf hf_pos hu hα hδ
  have hχ_lt : chiMinus f uPlus uMinus δ ε <
      chiMinus f uPlus uMinus δ (epsMin f uPlus uMinus α δ) :=
    chiMinus_strictAnti_eps hf hf_pos hu hδ (epsMin_ge_linearThreshold hf hf_pos hu hα hδ) hlt
  set L_cut : ℝ := (chiMinus f uPlus uMinus δ ε +
    chiMinus f uPlus uMinus δ (epsMin f uPlus uMinus α δ)) / 2
  have hL_lt_min : L_cut < chiMinus f uPlus uMinus δ (epsMin f uPlus uMinus α δ) := by
    dsimp only [L_cut]; linarith
  have hR_gt_min : chiPlus f uPlus uMinus δ (epsMin f uPlus uMinus α δ) <
      chiPlus f uPlus uMinus δ (epsMin f uPlus uMinus α δ) / 2 := by
    have hneg := chiPlus_lt_zero hf hf_pos hu hδ (epsMin_ge_linearThreshold hf hf_pos hu hα hδ)
    linarith
  have hR_neg_min : chiPlus f uPlus uMinus δ (epsMin f uPlus uMinus α δ) / 2 < 0 := by
    have hneg := chiPlus_lt_zero hf hf_pos hu hδ (epsMin_ge_linearThreshold hf hf_pos hu hα hδ)
    linarith
  have hmin_sl := eventually_slope_in_Ioo_of_ge_linearThreshold hf hf_pos hu hα hδ
    (epsMin_ge_linearThreshold hf hf_pos hu hα hδ) hL_lt_min hR_gt_min hR_neg_min hv_min
  have hanti_min := wave_strictAnti hf hf_pos hu hδ hv_min
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  rw [approachesSideDirection_iff] at hside
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hmin_sl
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hside.eventually (Iio_mem_nhds (by
    dsimp only [L_cut]; linarith : chiMinus f uPlus uMinus δ ε < L_cut)))
  set x₀ : ℝ := (uPlus + min (v_min M₁) (v M₂)) / 2
  have hx₀_mem : x₀ ∈ Ioo uPlus uMinus := by
    have hm1 := wave_mem_Ioo hf hf_pos hu hδ hv_min M₁
    have hm2 := wave_mem_Ioo hf hf_pos hu hδ hv M₂
    exact ⟨by dsimp only [x₀]; linarith [lt_min hm1.1 hm2.1],
      by dsimp only [x₀]; linarith [min_le_left (v_min M₁) (v M₂), hm1.2]⟩
  obtain ⟨ζ₁, hζ₁⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv_min).symm ▸ hx₀_mem
  obtain ⟨ζ₂, hζ₂⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx₀_mem
  have hm1 := wave_mem_Ioo hf hf_pos hu hδ hv_min M₁
  have hm2 := wave_mem_Ioo hf hf_pos hu hδ hv M₂
  have hζ₁_ge : M₁ ≤ ζ₁ := (hanti_min.lt_iff_gt.mp (by
    rw [hζ₁]; dsimp only [x₀]
    linarith [min_le_left (v_min M₁) (v M₂), hm1.1, hm2.1])).le
  have hζ₂_ge : M₂ ≤ ζ₂ := (hanti.lt_iff_gt.mp (by
    rw [hζ₂]; dsimp only [x₀]
    linarith [min_le_right (v_min M₁) (v M₂), hm1.1, hm2.1])).le
  have hsl1 : L_cut < wavePhaseProfile v_min x₀ / (x₀ - uPlus) := by
    rw [← hζ₁, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv_min ζ₁]
    exact (hM₁ ζ₁ hζ₁_ge).1
  have hsl2 : wavePhaseProfile v x₀ / (x₀ - uPlus) < L_cut := by
    rw [← hζ₂, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv ζ₂]
    exact hM₂ ζ₂ hζ₂_ge
  have hW_le := wavePhaseProfile_mono_eps hf hf_pos hu hα hδ hε_min_pos.le hlt hv_min hv x₀
    ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩
  have hdiv_le : wavePhaseProfile v_min x₀ / (x₀ - uPlus) ≤
      wavePhaseProfile v x₀ / (x₀ - uPlus) :=
    div_le_div_of_nonneg_right hW_le (sub_pos.mpr hx₀_mem.1).le
  linarith

/-- Theorem `\ref{cont}` (`MBCG.tex:495-538`): for all `\alpha \ge 0`, `\delta \mapsto
\epsilon_{\min}(\alpha, \delta)` is continuous on `(0, \infty)`. -/
theorem continuousOn_epsMin_delta {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) :
    ContinuousOn (fun δ ↦ epsMin f uPlus uMinus α δ) (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro δ₀ hδ₀
  have hδ₀_pos : 0 < δ₀ := mem_Ioi.mp hδ₀
  rw [Metric.continuousAt_iff]
  intro l hl
  set ε_hi : ℝ := epsMin f uPlus uMinus α δ₀ + l / 2
  have hε_hi_gt : epsMin f uPlus uMinus α δ₀ < ε_hi := by dsimp only [ε_hi]; linarith
  obtain ⟨v_hi, hv_hi⟩ := isMonotoneTravellingWave_iff.mp
    ((isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα hδ₀_pos
      (by linarith [epsMin_pos hf hf_pos hu hα hδ₀_pos])).mpr hε_hi_gt.le)
  have hmain_hi := approachesMain_of_gt_epsMin hf hf_pos hu hα hδ₀_pos hε_hi_gt hv_hi
  have hε_hi_lin : linearThreshold f uPlus uMinus δ₀ < ε_hi :=
    (epsMin_ge_linearThreshold hf hf_pos hu hα hδ₀_pos).trans_lt hε_hi_gt
  obtain ⟨r_δ, hr_δ, r_ε, hr_ε, hpert⟩ :=
    exists_monotoneTW_perturb_of_approachesMain hf hf_pos hu hα hδ₀_pos hε_hi_lin hv_hi hmain_hi
  have h_lower : ∃ k₂ > 0, k₂ ≤ δ₀ / 2 ∧
      ∀ δ : ℝ, |δ - δ₀| < k₂ → epsMin f uPlus uMinus α δ₀ - l < epsMin f uPlus uMinus α δ := by
    by_contra hnot
    push Not at hnot
    have hseq : ∀ n : ℕ, ∃ δ : ℝ, |δ - δ₀| < min (δ₀ / 2) (1 / ((n : ℝ) + 1)) ∧
        epsMin f uPlus uMinus α δ ≤ epsMin f uPlus uMinus α δ₀ - l := fun n ↦ by
      have hk_pos : 0 < min (δ₀ / 2) (1 / ((n : ℝ) + 1)) := by positivity
      obtain ⟨δ, hδ_d, hδ_le⟩ := hnot (min (δ₀ / 2) (1 / ((n : ℝ) + 1))) hk_pos (min_le_left _ _)
      exact ⟨δ, hδ_d, hδ_le⟩
    choose δₙ hδₙ_d hδₙ_le using hseq
    have hδₙ_pos : ∀ n : ℕ, 0 < δₙ n := fun n ↦ by
      have h1 : |δₙ n - δ₀| < δ₀ / 2 := (hδₙ_d n).trans_le (min_le_left _ _)
      rw [abs_lt] at h1; linarith
    have hδₙ_lim : Tendsto δₙ atTop (𝓝 δ₀) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : |δₙ n - δ₀| < 1 / ((n : ℝ) + 1) := (hδₙ_d n).trans_le (min_le_right _ _)
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact h1.trans_le (le_trans h2 hN.le)
    set ε_lo : ℝ := epsMin f uPlus uMinus α δ₀ - l / 2
    have hε_lo_pos : 0 < ε_lo := by
      have h0 : 0 < epsMin f uPlus uMinus α (δₙ 0) := epsMin_pos hf hf_pos hu hα (hδₙ_pos 0)
      dsimp only [ε_lo]; linarith [hδₙ_le 0]
    have hwaves : ∀ n : ℕ, IsMonotoneTravellingWave f uPlus uMinus α (δₙ n) ε_lo := fun n ↦
      (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα (hδₙ_pos n) hε_lo_pos.le).mpr
        (by dsimp only [ε_lo]; linarith [hδₙ_le n])
    have hex₀ := monotoneTW_closed_under_params hf hf_pos hu hα hδ₀_pos hε_lo_pos.le
      (fun _ ↦ hα) hδₙ_pos (fun _ ↦ hε_lo_pos.le) tendsto_const_nhds hδₙ_lim
      tendsto_const_nhds hwaves
    have hle₀ := (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα hδ₀_pos
      hε_lo_pos.le).mp hex₀
    dsimp only [ε_lo] at hle₀
    linarith
  obtain ⟨k₂, hk₂_pos, hk₂_le, hk₂⟩ := h_lower
  refine ⟨min (min r_δ (δ₀ / 2)) k₂, lt_min (lt_min hr_δ (half_pos hδ₀_pos)) hk₂_pos, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq] at hδ ⊢
  have hδ_pos : 0 < δ := by
    have h1 : |δ - δ₀| < δ₀ / 2 := hδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1; linarith
  have hδ_r : |δ - δ₀| ≤ r_δ :=
    (hδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hδ_k₂ : |δ - δ₀| < k₂ := hδ.trans_le (min_le_right _ _)
  have hex_hi := hpert δ ε_hi hδ_r (by rw [sub_self, abs_zero]; exact hr_ε.le)
  have hε_hi_pos : 0 < ε_hi := by linarith [epsMin_pos hf hf_pos hu hα hδ₀_pos]
  have hle_hi := (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα hδ_pos
    hε_hi_pos.le).mp hex_hi
  have hgt_lo := hk₂ δ hδ_k₂
  rw [abs_lt]
  dsimp only [ε_hi] at hle_hi
  exact ⟨by linarith, by linarith⟩

/-- Theorem `\ref{theoMonAlpha}` (`MBCG.tex:551-625`): for `0 ≤ α₁ ≤ α₂` and any `δ > 0`,
`\epsilon_{\min}(\alpha_1, \delta) \le \epsilon_{\min}(\alpha_2, \delta)`. -/
theorem epsMin_mono_alpha {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α₁ α₂ δ : ℝ}
    (hu : uPlus < uMinus) (hα₁ : 0 ≤ α₁) (hα_le : α₁ ≤ α₂) (hδ : 0 < δ) :
    epsMin f uPlus uMinus α₁ δ ≤ epsMin f uPlus uMinus α₂ δ := by
  have hα₂ : 0 ≤ α₂ := hα₁.trans hα_le
  set ε₀ : ℝ := epsMin f uPlus uMinus α₂ δ
  have hε₀_pos : 0 < ε₀ := epsMin_pos hf hf_pos hu hα₂ hδ
  obtain ⟨v₂, hv₂⟩ := isMonotoneTravellingWave_iff.mp
    (exists_monotoneTW_at_epsMin hf hf_pos hu hα₂ hδ)
  obtain ⟨M_h, _, hMh_bd, -⟩ :=
    exists_bound_deriv_negPhaseSlope hf hf_pos hu hα₂ hδ hε₀_pos.le hv₂
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hε_pos : 0 < ε₀ + η := by linarith
  have hex : IsMonotoneTravellingWave f uPlus uMinus α₁ δ (ε₀ + η) := by
    obtain ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, hγ₀_slope⟩ :=
      exists_unstableTail_uMinus hf hf_pos hu hα₁ hδ hε_pos.le
    have hθ_lt : thetaPlus f uPlus uMinus δ (ε₀ + η) < thetaPlus f uPlus uMinus δ ε₀ :=
      thetaPlus_strictAnti_eps hf hf_pos hu hδ hε₀_pos hε_pos (by linarith)
    have hW₂_slope := tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα₂ hδ hε₀_pos.le hv₂
    set θ_mid : ℝ := (thetaPlus f uPlus uMinus δ (ε₀ + η) + thetaPlus f uPlus uMinus δ ε₀) / 2
    have hW₂_ev : ∀ᶠ t in atBot, θ_mid < wavePhaseProfile v₂ (γ₀ t).1 / ((γ₀ t).1 - uMinus) := by
      have h1 : Tendsto (fun t ↦ (γ₀ t).1) atBot (𝓝[<] uMinus) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_fst.continuousAt.tendsto.comp hγ₀_lim)
          (eventually_atBot.mpr ⟨0, fun t ht ↦ (hγ₀_mem t ht).1.2⟩)
      exact (hW₂_slope.comp h1).eventually (Ioi_mem_nhds (by dsimp only [θ_mid]; linarith))
    have hγ₀_ev : ∀ᶠ t in atBot, (γ₀ t).2 / ((γ₀ t).1 - uMinus) < θ_mid :=
      hγ₀_slope.eventually (Iio_mem_nhds (by dsimp only [θ_mid]; linarith))
    obtain ⟨T, hT_prop⟩ := ((hW₂_ev.and hγ₀_ev).and (eventually_le_atBot 0)).exists
    obtain ⟨hγ₀_s_d, hγ₀_s_lim, hγ₀_s_mem⟩ :=
      unstableTail_shift hT_prop.2 hγ₀_d hγ₀_lim hγ₀_mem
    have hinit : -negPhaseSlope v₂ (γ₀ (0 + T)).1 ≤ (γ₀ (0 + T)).2 := by
      rw [zero_add, negPhaseSlope_apply, neg_neg]
      have hx_neg : (γ₀ T).1 - uMinus < 0 := sub_neg.mpr (hγ₀_mem T hT_prop.2).1.2
      have hlt_sl : (γ₀ T).2 / ((γ₀ T).1 - uMinus) <
          wavePhaseProfile v₂ (γ₀ T).1 / ((γ₀ T).1 - uMinus) :=
        hT_prop.1.2.trans hT_prop.1.1
      have hmul := mul_lt_mul_of_neg_right hlt_sl hx_neg
      rw [div_mul_cancel₀ _ hx_neg.ne, div_mul_cancel₀ _ hx_neg.ne] at hmul
      exact hmul.le
    refine exists_monotoneTW_of_barrier hf hf_pos hu hα₁ hδ hε_pos.le hγ₀_s_d hγ₀_s_lim hγ₀_s_mem
      ⟨(hγ₀_s_mem 0 le_rfl).1.2, le_rfl⟩ (h := negPhaseSlope v₂)
      (h' := deriv (negPhaseSlope v₂)) (M_h := M_h)
      (fun x hx ↦ by
        have hd := hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv₂ hx
        rwa [hd.deriv])
      (continuousWithinAt_negPhaseSlope_uPlus hf hf_pos hu hα₂ hδ hε₀_pos.le hv₂)
      (by rw [negPhaseSlope_apply, wavePhaseProfile_uPlus hf hf_pos hu hδ hv₂, neg_zero])
      hMh_bd (fun x hx ↦ ?_) hinit
    have hd := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv₂ hx).deriv
    have hF_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv₂ hx
    have hpow_le : (1 + negPhaseSlope v₂ x ^ 2) ^ α₁ ≤ (1 + negPhaseSlope v₂ x ^ 2) ^ α₂ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (negPhaseSlope v₂ x)]) hα_le
    have hrf_le : rosenauFlux α₂ (negPhaseSlope v₂ x) ≤ rosenauFlux α₁ (negPhaseSlope v₂ x) := by
      simp only [rosenauFlux_apply]
      exact div_le_div_of_nonneg_left hF_pos.le
        (Real.rpow_pos_of_pos (by positivity) α₁) hpow_le
    have hrf_pos : 0 ≤ rosenauFlux α₁ (negPhaseSlope v₂ x) := (rosenauFlux_pos (α := α₁) hF_pos).le
    calc δ * deriv (negPhaseSlope v₂) x * negPhaseSlope v₂ x - reactionG f uPlus uMinus x
        = δ * ((ε₀ * rosenauFlux α₂ (negPhaseSlope v₂ x) + reactionG f uPlus uMinus x) /
            (δ * negPhaseSlope v₂ x)) * negPhaseSlope v₂ x - reactionG f uPlus uMinus x := by
          rw [hd]
      _ = ε₀ * rosenauFlux α₂ (negPhaseSlope v₂ x) := by field_simp [hδ.ne', hF_pos.ne']; ring
      _ ≤ ε₀ * rosenauFlux α₁ (negPhaseSlope v₂ x) := mul_le_mul_of_nonneg_left hrf_le hε₀_pos.le
      _ ≤ (ε₀ + η) * rosenauFlux α₁ (negPhaseSlope v₂ x) :=
          mul_le_mul_of_nonneg_right (by linarith) hrf_pos
  exact (isMonotoneTravellingWave_iff_epsMin_le hf hf_pos hu hα₁ hδ hε_pos.le).mp hex

end Papers.arxiv_2408_14631

end
