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

public import Papers.arxiv_2408_14631.Manifolds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# General `\alpha \ge 0`: Existence, Monotonicity in `\epsilon`, and `\epsilon_{\min}` API

Monotone travelling-wave theory valid for all `\alpha \ge 0`:

- Large-`\epsilon` existence via linear barriers (`exists_monotoneTW_large_eps`, Theorem
  `\ref{thex}`);
- Upward monotonicity in `\epsilon` for existence (`exists_monotoneTW_of_lt`, Theorem
  `\ref{thex1}`) and strict/nonstrict phase-profile ordering (`wavePhaseProfile_strictMono_eps`,
  `wavePhaseProfile_mono_eps`, `negPhaseSlope_anti_eps`, Corollary `\ref{moneps1}`);
- Minimal viscosity `\epsilon_{\min}(\alpha, \delta)` attainment and threshold characterization
  (`epsMin_ge_linearThreshold`, `epsMin_pos`, `exists_monotoneTW_at_epsMin`,
  `isMonotoneTravellingWave_iff_epsMin_le`).

## Main declarations

- `unstableTail_shift`, `exists_bound_deriv_negPhaseSlope`
- `exists_monotoneTW_large_eps`, `exists_monotoneTW_of_lt`
- `wavePhaseProfile_strictMono_eps`, `wavePhaseProfile_mono_eps`, `negPhaseSlope_anti_eps`
- `epsMin_ge_linearThreshold`, `epsMin_pos`, `exists_monotoneTW_at_epsMin`,
  `isMonotoneTravellingWave_iff_epsMin_le`

## Source correspondence

- `MBCG.tex`, `\label{gen}` (`arXiv:2408.14631`):
  - Theorem `\ref{thex}`: `exists_monotoneTW_large_eps`.
  - Theorem `\ref{thex1}` & Corollary `\ref{moneps1}`: `exists_monotoneTW_of_lt`,
    `wavePhaseProfile_strictMono_eps`, `wavePhaseProfile_mono_eps`, `negPhaseSlope_anti_eps`.
  - Minimal viscosity `\epsilon_{\min}` attainment (`MBCG.tex:486`): `epsMin_ge_linearThreshold`,
    `epsMin_pos`, `exists_monotoneTW_at_epsMin`, `isMonotoneTravellingWave_iff_epsMin_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section TailAndSlopeBounds

/-- Time-shift an unstable-manifold tail `γ₀` by `T ≤ 0` while preserving all ODE, limit, and
quadrant conditions on `(-∞, 0]`. -/
theorem unstableTail_shift {f : ℝ → ℝ} {uPlus uMinus α δ ε T : ℝ} {γ₀ : ℝ → ℝ × ℝ}
    (hT : T ≤ 0)
    (hγ₀_deriv : ∀ t ≤ (0 : ℝ),
      HasDerivWithinAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) (Iic 0) t)
    (hγ₀_lim : Tendsto γ₀ atBot (𝓝 (uMinus, 0)))
    (hγ₀_mem : ∀ t ≤ (0 : ℝ), (γ₀ t).1 ∈ Ioo uPlus uMinus ∧ (γ₀ t).2 < 0) :
    let γ : ℝ → ℝ × ℝ := fun t ↦ γ₀ (t + T)
    (∀ t ≤ (0 : ℝ), HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Iic 0) t) ∧
      Tendsto γ atBot (𝓝 (uMinus, 0)) ∧
      (∀ t ≤ (0 : ℝ), (γ t).1 ∈ Ioo uPlus uMinus ∧ (γ t).2 < 0) := by
  intro γ
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ hγ₀_mem (t + T) (by linarith)⟩
  · have hlin : HasDerivWithinAt (fun s : ℝ ↦ s + T) 1 (Iic 0) t :=
      ((hasDerivAt_id t).add_const T).hasDerivWithinAt
    have hd := (hγ₀_deriv (t + T) (by linarith)).scomp t hlin
      (fun s hs ↦ show s + T ≤ 0 by linarith [show s ≤ 0 from hs])
    simpa [γ, Function.comp_def] using hd
  · exact hγ₀_lim.comp (Filter.tendsto_atBot.mpr fun b ↦
      eventually_atBot.mpr ⟨b - T, fun t ht ↦ by linarith⟩)

/-- For any monotone travelling wave `v`, `deriv (negPhaseSlope v)` is uniformly bounded on
`(u_+, u_-)` and converges to `-\theta_+(\delta, \epsilon)` as `v \to u_-^-`. -/
theorem exists_bound_deriv_negPhaseSlope {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    ∃ M_h > 0, (∀ x ∈ Ioo uPlus uMinus, |deriv (negPhaseSlope v) x| ≤ M_h) ∧
      Tendsto (deriv (negPhaseSlope v)) (𝓝[<] uMinus) (𝓝 (-thetaPlus f uPlus uMinus δ ε)) := by
  have hε_ge : linearThreshold f uPlus uMinus δ ≤ ε := by
    by_contra hlt
    exact no_monotoneTW_below_linearThreshold hf hf_pos hu hα hδ hε (not_le.mp hlt)
      (isMonotoneTravellingWave_iff.mpr ⟨v, hv⟩)
  set F := negPhaseSlope v
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hθ : 0 < thetaPlus f uPlus uMinus δ ε := thetaPlus_pos hf hf_pos hu hδ
  have hg_um : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uMinus) uMinus := by
    rw [deriv_reactionG hf1]; exact hasDerivAt_reactionG hf1 uPlus uMinus uMinus
  have hslope_g_um : Tendsto (fun x ↦ reactionG f uPlus uMinus x / (x - uMinus)) (𝓝[<] uMinus)
      (𝓝 (deriv (reactionG f uPlus uMinus) uMinus)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hg_um).mono_left
      (nhdsWithin_mono (s := Iio uMinus) (t := {uMinus}ᶜ) uMinus
        fun _ hx ↦ mem_compl_singleton_iff.mpr (ne_of_lt (mem_Iio.mp hx)))
    refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun x _ ↦ ?_)
    rw [slope_def_field, reactionG_uMinus, sub_zero]
  have hslope_F_um : Tendsto (fun x ↦ F x / (uMinus - x)) (𝓝[<] uMinus)
      (𝓝 (thetaPlus f uPlus uMinus δ ε)) := by
    have hlim := tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ hε hv
    refine hlim.congr fun x ↦ ?_
    have hxu : uMinus - x = -(x - uMinus) := by ring
    dsimp only [F]
    rw [negPhaseSlope_apply, hxu, div_neg, neg_div, neg_neg]
  have hderiv_um : Tendsto (deriv F) (𝓝[<] uMinus) (𝓝 (-thetaPlus f uPlus uMinus δ ε)) := by
    have hlimF := tendsto_negPhaseSlope_uMinus hf hf_pos hu hα hδ hε hv
    have hpow : Tendsto (fun x ↦ (ε / δ) / (1 + F x ^ 2) ^ α) (𝓝[<] uMinus) (𝓝 (ε / δ)) := by
      have hb : Tendsto (fun x ↦ 1 + F x ^ 2) (𝓝[<] uMinus) (𝓝 (1 : ℝ)) := by
        simpa [F] using (tendsto_const_nhds (x := (1 : ℝ))).add (hlimF.pow 2)
      have hrp : Tendsto (fun x ↦ (1 + F x ^ 2) ^ α) (𝓝[<] uMinus) (𝓝 (1 : ℝ)) := by
        simpa [Function.comp_def] using
          ((continuousAt_id (x := (1 : ℝ))).rpow_const (Or.inl one_ne_zero)).tendsto.comp hb
      have hdiv := (tendsto_const_nhds (x := ε / δ)).div hrp one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hrat : Tendsto (fun x ↦ (reactionG f uPlus uMinus x / (x - uMinus)) /
        (δ * (F x / (uMinus - x)))) (𝓝[<] uMinus)
        (𝓝 (deriv (reactionG f uPlus uMinus) uMinus / (δ * thetaPlus f uPlus uMinus δ ε))) :=
      hslope_g_um.div (hslope_F_um.const_mul δ) (mul_ne_zero hδ.ne' hθ.ne')
    have hsum := hpow.sub hrat
    have hlim_eq : ε / δ - deriv (reactionG f uPlus uMinus) uMinus /
        (δ * thetaPlus f uPlus uMinus δ ε) = -thetaPlus f uPlus uMinus δ ε := by
      have hq := thetaPlus_quadratic (ε := ε) hu hf hf_pos hδ
      have h1 : deriv (reactionG f uPlus uMinus) uMinus / (δ * thetaPlus f uPlus uMinus δ ε) =
          (deriv (reactionG f uPlus uMinus) uMinus / δ) / thetaPlus f uPlus uMinus δ ε :=
        (div_div _ _ _).symm
      have h2 : deriv (reactionG f uPlus uMinus) uMinus / δ =
          thetaPlus f uPlus uMinus δ ε ^ 2 + (ε / δ) * thetaPlus f uPlus uMinus δ ε := by
        linarith
      rw [h1, h2, add_div, sq, mul_div_cancel_right₀ _ hθ.ne', mul_div_cancel_right₀ _ hθ.ne']
      ring
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨uPlus, mem_Iio.mpr hu, fun x hx ↦ hx⟩]
      with x hx
    have hF_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hx
    have hF_ne : F x ≠ 0 := hF_pos.ne'
    have hx_ne : x - uMinus ≠ 0 := (sub_neg.mpr hx.2).ne
    have h1 : deriv F x = (ε * rosenauFlux α (F x) + reactionG f uPlus uMinus x) / (δ * F x) :=
      (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv hx).deriv
    rw [h1, rosenauFlux_apply]
    have hnum_eq : reactionG f uPlus uMinus x / (x - uMinus) / (δ * (F x / (uMinus - x))) =
        -reactionG f uPlus uMinus x / (δ * F x) := by
      have hxu : uMinus - x = -(x - uMinus) := by ring
      rw [hxu]
      field_simp [hδ.ne', hF_ne, hx_ne]
    rw [hnum_eq]
    field_simp [hδ.ne', hF_ne]
    ring
  obtain ⟨b_raw, hb_lt, hb_bd⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hderiv_um.eventually (Metric.ball_mem_nhds (-thetaPlus f uPlus uMinus δ ε)
      (zero_lt_one (α := ℝ))))
  set b : ℝ := max ((uPlus + uMinus) / 2) ((b_raw + uMinus) / 2)
  have hb_mem : b ∈ Ioo uPlus uMinus := ⟨lt_max_of_lt_left (by linarith),
    max_lt (by linarith) (by linarith [mem_Iio.mp hb_lt])⟩
  have hb_gt_raw : b_raw < b := lt_of_lt_of_le (by linarith [mem_Iio.mp hb_lt]) (le_max_right _ _)
  have hM_right : ∀ x ∈ Ico b uMinus, |deriv F x| ≤ thetaPlus f uPlus uMinus δ ε + 1 :=
    fun x hx ↦ by
      have hball := hb_bd ⟨hb_gt_raw.trans_le hx.1, hx.2⟩
      change dist (deriv F x) (-thetaPlus f uPlus uMinus δ ε) < 1 at hball
      rw [Real.dist_eq, abs_lt] at hball
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hχp_neg : chiPlus f uPlus uMinus δ ε < 0 := chiPlus_lt_zero hf hf_pos hu hδ hε_ge
  have hχm_le : chiMinus f uPlus uMinus δ ε ≤ chiPlus f uPlus uMinus δ ε :=
    chiMinus_le_chiPlus f uPlus uMinus δ ε
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (eventually_slope_in_Ioo_of_ge_linearThreshold hf hf_pos
    hu hα hδ hε_ge (by linarith : chiMinus f uPlus uMinus δ ε - 1 < chiMinus f uPlus uMinus δ ε)
    (by linarith : chiPlus f uPlus uMinus δ ε < chiPlus f uPlus uMinus δ ε / 2)
    (by linarith) hv)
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
  obtain ⟨a_raw, ha_gt, ha_bd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hslope_g_up.eventually (Metric.ball_mem_nhds (deriv (reactionG f uPlus uMinus) uPlus)
      (zero_lt_one (α := ℝ))))
  set a : ℝ := min ((uPlus + b) / 2) (min ((a_raw + uPlus) / 2) (v Z₀))
  have ha_mem : a ∈ Ioo uPlus b := by
    refine ⟨lt_min (by linarith [hb_mem.1]) (lt_min (by linarith [mem_Ioi.mp ha_gt])
      (wave_mem_Ioo hf hf_pos hu hδ hv Z₀).1), (min_le_left _ _).trans_lt (by linarith [hb_mem.1])⟩
  have ha_lt_raw : a < a_raw := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (by linarith [mem_Ioi.mp ha_gt]))
  have ha_le_vZ : a ≤ v Z₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  set C_L : ℝ := (ε / δ) + (|deriv (reactionG f uPlus uMinus) uPlus| + 1) /
    (δ * (-chiPlus f uPlus uMinus δ ε / 2))
  have hM_left : ∀ x ∈ Ioc uPlus a, |deriv F x| ≤ C_L := fun x hx ↦ by
    have hx_mem : x ∈ Ioo uPlus uMinus := ⟨hx.1, (hx.2.trans_lt ha_mem.2).trans hb_mem.2⟩
    have hF_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hx_mem
    obtain ⟨ζ, rfl⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx_mem
    have hζ_ge : Z₀ ≤ ζ := (hanti.le_iff_ge.mp (hx.2.trans ha_le_vZ))
    have hslope_mem := hZ₀ ζ hζ_ge
    have hF_lb : -chiPlus f uPlus uMinus δ ε / 2 < F (v ζ) / (v ζ - uPlus) := by
      dsimp only [F]
      rw [negPhaseSlope_apply, wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv ζ,
        show -deriv v ζ / (v ζ - uPlus) = -(deriv v ζ / (v ζ - uPlus)) by ring,
        show -chiPlus f uPlus uMinus δ ε / 2 = -(chiPlus f uPlus uMinus δ ε / 2) by ring]
      linarith [hslope_mem.2]
    have hF_lb_pos : 0 < -chiPlus f uPlus uMinus δ ε / 2 := by linarith
    have hg_bd_x : |reactionG f uPlus uMinus (v ζ) / (v ζ - uPlus)| ≤
        |deriv (reactionG f uPlus uMinus) uPlus| + 1 := by
      have hb := ha_bd ⟨hx.1, hx.2.trans_lt ha_lt_raw⟩
      change dist (reactionG f uPlus uMinus (v ζ) / (v ζ - uPlus))
        (deriv (reactionG f uPlus uMinus) uPlus) < 1 at hb
      rw [Real.dist_eq, abs_lt] at hb
      rw [abs_le]
      exact ⟨by linarith [neg_le_abs (deriv (reactionG f uPlus uMinus) uPlus)],
        by linarith [le_abs_self (deriv (reactionG f uPlus uMinus) uPlus)]⟩
    have h1 : deriv F (v ζ) =
        (ε / δ) / (1 + F (v ζ) ^ 2) ^ α +
        (reactionG f uPlus uMinus (v ζ) / (v ζ - uPlus)) / (δ * (F (v ζ) / (v ζ - uPlus))) := by
      have hd := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv hx_mem).deriv
      have hx_ne : v ζ - uPlus ≠ 0 := (sub_pos.mpr hx.1).ne'
      have hF_ne : F (v ζ) ≠ 0 := hF_pos.ne'
      rw [hd, rosenauFlux_apply]
      field_simp [hδ.ne', hF_ne, hx_ne]
      ring
    have hterm1 : |(ε / δ) / (1 + F (v ζ) ^ 2) ^ α| ≤ ε / δ := by
      have hpow : (1 : ℝ) ≤ (1 + F (v ζ) ^ 2) ^ α :=
        Real.one_le_rpow (by linarith [sq_nonneg (F (v ζ))]) hα
      rw [abs_div, abs_of_nonneg (div_nonneg hε hδ.le), abs_of_pos (zero_lt_one.trans_le hpow)]
      exact div_le_self (div_nonneg hε hδ.le) hpow
    have hterm2 : |(reactionG f uPlus uMinus (v ζ) / (v ζ - uPlus)) /
        (δ * (F (v ζ) / (v ζ - uPlus)))| ≤
        (|deriv (reactionG f uPlus uMinus) uPlus| + 1) /
          (δ * (-chiPlus f uPlus uMinus δ ε / 2)) := by
      have hden_lb : δ * (-chiPlus f uPlus uMinus δ ε / 2) ≤ δ * (F (v ζ) / (v ζ - uPlus)) :=
        mul_le_mul_of_nonneg_left hF_lb.le hδ.le
      rw [abs_div, abs_of_pos (mul_pos hδ (hF_lb_pos.trans hF_lb))]
      exact div_le_div₀ (by positivity) hg_bd_x (by positivity) hden_lb
    rw [h1]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hderiv_cont : ContinuousOn (fun x ↦ |deriv F x|) (Icc a b) := by
    have hsub : Icc a b ⊆ Ioo uPlus uMinus := fun x hx ↦
      ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
    have hF_c : ContinuousOn F (Icc a b) := fun x hx ↦
      (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hx)).continuousAt.continuousWithinAt
    have hF_ne : ∀ x ∈ Icc a b, δ * F x ≠ 0 := fun x hx ↦
      mul_ne_zero hδ.ne' (negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv (hsub hx)).ne'
    have hfun : EqOn (fun x ↦ |deriv F x|)
        (fun x ↦ |(ε * rosenauFlux α (F x) + reactionG f uPlus uMinus x) / (δ * F x)|)
        (Icc a b) := fun x hx ↦ by
      dsimp only [F]
      rw [(hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv (hsub hx)).deriv]
    refine ContinuousOn.congr ?_ hfun
    exact (((((differentiable_rosenauFlux α).continuous.continuousOn.comp hF_c
      (mapsTo_univ _ _)).const_mul ε).add
      (contDiff_reactionG hf uPlus uMinus).continuous.continuousOn).div
      (continuousOn_const.mul hF_c) hF_ne).abs
  obtain ⟨M_mid, hM_mid⟩ := isCompact_Icc.bddAbove_image hderiv_cont
  set M_h : ℝ := max 1 (max C_L (max M_mid (thetaPlus f uPlus uMinus δ ε + 1)))
  refine ⟨M_h, by positivity, fun x hx ↦ ?_, hderiv_um⟩
  rcases le_or_gt x a with hxa | hxa
  · exact (hM_left x ⟨hx.1, hxa⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_or_gt x b with hxb | hxb
    · exact (hM_mid ⟨x, ⟨hxa.le, hxb⟩, rfl⟩).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hM_right x ⟨hxb.le, hx.2⟩).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Right-continuity of `negPhaseSlope v` at `u_+` on `[u_+, \infty)`. -/
theorem continuousWithinAt_negPhaseSlope_uPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    ContinuousWithinAt (negPhaseSlope v) (Ici uPlus) uPlus := by
  have hlim := tendsto_negPhaseSlope_uPlus hf hf_pos hu hα hδ hε hv
  have h0 : negPhaseSlope v uPlus = 0 := by
    rw [negPhaseSlope_apply, wavePhaseProfile_uPlus hf hf_pos hu hδ hv, neg_zero]
  rw [Metric.continuousWithinAt_iff]
  intro r hr
  obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim r hr
  refine ⟨d, hd, fun x hx hxd ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
  · simpa using hr
  · rw [h0]; exact hdb hlt hxd

end TailAndSlopeBounds

section ExistenceAndMonotonicity

/-- Theorem `\ref{thex}` (`MBCG.tex:344-422`): for any fixed `\alpha \ge 0` and `\delta > 0`, a
monotone travelling wave exists for all sufficiently large `\epsilon`. -/
theorem exists_monotoneTW_large_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) :
    ∃ E > 0, ∀ ε ≥ E, IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
  have hg_neg : deriv (reactionG f uPlus uMinus) uPlus < 0 :=
    deriv_reactionG_uPlus_neg hf hf_pos hu
  set E : ℝ := (1 + (uMinus - uPlus) ^ 2) ^ α * (δ - deriv (reactionG f uPlus uMinus) uPlus)
  have hE : 0 < E := mul_pos (Real.rpow_pos_of_pos (by positivity) α) (by linarith)
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hE.trans_le hε
  obtain ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, -⟩ :=
    exists_unstableTail_uMinus hf hf_pos hu hα hδ hε_pos.le
  have hγ₀_ev : ∀ᶠ t in atBot,
      uPlus + (uMinus - uPlus) / 2 < (γ₀ t).1 ∧ -(uMinus - uPlus) / 2 < (γ₀ t).2 := by
    have h1 := (continuous_fst.continuousAt.tendsto.comp hγ₀_lim).eventually
      (Ioi_mem_nhds (by linarith : uPlus + (uMinus - uPlus) / 2 < uMinus))
    have h2 := (continuous_snd.continuousAt.tendsto.comp hγ₀_lim).eventually
      (Ioi_mem_nhds (by linarith : -(uMinus - uPlus) / 2 < 0))
    exact h1.and h2
  obtain ⟨T, hT_prop⟩ := (hγ₀_ev.and (eventually_le_atBot 0)).exists
  obtain ⟨hγ₀_s_d, hγ₀_s_lim, hγ₀_s_mem⟩ :=
    unstableTail_shift hT_prop.2 hγ₀_d hγ₀_lim hγ₀_mem
  have hconv := strictConvexOn_reactionG hf hf_pos uPlus uMinus
  have hg_d1 : Differentiable ℝ (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).differentiable (by norm_num)
  let h : ℝ → ℝ := fun x ↦ x - uPlus
  have hinit : -h (γ₀ (0 + T)).1 ≤ (γ₀ (0 + T)).2 := by
    simp only [zero_add, h]
    linarith [hT_prop.1.1, hT_prop.1.2]
  refine exists_monotoneTW_of_barrier hf hf_pos hu hα hδ hε_pos.le hγ₀_s_d hγ₀_s_lim hγ₀_s_mem
    ⟨(hγ₀_s_mem 0 le_rfl).1.2, le_rfl⟩ (h := h) (h' := fun _ ↦ 1) (M_h := 1)
    (fun x _ ↦ (hasDerivAt_id x).sub_const uPlus)
    (continuous_sub_right uPlus).continuousAt.continuousWithinAt (sub_self uPlus)
    (fun _ _ ↦ by norm_num) (fun x hx ↦ ?_) hinit
  have hslope := hconv.deriv_lt_slope (mem_univ uPlus) (mem_univ x) hx.1 (hg_d1 uPlus)
  rw [slope_def_field, reactionG_uPlus hu.ne, sub_zero] at hslope
  have hdx : 0 < x - uPlus := sub_pos.mpr hx.1
  have hgx : deriv (reactionG f uPlus uMinus) uPlus * (x - uPlus) ≤
      reactionG f uPlus uMinus x := by
    have hlt := mul_lt_mul_of_pos_right hslope hdx
    rw [div_mul_cancel₀ _ hdx.ne'] at hlt
    exact hlt.le
  have hpow_le : (1 + (x - uPlus) ^ 2) ^ α ≤ (1 + (uMinus - uPlus) ^ 2) ^ α := by
    have hsq : (x - uPlus) ^ 2 ≤ (uMinus - uPlus) ^ 2 :=
      pow_le_pow_left₀ hdx.le (sub_le_sub_right hx.2.le uPlus) 2
    exact Real.rpow_le_rpow (by positivity) (by linarith) hα
  have hE_ge : (1 + (x - uPlus) ^ 2) ^ α * (δ - deriv (reactionG f uPlus uMinus) uPlus) ≤ ε :=
    (mul_le_mul_of_nonneg_right hpow_le (by linarith)).trans hε
  have hdiv_ge : δ - deriv (reactionG f uPlus uMinus) uPlus ≤
      ε / (1 + (x - uPlus) ^ 2) ^ α :=
    (le_div_iff₀' (Real.rpow_pos_of_pos (by positivity) α)).mpr hE_ge
  have hmul : (δ - deriv (reactionG f uPlus uMinus) uPlus) * (x - uPlus) ≤
      ε * (x - uPlus) / (1 + (x - uPlus) ^ 2) ^ α := by
    calc (δ - deriv (reactionG f uPlus uMinus) uPlus) * (x - uPlus)
        ≤ (ε / (1 + (x - uPlus) ^ 2) ^ α) * (x - uPlus) :=
          mul_le_mul_of_nonneg_right hdiv_ge hdx.le
      _ = ε * (x - uPlus) / (1 + (x - uPlus) ^ 2) ^ α := by ring
  rw [rosenauFlux_apply, ← mul_div_assoc]
  dsimp only [h]
  linarith

/-- Theorem `\ref{thex1}` (`MBCG.tex:427-453`): if a monotone travelling wave exists at `\epsilon₁`,
then a monotone travelling wave also exists for every `\epsilon₂ > \epsilon₁`. -/
theorem exists_monotoneTW_of_lt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε₁ ε₂ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε₁ : 0 ≤ ε₁) (hlt : ε₁ < ε₂)
    (hex : IsMonotoneTravellingWave f uPlus uMinus α δ ε₁) :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε₂ := by
  obtain ⟨v₁, hv₁⟩ := isMonotoneTravellingWave_iff.mp hex
  have hε₁_pos : 0 < ε₁ := by
    by_contra hle
    have heq : ε₁ = 0 := le_antisymm (not_lt.mp hle) hε₁
    have hlt_lin : ε₁ < linearThreshold f uPlus uMinus δ := by
      rw [heq]; exact linearThreshold_pos hf hf_pos hu hδ
    exact no_monotoneTW_below_linearThreshold hf hf_pos hu hα hδ hε₁ hlt_lin hex
  have hε₂_pos : 0 < ε₂ := hε₁_pos.trans hlt
  obtain ⟨M_h, _, hMh_bd, -⟩ := exists_bound_deriv_negPhaseSlope hf hf_pos hu hα hδ hε₁ hv₁
  obtain ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, hγ₀_slope⟩ :=
    exists_unstableTail_uMinus hf hf_pos hu hα hδ hε₂_pos.le
  have hθ_lt : thetaPlus f uPlus uMinus δ ε₂ < thetaPlus f uPlus uMinus δ ε₁ :=
    thetaPlus_strictAnti_eps hf hf_pos hu hδ hε₁_pos hε₂_pos hlt
  have hW₁_slope := tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ hε₁ hv₁
  set θ_mid : ℝ := (thetaPlus f uPlus uMinus δ ε₂ + thetaPlus f uPlus uMinus δ ε₁) / 2
  have hW₁_ev : ∀ᶠ t in atBot, θ_mid < wavePhaseProfile v₁ (γ₀ t).1 / ((γ₀ t).1 - uMinus) := by
    have h1 : Tendsto (fun t ↦ (γ₀ t).1) atBot (𝓝[<] uMinus) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_fst.continuousAt.tendsto.comp hγ₀_lim)
        (eventually_atBot.mpr ⟨0, fun t ht ↦ (hγ₀_mem t ht).1.2⟩)
    exact (hW₁_slope.comp h1).eventually (Ioi_mem_nhds (by dsimp only [θ_mid]; linarith))
  have hγ₀_ev : ∀ᶠ t in atBot, (γ₀ t).2 / ((γ₀ t).1 - uMinus) < θ_mid :=
    hγ₀_slope.eventually (Iio_mem_nhds (by dsimp only [θ_mid]; linarith))
  obtain ⟨T, hT_prop⟩ := ((hW₁_ev.and hγ₀_ev).and (eventually_le_atBot 0)).exists
  obtain ⟨hγ₀_s_d, hγ₀_s_lim, hγ₀_s_mem⟩ :=
    unstableTail_shift hT_prop.2 hγ₀_d hγ₀_lim hγ₀_mem
  have hinit : -negPhaseSlope v₁ (γ₀ (0 + T)).1 ≤ (γ₀ (0 + T)).2 := by
    rw [zero_add, negPhaseSlope_apply, neg_neg]
    have hx_neg : (γ₀ T).1 - uMinus < 0 := sub_neg.mpr (hγ₀_mem T hT_prop.2).1.2
    have h1 := hT_prop.1.1
    have h2 := hT_prop.1.2
    have hlt_slope : (γ₀ T).2 / ((γ₀ T).1 - uMinus) <
        wavePhaseProfile v₁ (γ₀ T).1 / ((γ₀ T).1 - uMinus) := h2.trans h1
    have hmul := mul_lt_mul_of_neg_right hlt_slope hx_neg
    rw [div_mul_cancel₀ _ hx_neg.ne, div_mul_cancel₀ _ hx_neg.ne] at hmul
    exact hmul.le
  refine exists_monotoneTW_of_barrier hf hf_pos hu hα hδ hε₂_pos.le hγ₀_s_d hγ₀_s_lim hγ₀_s_mem
    ⟨(hγ₀_s_mem 0 le_rfl).1.2, le_rfl⟩ (h := negPhaseSlope v₁)
    (h' := deriv (negPhaseSlope v₁)) (M_h := M_h)
    (fun x hx ↦ by
      have hd := hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv₁ hx
      rwa [hd.deriv])
    (continuousWithinAt_negPhaseSlope_uPlus hf hf_pos hu hα hδ hε₁ hv₁)
    (by rw [negPhaseSlope_apply, wavePhaseProfile_uPlus hf hf_pos hu hδ hv₁, neg_zero])
    hMh_bd (fun x hx ↦ ?_) hinit
  have hd := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv₁ hx).deriv
  have hF_pos := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv₁ hx
  have hrf_pos := rosenauFlux_pos (α := α) hF_pos
  calc δ * deriv (negPhaseSlope v₁) x * negPhaseSlope v₁ x - reactionG f uPlus uMinus x
      = δ * ((ε₁ * rosenauFlux α (negPhaseSlope v₁ x) + reactionG f uPlus uMinus x) /
          (δ * negPhaseSlope v₁ x)) * negPhaseSlope v₁ x - reactionG f uPlus uMinus x := by
        rw [hd]
    _ = ε₁ * rosenauFlux α (negPhaseSlope v₁ x) := by field_simp [hδ.ne', hF_pos.ne']; ring
    _ ≤ ε₂ * rosenauFlux α (negPhaseSlope v₁ x) := mul_le_mul_of_nonneg_right hlt.le hrf_pos.le

/-- Corollary `\ref{moneps1}` (`MBCG.tex:464-470`, strict interior version): for `\epsilon₁ <
\epsilon₂`, the phase profile `W_2(v)` lies strictly above `W_1(v)` on `(u_+, u_-)`. -/
theorem wavePhaseProfile_strictMono_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε₁ ε₂ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε₁ : 0 ≤ ε₁) (hlt : ε₁ < ε₂)
    {v₁ v₂ : ℝ → ℝ} (hv₁ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε₁ v₁)
    (hv₂ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε₂ v₂) :
    ∀ x ∈ Ioo uPlus uMinus, wavePhaseProfile v₁ x < wavePhaseProfile v₂ x := by
  have hε₁_pos : 0 < ε₁ := by
    by_contra hle
    have heq : ε₁ = 0 := le_antisymm (not_lt.mp hle) hε₁
    have hlt_lin : ε₁ < linearThreshold f uPlus uMinus δ := by
      rw [heq]; exact linearThreshold_pos hf hf_pos hu hδ
    exact no_monotoneTW_below_linearThreshold hf hf_pos hu hα hδ hε₁ hlt_lin
      (isMonotoneTravellingWave_iff.mpr ⟨v₁, hv₁⟩)
  have hε₂_pos : 0 < ε₂ := hε₁_pos.trans hlt
  obtain ⟨M_h, _, hMh_bd, -⟩ := exists_bound_deriv_negPhaseSlope hf hf_pos hu hα hδ hε₁ hv₁
  have hθ_lt : thetaPlus f uPlus uMinus δ ε₂ < thetaPlus f uPlus uMinus δ ε₁ :=
    thetaPlus_strictAnti_eps hf hf_pos hu hδ hε₁_pos hε₂_pos hlt
  set θ_mid : ℝ := (thetaPlus f uPlus uMinus δ ε₂ + thetaPlus f uPlus uMinus δ ε₁) / 2
  have hW₁_ev : ∀ᶠ x in 𝓝[<] uMinus, θ_mid < wavePhaseProfile v₁ x / (x - uMinus) :=
    (tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ hε₁ hv₁).eventually
      (Ioi_mem_nhds (by dsimp only [θ_mid]; linarith))
  have hW₂_ev : ∀ᶠ x in 𝓝[<] uMinus, wavePhaseProfile v₂ x / (x - uMinus) < θ_mid :=
    (tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ hε₂_pos.le hv₂).eventually
      (Iio_mem_nhds (by dsimp only [θ_mid]; linarith))
  obtain ⟨a_raw, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hW₁_ev.and hW₂_ev)
  set v_R : ℝ := max ((uPlus + uMinus) / 2) ((a_raw + uMinus) / 2)
  have hv_R : v_R ∈ Ioo uPlus uMinus := ⟨lt_max_of_lt_left (by linarith),
    max_lt (by linarith) (by linarith [mem_Iio.mp ha_lt])⟩
  have ha_lt_vR : a_raw < v_R :=
    lt_of_lt_of_le (by linarith [mem_Iio.mp ha_lt]) (le_max_right _ _)
  have h_right : ∀ x ∈ Ico v_R uMinus, wavePhaseProfile v₁ x < wavePhaseProfile v₂ x :=
    fun x hx ↦ by
      have ha_mem : x ∈ Ioo a_raw uMinus := ⟨ha_lt_vR.trans_le hx.1, hx.2⟩
      obtain ⟨h1, h2⟩ := ha_sub ha_mem
      have hneg : x - uMinus < 0 := sub_neg.mpr hx.2
      have hmul := mul_lt_mul_of_neg_right (h2.trans h1) hneg
      rwa [div_mul_cancel₀ _ hneg.ne, div_mul_cancel₀ _ hneg.ne] at hmul
  intro x hx
  rcases le_or_gt v_R x with hrx | hxr
  · exact h_right x ⟨hrx, hx.2⟩
  · obtain ⟨t₀, ht₀⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv₂).symm ▸ hv_R
    obtain ⟨tx, htx⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv₂).symm ▸ hx
    have hanti₂ := wave_strictAnti hf hf_pos hu hδ hv₂
    have ht₀_lt : t₀ < tx := hanti₂.lt_iff_gt.mp (by rw [ht₀, htx]; exact hxr)
    set T : ℝ := tx - t₀ + 1
    have hT : 0 < T := by linarith
    let γ : ℝ → ℝ × ℝ := fun s ↦ (v₂ (t₀ + s), deriv v₂ (t₀ + s))
    have hγ_d : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε₂ (γ s)) (Ici 0) s :=
      fun s _ ↦ by
        have hgs := (isGlobalODESol_of_waveSol hδ.ne' hv₂).hasDerivAt (t₀ + s)
        have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
          simpa using (hasDerivAt_id s).const_add t₀
        have hc := HasDerivAt.scomp (h := fun r : ℝ ↦ t₀ + r) s hgs hlin
        simpa [γ, Function.comp_def, one_smul] using hc.hasDerivWithinAt
    have hγ_mem : ∀ s ∈ Ico 0 T, (γ s).1 ∈ Ioo uPlus uMinus := fun s _ ↦
      wave_mem_Ioo hf hf_pos hu hδ hv₂ (t₀ + s)
    have hinit : -negPhaseSlope v₁ (γ 0).1 < (γ 0).2 := by
      simp only [γ, add_zero, ht₀, negPhaseSlope_apply, neg_neg]
      rw [← wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv₂ t₀, ht₀]
      exact h_right v_R ⟨le_rfl, hv_R.2⟩
    have hstrict := trap_above_strict_barrier hα hδ hε₂_pos.le hT
      (h' := deriv (negPhaseSlope v₁))
      (fun y hy ↦ by
        have hd := hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv₁ hy
        rwa [hd.deriv])
      hMh_bd
      (fun y hy ↦ by
        have hd := (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv₁ hy).deriv
        have hF := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv₁ hy
        have hrf := rosenauFlux_pos (α := α) hF
        calc δ * deriv (negPhaseSlope v₁) y * negPhaseSlope v₁ y - reactionG f uPlus uMinus y
            = δ * ((ε₁ * rosenauFlux α (negPhaseSlope v₁ y) + reactionG f uPlus uMinus y) /
                (δ * negPhaseSlope v₁ y)) * negPhaseSlope v₁ y - reactionG f uPlus uMinus y := by
              rw [hd]
          _ = ε₁ * rosenauFlux α (negPhaseSlope v₁ y) := by field_simp [hδ.ne', hF.ne']; ring
          _ ≤ ε₂ * rosenauFlux α (negPhaseSlope v₁ y) :=
              mul_le_mul_of_nonneg_right hlt.le hrf.le)
      hγ_d hγ_mem hinit
    have hs_mem : tx - t₀ ∈ Ico 0 T := ⟨by linarith, by dsimp only [T]; linarith⟩
    have hres := hstrict (tx - t₀) hs_mem
    have htx_eq : t₀ + (tx - t₀) = tx := by ring
    dsimp only [γ] at hres
    rw [htx_eq, htx, negPhaseSlope_apply, neg_neg, ← htx,
      ← wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv₂ tx, htx] at hres
    exact hres

/-- Corollary `\ref{moneps1}` (`MBCG.tex:464-470`, closed interval version). -/
theorem wavePhaseProfile_mono_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε₁ ε₂ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε₁ : 0 ≤ ε₁) (hlt : ε₁ < ε₂)
    {v₁ v₂ : ℝ → ℝ} (hv₁ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε₁ v₁)
    (hv₂ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε₂ v₂) :
    ∀ x ∈ Icc uPlus uMinus, wavePhaseProfile v₁ x ≤ wavePhaseProfile v₂ x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · rw [wavePhaseProfile_uPlus hf hf_pos hu hδ hv₁, wavePhaseProfile_uPlus hf hf_pos hu hδ hv₂]
  · rcases eq_or_lt_of_le hx.2 with rfl | h2
    · rw [wavePhaseProfile_uMinus hf hf_pos hu hδ hv₁,
        wavePhaseProfile_uMinus hf hf_pos hu hδ hv₂]
    · exact (wavePhaseProfile_strictMono_eps hf hf_pos hu hα hδ hε₁ hlt hv₁ hv₂ x ⟨h1, h2⟩).le

theorem negPhaseSlope_anti_eps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε₁ ε₂ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε₁ : 0 ≤ ε₁) (hlt : ε₁ < ε₂)
    {v₁ v₂ : ℝ → ℝ} (hv₁ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε₁ v₁)
    (hv₂ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε₂ v₂) :
    ∀ x ∈ Icc uPlus uMinus, negPhaseSlope v₂ x ≤ negPhaseSlope v₁ x := fun x hx ↦ by
  simp only [negPhaseSlope_apply]
  exact neg_le_neg (wavePhaseProfile_mono_eps hf hf_pos hu hα hδ hε₁ hlt hv₁ hv₂ x hx)

end ExistenceAndMonotonicity

section EpsMinAPI

theorem epsMin_ge_linearThreshold {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) :
    linearThreshold f uPlus uMinus δ ≤ epsMin f uPlus uMinus α δ := by
  rw [epsMin_def]
  obtain ⟨E, hE, hE_ex⟩ := exists_monotoneTW_large_eps hf hf_pos hu hα hδ
  refine le_csInf ⟨E, hE, hE_ex E le_rfl⟩ fun ε hε ↦ ?_
  by_contra hlt
  exact no_monotoneTW_below_linearThreshold hf hf_pos hu hα hδ hε.1.le (not_le.mp hlt) hε.2

theorem epsMin_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) :
    0 < epsMin f uPlus uMinus α δ :=
  (linearThreshold_pos hf hf_pos hu hδ).trans_le (epsMin_ge_linearThreshold hf hf_pos hu hα hδ)

/-- Existence of a monotone travelling wave at the minimal viscosity `\epsilon_{\min}(\alpha,
\delta)` (`MBCG.tex:486`). -/
theorem exists_monotoneTW_at_epsMin {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) :
    IsMonotoneTravellingWave f uPlus uMinus α δ (epsMin f uPlus uMinus α δ) := by
  set S : Set ℝ := {ε : ℝ | 0 < ε ∧ IsMonotoneTravellingWave f uPlus uMinus α δ ε}
  obtain ⟨E, hE, hE_ex⟩ := exists_monotoneTW_large_eps hf hf_pos hu hα hδ
  have hS_ne : S.Nonempty := ⟨E, hE, hE_ex E le_rfl⟩
  have hmem : ∀ n : ℕ, ∃ ε ∈ S, ε < epsMin f uPlus uMinus α δ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : sInf S < epsMin f uPlus uMinus α δ + 1 / ((n : ℝ) + 1) := by
      rw [← epsMin_def]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact exists_lt_of_csInf_lt hS_ne hlt
  choose εₙ hεₙ_S hεₙ_lt using hmem
  have hεₙ_ge : ∀ n : ℕ, epsMin f uPlus uMinus α δ ≤ εₙ n := fun n ↦ by
    rw [epsMin_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ (hεₙ_S n)
  have hε_lim : Tendsto εₙ atTop (𝓝 (epsMin f uPlus uMinus α δ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall hεₙ_ge) (Eventually.of_forall fun n ↦ (hεₙ_lt n).le)
    simpa using (tendsto_const_nhds (x := epsMin f uPlus uMinus α δ)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact monotoneTW_closed_under_params hf hf_pos hu hα hδ
    (epsMin_pos hf hf_pos hu hα hδ).le (fun _ ↦ hα) (fun _ ↦ hδ) (fun n ↦ (hεₙ_S n).1.le)
    tendsto_const_nhds tendsto_const_nhds hε_lim fun n ↦ (hεₙ_S n).2

theorem isMonotoneTravellingWave_iff_epsMin_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε ↔ epsMin f uPlus uMinus α δ ≤ ε := by
  constructor
  · intro hex
    have hε_pos : 0 < ε := by
      by_contra hle
      have heq : ε = 0 := le_antisymm (not_lt.mp hle) hε
      have hlt_lin : ε < linearThreshold f uPlus uMinus δ := by
        rw [heq]; exact linearThreshold_pos hf hf_pos hu hδ
      exact no_monotoneTW_below_linearThreshold hf hf_pos hu hα hδ hε hlt_lin hex
    rw [epsMin_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε_pos, hex⟩
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact exists_monotoneTW_at_epsMin hf hf_pos hu hα hδ
    · exact exists_monotoneTW_of_lt hf hf_pos hu hα hδ
        (epsMin_pos hf hf_pos hu hα hδ).le hlt
        (exists_monotoneTW_at_epsMin hf hf_pos hu hα hδ)

end EpsMinAPI

end Papers.arxiv_2408_14631

end
