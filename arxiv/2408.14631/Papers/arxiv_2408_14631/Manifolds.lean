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

public import Papers.arxiv_2408_14631.Asymptotics
public import PaperLib.Analysis.ODE.PlanarSeparatrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Saddle Manifolds at `(u_-, 0)`, Global Wave Uniqueness, and Parameter Closedness

Analysis at the saddle equilibrium `(u_-, 0)` and compactness of the monotone travelling-wave
locus: existence and trajectory properties of the `C^1` unstable manifold at `(u_-, 0)` via
`PlanarSaddleManifold`, automatic asymptotic slope `\theta_+` at `u_-` for every monotone
travelling wave, global uniqueness of the phase profile `W(v)` across any waves sharing
`(\alpha, \delta, \epsilon)` via `PlanarSeparatrix`, and closedness of `IsMonotoneTravellingWave`
under limits of `(\alpha_n, \delta_n, \epsilon_n)`.

## Main declarations

- `exists_unstableManifold_uMinus`, `exists_unstableTail_uMinus`
- `tendsto_slope_uMinus_of_waveSol`, `tendsto_wavePhaseProfile_slope_uMinus`
- `wavePhaseProfile_eqOn_of_monotoneTW`, `negPhaseSlope_eqOn_of_monotoneTW`
- `monotoneTW_closed_under_params`

## Source correspondence

- `MBCG.tex`, `\label{gen}` (arXiv:2408.14631):
  - `(\ref{twsys})`, Lemma `\ref{rot1}`, Lemma `\ref{sm}`, Theorem `\ref{cont}`:
    `exists_unstableManifold_uMinus`, `tendsto_slope_uMinus_of_waveSol`,
    `wavePhaseProfile_eqOn_of_monotoneTW`, `monotoneTW_closed_under_params`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section UnstableManifold

private lemma antitoneOn_fst_of_snd_neg {f : ℝ → ℝ} {uPlus uMinus α δ ε a b : ℝ}
    {γ : ℝ → ℝ × ℝ} (hab : a ≤ b)
    (hγ_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Iic 0) t)
    (hγ_snd : ∀ t ∈ Ioo a b, (γ t).2 < 0)
    (hb0 : b ≤ 0) : (γ b).1 ≤ (γ a).1 := by
  have hsub : Icc a b ⊆ Iic 0 := fun s hs ↦ hs.2.trans hb0
  have hcont : ContinuousOn (fun s ↦ (γ s).1) (Icc a b) := fun s hs ↦
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt s
      ((hγ_deriv s hs).mono hsub)).continuousWithinAt
  have hanti : AntitoneOn (fun s ↦ (γ s).1) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_
    · intro s hs
      have hs' : s ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ hs
      have hd := (hγ_deriv s ⟨hs'.1.le, hs'.2.le⟩).hasDerivAt
        (Iic_mem_nhds (hs'.2.trans_le hb0))
      exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivAt s
        hd).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ hs
      have hd := (hγ_deriv s ⟨hs'.1.le, hs'.2.le⟩).hasDerivAt
        (Iic_mem_nhds (hs'.2.trans_le hb0))
      have hd1 : HasDerivAt (fun r ↦ (γ r).1) (γ s).2 s := by
        simpa [twSysField_apply, Function.comp_def] using
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivAt s hd
      rw [hd1.deriv]
      exact (hγ_snd s hs').le
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Existence of the `C^1` local unstable manifold `w = y(v)` at the saddle `(u_-, 0)`, with
backward integral curves `γ₀ : (-∞, 0] → Ioo u_+ u_- × Iio 0` launching from any point `(x, y x)`
with `x ∈ (u_- - ρ, u_-)`. -/
theorem exists_unstableManifold_uMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (_hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) :
    ∃ (y : ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ uPlus < uMinus - ρ ∧
      ContDiffAt ℝ 1 y uMinus ∧ y uMinus = 0 ∧
      deriv y uMinus = thetaPlus f uPlus uMinus δ ε ∧
      (∀ u ∈ Ioo (uMinus - ρ) uMinus, y u < 0) ∧
      Tendsto (fun u ↦ y u / (u - uMinus)) (𝓝[<] uMinus)
        (𝓝 (thetaPlus f uPlus uMinus δ ε)) ∧
      ∀ x ∈ Ioo (uMinus - ρ) uMinus, ∃ γ₀ : ℝ → ℝ × ℝ,
        γ₀ 0 = (x, y x) ∧
        (∀ t ≤ (0 : ℝ),
          HasDerivWithinAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) (Iic 0) t) ∧
        Tendsto γ₀ atBot (𝓝 (uMinus, 0)) ∧
        (∀ t ≤ (0 : ℝ), (γ₀ t).1 ∈ Ioo uPlus uMinus ∧ (γ₀ t).2 < 0) ∧
        (∀ t ≤ (0 : ℝ), (γ₀ t).2 = y (γ₀ t).1) := by
  set θp := thetaPlus f uPlus uMinus δ ε
  have hθ_pos : 0 < θp := thetaPlus_pos hf hf_pos hu hδ
  have hV_cd : ContDiffAt ℝ 1 (twSysField f uPlus uMinus α δ ε) (uMinus, 0) :=
    ((contDiff_twSysField hf uPlus uMinus α δ ε).of_le (by norm_num)).contDiffAt
  have hV0 := twSysField_uMinus f uPlus uMinus α δ ε
  have hdV := hasFDerivAt_twSysField_uMinus hf uPlus uMinus α δ ε
  have hm : (1 : ℝ) * θp ^ 2 + (0 - (-ε / δ)) * θp -
      deriv (reactionG f uPlus uMinus) uMinus / δ = 0 := by
    have hq := thetaPlus_quadratic (ε := ε) hu hf hf_pos hδ
    dsimp only [θp]
    linear_combination hq
  have hlam : (0 : ℝ) + 1 * θp ≠ 0 := by linarith
  have hsaddle : (-ε / δ - 1 * θp) / ((0 : ℝ) + 1 * θp) < 0 := by
    have hneg : -ε / δ - 1 * θp < 0 := by
      have : 0 ≤ ε / δ := div_nonneg hε hδ.le
      rw [neg_div]
      linarith
    exact div_neg_of_neg_of_pos hneg (by linarith)
  obtain ⟨y, hy_cd, hy0, hyd, -, δ_sep, hδ_sep, h_ic⟩ :=
    ODE.exists_planarC1Field_separatrix_isIntegralCurve hV_cd hV0 hdV hm hlam hsaddle
  dsimp only at hy_cd hy0 hyd
  have hy_has : HasDerivAt y θp uMinus :=
    (hy_cd.differentiableAt one_ne_zero).hasDerivAt.congr_deriv hyd
  have hslope : Tendsto (fun u ↦ y u / (u - uMinus)) (𝓝[<] uMinus) (𝓝 θp) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hy_has).mono_left
      (nhdsWithin_mono (s := Iio uMinus) (t := {uMinus}ᶜ) uMinus
        fun _ hx ↦ mem_compl_singleton_iff.mpr (ne_of_lt (mem_Iio.mp hx)))
    refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun u _ ↦ ?_)
    rw [slope_def_field, hy0, sub_zero]
  have h_pos_slope : ∀ᶠ u in 𝓝[<] uMinus, θp / 2 < y u / (u - uMinus) :=
    hslope.eventually (Ioi_mem_nhds (half_lt_self hθ_pos))
  obtain ⟨a, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h_pos_slope
  set ρ : ℝ := min (δ_sep / 2) (min ((uMinus - uPlus) / 2) ((uMinus - a) / 2))
  have hρ_pos : 0 < ρ :=
    lt_min (half_pos hδ_sep) (lt_min (half_pos (sub_pos.mpr hu)) (half_pos (sub_pos.mpr ha_lt)))
  have hρ_uPlus : uPlus < uMinus - ρ := by
    have : ρ ≤ (uMinus - uPlus) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [sub_pos.mpr hu]
  have hy_neg : ∀ u ∈ Ioo (uMinus - ρ) uMinus, y u < 0 := fun u hu_mem ↦ by
    have hu_a : u ∈ Ioo a uMinus := by
      have : ρ ≤ (uMinus - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hu_mem.1], hu_mem.2⟩
    have hquot : 0 < y u / (u - uMinus) := (half_pos hθ_pos).trans (ha_sub hu_a)
    have hsub_neg : u - uMinus < 0 := sub_neg.mpr hu_mem.2
    exact (div_pos_iff.mp hquot).elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.1)
  refine ⟨y, ρ, hρ_pos, hρ_uPlus, hy_cd, hy0, hyd, hy_neg, hslope, fun x hx ↦ ?_⟩
  have hx_ball : x ∈ ball uMinus δ_sep := by
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith [hx.1, min_le_left (δ_sep / 2) (min ((uMinus - uPlus) / 2) ((uMinus - a) / 2))]
  obtain ⟨γ₀, hγ₀_ic, hγ₀_0, hγ₀_lim, hγ₀_graph⟩ := (h_ic x hx_ball).2 (by linarith)
  have hγ₀_lt_uMinus : ∀ t ≤ (0 : ℝ), (γ₀ t).1 < uMinus := by
    intro t ht
    by_contra hnot
    push Not at hnot
    have hcont : ContinuousOn (fun s ↦ (γ₀ s).1) (Icc t 0) :=
      continuous_fst.comp_continuousOn (hγ₀_ic.continuousOn.mono fun s hs ↦ hs.2)
    have hx_lt : (γ₀ 0).1 < uMinus := by simpa [hγ₀_0] using hx.2
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' ht hcont ⟨hx_lt.le, hnot⟩
    have ht₁_lt0 : t₁ < 0 := lt_of_le_of_ne ht₁_mem.2 fun heq ↦ by
      rw [heq] at ht₁_eq; linarith
    have hw₁_eq : (γ₀ t₁).2 = 0 := by
      rw [hγ₀_graph t₁ ht₁_mem.2, show (γ₀ t₁).1 = uMinus from ht₁_eq, hy0]
    have hlip := locallyLipschitzOn_twSysField hf uPlus uMinus α δ ε
    have hsol1 : ODE.IsLocalODESolIcc (twSysField f uPlus uMinus α δ ε) univ t₁ 0 γ₀ :=
      ⟨ht₁_lt0.le, fun _ _ ↦ mem_univ _, fun s hs ↦
        (hγ₀_ic s hs.2).mono fun _ hr ↦ hr.2⟩
    have hsol2 : ODE.IsLocalODESolIcc (twSysField f uPlus uMinus α δ ε) univ t₁ 0
        (fun _ ↦ (uMinus, 0)) :=
      ⟨ht₁_lt0.le, fun _ _ ↦ mem_univ _, fun s _ ↦ by
        rw [twSysField_uMinus f uPlus uMinus α δ ε]
        exact hasDerivWithinAt_const s (Icc t₁ 0) (uMinus, 0)⟩
    have heq_on := ODE.eqOn_Icc_of_locallyLipschitzOn_left hlip hsol1 hsol2
      (Prod.ext ht₁_eq hw₁_eq)
    have h0 := congrArg Prod.fst (heq_on ⟨ht₁_lt0.le, le_rfl⟩)
    linarith [hx_lt, h0]
  have hγ₀_gt_lo : ∀ t ≤ (0 : ℝ), uMinus - ρ < (γ₀ t).1 := by
    intro t ht
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Icc t 0 | (γ₀ s).1 ≤ uMinus - ρ}
    have hS_ne : S.Nonempty := ⟨t, ⟨le_rfl, ht⟩, hnot⟩
    have hS_bdd : BddAbove S := ⟨0, fun _ hs ↦ hs.1.2⟩
    have hcont : ContinuousOn (fun s ↦ (γ₀ s).1) (Icc t 0) :=
      continuous_fst.comp_continuousOn (hγ₀_ic.continuousOn.mono fun s hs ↦ hs.2)
    have hS_closed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set s₁ : ℝ := sSup S
    have hs₁_mem : s₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hs₁_lt0 : s₁ < 0 := lt_of_le_of_ne hs₁_mem.1.2 fun heq ↦ by
      have h0 : (γ₀ 0).1 ≤ uMinus - ρ := heq ▸ hs₁_mem.2
      have hgt : uMinus - ρ < (γ₀ 0).1 := by simpa [hγ₀_0] using hx.1
      linarith
    have h_in_Ioo : ∀ s ∈ Ioo s₁ 0, (γ₀ s).1 ∈ Ioo (uMinus - ρ) uMinus := fun s hs ↦ by
      have hnotS : s ∉ S := fun hsS ↦ hs.1.not_ge (le_csSup hS_bdd hsS)
      have hs_Icc : s ∈ Icc t 0 := ⟨hs₁_mem.1.1.trans hs.1.le, hs.2.le⟩
      have hgt : uMinus - ρ < (γ₀ s).1 := by
        by_contra hle
        exact hnotS ⟨hs_Icc, not_lt.mp hle⟩
      exact ⟨hgt, hγ₀_lt_uMinus s hs.2.le⟩
    have h_snd_neg : ∀ s ∈ Ioo s₁ 0, (γ₀ s).2 < 0 := fun s hs ↦ by
      rw [hγ₀_graph s hs.2.le]
      exact hy_neg _ (h_in_Ioo s hs)
    have hanti := antitoneOn_fst_of_snd_neg hs₁_lt0.le (fun s hs ↦ hγ₀_ic s hs.2) h_snd_neg le_rfl
    have hgt : uMinus - ρ < (γ₀ 0).1 := by simpa [hγ₀_0] using hx.1
    linarith [hanti, hs₁_mem.2]
  refine ⟨γ₀, hγ₀_0, fun t ht ↦ hγ₀_ic t ht, hγ₀_lim, fun t ht ↦ ?_, hγ₀_graph⟩
  have hm1 : (γ₀ t).1 ∈ Ioo uPlus uMinus :=
    ⟨hρ_uPlus.trans (hγ₀_gt_lo t ht), hγ₀_lt_uMinus t ht⟩
  have hm2 : (γ₀ t).2 < 0 := by
    rw [hγ₀_graph t ht]
    exact hy_neg _ ⟨hγ₀_gt_lo t ht, hγ₀_lt_uMinus t ht⟩
  exact ⟨hm1, hm2⟩

/-- Convenience wrapper picking a concrete unstable-manifold tail `γ₀ : (-∞, 0] → Ioo u_+ u_- ×
Iio 0` converging to `(u_-, 0)` with asymptotic slope `\theta_+` as `t → -\infty`. -/
theorem exists_unstableTail_uMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) :
    ∃ γ₀ : ℝ → ℝ × ℝ,
      (∀ t ≤ (0 : ℝ),
        HasDerivWithinAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) (Iic 0) t) ∧
      Tendsto γ₀ atBot (𝓝 (uMinus, 0)) ∧
      (∀ t ≤ (0 : ℝ), (γ₀ t).1 ∈ Ioo uPlus uMinus ∧ (γ₀ t).2 < 0) ∧
      Tendsto (fun t ↦ (γ₀ t).2 / ((γ₀ t).1 - uMinus)) atBot
        (𝓝 (thetaPlus f uPlus uMinus δ ε)) := by
  obtain ⟨y, ρ, hρ, -, -, -, -, -, hslope, hex⟩ :=
    exists_unstableManifold_uMinus hf hf_pos hu hα hδ hε
  obtain ⟨γ₀, -, hγ₀_d, hγ₀_lim, hγ₀_mem, hγ₀_gr⟩ :=
    hex (uMinus - ρ / 2) ⟨by linarith, by linarith⟩
  refine ⟨γ₀, hγ₀_d, hγ₀_lim, hγ₀_mem, ?_⟩
  have h1 : Tendsto (fun t ↦ (γ₀ t).1) atBot (𝓝[<] uMinus) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousAt.tendsto.comp hγ₀_lim) ?_
    exact eventually_atBot.mpr ⟨0, fun t ht ↦ (hγ₀_mem t ht).1.2⟩
  refine (hslope.comp h1).congr' ?_
  exact eventually_atBot.mpr ⟨0, fun t ht ↦ by simp only [Function.comp_apply, hγ₀_gr t ht]⟩

end UnstableManifold

section SlopeAtUMinusAndGlobalUniqueness

private lemma wave_slope_uMinus_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    (ζ : ℝ) :
    HasDerivAt (fun t ↦ deriv v t / (v t - uMinus))
      (-(ε / δ) * (1 / (1 + deriv v ζ ^ 2) ^ α) * (deriv v ζ / (v ζ - uMinus)) +
        reactionG f uPlus uMinus (v ζ) / (δ * (v ζ - uMinus)) -
        (deriv v ζ / (v ζ - uMinus)) ^ 2) ζ := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv1 : Differentiable ℝ v := hv_sol.1.differentiable (by norm_num)
  have hv2 : Differentiable ℝ (deriv v) := hv_sol.1.differentiable_deriv_two
  have hmem := wave_mem_Ioo hf hf_pos hu hδ hv ζ
  have hv_ne : v ζ - uMinus ≠ 0 := (sub_neg.mpr hmem.2).ne
  have hd1 : HasDerivAt (fun t ↦ v t - uMinus) (deriv v ζ) ζ :=
    ((hv1 ζ).hasDerivAt).sub_const uMinus
  have hdd_eq : deriv (deriv v) ζ =
      (-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ := by
    have hspec := hv_sol.2.2.2.2 ζ
    rw [rosenauFlux_apply]
    field_simp [hδ.ne'] at hspec ⊢
    linarith
  have hd2 : HasDerivAt (deriv v)
      ((-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ) ζ := by
    rw [← hdd_eq]; exact (hv2 ζ).hasDerivAt
  refine (hd2.div hd1 hv_ne).congr_deriv ?_
  rw [rosenauFlux_apply]
  field_simp [hv_ne, hδ.ne']

private lemma backward_stay_below_of_deriv_quad_ge {r : ℝ → ℝ} {U m κ Z₀ : ℝ}
    (hm : 0 < m) (hκ : 0 < κ) (hr_diff : ∀ t : ℝ, DifferentiableAt ℝ r t)
    (hr_bd : ∀ t ≥ Z₀, U ≤ r t → κ * (1 + r t ^ 2) + m ≤ deriv r t) :
    ∀ t ≥ Z₀, r t < U := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀_ge, ht₀_ge_U⟩ := hnot
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun s ↦ (hr_diff s).continuousAt
  have hstay : ∀ t ≥ t₀, U ≤ r t := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {s ∈ Icc t₀ t | r s < U}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hlt⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    set s₁ : ℝ := sInf S
    have hs₁_ge : t₀ ≤ s₁ := le_csInf hS_ne fun _ hs ↦ hs.1.1
    have hs₁_le : s₁ ≤ t := csInf_le hS_bdd ⟨⟨ht, le_rfl⟩, hlt⟩
    have hr_ge_s₁ : U ≤ r s₁ := by
      rcases eq_or_lt_of_le hs₁_ge with heq | hs₁_gt
      · rw [← heq]; exact ht₀_ge_U
      · by_contra hlt1
        push Not at hlt1
        have hnhds : ∀ᶠ s in 𝓝 s₁, r s < U :=
          hr_cont.continuousAt.eventually (Iio_mem_nhds hlt1)
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨ρ, hρ, hball⟩ := hnhds
        set u : ℝ := max t₀ (s₁ - ρ / 2)
        have hu_mem : u ∈ S := by
          refine ⟨⟨le_max_left _ _, (max_le hs₁_ge (by linarith)).trans hs₁_le⟩, hball ?_⟩
          rw [Real.dist_eq, abs_lt]
          have hu_le : u ≤ s₁ := max_le hs₁_gt.le (by linarith)
          exact ⟨by linarith [le_max_right t₀ (s₁ - ρ / 2)], by linarith⟩
        have hle := csInf_le hS_bdd hu_mem
        have : u < s₁ := max_lt hs₁_gt (by linarith)
        linarith
    have hderiv_pos : 0 < deriv r s₁ := by
      have h1 := hr_bd s₁ (ht₀_ge.trans hs₁_ge) hr_ge_s₁
      have h2 : 0 ≤ κ * (1 + r s₁ ^ 2) := by positivity
      linarith
    have hr_ev : ∀ᶠ s in 𝓝[>] s₁, U ≤ r s := by
      have hslope : Tendsto (slope r s₁) (𝓝[>] s₁) (𝓝 (deriv r s₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hr_diff s₁).hasDerivAt).mono_left
          (nhdsWithin_mono s₁ fun _ hs ↦ ne_of_gt hs)
      filter_upwards [self_mem_nhdsWithin, hslope.eventually (Ioi_mem_nhds hderiv_pos)] with
        s hs hgt
      rw [slope_def_field] at hgt
      have hsub : 0 < s - s₁ := sub_pos.mpr hs
      have hpos : 0 < r s - r s₁ :=
        (div_pos_iff.mp hgt).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
      linarith
    obtain ⟨b, hb_gt, hb_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr_ev
    obtain ⟨u, huS, hu_lt⟩ : ∃ u ∈ S, u < b := by
      by_contra hnone
      simp only [not_exists, not_and, not_lt] at hnone
      have : b ≤ s₁ := le_csInf hS_ne hnone
      linarith [mem_Ioi.mp hb_gt]
    have hu_ge : s₁ ≤ u := csInf_le hS_bdd huS
    have hu_ne : u ≠ s₁ := fun heq ↦ by rw [heq] at huS; linarith [huS.2]
    exact huS.2.not_ge (hb_le ⟨lt_of_le_of_ne hu_ge hu_ne.symm, hu_lt⟩)
  let θ : ℝ → ℝ := fun t ↦ Real.arctan (r t)
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (deriv r t / (1 + r t ^ 2)) t := fun t ↦
    ((Real.hasDerivAt_arctan _).comp t (hr_diff t).hasDerivAt).congr_deriv (by ring)
  have hθ_cont : Continuous θ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hθ_ge : ∀ t ≥ t₀, κ ≤ deriv θ t := fun t ht ↦ by
    rw [(hθ_deriv t).deriv]
    have hbd := hr_bd t (ht₀_ge.trans ht) (hstay t ht)
    have hden : 0 < 1 + r t ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    linarith
  set t₁ : ℝ := t₀ + (Real.pi / κ + 1)
  have hlt_t : t₀ < t₁ := by dsimp only [t₁]; linarith [div_pos Real.pi_pos hκ]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope θ (deriv θ) hlt_t hθ_cont.continuousOn
    fun t _ ↦ ((hθ_deriv t).differentiableAt).hasDerivAt
  have hderiv_ξ : κ ≤ deriv θ ξ := hθ_ge ξ hξ.1.le
  have hslope_ge : κ ≤ (θ t₁ - θ t₀) / (t₁ - t₀) := hξ_eq ▸ hderiv_ξ
  have hsub : t₁ - t₀ = Real.pi / κ + 1 := by dsimp only [t₁]; ring
  have hprod : κ * (Real.pi / κ + 1) ≤ θ t₁ - θ t₀ := by
    have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt_t
    nlinarith [(le_div_iff₀ hpos).mp hslope_ge]
  have hκ_mul : κ * (Real.pi / κ + 1) = Real.pi + κ := by
    field_simp [hκ.ne']
  have hhi := Real.arctan_lt_pi_div_two (r t₁)
  have hlo := Real.neg_pi_div_two_lt_arctan (r t₀)
  linarith

private lemma backward_stay_above_of_pos_deriv_neg {r : ℝ → ℝ} {L m Z₀ : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hr_pos : ∀ t : ℝ, 0 < r t)
    (hr_diff : ∀ t : ℝ, DifferentiableAt ℝ r t)
    (hr_bd : ∀ t ≥ Z₀, r t ≤ L → deriv r t ≤ -m) :
    ∀ t ≥ Z₀, L < r t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀_ge, ht₀_le⟩ := hnot
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun s ↦ (hr_diff s).continuousAt
  have hstay : ∀ t ≥ t₀, r t ≤ L := fun t ht ↦ by
    by_contra hgt
    push Not at hgt
    let S : Set ℝ := {s ∈ Icc t₀ t | L < r s}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hgt⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    set s₁ : ℝ := sInf S
    have hs₁_ge : t₀ ≤ s₁ := le_csInf hS_ne fun _ hs ↦ hs.1.1
    have hs₁_le : s₁ ≤ t := csInf_le hS_bdd ⟨⟨ht, le_rfl⟩, hgt⟩
    have hr_le_s₁ : r s₁ ≤ L := by
      rcases eq_or_lt_of_le hs₁_ge with heq | hs₁_gt
      · rw [← heq]; exact ht₀_le
      · by_contra hgt1
        push Not at hgt1
        have hnhds : ∀ᶠ s in 𝓝 s₁, L < r s :=
          hr_cont.continuousAt.eventually (Ioi_mem_nhds hgt1)
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨ρ, hρ, hball⟩ := hnhds
        set u : ℝ := max t₀ (s₁ - ρ / 2)
        have hu_mem : u ∈ S := by
          refine ⟨⟨le_max_left _ _, (max_le hs₁_ge (by linarith)).trans hs₁_le⟩, hball ?_⟩
          rw [Real.dist_eq, abs_lt]
          have hu_le : u ≤ s₁ := max_le hs₁_gt.le (by linarith)
          exact ⟨by linarith [le_max_right t₀ (s₁ - ρ / 2)], by linarith⟩
        have hle := csInf_le hS_bdd hu_mem
        have : u < s₁ := max_lt hs₁_gt (by linarith)
        linarith
    have hderiv_neg : deriv r s₁ < 0 := by linarith [hr_bd s₁ (ht₀_ge.trans hs₁_ge) hr_le_s₁]
    have hr_ev : ∀ᶠ s in 𝓝[>] s₁, r s ≤ L := by
      have hslope : Tendsto (slope r s₁) (𝓝[>] s₁) (𝓝 (deriv r s₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hr_diff s₁).hasDerivAt).mono_left
          (nhdsWithin_mono s₁ fun _ hs ↦ ne_of_gt hs)
      filter_upwards [self_mem_nhdsWithin, hslope.eventually (Iio_mem_nhds hderiv_neg)] with
        s hs hlt
      rw [slope_def_field] at hlt
      have hsub : 0 < s - s₁ := sub_pos.mpr hs
      have hlt' : r s - r s₁ < 0 :=
        (div_neg_iff.mp hlt).elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.1)
      linarith
    obtain ⟨b, hb_gt, hb_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr_ev
    obtain ⟨u, huS, hu_lt⟩ : ∃ u ∈ S, u < b := by
      by_contra hnone
      simp only [not_exists, not_and, not_lt] at hnone
      have : b ≤ s₁ := le_csInf hS_ne hnone
      linarith [mem_Ioi.mp hb_gt]
    have hu_ge : s₁ ≤ u := csInf_le hS_bdd huS
    have hu_ne : u ≠ s₁ := fun heq ↦ by rw [heq] at huS; linarith [huS.2]
    exact huS.2.not_ge (hb_le ⟨lt_of_le_of_ne hu_ge hu_ne.symm, hu_lt⟩)
  set t₁ : ℝ := t₀ + (L / m + 1)
  have hlt_t : t₀ < t₁ := by dsimp only [t₁]; linarith [div_pos hL hm]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope r (deriv r) hlt_t hr_cont.continuousOn
    fun t _ ↦ (hr_diff t).hasDerivAt
  have hderiv_ξ : deriv r ξ ≤ -m := hr_bd ξ (ht₀_ge.trans hξ.1.le) (hstay ξ hξ.1.le)
  have hslope_le : (r t₁ - r t₀) / (t₁ - t₀) ≤ -m := hξ_eq ▸ hderiv_ξ
  have hsub : t₁ - t₀ = L / m + 1 := by dsimp only [t₁]; ring
  have hprod : r t₁ - r t₀ ≤ -m * (L / m + 1) := by
    have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt_t
    nlinarith [(div_le_iff₀ hpos).mp hslope_le]
  have hm_mul : -m * (L / m + 1) = -L - m := by
    field_simp [hm.ne']; ring
  linarith [hr_pos t₁]

/-- Every monotone travelling wave approaches the saddle `(u_-, 0)` as `\zeta \to -\infty` with
exact asymptotic slope `\theta_+`. -/
theorem tendsto_slope_uMinus_of_waveSol {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (fun ζ ↦ deriv v ζ / (v ζ - uMinus)) atBot
      (𝓝 (thetaPlus f uPlus uMinus δ ε)) := by
  set θp := thetaPlus f uPlus uMinus δ ε
  have hθ_pos : 0 < θp := thetaPlus_pos hf hf_pos hu hδ
  have hquad : θp ^ 2 + (ε / δ) * θp - deriv (reactionG f uPlus uMinus) uMinus / δ = 0 :=
    thetaPlus_quadratic hu hf hf_pos hδ
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_at : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uMinus) uMinus := by
    rw [deriv_reactionG hf1]
    exact hasDerivAt_reactionG hf1 uPlus uMinus uMinus
  have hslope_g : Tendsto (fun u ↦ reactionG f uPlus uMinus u / (u - uMinus)) (𝓝[≠] uMinus)
      (𝓝 (deriv (reactionG f uPlus uMinus) uMinus)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hg_at).congr'
      (eventually_of_mem self_mem_nhdsWithin fun u _ ↦ ?_)
    rw [slope_def_field, reactionG_uMinus, sub_zero]
  have hv_nhds : Tendsto (fun s ↦ v (-s)) atTop (𝓝[≠] uMinus) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hv_sol.2.2.1.comp tendsto_neg_atTop_atBot) ?_
    exact Eventually.of_forall fun s ↦ (wave_mem_Ioo hf hf_pos hu hδ hv (-s)).2.ne
  have hg_lim : Tendsto (fun s ↦ reactionG f uPlus uMinus (v (-s)) / (δ * (v (-s) - uMinus)))
      atTop (𝓝 (deriv (reactionG f uPlus uMinus) uMinus / δ)) := by
    have h1 := (hslope_g.comp hv_nhds).div_const δ
    refine h1.congr fun s ↦ ?_
    rw [Function.comp_apply, div_div, mul_comm (v (-s) - uMinus) δ]
  have hdv_lim : Tendsto (fun s ↦ (1 : ℝ) / (1 + deriv v (-s) ^ 2) ^ α) atTop (𝓝 1) := by
    have h0 := (tendsto_deriv_wave_atBot hf hf_pos hu hα hδ hε hv).comp tendsto_neg_atTop_atBot
    have hbase : Tendsto (fun s ↦ 1 + deriv v (-s) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h0.pow 2)
    have hrpow : Tendsto (fun s ↦ (1 + deriv v (-s) ^ 2) ^ α) atTop (𝓝 (1 : ℝ)) := by
      simpa [Function.comp_def] using
        ((continuousAt_id (x := (1 : ℝ))).rpow_const (Or.inl one_ne_zero)).tendsto.comp hbase
    simpa [one_div] using hrpow.inv₀ one_ne_zero
  let r : ℝ → ℝ := fun s ↦ deriv v (-s) / (v (-s) - uMinus)
  have hr_pos : ∀ s : ℝ, 0 < r s := fun s ↦
    div_pos_of_neg_of_neg (deriv_wave_neg hf hf_pos hu hδ hv (-s))
      (sub_neg.mpr (wave_mem_Ioo hf hf_pos hu hδ hv (-s)).2)
  have hr_deriv : ∀ s : ℝ, HasDerivAt r
      (r s ^ 2 + (ε / δ) * (1 / (1 + deriv v (-s) ^ 2) ^ α) * r s -
        reactionG f uPlus uMinus (v (-s)) / (δ * (v (-s) - uMinus))) s := fun s ↦ by
    have h1 := (wave_slope_uMinus_hasDerivAt hf hf_pos hu hδ hv (-s)).comp s
      (hasDerivAt_neg s)
    refine h1.congr_deriv ?_
    dsimp only [r]
    ring
  have hr_diff : ∀ s : ℝ, DifferentiableAt ℝ r s := fun s ↦ (hr_deriv s).differentiableAt
  rw [Metric.tendsto_nhds]
  intro η hη
  rw [eventually_atBot]
  set η' : ℝ := min η (θp / 2)
  have hη' : 0 < η' := lt_min hη (half_pos hθ_pos)
  set c_frac : ℝ := 1 - θp ^ 2 / (θp + η') ^ 2
  have hc_frac : 0 < c_frac := by
    have hsq : θp ^ 2 < (θp + η') ^ 2 := by nlinarith
    dsimp only [c_frac]
    rw [sub_pos, div_lt_one (by positivity)]
    exact hsq
  set κ : ℝ := min (c_frac / 8) (η' * θp / 8)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hg_ev1 : ∀ᶠ s in atTop,
      reactionG f uPlus uMinus (v (-s)) / (δ * (v (-s) - uMinus)) <
        deriv (reactionG f uPlus uMinus) uMinus / δ + κ :=
    hg_lim.eventually (Iio_mem_nhds (by linarith))
  have hdv_ev : ∀ᶠ s in atTop,
      (ε / δ) * (1 - 1 / (1 + deriv v (-s) ^ 2) ^ α) < κ := by
    have hlim : Tendsto (fun s ↦ (ε / δ) * (1 - 1 / (1 + deriv v (-s) ^ 2) ^ α)) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := ε / δ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdv_lim)
    exact hlim.eventually (Iio_mem_nhds hκ)
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp (hg_ev1.and hdv_ev)
  have h_upper : ∀ s ≥ Z₁, r s < θp + η' :=
    backward_stay_below_of_deriv_quad_ge (U := θp + η') hκ hκ hr_diff fun s hs hrs ↦ by
      rw [(hr_deriv s).deriv]
      obtain ⟨hg_s, hdv_s⟩ := hZ₁ s hs
      have hpow_le : (1 : ℝ) / (1 + deriv v (-s) ^ 2) ^ α ≤ 1 :=
        div_le_one_of_le₀ (Real.one_le_rpow (by linarith [sq_nonneg (deriv v (-s))]) hα)
          (by positivity)
      have h_err : (ε / δ) * r s -
          (ε / δ) * (1 / (1 + deriv v (-s) ^ 2) ^ α) * r s ≤ κ * (1 + r s ^ 2) := by
        have h1 : (ε / δ) * r s - (ε / δ) * (1 / (1 + deriv v (-s) ^ 2) ^ α) * r s =
            ((ε / δ) * (1 - 1 / (1 + deriv v (-s) ^ 2) ^ α)) * r s := by ring
        rw [h1]
        have hr_le : r s ≤ 1 + r s ^ 2 := by nlinarith [sq_nonneg (r s - 1 / 2)]
        have hpos_r : 0 ≤ r s := (hr_pos s).le
        calc ((ε / δ) * (1 - 1 / (1 + deriv v (-s) ^ 2) ^ α)) * r s
            ≤ κ * r s := mul_le_mul_of_nonneg_right hdv_s.le hpos_r
          _ ≤ κ * (1 + r s ^ 2) := mul_le_mul_of_nonneg_left hr_le hκ.le
      have h_quad : r s ^ 2 + (ε / δ) * r s - deriv (reactionG f uPlus uMinus) uMinus / δ =
          (r s - θp) * (r s + θp + ε / δ) := by linarith [hquad]
      have h1_ge : (r s - θp) * (r s + θp) ≤ (r s - θp) * (r s + θp + ε / δ) := by
        have hsub_nn : 0 ≤ r s - θp := by linarith
        have heps_nn : 0 ≤ ε / δ := div_nonneg hε hδ.le
        nlinarith
      have h2_ge : c_frac * r s ^ 2 ≤ (r s - θp) * (r s + θp) := by
        have hdiv : θp ≤ (θp / (θp + η')) * r s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hrs hθ_pos.le
        have hsq : θp ^ 2 ≤ (θp ^ 2 / (θp + η') ^ 2) * r s ^ 2 := by
          have hmul := mul_self_le_mul_self hθ_pos.le hdiv
          have heq : (θp / (θp + η') * r s) * (θp / (θp + η') * r s) =
              (θp ^ 2 / (θp + η') ^ 2) * r s ^ 2 := by
            field_simp [show θp + η' ≠ 0 by positivity]
          nlinarith
        dsimp only [c_frac]
        linarith [show (r s - θp) * (r s + θp) = r s ^ 2 - θp ^ 2 by ring]
      have h3_ge : η' * θp ≤ (r s - θp) * (r s + θp) := by
        have hsub : η' ≤ r s - θp := by linarith
        have hsum_ge : θp ≤ r s + θp := by linarith [(hr_pos s).le]
        nlinarith
      have h4_ge : 4 * κ * (1 + r s ^ 2) ≤ (r s - θp) * (r s + θp) := by
        have hκ1 : κ ≤ c_frac / 8 := min_le_left _ _
        have hκ2 : κ ≤ η' * θp / 8 := min_le_right _ _
        have h5 : 4 * κ * r s ^ 2 ≤ (c_frac / 2) * r s ^ 2 := by nlinarith [sq_nonneg (r s)]
        have h6 : 4 * κ ≤ (η' * θp) / 2 := by linarith
        linarith
      have hκ_le : 2 * κ * (1 + r s ^ 2) + 2 * κ ≤ 4 * κ * (1 + r s ^ 2) := by
        nlinarith [sq_nonneg (r s)]
      linarith
  set m₂ : ℝ := η' * θp / 2
  have hm₂ : 0 < m₂ := by positivity
  have hg_ev2 : ∀ᶠ s in atTop,
      deriv (reactionG f uPlus uMinus) uMinus / δ - m₂ <
        reactionG f uPlus uMinus (v (-s)) / (δ * (v (-s) - uMinus)) :=
    hg_lim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨Z₂, hZ₂⟩ := eventually_atTop.mp hg_ev2
  have h_lower : ∀ s ≥ Z₂, θp - η' < r s :=
    backward_stay_above_of_pos_deriv_neg (L := θp - η')
      (by have : η' ≤ θp / 2 := min_le_right _ _; linarith)
      hm₂ hr_pos hr_diff fun s hs hrs ↦ by
        rw [(hr_deriv s).deriv]
        have hg_s := hZ₂ s hs
        have hpow_le : (1 : ℝ) / (1 + deriv v (-s) ^ 2) ^ α ≤ 1 :=
          div_le_one_of_le₀ (Real.one_le_rpow (by linarith [sq_nonneg (deriv v (-s))]) hα)
            (by positivity)
        have hterm1 : (ε / δ) * (1 / (1 + deriv v (-s) ^ 2) ^ α) * r s ≤ (ε / δ) * r s := by
          have hc : 0 ≤ (ε / δ) * r s := mul_nonneg (div_nonneg hε hδ.le) (hr_pos s).le
          calc (ε / δ) * (1 / (1 + deriv v (-s) ^ 2) ^ α) * r s
              = (1 / (1 + deriv v (-s) ^ 2) ^ α) * ((ε / δ) * r s) := by ring
            _ ≤ 1 * ((ε / δ) * r s) := mul_le_mul_of_nonneg_right hpow_le hc
            _ = (ε / δ) * r s := one_mul _
        have h_quad : r s ^ 2 + (ε / δ) * r s - deriv (reactionG f uPlus uMinus) uMinus / δ =
            (r s - θp) * (r s + θp + ε / δ) := by linarith [hquad]
        have hneg_prod : (r s - θp) * (r s + θp + ε / δ) ≤ -(η' * θp) := by
          have h1 : r s - θp ≤ -η' := by linarith
          have h2 : θp ≤ r s + θp + ε / δ := by
            linarith [(hr_pos s).le, div_nonneg hε hδ.le]
          nlinarith
        dsimp only [m₂] at hg_s hm₂ ⊢
        linarith
  refine ⟨-(max Z₁ Z₂), fun ζ hζ ↦ ?_⟩
  have hs_ge : max Z₁ Z₂ ≤ -ζ := by linarith
  have h1 := h_lower (-ζ) ((le_max_right Z₁ Z₂).trans hs_ge)
  have h2 := h_upper (-ζ) ((le_max_left Z₁ Z₂).trans hs_ge)
  have heq : deriv v ζ / (v ζ - uMinus) = r (-ζ) := by dsimp only [r]; rw [neg_neg]
  rw [heq, Real.dist_eq, abs_lt]
  have hη'_le : η' ≤ η := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

theorem tendsto_wavePhaseProfile_slope_uMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (fun x ↦ wavePhaseProfile v x / (x - uMinus)) (𝓝[<] uMinus)
      (𝓝 (thetaPlus f uPlus uMinus δ ε)) := by
  have hlim := tendsto_slope_uMinus_of_waveSol hf hf_pos hu hα hδ hε hv
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hlim.eventually (Metric.ball_mem_nhds _ hη))
  refine ⟨uMinus - v M, sub_pos.mpr (wave_mem_Ioo hf hf_pos hu hδ hv M).2, fun x hx hdist ↦ ?_⟩
  have hx_mem : x ∈ Ioo uPlus uMinus := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx)] at hdist
    exact ⟨(wave_mem_Ioo hf hf_pos hu hδ hv M).1.trans (by linarith), hx⟩
  obtain ⟨ζ, rfl⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx_mem
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx)] at hdist
  have hζ_le : ζ ≤ M := (hanti.lt_iff_gt.mp (by linarith)).le
  rw [wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv]
  exact hM ζ hζ_le

/-- Any two monotone travelling waves for the same parameters `(\alpha, \delta, \epsilon)` have
identical phase profiles `wavePhaseProfile v₁ = wavePhaseProfile v₂` (and hence identical
`negPhaseSlope`). -/
theorem wavePhaseProfile_eqOn_of_monotoneTW {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v₁)
    (hv₂ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v₂) :
    wavePhaseProfile v₁ = wavePhaseProfile v₂ := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ
  let G : ℝ × ℝ → ℝ := fun p ↦ p.2
  have hF_cd : ContDiffAt ℝ 2 F (uMinus, 0) := by
    have hFeq : F = Prod.snd ∘ twSysField f uPlus uMinus α δ ε :=
      funext fun p ↦ by simp [F, twSysField_apply]
    rw [hFeq]
    exact (contDiff_snd.comp (contDiff_twSysField hf uPlus uMinus α δ ε)).contDiffAt
  have hG_cd : ContDiffAt ℝ 2 G (uMinus, 0) := contDiffAt_snd
  have hF0 : F (uMinus, 0) = 0 := by
    simp only [F, rosenauFlux_apply, reactionG_uMinus, mul_zero, zero_add, zero_div]
  have hG0 : G (uMinus, 0) = 0 := rfl
  have hdG : HasFDerivAt G ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0) := by
    simpa using (hasFDerivAt_snd :
      HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0))
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_d : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uMinus) uMinus := by
    rw [deriv_reactionG hf1]
    exact hasDerivAt_reactionG hf1 uPlus uMinus uMinus
  have hr_0 : HasDerivAt (rosenauFlux α) 1 0 := by
    simpa using hasDerivAt_rosenauFlux α 0
  have hr_f : HasFDerivAt (fun p : ℝ × ℝ ↦ -ε * rosenauFlux α p.2)
      ((-ε) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0) := by
    have hcomp := (hr_0.const_mul (-ε)).comp_hasFDerivAt (uMinus, 0)
      (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0))
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [smul_eq_mul]
  have hg_f : HasFDerivAt (fun p : ℝ × ℝ ↦ reactionG f uPlus uMinus p.1)
      (deriv (reactionG f uPlus uMinus) uMinus • ContinuousLinearMap.fst ℝ ℝ ℝ) (uMinus, 0) :=
    hg_d.comp_hasFDerivAt (uMinus, 0)
      (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (uMinus, 0))
  have hdF : HasFDerivAt F ((deriv (reactionG f uPlus uMinus) uMinus / δ) •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (-ε / δ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0) := by
    have hfn : F = fun p ↦ δ⁻¹ *
        ((fun q : ℝ × ℝ ↦ -ε * rosenauFlux α q.2) +
          (fun q : ℝ × ℝ ↦ reactionG f uPlus uMinus q.1)) p :=
      funext fun p ↦ by simp [F, div_eq_inv_mul]
    rw [hfn]
    refine ((hr_f.add hg_f).const_mul δ⁻¹).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  set θp := thetaPlus f uPlus uMinus δ ε
  have hθ_pos : 0 < θp := thetaPlus_pos hf hf_pos hu hδ
  have hm : (1 : ℝ) * θp ^ 2 + (0 - (-ε / δ)) * θp -
      deriv (reactionG f uPlus uMinus) uMinus / δ = 0 := by
    have hq := thetaPlus_quadratic (ε := ε) hu hf hf_pos hδ
    dsimp only [θp]
    linear_combination hq
  have hlam : (0 : ℝ) + 1 * θp ≠ 0 := by linarith
  have hsaddle : (-ε / δ - 1 * θp) / ((0 : ℝ) + 1 * θp) < 0 := by
    have hneg : -ε / δ - 1 * θp < 0 := by
      have : 0 ≤ ε / δ := div_nonneg hε hδ.le
      rw [neg_div]; linarith
    exact div_neg_of_neg_of_pos hneg (by linarith)
  have mk_sol : ∀ {v : ℝ → ℝ}, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v →
      ∀ᶠ x in 𝓝[<] uMinus, DifferentiableAt ℝ (wavePhaseProfile v) x ∧
        G (x, wavePhaseProfile v x) * deriv (wavePhaseProfile v) x = F (x, wavePhaseProfile v x) :=
    fun {v} hv ↦ by
      refine mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨uPlus, mem_Iio.mpr hu, fun x hx ↦ ?_⟩
      have hd := hasDerivAt_wavePhaseProfile hf hf_pos hu hδ hv hx
      have hneg := wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv hx
      refine ⟨hd.differentiableAt, ?_⟩
      dsimp only [G, F]
      rw [hd.deriv]
      field_simp [hneg.ne]
  have heq_lt := ODE.eventuallyEq_nhdsWithin_Iio_of_planarSaddle hF_cd hG_cd hF0 hG0 hdG hdF
    hm hlam hsaddle
    (by simpa [sub_zero] using tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ hε hv₁)
    (mk_sol hv₁)
    (by simpa [sub_zero] using tendsto_wavePhaseProfile_slope_uMinus hf hf_pos hu hα hδ hε hv₂)
    (mk_sol hv₂)
  obtain ⟨a, ha_lt, ha_eq⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp heq_lt
  set x₀ : ℝ := max (uPlus + (uMinus - uPlus) / 2) ((a + uMinus) / 2)
  have hxm1 : uPlus + (uMinus - uPlus) / 2 ≤ x₀ := le_max_left _ _
  have hxm2 : (a + uMinus) / 2 ≤ x₀ := le_max_right _ _
  have ha_lt' : a < uMinus := mem_Iio.mp ha_lt
  have hx₀ : x₀ ∈ Ioo uPlus uMinus :=
    ⟨by linarith, max_lt (by linarith) (by linarith)⟩
  have hx₀_a : x₀ ∈ Ioo a uMinus := ⟨by linarith, hx₀.2⟩
  have heq₀ : wavePhaseProfile v₁ x₀ = wavePhaseProfile v₂ x₀ := ha_eq hx₀_a
  have hode_Icc : ∀ {x y : ℝ}, x ∈ Ioo uPlus uMinus → y ∈ Ioo uPlus uMinus → x ≤ y →
      ∀ {v : ℝ → ℝ}, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v →
      (∀ z ∈ Icc x y, DifferentiableAt ℝ (wavePhaseProfile v) z ∧
        wavePhaseProfile v z * deriv (wavePhaseProfile v) z =
          (-ε * rosenauFlux α (wavePhaseProfile v z) + reactionG f uPlus uMinus z) / δ) := by
    intro x y hx hy _ v hv z hz
    have hz_mem : z ∈ Ioo uPlus uMinus := ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    have hd := hasDerivAt_wavePhaseProfile hf hf_pos hu hδ hv hz_mem
    have hneg := wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv hz_mem
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]; field_simp [hneg.ne]
  funext x
  by_cases hx : x ∈ Ioo uPlus uMinus
  · rcases le_total x x₀ with hle | hge
    · exact phaseProfile_eqOn_Icc_of_ode hf hδ hle (hode_Icc hx hx₀ hle hv₁)
        (hode_Icc hx hx₀ hle hv₂) (fun z hz ↦ wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv₁
          ⟨hx.1.trans_le hz.1, hz.2.trans_lt hx₀.2⟩)
        (fun z hz ↦ wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv₂
          ⟨hx.1.trans_le hz.1, hz.2.trans_lt hx₀.2⟩) (Or.inr heq₀) ⟨le_rfl, hle⟩
    · exact phaseProfile_eqOn_Icc_of_ode hf hδ hge (hode_Icc hx₀ hx hge hv₁)
        (hode_Icc hx₀ hx hge hv₂) (fun z hz ↦ wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv₁
          ⟨hx₀.1.trans_le hz.1, hz.2.trans_lt hx.2⟩)
        (fun z hz ↦ wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv₂
          ⟨hx₀.1.trans_le hz.1, hz.2.trans_lt hx.2⟩) (Or.inl heq₀) ⟨hge, le_rfl⟩
  · have hnot : ∀ {v : ℝ → ℝ}, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v →
        wavePhaseProfile v x = 0 := by
      intro v hv
      have hnone : ¬ ∃ ζ : ℝ, v ζ = x := fun ⟨ζ, hζ⟩ ↦
        hx (hζ ▸ wave_mem_Ioo hf hf_pos hu hδ hv ζ)
      rw [wavePhaseProfile_def]
      dsimp only
      exact dite_eq_right hnone
    rw [hnot hv₁, hnot hv₂]

theorem negPhaseSlope_eqOn_of_monotoneTW {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v₁)
    (hv₂ : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v₂) :
    negPhaseSlope v₁ = negPhaseSlope v₂ := by
  funext x
  rw [negPhaseSlope_apply, negPhaseSlope_apply,
    wavePhaseProfile_eqOn_of_monotoneTW hf hf_pos hu hα hδ hε hv₁ hv₂]

end SlopeAtUMinusAndGlobalUniqueness

section CompactnessUnderParameters

private lemma twSysField_uniform_tendsto {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {uPlus uMinus α δ ε : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε)
    {αₙ δₙ εₙ : ℕ → ℝ} (hαₙ_nn : ∀ n, 0 ≤ αₙ n) (hδₙ_pos : ∀ n, 0 < δₙ n)
    (hα_lim : Tendsto αₙ atTop (𝓝 α)) (hδ_lim : Tendsto δₙ atTop (𝓝 δ))
    (hε_lim : Tendsto εₙ atTop (𝓝 ε)) {R : ℝ} (hR : 0 ≤ R) :
    ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ closedBall (0 : ℝ × ℝ) R,
      ‖twSysField f uPlus uMinus (αₙ n) (δₙ n) (εₙ n) p -
        twSysField f uPlus uMinus α δ ε p‖ ≤ η := by
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  obtain ⟨M_g, hM_g⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
    hg_cont.continuousOn.norm
  set C_g : ℝ := max M_g 0
  have hC_g : ∀ x ∈ Icc (-R) R, |reactionG f uPlus uMinus x| ≤ C_g := fun x hx ↦
    (hM_g ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hC_g_nn : 0 ≤ C_g := le_max_right _ _
  have hδ_inv : Tendsto (fun n ↦ 1 / δₙ n) atTop (𝓝 (1 / δ)) :=
    tendsto_const_nhds.div hδ_lim hδ.ne'
  have hε_bd : ∃ B_ε > 0, ∀ n : ℕ, |εₙ n| ≤ B_ε := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hε_lim.eventually (Metric.ball_mem_nhds ε one_pos))
    refine ⟨max (|ε| + 1) (∑ i ∈ Finset.range N₁, |εₙ i| + 1), by positivity, fun n ↦ ?_⟩
    by_cases hn : n < N₁
    · have hle : |εₙ n| ≤ ∑ i ∈ Finset.range N₁, |εₙ i| :=
        Finset.single_le_sum (f := fun i ↦ |εₙ i|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hn)
      linarith [le_max_right (|ε| + 1) (∑ i ∈ Finset.range N₁, |εₙ i| + 1)]
    · have h1 := hN₁ n (not_lt.mp hn)
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : |εₙ n| ≤ |ε| + 1 := by
        rw [abs_le]; constructor <;> linarith [neg_le_abs ε, le_abs_self ε]
      exact h2.trans (le_max_left _ _)
  obtain ⟨B_ε, hB_ε, hεₙ_bd⟩ := hε_bd
  have hδ_lb : ∃ N₀ : ℕ, ∀ n ≥ N₀, δ / 2 ≤ δₙ n :=
    eventually_atTop.mp (hδ_lim.eventually (Ici_mem_nhds (half_lt_self hδ)))
  obtain ⟨N₀, hN₀⟩ := hδ_lb
  intro η hη
  set L : ℝ := Real.log (1 + R ^ 2)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith [sq_nonneg R])
  have h1_lim : Tendsto (fun n ↦ (2 / δ) * (B_ε * R * L * |αₙ n - α|)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ |αₙ n - α|) atTop (𝓝 0) := by
      simpa using (hα_lim.sub (tendsto_const_nhds (x := α))).abs
    simpa [mul_assoc] using (h0.const_mul ((2 / δ) * (B_ε * R * L)))
  have h2_lim : Tendsto (fun n ↦ (2 / δ) * (|εₙ n - ε| * R)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ |εₙ n - ε|) atTop (𝓝 0) := by
      simpa using (hε_lim.sub (tendsto_const_nhds (x := ε))).abs
    simpa [mul_assoc] using ((h0.mul (tendsto_const_nhds (x := R))).const_mul (2 / δ))
  have h3_lim : Tendsto (fun n ↦ (ε * R + C_g) * |1 / δₙ n - 1 / δ|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ |1 / δₙ n - 1 / δ|) atTop (𝓝 0) := by
      simpa using (hδ_inv.sub (tendsto_const_nhds (x := 1 / δ))).abs
    simpa using (h0.const_mul (ε * R + C_g))
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (h1_lim.eventually (Iio_mem_nhds (by linarith : 0 < η / 3)))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (h2_lim.eventually (Iio_mem_nhds (by linarith : 0 < η / 3)))
  obtain ⟨N₃, hN₃⟩ :=
    eventually_atTop.mp (h3_lim.eventually (Iio_mem_nhds (by linarith : 0 < η / 3)))
  refine ⟨max N₀ (max N₁ (max N₂ N₃)), fun n hn p hp ↦ ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₂ : N₂ ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn₃ : N₃ ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hp_fst : |p.1| ≤ R := by
    have : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have : ‖p‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hp
    rw [Real.norm_eq_abs] at *; linarith
  have hp_snd : |p.2| ≤ R := by
    have : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have : ‖p‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hp
    rw [Real.norm_eq_abs] at *; linarith
  have hp1_Icc : p.1 ∈ Icc (-R) R := abs_le.mp hp_fst
  have hnorm_sub : ‖twSysField f uPlus uMinus (αₙ n) (δₙ n) (εₙ n) p -
      twSysField f uPlus uMinus α δ ε p‖ =
      |(-εₙ n * rosenauFlux (αₙ n) p.2 + reactionG f uPlus uMinus p.1) / δₙ n -
        (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ| := by
    have h0 : (twSysField f uPlus uMinus (αₙ n) (δₙ n) (εₙ n) p -
        twSysField f uPlus uMinus α δ ε p).1 = 0 := by
      simp [twSysField_apply]
    have h1 : (twSysField f uPlus uMinus (αₙ n) (δₙ n) (εₙ n) p -
        twSysField f uPlus uMinus α δ ε p).2 =
        (-εₙ n * rosenauFlux (αₙ n) p.2 + reactionG f uPlus uMinus p.1) / δₙ n -
          (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ := by
      simp [twSysField_apply]
    rw [Prod.norm_def, h0, h1, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
  rw [hnorm_sub]
  have hy_pos : 0 < 1 + p.2 ^ 2 := by positivity
  have hy_ge : 1 ≤ 1 + p.2 ^ 2 := by linarith [sq_nonneg p.2]
  have hy_le : 1 + p.2 ^ 2 ≤ 1 + R ^ 2 := by
    have hsq : |p.2| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp_snd 2
    linarith [sq_abs p.2]
  have hlog_nn : 0 ≤ Real.log (1 + p.2 ^ 2) := Real.log_nonneg hy_ge
  have hlog_le : Real.log (1 + p.2 ^ 2) ≤ L := Real.log_le_log hy_pos hy_le
  have hr_diff : |rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2| ≤ R * L * |αₙ n - α| := by
    have hinv_diff : |(1 + p.2 ^ 2) ^ (-αₙ n) - (1 + p.2 ^ 2) ^ (-α)| ≤ L * |αₙ n - α| := by
      rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos]
      set x := Real.log (1 + p.2 ^ 2) * (-αₙ n)
      set y := Real.log (1 + p.2 ^ 2) * (-α)
      have hx_np : x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlog_nn (neg_nonpos.mpr (hαₙ_nn n))
      have hy_np : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlog_nn (neg_nonpos.mpr hα)
      have hmvt : |Real.exp x - Real.exp y| ≤ 1 * |x - y| := by
        have hconv : Convex ℝ (Iic (0 : ℝ)) := convex_Iic 0
        refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (E := ℝ) (G := ℝ)
          (f := Real.exp) (f' := fun t ↦ Real.exp t • ContinuousLinearMap.id ℝ ℝ) (C := 1)
          (fun t _ ↦ by
            have hfd := (Real.hasDerivAt_exp t).hasFDerivAt
            have heq : Real.exp t • ContinuousLinearMap.id ℝ ℝ =
                ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp t) :=
              ContinuousLinearMap.ext fun z ↦ by simp [smul_eq_mul, mul_comm]
            rw [heq]
            exact hfd.hasFDerivWithinAt)
          (fun t ht ↦ by
            rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos t)]
            exact Real.exp_le_one_iff.mpr ht)
          hconv hy_np hx_np
      have hxy : |x - y| = Real.log (1 + p.2 ^ 2) * |αₙ n - α| := by
        have : x - y = Real.log (1 + p.2 ^ 2) * -(αₙ n - α) := by dsimp only [x, y]; ring
        rw [this, abs_mul, abs_neg, abs_of_nonneg hlog_nn]
      rw [one_mul, hxy] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_right hlog_le (abs_nonneg _))
    have heq_sub : rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2 =
        p.2 * ((1 + p.2 ^ 2) ^ (-αₙ n) - (1 + p.2 ^ 2) ^ (-α)) := by
      simp only [rosenauFlux_apply, Real.rpow_neg hy_pos.le, div_eq_mul_inv]; ring
    rw [heq_sub, abs_mul]
    calc |p.2| * |(1 + p.2 ^ 2) ^ (-αₙ n) - (1 + p.2 ^ 2) ^ (-α)|
        ≤ R * (L * |αₙ n - α|) := by gcongr
      _ = R * L * |αₙ n - α| := by ring
  have hr_α : |rosenauFlux α p.2| ≤ R := (abs_rosenauFlux_le_abs hα p.2).trans hp_snd
  have h_split : (-εₙ n * rosenauFlux (αₙ n) p.2 + reactionG f uPlus uMinus p.1) / δₙ n -
      (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ =
      (-εₙ n * (rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2)) / δₙ n +
        (-(εₙ n - ε) * rosenauFlux α p.2) / δₙ n +
        (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) * (1 / δₙ n - 1 / δ) := by
    field_simp [(hδₙ_pos n).ne', hδ.ne']; ring
  rw [h_split]
  have hδₙ_ge : δ / 2 ≤ δₙ n := hN₀ n hn₀
  have hinv_le : 1 / δₙ n ≤ 2 / δ := by
    rw [div_le_div_iff₀ (hδₙ_pos n) hδ]; linarith
  have ht1 : |(-εₙ n * (rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2)) / δₙ n| < η / 3 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (hδₙ_pos n), div_eq_mul_inv, mul_comm _ (δₙ n)⁻¹]
    have hle : 1 / δₙ n * (|εₙ n| * |rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2|) ≤
        (2 / δ) * (B_ε * R * L * |αₙ n - α|) := by
      have : |εₙ n| * |rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2| ≤
          B_ε * (R * L * |αₙ n - α|) := mul_le_mul (hεₙ_bd n) hr_diff (abs_nonneg _) hB_ε.le
      have : 1 / δₙ n * (|εₙ n| * |rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2|) ≤
          (2 / δ) * (B_ε * (R * L * |αₙ n - α|)) :=
        mul_le_mul hinv_le this (by positivity) (by positivity)
      linarith
    have hinv_eq : (δₙ n)⁻¹ * (|εₙ n| * |rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2|) =
        1 / δₙ n * (|εₙ n| * |rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2|) := by simp [one_div]
    linarith [hinv_eq, hN₁ n hn₁]
  have ht2 : |(-(εₙ n - ε) * rosenauFlux α p.2) / δₙ n| < η / 3 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (hδₙ_pos n), div_eq_mul_inv, mul_comm _ (δₙ n)⁻¹]
    have hle : 1 / δₙ n * (|εₙ n - ε| * |rosenauFlux α p.2|) ≤ (2 / δ) * (|εₙ n - ε| * R) := by
      have : |εₙ n - ε| * |rosenauFlux α p.2| ≤ |εₙ n - ε| * R :=
        mul_le_mul_of_nonneg_left hr_α (abs_nonneg _)
      exact mul_le_mul hinv_le this (by positivity) (by positivity)
    have hinv_eq : (δₙ n)⁻¹ * (|εₙ n - ε| * |rosenauFlux α p.2|) =
        1 / δₙ n * (|εₙ n - ε| * |rosenauFlux α p.2|) := by simp [one_div]
    linarith [hinv_eq, hN₂ n hn₂]
  have ht3 : |(-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) *
      (1 / δₙ n - 1 / δ)| < η / 3 := by
    rw [abs_mul]
    have hfac : |-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1| ≤ ε * R + C_g := by
      calc |-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1|
          ≤ |-ε * rosenauFlux α p.2| + |reactionG f uPlus uMinus p.1| := abs_add_le _ _
        _ = ε * |rosenauFlux α p.2| + |reactionG f uPlus uMinus p.1| := by
            rw [abs_mul, abs_neg, abs_of_nonneg hε]
        _ ≤ ε * R + C_g := add_le_add (mul_le_mul_of_nonneg_left hr_α hε) (hC_g p.1 hp1_Icc)
    have hle : |-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1| * |1 / δₙ n - 1 / δ| ≤
        (ε * R + C_g) * |1 / δₙ n - 1 / δ| :=
      mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    linarith [hN₃ n hn₃]
  calc |(-εₙ n * (rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2)) / δₙ n +
          (-(εₙ n - ε) * rosenauFlux α p.2) / δₙ n +
          (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) * (1 / δₙ n - 1 / δ)|
      ≤ |(-εₙ n * (rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2)) / δₙ n +
          (-(εₙ n - ε) * rosenauFlux α p.2) / δₙ n| +
          |(-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) * (1 / δₙ n - 1 / δ)| :=
        abs_add_le _ _
    _ ≤ |(-εₙ n * (rosenauFlux (αₙ n) p.2 - rosenauFlux α p.2)) / δₙ n| +
          |(-(εₙ n - ε) * rosenauFlux α p.2) / δₙ n| +
          |(-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) * (1 / δₙ n - 1 / δ)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ η := by linarith

private lemma forward_compact_convergence
    {V : ℝ × ℝ → ℝ × ℝ} {Vₙ : ℕ → ℝ × ℝ → ℝ × ℝ}
    (hV_cd : ContDiffOn ℝ 1 V univ) (hV_lip : LocallyLipschitzOn univ V)
    (hV_unif : ∀ R ≥ 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ closedBall (0 : ℝ × ℝ) R,
      ‖Vₙ n p - V p‖ ≤ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (_hK_ne : K.Nonempty)
    {γₙ : ℕ → ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (_hx₀ : x₀ ∈ K)
    (hγₙ_mem : ∀ n : ℕ, ∀ t ≥ (0 : ℝ), γₙ n t ∈ K)
    (hγₙ_sol : ∀ n : ℕ, ∀ t ≥ (0 : ℝ), HasDerivAt (γₙ n) (Vₙ n (γₙ n t)) t)
    (hγₙ_0 : Tendsto (fun n ↦ γₙ n 0) atTop (𝓝 x₀)) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = x₀ ∧ (∀ t ≥ (0 : ℝ), HasDerivAt γ (V (γ t)) t) ∧
      (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧ ∀ t ≥ (0 : ℝ), Tendsto (fun n ↦ γₙ n t) atTop (𝓝 (γ t)) := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hJ_exit⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hV_cd (mem_univ x₀)
  have hconv_Icc : ∀ T : ℝ, 0 ≤ T → Icc 0 T ⊆ J →
      (∀ t ∈ Icc 0 T, γ t ∈ K) ∧ ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ γₙ n t) atTop (𝓝 (γ t)) := by
    intro T hT hIJ
    obtain ⟨M_K, hM_K⟩ := hK.bddAbove_image continuousOn_id.norm
    obtain ⟨M_γ, hM_γ⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
      ((continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun t ↦
          ((hγ_sol t.1 (hIJ t.2)).2).continuousAt.comp continuousAt_subtype_val)).norm)
    set R : ℝ := max (max M_K M_γ) 0 + 1
    have hR_pos : 0 < R := by positivity
    have hK_sub : K ⊆ closedBall (0 : ℝ × ℝ) R := fun p hp ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hm1 : M_K ≤ max M_K M_γ := le_max_left _ _
      have hm2 : max M_K M_γ ≤ max (max M_K M_γ) 0 := le_max_left _ _
      exact (hM_K ⟨p, hp, rfl⟩).trans (by linarith)
    have hγ_sub : ∀ t ∈ Icc 0 T, γ t ∈ closedBall (0 : ℝ × ℝ) R := fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖γ t‖ ≤ M_γ := hM_γ ⟨t, ht, rfl⟩
      linarith [le_max_left (max M_K M_γ) 0, le_max_right M_K M_γ]
    obtain ⟨ρ_th, hρ_th, L, -, hL_lip⟩ :=
      hV_lip.exists_lipschitzOnWith_thickening_of_isCompact isOpen_univ (isCompact_closedBall 0 R)
        (subset_univ _)
    have hL_lip' : LipschitzOnWith L V (closedBall 0 R) :=
      hL_lip.mono (self_subset_thickening hρ_th (closedBall 0 R))
    set K_G : ℝ := max (L : ℝ) 1
    have hK_G : 0 < K_G := by positivity
    have h_tend : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ γₙ n t) atTop (𝓝 (γ t)) := by
      intro t ht
      rw [Metric.tendsto_atTop]
      intro r hr
      set C_T : ℝ := Real.exp (K_G * T) + (Real.exp (K_G * T) - 1) / K_G + 1
      have hC_T : 0 < C_T := by
        have h1 : 0 ≤ Real.exp (K_G * T) - 1 := by
          linarith [Real.one_le_exp (mul_nonneg hK_G.le hT)]
        have h2 : 0 ≤ (Real.exp (K_G * T) - 1) / K_G := div_nonneg h1 hK_G.le
        positivity
      set η : ℝ := r / (2 * C_T)
      have hη : 0 < η := by positivity
      obtain ⟨N₁, hN₁⟩ := hV_unif R hR_pos.le η hη
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hγₙ_0 η hη
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hdiff_cont : ContinuousOn (fun s ↦ γₙ n s - γ s) (Icc 0 T) := fun s hs ↦
        ((hγₙ_sol n s hs.1).continuousAt.sub
          ((hγ_sol s (hIJ hs)).2).continuousAt).continuousWithinAt
      have hdiff_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ γₙ n u - γ u)
          (Vₙ n (γₙ n s) - V (γ s)) (Ici s) s := fun s hs ↦
        ((hγₙ_sol n s hs.1).sub ((hγ_sol s (hIJ ⟨hs.1, hs.2.le⟩)).2)).hasDerivWithinAt
      have h0_bd : ‖γₙ n 0 - γ 0‖ ≤ η := by
        rw [hγ0, ← dist_eq_norm]
        exact (hN₂ n ((le_max_right _ _).trans hn)).le
      have h_rhs_bd : ∀ s ∈ Ico 0 T,
          ‖Vₙ n (γₙ n s) - V (γ s)‖ ≤ K_G * ‖γₙ n s - γ s‖ + η := fun s hs ↦ by
        have h1 : Vₙ n (γₙ n s) - V (γ s) =
            (Vₙ n (γₙ n s) - V (γₙ n s)) + (V (γₙ n s) - V (γ s)) := by abel
        rw [h1]
        have h_unif := hN₁ n ((le_max_left _ _).trans hn) (γₙ n s) (hK_sub (hγₙ_mem n s hs.1))
        have h_lip := hL_lip'.norm_sub_le (hK_sub (hγₙ_mem n s hs.1))
          (hγ_sub s ⟨hs.1, hs.2.le⟩)
        have h_KL : (L : ℝ) * ‖γₙ n s - γ s‖ ≤ K_G * ‖γₙ n s - γ s‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        exact (norm_add_le _ _).trans (by linarith)
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hdiff_cont hdiff_deriv
        h0_bd h_rhs_bd t ht
      rw [sub_zero, gronwallBound, ite_eq_right hK_G.ne'] at hgron
      have hexp_le : Real.exp (K_G * t) ≤ Real.exp (K_G * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_G.le)
      have hbd : η * Real.exp (K_G * t) + η / K_G * (Real.exp (K_G * t) - 1) ≤
          η * C_T := by
        have h_sub1 : η * Real.exp (K_G * t) ≤ η * Real.exp (K_G * T) :=
          mul_le_mul_of_nonneg_left hexp_le hη.le
        have h_sub2 : η / K_G * (Real.exp (K_G * t) - 1) ≤
            η * ((Real.exp (K_G * T) - 1) / K_G) := by
          have : (Real.exp (K_G * t) - 1) ≤ (Real.exp (K_G * T) - 1) := by linarith
          calc η / K_G * (Real.exp (K_G * t) - 1)
              = η * ((Real.exp (K_G * t) - 1) / K_G) := by ring
            _ ≤ η * ((Real.exp (K_G * T) - 1) / K_G) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hK_G.le) hη.le
        dsimp only [C_T]
        linarith
      rw [dist_eq_norm]
      calc ‖γₙ n t - γ t‖ ≤ η * C_T := hgron.trans hbd
        _ = r / 2 := by dsimp only [η]; field_simp [hC_T.ne']
        _ < r := half_lt_self hr
    refine ⟨fun t ht ↦ hK.isClosed.mem_of_tendsto (h_tend t ht)
      (Eventually.of_forall fun n ↦ hγₙ_mem n t ht.1), h_tend⟩
  have hIci_sub : Ici 0 ⊆ J := by
    by_contra hnot
    have hbdd : BddAbove J := by
      rw [not_subset] at hnot
      obtain ⟨T, hT0, hTnJ⟩ := hnot
      refine ⟨T, fun s hs ↦ ?_⟩
      by_contra hsT
      exact hTnJ (hJ_ord.out h0J hs ⟨hT0, (not_le.mp hsT).le⟩)
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    have h_sup_pos : 0 < sSup J := by
      have hmem : r₀ / 2 ∈ J := hr₀_ball (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₀)]
        exact half_lt_self hr₀)
      exact (half_pos hr₀).trans_le (le_csSup hbdd hmem)
    have h_exit := hJ_exit hbdd K hK (subset_univ _)
    obtain ⟨t, ht_not, ht_mem⟩ := (h_exit.and (Ioo_mem_nhdsLT h_sup_pos)).exists
    have ht_lt_sup : t < sSup J := ht_mem.2
    obtain ⟨s, hsJ, hts⟩ := (lt_csSup_iff hbdd ⟨0, h0J⟩).mp ht_lt_sup
    have htJ : t ∈ J := hJ_ord.out h0J hsJ ⟨ht_mem.1.le, hts.le⟩
    have hIcc_sub : Icc 0 t ⊆ J := fun u hu ↦ hJ_ord.out h0J htJ hu
    exact ht_not ((hconv_Icc t ht_mem.1.le hIcc_sub).1 t ⟨ht_mem.1.le, le_rfl⟩)
  refine ⟨γ, hγ0, fun t ht ↦ (hγ_sol t (hIci_sub ht)).2,
    fun t ht ↦ (hconv_Icc t ht fun u hu ↦ hIci_sub hu.1).1 t ⟨ht, le_rfl⟩,
    fun t ht ↦ (hconv_Icc t ht fun u hu ↦ hIci_sub hu.1).2 t ⟨ht, le_rfl⟩⟩

/-- If a sequence of parameters `(\alpha_n, \delta_n, \epsilon_n)` with `0 \le \alpha_n`,
`\delta_n > 0`, `0 \le \epsilon_n` admits monotone travelling waves and converges to
`(\alpha, \delta, \epsilon)` with `0 \le \alpha`, `\delta > 0`, `0 \le \epsilon`, then a monotone
travelling wave also exists at `(\alpha, \delta, \epsilon)`. -/
theorem monotoneTW_closed_under_params {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε)
    {αₙ δₙ εₙ : ℕ → ℝ} (hαₙ : ∀ n, 0 ≤ αₙ n) (hδₙ : ∀ n, 0 < δₙ n) (hεₙ : ∀ n, 0 ≤ εₙ n)
    (hα_lim : Tendsto αₙ atTop (𝓝 α)) (hδ_lim : Tendsto δₙ atTop (𝓝 δ))
    (hε_lim : Tendsto εₙ atTop (𝓝 ε))
    (hwaves : ∀ n, IsMonotoneTravellingWave f uPlus uMinus (αₙ n) (δₙ n) (εₙ n)) :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
  choose v_raw hv_raw using fun n ↦ isMonotoneTravellingWave_iff.mp (hwaves n)
  let m_mid : ℝ := (uPlus + uMinus) / 2
  have hm_mid : m_mid ∈ Ioo uPlus uMinus := ⟨by dsimp only [m_mid]; linarith,
    by dsimp only [m_mid]; linarith⟩
  have h_shift : ∀ n : ℕ, ∃ v : ℝ → ℝ,
      IsMonotoneTravellingWaveSol f uPlus uMinus (αₙ n) (δₙ n) (εₙ n) v ∧ v 0 = m_mid := by
    intro n
    have hrng := wave_range_eq_Ioo hf hf_pos hu (hδₙ n) (hv_raw n)
    obtain ⟨ζ₀, hζ₀⟩ := hrng.symm ▸ hm_mid
    let v : ℝ → ℝ := fun ζ ↦ v_raw n (ζ + ζ₀)
    have hsol := isMonotoneTravellingWaveSol_iff.mp (hv_raw n)
    refine ⟨v, isMonotoneTravellingWaveSol_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, by simp [v, hζ₀]⟩
    · exact hsol.1.comp (contDiff_id.add contDiff_const)
    · exact fun a b hab ↦ hsol.2.1 (by linarith)
    · exact hsol.2.2.1.comp (Filter.tendsto_atBot.mpr fun b ↦
        eventually_atBot.mpr ⟨b - ζ₀, fun x hx ↦ by linarith⟩)
    · exact hsol.2.2.2.1.comp (Filter.tendsto_atTop.mpr fun b ↦
        eventually_atTop.mpr ⟨b - ζ₀, fun x hx ↦ by linarith⟩)
    · intro ζ
      have hv_d : ∀ t : ℝ, deriv v t = deriv (v_raw n) (t + ζ₀) := fun t ↦ by
        have hv1 := (hsol.1.differentiable (by norm_num) (t + ζ₀)).hasDerivAt
        have hcomp := hv1.comp t ((hasDerivAt_id' t).add_const ζ₀)
        simpa [v, Function.comp_def] using hcomp.deriv
      have hv_dd : deriv (deriv v) ζ = deriv (deriv (v_raw n)) (ζ + ζ₀) := by
        have heq : deriv v = fun t ↦ deriv (v_raw n) (t + ζ₀) := funext hv_d
        rw [heq]
        have hv2 := (hsol.1.differentiable_deriv_two (ζ + ζ₀)).hasDerivAt
        have hcomp := hv2.comp ζ ((hasDerivAt_id' ζ).add_const ζ₀)
        simpa [Function.comp_def] using hcomp.deriv
      rw [hv_d ζ, hv_dd]
      exact hsol.2.2.2.2 (ζ + ζ₀)
  choose v hv_sol hv_0 using h_shift
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hδ_lim.eventually (Ici_mem_nhds (half_lt_self hδ)))
  set M_w : ℝ := Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / (δ / 2)) + 1
  have hM_w : 0 < M_w := by positivity
  let K : Set (ℝ × ℝ) := Icc uPlus uMinus ×ˢ Icc (-M_w) 0
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(m_mid, 0), ⟨hm_mid.1.le, hm_mid.2.le⟩, by linarith, le_rfl⟩
  let u : ℕ → ℝ → ℝ := fun k ↦ v (k + N₀)
  have hu_mem : ∀ k : ℕ, ∀ t : ℝ, (u k t, deriv (u k) t) ∈ K := fun k t ↦ by
    have hn : N₀ ≤ k + N₀ := Nat.le_add_left N₀ k
    have hm1 := wave_mem_Ioo hf hf_pos hu (hδₙ (k + N₀)) (hv_sol (k + N₀)) t
    have hm2 := deriv_wave_neg hf hf_pos hu (hδₙ (k + N₀)) (hv_sol (k + N₀)) t
    have hbd := negPhaseSlope_le_sqrt hf hf_pos hu (hαₙ (k + N₀)) (hδₙ (k + N₀))
      (hεₙ (k + N₀)) (hv_sol (k + N₀)) (u k t)
    rw [negPhaseSlope_apply, wavePhaseProfile_eq_deriv hf hf_pos hu (hδₙ (k + N₀))
      (hv_sol (k + N₀)) t] at hbd
    have hδ_ge : δ / 2 ≤ δₙ (k + N₀) := hN₀ (k + N₀) hn
    have hint_nn : 0 ≤ ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| :=
      intervalIntegral.integral_nonneg hu.le fun _ _ ↦ abs_nonneg _
    have hsqrt_le : Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) /
        δₙ (k + N₀)) ≤ M_w := by
      have hdiv : 2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δₙ (k + N₀) ≤
          2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / (δ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hδ) hδ_ge
      have hrt := Real.sqrt_le_sqrt hdiv
      dsimp only [M_w]
      linarith
    exact ⟨⟨hm1.1.le, hm1.2.le⟩, by linarith, hm2.le⟩
  have hsub_ex : ∃ w₀ ∈ Icc (-M_w) 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ deriv (u (φ k)) 0) atTop (𝓝 w₀) := by
    obtain ⟨w₀, hw₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
      (x := fun k ↦ deriv (u k) 0) fun k ↦ (hu_mem k 0).2
    exact ⟨w₀, hw₀, φ, hφ, hlim⟩
  obtain ⟨w₀, hw₀, φ, hφ, hw₀_lim⟩ := hsub_ex
  have h_shift_lim : ∀ {g : ℕ → ℝ} {l : ℝ}, Tendsto g atTop (𝓝 l) →
      Tendsto (fun k ↦ g (φ k + N₀)) atTop (𝓝 l) := fun {g} {l} hg ↦
    hg.comp (tendsto_add_atTop_nat N₀ |>.comp hφ.tendsto_atTop)
  let α' : ℕ → ℝ := fun k ↦ αₙ (φ k + N₀)
  let δ' : ℕ → ℝ := fun k ↦ δₙ (φ k + N₀)
  let ε' : ℕ → ℝ := fun k ↦ εₙ (φ k + N₀)
  let V := twSysField f uPlus uMinus α δ ε
  let Vₙ : ℕ → ℝ × ℝ → ℝ × ℝ := fun k ↦ twSysField f uPlus uMinus (α' k) (δ' k) (ε' k)
  have hV_cd : ContDiffOn ℝ 1 V univ := ((contDiff_twSysField hf uPlus uMinus α δ ε).of_le
    (by norm_num)).contDiffOn
  have hV_lip : LocallyLipschitzOn univ V := locallyLipschitzOn_twSysField hf uPlus uMinus α δ ε
  have hV_unif : ∀ R ≥ 0, ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ closedBall (0 : ℝ × ℝ) R,
      ‖Vₙ k p - V p‖ ≤ η := fun R hR η hη ↦
    twSysField_uniform_tendsto hf hα hδ hε (fun k ↦ hαₙ _) (fun k ↦ hδₙ _)
      (h_shift_lim hα_lim) (h_shift_lim hδ_lim) (h_shift_lim hε_lim) hR η hη
  let γ_fwd : ℕ → ℝ → ℝ × ℝ := fun k t ↦ (u (φ k) t, deriv (u (φ k)) t)
  have hγ_fwd_0 : Tendsto (fun k ↦ γ_fwd k 0) atTop (𝓝 (m_mid, w₀)) := by
    have hfst : Tendsto (fun k ↦ u (φ k) 0) atTop (𝓝 m_mid) := by
      simp only [u, hv_0]; exact tendsto_const_nhds
    exact hfst.prodMk_nhds hw₀_lim
  obtain ⟨γ_plus, hγ_plus_0, hγ_plus_sol, hγ_plus_K, hγ_plus_lim⟩ :=
    forward_compact_convergence hV_cd hV_lip hV_unif hK hK_ne (⟨⟨hm_mid.1.le, hm_mid.2.le⟩, hw₀⟩)
      (fun k t _ ↦ hu_mem (φ k) t)
      (fun k t _ ↦ (isGlobalODESol_of_waveSol (hδₙ _).ne' (hv_sol _)).hasDerivAt t)
      hγ_fwd_0
  let V_neg : ℝ × ℝ → ℝ × ℝ := fun p ↦ -V p
  let Vₙ_neg : ℕ → ℝ × ℝ → ℝ × ℝ := fun k p ↦ -Vₙ k p
  have hV_neg_cd : ContDiffOn ℝ 1 V_neg univ := hV_cd.neg
  have hV_neg_lip : LocallyLipschitzOn univ V_neg :=
    (contDiffOn_univ.mp hV_neg_cd).locallyLipschitz.locallyLipschitzOn
  have hV_neg_unif : ∀ R ≥ 0, ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ closedBall (0 : ℝ × ℝ) R,
      ‖Vₙ_neg k p - V_neg p‖ ≤ η := fun R hR η hη ↦ by
    obtain ⟨N, hN⟩ := hV_unif R hR η hη
    refine ⟨N, fun k hk p hp ↦ ?_⟩
    rw [show Vₙ_neg k p - V_neg p = -(Vₙ k p - V p) by dsimp only [Vₙ_neg, V_neg]; abel, norm_neg]
    exact hN k hk p hp
  let γ_bwd : ℕ → ℝ → ℝ × ℝ := fun k t ↦ (u (φ k) (-t), deriv (u (φ k)) (-t))
  have hγ_bwd_0 : Tendsto (fun k ↦ γ_bwd k 0) atTop (𝓝 (m_mid, w₀)) := by
    simpa [γ_bwd, γ_fwd] using hγ_fwd_0
  obtain ⟨γ_minus, hγ_minus_0, hγ_minus_sol, hγ_minus_K, hγ_minus_lim⟩ :=
    forward_compact_convergence hV_neg_cd hV_neg_lip hV_neg_unif hK hK_ne
      (⟨⟨hm_mid.1.le, hm_mid.2.le⟩, hw₀⟩)
      (fun k t _ ↦ hu_mem (φ k) (-t))
      (fun k t _ ↦ by
        have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := by
          simpa using hasDerivAt_neg t
        have hd := HasDerivAt.scomp (h := fun x : ℝ ↦ -x) t
          ((isGlobalODESol_of_waveSol (hδₙ (φ k + N₀)).ne'
            (hv_sol (φ k + N₀))).hasDerivAt (-t)) hneg
        simpa [Vₙ_neg, u, α', δ', ε', Vₙ, Function.comp_def, neg_one_smul] using hd)
      hγ_bwd_0
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γ_plus t else γ_minus (-t)
  have hγ_sol : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : γ =ᶠ[𝓝 t] fun s ↦ γ_minus (-s) :=
        eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
          dsimp only [γ]; rw [ite_eq_right (not_le_of_gt (show s < 0 from hs))]
      have hγ_eq : γ t = γ_minus (-t) := by dsimp only [γ]; rw [ite_eq_right (not_le_of_gt ht)]
      rw [hγ_eq]
      have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := by
        simpa using hasDerivAt_neg t
      have hd := HasDerivAt.scomp (h := fun x : ℝ ↦ -x) t (hγ_minus_sol (-t) (by linarith)) hneg
      have hd' : HasDerivAt (fun s ↦ γ_minus (-s)) (V (γ_minus (-t))) t := by
        simpa [V_neg, Function.comp_def, neg_one_smul] using hd
      exact hd'.congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt γ (V (γ 0)) (Iic 0) 0 := by
        have h1 : γ =ᶠ[𝓝[Iic 0] 0] fun s ↦ γ_minus (-s) :=
          eventually_nhdsWithin_of_forall fun s hs ↦ by
            rcases eq_or_lt_of_le (show s ≤ 0 from hs) with rfl | hs_neg
            · dsimp only [γ]; simp [hγ_plus_0, hγ_minus_0]
            · dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hs_neg)]
        have h0 : γ 0 = γ_minus 0 := by dsimp only [γ]; simp [hγ_plus_0, hγ_minus_0]
        rw [h0]
        have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) (0 : ℝ) := by
          simpa using hasDerivAt_neg (0 : ℝ)
        have hd := HasDerivAt.scomp (h := fun x : ℝ ↦ -x) (0 : ℝ)
          ((by simpa [neg_zero] using hγ_minus_sol 0 le_rfl) :
            HasDerivAt γ_minus (V_neg (γ_minus (-0))) (-0)) hneg
        have hd' : HasDerivAt (fun s ↦ γ_minus (-s)) (V (γ_minus 0)) 0 := by
          simpa [V_neg, Function.comp_def, neg_one_smul, neg_zero] using hd
        exact hd'.hasDerivWithinAt.congr_of_eventuallyEq h1 (by simpa [neg_zero] using h0)
      have hright : HasDerivWithinAt γ (V (γ 0)) (Ici 0) 0 := by
        have h1 : γ =ᶠ[𝓝[Ici 0] 0] γ_plus :=
          eventually_nhdsWithin_of_forall fun s hs ↦ by
            dsimp only [γ]; rw [ite_eq_left (show 0 ≤ s from hs)]
        have h0 : γ 0 = γ_plus 0 := by dsimp only [γ]; rw [ite_eq_left le_rfl]
        rw [h0]
        exact (hγ_plus_sol 0 le_rfl).hasDerivWithinAt.congr_of_eventuallyEq h1 h0
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · have hev : γ =ᶠ[𝓝 t] γ_plus :=
        eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
          dsimp only [γ]; rw [ite_eq_left (le_of_lt (show (0 : ℝ) < s from hs))]
      have hγ_eq : γ t = γ_plus t := by dsimp only [γ]; rw [ite_eq_left (le_of_lt ht)]
      rw [hγ_eq]
      exact (hγ_plus_sol t (le_of_lt ht)).congr_of_eventuallyEq hev
  have hγ_K : ∀ t : ℝ, γ t ∈ K := fun t ↦ by
    by_cases ht : 0 ≤ t
    · simpa [γ, ht] using hγ_plus_K t ht
    · simpa [γ, ht] using hγ_minus_K (-t) (by linarith)
  have hγ_0 : γ 0 = (m_mid, w₀) := by dsimp only [γ]; simp [hγ_plus_0]
  let v : ℝ → ℝ := fun t ↦ (γ t).1
  let w : ℝ → ℝ := fun t ↦ (γ t).2
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (w t) t := fun t ↦ by
    simpa [v, w, V, twSysField_apply, Function.comp_def] using
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_sol t)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w
      ((-ε * rosenauFlux α (w t) + reactionG f uPlus uMinus (v t)) / δ) t := fun t ↦ by
    simpa [v, w, V, twSysField_apply, Function.comp_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_sol t)
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv_deriv t).continuousAt
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hdv_eq : deriv v = w := funext fun t ↦ (hv_deriv t).deriv
  have hdw_eq : deriv w = fun t ↦ (-ε * rosenauFlux α (w t) + reactionG f uPlus uMinus (v t)) / δ :=
    funext fun t ↦ (hw_deriv t).deriv
  have hw_c1 : ContDiff ℝ 1 w := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hw_deriv t).differentiableAt, by simp, ?_⟩
    rw [hdw_eq]
    exact contDiff_zero.mpr (((((contDiff_rosenauFlux α).continuous.comp hw_cont).const_mul
      (-ε)).add ((contDiff_reactionG hf uPlus uMinus).continuous.comp hv_cont)).div_const δ)
  have hv_c2 : ContDiff ℝ 2 v := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, by simp, ?_⟩
    rwa [hdv_eq]
  have hv_anti : Antitone v := antitone_of_deriv_nonpos (fun t ↦ (hv_deriv t).differentiableAt)
    fun t ↦ by rw [hdv_eq]; exact (hγ_K t).2.2
  have hv_Ioo : ∀ t : ℝ, v t ∈ Ioo uPlus uMinus := fun t ↦ by
    have hmem := (hγ_K t).1
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
    · have hconst : ∀ s ≥ t, v s = uPlus := fun s hs ↦
        le_antisymm (heq ▸ hv_anti hs) (hγ_K s).1.1
      have hd0 : w t = 0 := by
        rcases le_or_gt (w t) 0 with hle | _
        · have hmin : IsMinOn v univ t := fun s _ ↦ by
            rcases le_or_gt s t with hs | hs
            · exact heq ▸ hv_anti hs
            · exact heq ▸ (hconst s hs.le).ge
          simpa [hdv_eq] using (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
        · linarith [(hγ_K t).2.2]
      have hsol1 : ODE.IsGlobalODESol V univ (γ t) (fun s ↦ γ (s + t)) :=
        ⟨by simp, fun _ ↦ mem_univ _, fun s ↦ by
          have hs : HasDerivAt (fun x : ℝ ↦ x + t) 1 s := by
            simpa using (hasDerivAt_id s).add_const t
          simpa [Function.comp_def, one_smul] using
            HasDerivAt.scomp (h := fun x : ℝ ↦ x + t) s (hγ_sol (s + t)) hs⟩
      have hsol2 : ODE.IsGlobalODESol V univ (uPlus, 0) (fun _ ↦ (uPlus, 0)) :=
        ⟨rfl, fun _ ↦ mem_univ _, fun s ↦ by
          dsimp only [V]; rw [twSysField_uPlus uPlus uMinus α δ ε hu.ne]
          exact hasDerivAt_const s (uPlus, 0)⟩
      have heq_p : γ t = (uPlus, 0) := Prod.ext heq.symm hd0
      have heq_univ := ODE.eqOn_univ_of_locallyLipschitzOn hV_lip (heq_p ▸ hsol1) hsol2
      have h0 := congrArg Prod.fst (heq_univ (mem_univ (-t)))
      simp only [neg_add_cancel] at h0
      linarith [hm_mid.1, congrArg Prod.fst hγ_0, h0]
    · have hconst : ∀ s ≤ t, v s = uMinus := fun s hs ↦
        le_antisymm (hγ_K s).1.2 (heq ▸ hv_anti hs)
      have hd0 : w t = 0 := by
        have hmax : IsMaxOn v univ t := fun s _ ↦ by
          rcases le_or_gt s t with hs | hs
          · exact (hconst s hs).le.trans heq.symm.le
          · exact heq ▸ hv_anti hs.le
        simpa [hdv_eq] using (hmax.isLocalMax Filter.univ_mem).deriv_eq_zero
      have hsol1 : ODE.IsGlobalODESol V univ (γ t) (fun s ↦ γ (s + t)) :=
        ⟨by simp, fun _ ↦ mem_univ _, fun s ↦ by
          have hs : HasDerivAt (fun x : ℝ ↦ x + t) 1 s := by
            simpa using (hasDerivAt_id s).add_const t
          simpa [Function.comp_def, one_smul] using
            HasDerivAt.scomp (h := fun x : ℝ ↦ x + t) s (hγ_sol (s + t)) hs⟩
      have hsol2 : ODE.IsGlobalODESol V univ (uMinus, 0) (fun _ ↦ (uMinus, 0)) :=
        ⟨rfl, fun _ ↦ mem_univ _, fun s ↦ by
          dsimp only [V]; rw [twSysField_uMinus f uPlus uMinus α δ ε]
          exact hasDerivAt_const s (uMinus, 0)⟩
      have heq_p : γ t = (uMinus, 0) := Prod.ext heq hd0
      have heq_univ := ODE.eqOn_univ_of_locallyLipschitzOn hV_lip (heq_p ▸ hsol1) hsol2
      have h0 := congrArg Prod.fst (heq_univ (mem_univ (-t)))
      simp only [neg_add_cancel] at h0
      linarith [hm_mid.2, congrArg Prod.fst hγ_0, h0]
  have hw_neg : ∀ t : ℝ, w t < 0 := fun t ↦ by
    refine lt_of_le_of_ne (hγ_K t).2.2 fun hw0 ↦ ?_
    have hg_neg : reactionG f uPlus uMinus (v t) < 0 :=
      reactionG_neg_on_Ioo hf hf_pos hu (hv_Ioo t)
    have hdw_neg : deriv w t < 0 := by
      rw [hdw_eq]; dsimp only
      rw [hw0, show rosenauFlux α 0 = 0 by simp [rosenauFlux_apply], mul_zero, zero_add]
      exact div_neg_of_neg_of_pos hg_neg hδ
    have hslope : Tendsto (slope w t) (𝓝[<] t) (𝓝 (deriv w t)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hw_c1.differentiable (by norm_num) t).hasDerivAt).mono_left
        (nhdsWithin_mono t fun _ h ↦ ne_of_lt h)
    obtain ⟨s, hss, hs_lt⟩ := ((hslope.eventually (Iio_mem_nhds hdw_neg)).and
      self_mem_nhdsWithin).exists
    have hquot : (w s - 0) / (s - t) < 0 := by simpa [slope_def_field, hw0] using hss
    have hpos : 0 < w s := (div_neg_iff.mp hquot).elim (fun h ↦ by linarith [h.2])
      (fun h ↦ by linarith [h.1])
    exact hpos.not_ge (hγ_K s).2.2
  obtain ⟨uBar, ⟨-, -, -, -, hmin, hS⟩, -⟩ := exists_unique_minimizer_reactionG hf hf_pos hu
  set S : ℝ := maxNegG f uPlus uMinus
  have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
  set M_d : ℝ := (ε * M_w + S) / δ
  have hMd : 0 < M_d := div_pos (by positivity) hδ
  have hw_bd_d : ∀ t : ℝ, |deriv w t| ≤ M_d := fun t ↦ by
    have hw_abs : |w t| ≤ M_w := by rw [abs_of_neg (hw_neg t)]; linarith [(hγ_K t).2.1]
    have hg_abs : |reactionG f uPlus uMinus (v t)| ≤ S := by
      rw [abs_of_neg (reactionG_neg_on_Ioo hf hf_pos hu (hv_Ioo t))]
      linarith [hmin (v t) ⟨(hv_Ioo t).1.le, (hv_Ioo t).2.le⟩, hS]
    have hr_abs : |rosenauFlux α (w t)| ≤ M_w := (abs_rosenauFlux_le_abs hα _).trans hw_abs
    rw [hdw_eq, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    calc |-ε * rosenauFlux α (w t) + reactionG f uPlus uMinus (v t)|
        ≤ |-ε * rosenauFlux α (w t)| + |reactionG f uPlus uMinus (v t)| := abs_add_le _ _
      _ = ε * |rosenauFlux α (w t)| + |reactionG f uPlus uMinus (v t)| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hε]
      _ ≤ ε * M_w + S := by gcongr
  let L_pos : ℝ := ⨅ t : ℝ, v t
  have hv_bdd_lo : BddBelow (Set.range v) := ⟨uPlus, fun _ ⟨t, ht⟩ ↦ ht ▸ (hv_Ioo t).1.le⟩
  have hv_lim_pos : Tendsto v atTop (𝓝 L_pos) := tendsto_atTop_ciInf hv_anti hv_bdd_lo
  have hL_pos_ge : uPlus ≤ L_pos := le_ciInf fun t ↦ (hv_Ioo t).1.le
  have hL_pos_lt : L_pos < uMinus := (ciInf_le hv_bdd_lo 0).trans_lt (hv_Ioo 0).2
  have hw_lim_pos : Tendsto w atTop (𝓝 0) :=
    tendsto_deriv_atTop_zero_of_eventually_bounded_deriv (A := 0) hMd hv_lim_pos hv_deriv
      hw_neg (fun t ↦ (hw_deriv t).differentiableAt) fun t _ ↦ hw_bd_d t
  have hL_pos_eq : L_pos = uPlus := by
    by_contra hne
    have hL_Ioo : L_pos ∈ Ioo uPlus uMinus := ⟨lt_of_le_of_ne hL_pos_ge (Ne.symm hne), hL_pos_lt⟩
    set gL : ℝ := reactionG f uPlus uMinus L_pos / δ
    have hgL_neg : gL < 0 := div_neg_of_neg_of_pos (reactionG_neg_on_Ioo hf hf_pos hu hL_Ioo) hδ
    have hdw_lim : Tendsto (deriv w) atTop (𝓝 gL) := by
      rw [hdw_eq]
      have h1 : Tendsto (fun t ↦ -ε * rosenauFlux α (w t)) atTop (𝓝 0) := by
        have hrf := (differentiable_rosenauFlux α).continuous.continuousAt.tendsto.comp hw_lim_pos
        simpa [rosenauFlux_apply] using (tendsto_const_nhds (x := -ε)).mul hrf
      have h2 := (contDiff_reactionG hf uPlus uMinus).continuous.continuousAt.tendsto.comp
        hv_lim_pos
      simpa [gL] using (h1.add h2).div_const δ
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hdw_lim.eventually (Iio_mem_nhds (by linarith : gL < gL / 2)))
    set Δ : ℝ := (2 * (w T₀ + M_w + 1)) / (-gL)
    have hΔ : 0 < Δ := div_pos (by linarith [(hγ_K T₀).2.1]) (by linarith)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope w (deriv w)
      (lt_add_of_pos_right T₀ hΔ) hw_cont.continuousOn fun x _ ↦ by rw [hdw_eq]; exact hw_deriv x
    have hdw_le : deriv w ξ ≤ gL / 2 := (hT₀ ξ hξ_mem.1.le).le
    have hw_lt : w (T₀ + Δ) < -M_w := by
      have hsub : T₀ + Δ - T₀ = Δ := by ring
      have h1 : w (T₀ + Δ) - w T₀ ≤ (gL / 2) * Δ := by
        rw [hξ_eq, hsub, div_le_iff₀ hΔ] at hdw_le; exact hdw_le
      have h2 : (gL / 2) * Δ = -(w T₀ + M_w + 1) := by dsimp only [Δ]; field_simp [hgL_neg.ne]
      linarith
    linarith [(hγ_K (T₀ + Δ)).2.1]
  let L_neg : ℝ := ⨆ t : ℝ, v t
  have hv_bdd_hi : BddAbove (Set.range v) := ⟨uMinus, fun _ ⟨t, ht⟩ ↦ ht ▸ (hv_Ioo t).2.le⟩
  have hv_lim_neg : Tendsto v atBot (𝓝 L_neg) := tendsto_atBot_ciSup hv_anti hv_bdd_hi
  have hL_neg_le : L_neg ≤ uMinus := ciSup_le fun t ↦ (hv_Ioo t).2.le
  have hL_neg_gt : uPlus < L_neg := (hv_Ioo 0).1.trans_le (le_ciSup hv_bdd_hi 0)
  have hw_lim_neg : Tendsto w atBot (𝓝 0) := by
    have h_flip : Tendsto (fun t ↦ w (-t)) atTop (𝓝 0) := by
      refine tendsto_deriv_atTop_zero_of_eventually_bounded_deriv (A := 0) hMd
        (hv_lim_neg.neg.comp tendsto_neg_atTop_atBot) (fun t ↦ ?_) (fun t ↦ hw_neg (-t))
        (fun t ↦ (hw_deriv (-t)).differentiableAt.comp t differentiableAt_id.neg)
        fun t _ ↦ ?_
      · have h1 := ((hv_deriv (-t)).comp t (hasDerivAt_neg t)).neg
        simpa [Pi.neg_def, Function.comp_def] using h1
      · have h1 := (hw_deriv (-t)).comp t (hasDerivAt_neg t)
        have heq : deriv (fun s ↦ w (-s)) t = -deriv w (-t) := by
          have hd : deriv (fun s ↦ w (-s)) t = deriv (w ∘ Neg.neg) t := rfl
          rw [hd, h1.deriv, (hw_deriv (-t)).deriv]
          ring
        rw [heq, abs_neg]
        exact hw_bd_d (-t)
    simpa [Function.comp_def] using h_flip.comp tendsto_neg_atBot_atTop
  have hL_neg_eq : L_neg = uMinus := by
    by_contra hne
    have hL_Ioo : L_neg ∈ Ioo uPlus uMinus := ⟨hL_neg_gt, lt_of_le_of_ne hL_neg_le hne⟩
    set gL : ℝ := reactionG f uPlus uMinus L_neg / δ
    have hgL_neg : gL < 0 := div_neg_of_neg_of_pos (reactionG_neg_on_Ioo hf hf_pos hu hL_Ioo) hδ
    have hdw_lim : Tendsto (deriv w) atBot (𝓝 gL) := by
      rw [hdw_eq]
      have h1 : Tendsto (fun t ↦ -ε * rosenauFlux α (w t)) atBot (𝓝 0) := by
        have hrf := (differentiable_rosenauFlux α).continuous.continuousAt.tendsto.comp hw_lim_neg
        simpa [rosenauFlux_apply] using (tendsto_const_nhds (x := -ε)).mul hrf
      have h2 := (contDiff_reactionG hf uPlus uMinus).continuous.continuousAt.tendsto.comp
        hv_lim_neg
      simpa [gL] using (h1.add h2).div_const δ
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
      (hdw_lim.eventually (Iio_mem_nhds (by linarith : gL < gL / 2)))
    set Δ : ℝ := (2 * (w T₀ - 1)) / gL
    have hΔ : 0 < Δ := div_pos_of_neg_of_neg (by linarith [hw_neg T₀]) (by linarith)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope w (deriv w)
      (sub_lt_self T₀ hΔ) hw_cont.continuousOn fun x _ ↦ by rw [hdw_eq]; exact hw_deriv x
    have hdw_le : deriv w ξ ≤ gL / 2 := (hT₀ ξ hξ_mem.2.le).le
    have hw_gt : 0 < w (T₀ - Δ) := by
      have hsub : T₀ - (T₀ - Δ) = Δ := by ring
      have h1 : w T₀ - w (T₀ - Δ) ≤ (gL / 2) * Δ := by
        rw [hξ_eq, hsub, div_le_iff₀ hΔ] at hdw_le; exact hdw_le
      have h2 : (gL / 2) * Δ = w T₀ - 1 := by dsimp only [Δ]; field_simp [hgL_neg.ne]
      linarith
    linarith [hw_neg (T₀ - Δ)]
  have hode : ∀ ζ : ℝ, -ε * deriv v ζ / (1 + deriv v ζ ^ 2) ^ α =
      δ * deriv (deriv v) ζ - reactionG f uPlus uMinus (v ζ) := fun ζ ↦ by
    have h1 : deriv (deriv v) ζ =
        (-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ := by
      rw [hdv_eq, hdw_eq]
    rw [rosenauFlux_apply] at h1
    field_simp [hδ.ne'] at h1 ⊢
    linarith
  exact isMonotoneTravellingWave_iff.mpr
    ⟨v, isMonotoneTravellingWaveSol_iff.mpr
      ⟨hv_c2, hv_anti, hL_neg_eq ▸ hv_lim_neg, hL_pos_eq ▸ hv_lim_pos, hode⟩⟩

end CompactnessUnderParameters

end Papers.arxiv_2408_14631

end
