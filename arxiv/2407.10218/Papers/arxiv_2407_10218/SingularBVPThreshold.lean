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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2407_10218.SingularBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2407_10218.OriginDichotomy

/-!
# Threshold Existence and Origin Slope for the Auxiliary Singular BVP

Establishes Proposition `p:sistw` of Malaguti and Sovrano (`arXiv:2407.10218v1`, Section 4) under
standard Lean axioms: for every `D > 0` and admissible weight `g`, there is a unique threshold
`σ* ∈ (0, 2 * √(D * exp D)]` such that the auxiliary singular boundary value problem on `[0, 2]`
has a (unique) solution `w_σ` if and only if `σ ≥ σ*`, with `w_{σ*}(β) / β → -σ*` and
`w_σ(β) / β → 0` for `σ > σ*` as `β → 0⁺`.

## Main declarations

* `Papers.«arxiv-2407.10218».singularBVP_threshold_pos_lower_bound`: every parameter `σ` admitting
  a solution satisfies `√(D * exp D / 6) ≤ σ`.
* `Papers.«arxiv-2407.10218».exists_singularBVP_of_gt_two_sqrt`: existence of a solution for every
  `σ > 2 * √(D * exp D)`.
* `Papers.«arxiv-2407.10218».exists_unique_singularBVP_threshold`: Proposition `p:sistw`,
  existence and uniqueness of the threshold `σ*`, solution existence/uniqueness characterization,
  and origin slope behavior at `σ = σ*` and `σ > σ*`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 4):
  Proposition `p:sistw`.

## Formalization notes

None (uses the corrected negativity condition `w(β) < 0` on `(0, 2)` from `SingularBVP.lean`).
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Metric Set Topology

section SingularBVPThreshold

/-- Perturbed backward IVP solution predicate used to pass to the singular BVP limit `ε ↓ 0`. -/
private def IsPerturbedBVP (D : ℝ) (g : ℝ → ℝ) (σ ε : ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Icc 0 2) ∧
    w 2 = -ε ∧
    (∀ β ∈ Icc 0 2, w β ≤ -ε) ∧
    (∀ β ∈ Icc 0 2, -(2 * (D * Real.exp D + 2 * σ) / σ + 1) < w β) ∧
    (∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - (g β + 2 * σ * ε) / w β) β)

/-- Strict monotonicity of perturbed solutions in the perturbation parameter `ε`. -/
private theorem perturbedBVP_strict_mono_eps {D σ ε₁ ε₂ : ℝ} (hσ : 0 < σ)
    (hε₂ : 0 < ε₂) (hε : ε₂ < ε₁) {g w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsPerturbedBVP D g σ ε₁ w₁) (hw₂ : IsPerturbedBVP D g σ ε₂ w₂) :
    ∀ β ∈ Ioc 0 2, w₁ β < w₂ β := by
  refine lt_of_deriv_crossing_right hw₂.1 hw₁.1
    (fun β hβ ↦ (hw₂.2.2.2.2 β hβ).differentiableAt)
    (fun β hβ ↦ (hw₁.2.2.2.2 β hβ).differentiableAt)
    (by rw [hw₁.2.1, hw₂.2.1]; linarith) ?_
  intro β hβ heq
  rw [(hw₂.2.2.2.2 β hβ).deriv, (hw₁.2.2.2.2 β hβ).deriv, heq]
  have hw_neg : w₁ β < 0 := lt_of_le_of_lt (hw₁.2.2.1 β (Ioo_subset_Icc_self hβ)) (by linarith)
  have hpos : 0 < -w₁ β := neg_pos.mpr hw_neg
  have hlt : (g β + 2 * σ * ε₂) / (-w₁ β) < (g β + 2 * σ * ε₁) / (-w₁ β) :=
    div_lt_div_of_pos_right (by nlinarith) hpos
  have h1 : -σ - (g β + 2 * σ * ε₂) / w₁ β = -σ + (g β + 2 * σ * ε₂) / (-w₁ β) := by
    rw [div_neg]; ring
  have h2 : -σ - (g β + 2 * σ * ε₁) / w₁ β = -σ + (g β + 2 * σ * ε₁) / (-w₁ β) := by
    rw [div_neg]; ring
  linarith

/-- Uniform negativity bound on compact `[a, b] ⊂ (0, 2)` for both perturbed (`ε > 0`) and exact
(`ε = 0`) solutions across any compact parameter range `[σ_min, σ_max] ⊂ (0, ∞)`. -/
private theorem uniform_neg_on_Icc {D a b σ_min σ_max : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 2) (hσ_min : 0 < σ_min) (hσ_le : σ_min ≤ σ_max)
    {g : ℝ → ℝ} (hg : IsSingularBVPWeight D g) :
    ∃ δ > 0, ∀ {σ ε : ℝ} {w : ℝ → ℝ}, σ ∈ Icc σ_min σ_max → 0 ≤ ε →
      ContinuousOn w (Icc 0 2) →
      (∀ β ∈ Ioo 0 2, w β < 0) →
      (∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - (g β + 2 * σ * ε) / w β) β) →
      ∀ β ∈ Icc a b, w β ≤ -δ := by
  obtain ⟨hg_cont_all, _, _, _⟩ := isSingularBVPWeight_iff.mp hg
  set β₁ : ℝ := (b + 2) / 2
  have hb_lt_β₁ : b < β₁ := by dsimp [β₁]; linarith
  have hβ₁_lt2 : β₁ < 2 := by dsimp [β₁]; linarith
  have hne : (Icc a β₁).Nonempty := ⟨a, left_mem_Icc.mpr (hab.trans hb_lt_β₁.le)⟩
  have hg_cont : ContinuousOn g (Icc a β₁) :=
    hg_cont_all.mono fun s hs ↦ ⟨ha.le.trans hs.1, hs.2.trans hβ₁_lt2.le⟩
  obtain ⟨s_min, hs_min_mem, hs_min_le⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  set m : ℝ := g s_min
  have hm_pos : 0 < m := hg.pos_on_Ioo hD ⟨ha.trans_le hs_min_mem.1, hs_min_mem.2.trans_lt hβ₁_lt2⟩
  set δ : ℝ := min (m / (2 * σ_max)) (σ_min * (β₁ - b) / 2)
  have hσ_max : 0 < σ_max := hσ_min.trans_le hσ_le
  have hδ_pos : 0 < δ := lt_min (by positivity) (by nlinarith)
  refine ⟨δ, hδ_pos, fun {σ ε w} hσ hε hw_cont hw_neg hw_deriv β₀ hβ₀ ↦ ?_⟩
  by_contra! hgt
  have hσ_pos : 0 < σ := hσ_min.trans_le hσ.1
  let v : ℝ → ℝ := fun s ↦ -δ + σ * (s - β₀)
  have hβ₀_lt_β₁ : β₀ < β₁ := hβ₀.2.trans_lt hb_lt_β₁
  have hsub : Icc β₀ β₁ ⊆ Icc 0 2 := fun s hs ↦
    ⟨(ha.trans_le hβ₀.1).le.trans hs.1, hs.2.trans hβ₁_lt2.le⟩
  have hlt_left : ∀ s ∈ Ico β₀ β₁, v s < w s := by
    refine lt_of_deriv_crossing_left (hw_cont.mono hsub) (by fun_prop)
      (fun s hs ↦ (hw_deriv s ⟨(ha.trans_le hβ₀.1).trans hs.1,
        hs.2.trans hβ₁_lt2⟩).differentiableAt)
      (fun s _ ↦ by
        have : HasDerivAt v σ s := by
          simpa [v] using ((hasDerivAt_id s).sub_const β₀).const_mul σ |>.const_add (-δ)
        exact this.differentiableAt)
      (by simp [v]; linarith) ?_
    intro s hs heq
    have hs_Ioo : s ∈ Ioo 0 2 := ⟨(ha.trans_le hβ₀.1).trans hs.1, hs.2.trans hβ₁_lt2⟩
    have hv_deriv : HasDerivAt v σ s := by
      simpa [v] using ((hasDerivAt_id s).sub_const β₀).const_mul σ |>.const_add (-δ)
    rw [hv_deriv.deriv, (hw_deriv s hs_Ioo).deriv]
    have hws_neg : w s < 0 := hw_neg s hs_Ioo
    have hws_gt : -δ < w s := by
      rw [heq]; dsimp [v]; nlinarith [hs.1]
    have hneg_lt_δ : -w s < δ := by linarith
    have hm_le_gs : m ≤ g s := hs_min_le ⟨hβ₀.1.trans hs.1.le, hs.2.le⟩
    have hnum_ge : m ≤ g s + 2 * σ * ε := by nlinarith
    have hdiv_gt : m / δ < (g s + 2 * σ * ε) / (-w s) := by
      calc m / δ < m / (-w s) := div_lt_div_of_pos_left hm_pos (neg_pos.mpr hws_neg) hneg_lt_δ
        _ ≤ (g s + 2 * σ * ε) / (-w s) :=
          div_le_div_of_nonneg_right hnum_ge (neg_pos.mpr hws_neg).le
    have hm_div_ge : 2 * σ ≤ m / δ := by
      rw [le_div_iff₀ hδ_pos]
      have hδ_le : δ ≤ m / (2 * σ_max) := min_le_left _ _
      have h1 : 2 * σ_max * δ ≤ m := (le_div_iff₀' (by positivity)).mp hδ_le
      nlinarith [hσ.2]
    have hrew : -σ - (g s + 2 * σ * ε) / w s = -σ + (g s + 2 * σ * ε) / (-w s) := by
      rw [div_neg]; ring
    linarith
  have hv_le_w : v β₁ ≤ w β₁ := by
    have htend_v : Tendsto v (𝓝[<] β₁) (𝓝 (v β₁)) :=
      (by fun_prop : Continuous v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend_w : Tendsto w (𝓝[<] β₁) (𝓝 (w β₁)) :=
      (hw_cont.continuousAt (Icc_mem_nhds (by linarith) hβ₁_lt2)).tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto htend_v htend_w ?_
    filter_upwards [Ioo_mem_nhdsLT hβ₀_lt_β₁] with s hs
    exact (hlt_left s ⟨hs.1.le, hs.2⟩).le
  have hw_β₁_neg : w β₁ < 0 := hw_neg β₁ ⟨by linarith, hβ₁_lt2⟩
  have hδ_le2 : δ ≤ σ_min * (β₁ - b) / 2 := min_le_right _ _
  have hv_pos : 0 < v β₁ := by
    dsimp [v]
    have h1 : σ_min * (β₁ - b) ≤ σ * (β₁ - β₀) := by nlinarith [hσ.1, hβ₀.2]
    nlinarith
  linarith

/-- Uniform continuity barrier near `2⁻` for both perturbed (`0 < ε < δ / 4`) and exact (`ε = 0`)
solutions across all `σ ≥ σ_min > 0`. -/
private theorem uniform_tendsto_two {D σ_min δ : ℝ} (hσ_min : 0 < σ_min)
    (hδ : 0 < δ) {g : ℝ → ℝ} (hg : IsSingularBVPWeight D g) :
    ∃ a ∈ Ioo (1 : ℝ) 2, ∀ {σ ε : ℝ} {w : ℝ → ℝ}, σ_min ≤ σ → 0 ≤ ε → ε < δ / 4 →
      ContinuousOn w (Icc 0 2) →
      w 2 = -ε →
      (∀ β ∈ Ioo 0 2, w β < 0) →
      (∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - (g β + 2 * σ * ε) / w β) β) →
      ∀ β ∈ Ioc a 2, -δ < w β := by
  obtain ⟨hg_cont, _, _, hg2⟩ := isSingularBVPWeight_iff.mp hg
  have hg_cont2 : ContinuousWithinAt g (Icc 0 2) 2 := hg_cont 2 ⟨by norm_num, le_rfl⟩
  have hlim : Tendsto g (𝓝[Icc 0 2] 2) (𝓝 0) := by
    have h := hg_cont2.tendsto
    rwa [hg2] at h
  have hev : ∀ᶠ s in 𝓝[Icc 0 2] 2, g s < σ_min * δ / 2 :=
    hlim (Iio_mem_nhds (by positivity))
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set a : ℝ := max (3 / 2 : ℝ) (2 - r / 2)
  have ha1 : 1 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha2 : a < 2 := max_lt (by norm_num) (by linarith)
  refine ⟨a, ⟨ha1, ha2⟩, fun {σ ε w} hσ hε0 hε_lt hw_cont hw2 hw_neg hw_deriv ↦ ?_⟩
  have hσ_pos : 0 < σ := hσ_min.trans_le hσ
  have hsub : Icc a 2 ⊆ Icc 0 2 := fun s hs ↦ ⟨(zero_lt_one.trans ha1).le.trans hs.1, hs.2⟩
  refine lt_of_deriv_crossing_right (hw_cont.mono hsub) continuousOn_const
    (fun β hβ ↦ (hw_deriv β ⟨(zero_lt_one.trans ha1).trans hβ.1, hβ.2⟩).differentiableAt)
    (fun β _ ↦ differentiableAt_const (-δ))
    (by rw [hw2]; linarith) ?_
  intro β hβ heq
  have hβ_Ioo : β ∈ Ioo 0 2 := ⟨(zero_lt_one.trans ha1).trans hβ.1, hβ.2⟩
  rw [(hw_deriv β hβ_Ioo).deriv, deriv_const, heq]
  have hβ_ball : β ∈ ball (2 : ℝ) r ∩ Icc 0 2 := by
    refine ⟨Metric.mem_ball.mpr ?_, Ioo_subset_Icc_self hβ_Ioo⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ.2)]
    have : 2 - r / 2 ≤ a := le_max_right _ _
    linarith [hβ.1]
  have hg_lt : g β < σ_min * δ / 2 := hr_mem hβ_ball
  have h1 : g β / δ < σ / 2 := by
    rw [div_lt_iff₀ hδ]
    nlinarith
  have h2 : 2 * σ * ε / δ < σ / 2 := by
    rw [div_lt_iff₀ hδ]
    nlinarith
  have hrew : -σ - (g β + 2 * σ * ε) / (-δ) = -σ + g β / δ + 2 * σ * ε / δ := by
    field_simp [hδ.ne']
    ring
  linarith

/-- General limit extraction: if a sequence of perturbed or exact solutions `w_n` with parameters
`σ_n → σ > 0` and `0 ≤ ε_n → 0` converges pointwise on `(0, 2)` to `w` with `w 0 = w 2 = 0` and
linear lower bound `-K * β ≤ w β` on `(0, 2)`, then `w` solves the singular BVP for `σ`. -/
private theorem isSingularBVP_of_tendsto {D σ K : ℝ} (hD : 0 < D) (hσ : 0 < σ)
    {g : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    {σ_n ε_n : ℕ → ℝ} {w_n : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hσ_lim : Tendsto σ_n atTop (𝓝 σ))
    (hε_lim : Tendsto ε_n atTop (𝓝 0))
    (hε_nn : ∀ n, 0 ≤ ε_n n)
    (hw_cont : ∀ n, ContinuousOn (w_n n) (Icc 0 2))
    (hw_two : ∀ n, w_n n 2 = -ε_n n)
    (hw_neg : ∀ n, ∀ β ∈ Ioo 0 2, w_n n β < 0)
    (hw_deriv : ∀ n, ∀ β ∈ Ioo 0 2,
      HasDerivAt (w_n n) (-σ_n n - (g β + 2 * σ_n n * ε_n n) / w_n n β) β)
    (hw_lim : ∀ β ∈ Ioo 0 2, Tendsto (fun n ↦ w_n n β) atTop (𝓝 (w β)))
    (hw0 : w 0 = 0) (hw2 : w 2 = 0)
    (hw_lower : ∀ β ∈ Ioo 0 2, -K * β ≤ w β) :
    IsSingularBVP g σ w := by
  obtain ⟨hg_cont, _, _, _⟩ := isSingularBVPWeight_iff.mp hg
  have hev_σ : ∀ᶠ n in atTop, σ_n n ∈ Icc (σ / 2) (2 * σ) :=
    hσ_lim (Icc_mem_nhds (by linarith : σ / 2 < σ) (by linarith : σ < 2 * σ))
  have hev_ε1 : ∀ᶠ n in atTop, ε_n n ≤ 1 :=
    hε_lim (Iic_mem_nhds zero_lt_one)
  have hneg_Icc : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 2 →
      ∃ m > 0, (∀ᶠ n in atTop, ∀ β ∈ Icc a b, w_n n β ≤ -m) ∧
        ∀ β ∈ Icc a b, w β ≤ -m := by
    intro a b ha hab hb
    obtain ⟨m, hm_pos, hm_bd⟩ :=
      uniform_neg_on_Icc hD ha hab hb (half_pos hσ) (by linarith : σ / 2 ≤ 2 * σ) hg
    have hev_m : ∀ᶠ n in atTop, ∀ β ∈ Icc a b, w_n n β ≤ -m := by
      filter_upwards [hev_σ] with n hn
      exact hm_bd hn (hε_nn n) (hw_cont n) (hw_neg n) (hw_deriv n)
    refine ⟨m, hm_pos, hev_m, fun β hβ ↦ ?_⟩
    have hβ_Ioo : β ∈ Ioo 0 2 := ⟨ha.trans_le hβ.1, hβ.2.trans_lt hb⟩
    refine le_of_tendsto (hw_lim β hβ_Ioo) ?_
    filter_upwards [hev_m] with n hn using hn β hβ
  have hw_neg_Ioo : ∀ β ∈ Ioo 0 2, w β < 0 := by
    intro β hβ
    obtain ⟨m, hm_pos, _, hle⟩ := hneg_Icc hβ.1 le_rfl hβ.2
    linarith [hle β ⟨le_rfl, le_rfl⟩]
  have hw_deriv_Ioo : ∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - g β / w β) β := by
    intro β₀ hβ₀
    set a : ℝ := β₀ / 2
    set b : ℝ := (β₀ + 2) / 2
    have ha_pos : 0 < a := half_pos hβ₀.1
    have ha_lt_β₀ : a < β₀ := half_lt_self hβ₀.1
    have hβ₀_lt_b : β₀ < b := by dsimp [b]; linarith [hβ₀.2]
    have hb_lt2 : b < 2 := by dsimp [b]; linarith [hβ₀.2]
    have hab : a < b := ha_lt_β₀.trans hβ₀_lt_b
    obtain ⟨m, hm_pos, hev_m, hm_w⟩ := hneg_Icc ha_pos hab.le hb_lt2
    set C_bd : ℝ := 2 * σ + (2 * D * Real.exp D + 4 * σ) / m
    have hC_nn : 0 ≤ C_bd := by positivity
    let F : ℕ → ℝ → ℝ := fun n s ↦ -σ_n n - (g s + 2 * σ_n n * ε_n n) / w_n n s
    let f : ℝ → ℝ := fun s ↦ -σ - g s / w s
    have hF_bd : ∀ᶠ n in atTop, ∀ s ∈ Icc a b, ‖F n s‖ ≤ C_bd := by
      filter_upwards [hev_σ, hev_ε1, hev_m] with n hσn hεn hmn s hs
      have hs_Icc : s ∈ Icc (0 : ℝ) 2 := ⟨ha_pos.le.trans hs.1, hs.2.trans hb_lt2.le⟩
      have hgnn : 0 ≤ g s := hg.nonneg_on_Icc hD hs_Icc
      have hgle : g s ≤ 2 * D * Real.exp D := by
        have h1 := hg.le_mul hD hs_Icc
        have hpos : 0 ≤ D * Real.exp D := by positivity
        nlinarith [hs_Icc.2]
      have hnum_nn : 0 ≤ g s + 2 * σ_n n * ε_n n := by nlinarith [hσn.1, hε_nn n]
      have hnum_le : g s + 2 * σ_n n * ε_n n ≤ 2 * D * Real.exp D + 4 * σ := by
        nlinarith [hσn.2, hε_nn n]
      have hden_ge : m ≤ -w_n n s := by linarith [hmn s hs]
      have hdiv_le : (g s + 2 * σ_n n * ε_n n) / (-w_n n s) ≤ (2 * D * Real.exp D + 4 * σ) / m :=
        div_le_div₀ (by positivity) hnum_le hm_pos hden_ge
      have hdiv_nn : 0 ≤ (g s + 2 * σ_n n * ε_n n) / (-w_n n s) :=
        div_nonneg hnum_nn (by linarith)
      rw [Real.norm_eq_abs, abs_le]
      have hrew : F n s = -σ_n n + (g s + 2 * σ_n n * ε_n n) / (-w_n n s) := by
        dsimp [F]; rw [div_neg]; ring
      rw [hrew]
      constructor <;> linarith [hσn.1, hσn.2]
    have hw_lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |w x - w y| ≤ C_bd * |x - y| := by
      have hlip_le : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
          |w v - w u| ≤ C_bd * (v - u) := by
        intro u v hu hv huv
        rcases eq_or_lt_of_le huv with rfl | hlt
        · simp
        · have hu_Ioo : u ∈ Ioo 0 2 := ⟨ha_pos.trans_le hu.1, hu.2.trans_lt hb_lt2⟩
          have hv_Ioo : v ∈ Ioo 0 2 := ⟨ha_pos.trans_le hv.1, hv.2.trans_lt hb_lt2⟩
          have hlim_abs : Tendsto (fun n ↦ |w_n n v - w_n n u|) atTop (𝓝 |w v - w u|) :=
            ((hw_lim v hv_Ioo).sub (hw_lim u hu_Ioo)).abs
          refine le_of_tendsto hlim_abs ?_
          filter_upwards [hF_bd] with n hbd
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (w_n n) (F n) hlt
            ((hw_cont n).mono fun s hs ↦ ⟨ha_pos.le.trans (hu.1.trans hs.1),
              (hs.2.trans hv.2).trans hb_lt2.le⟩)
            (fun s hs ↦ hw_deriv n s ⟨ha_pos.trans_le (hu.1.trans hs.1.le),
              (hs.2.le.trans hv.2).trans_lt hb_lt2⟩)
          have hξ_ab : ξ ∈ Icc a b := ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
          have hbd_ξ : |F n ξ| ≤ C_bd := by simpa [Real.norm_eq_abs] using hbd ξ hξ_ab
          have hpos_vu : 0 < v - u := sub_pos.mpr hlt
          have hdiv : |w_n n v - w_n n u| / (v - u) ≤ C_bd := by
            rw [← abs_of_pos hpos_vu, ← abs_div, ← hslope]
            exact hbd_ξ
          exact (div_le_iff₀ hpos_vu).mp hdiv
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hlip_le hx hy hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hlip_le hy hx hyx
    have hw_cont_ab : ContinuousOn w (Icc a b) := by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      refine ⟨ε / (C_bd + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      calc |w y - w x| ≤ C_bd * |y - x| := hw_lip y hy x hx
        _ ≤ C_bd * (ε / (C_bd + 1)) := mul_le_mul_of_nonneg_left hdist.le hC_nn
        _ < (C_bd + 1) * (ε / (C_bd + 1)) := by nlinarith [div_pos hε (by linarith : 0 < C_bd + 1)]
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hf_cont_ab : ContinuousOn f (Icc a b) := by
      refine continuousOn_const.sub ((hg_cont.mono fun s (hs : s ∈ Icc a b) ↦
        ⟨ha_pos.le.trans hs.1, hs.2.trans hb_lt2.le⟩).div hw_cont_ab ?_)
      intro s hs
      exact (lt_of_le_of_lt (hm_w s hs) (neg_lt_zero.mpr hm_pos)).ne
    have hF_lim : ∀ s ∈ Icc a b, Tendsto (fun n ↦ F n s) atTop (𝓝 (f s)) := by
      intro s hs
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨ha_pos.trans_le hs.1, hs.2.trans_lt hb_lt2⟩
      have hw_ne : w s ≠ 0 := (hw_neg_Ioo s hs_Ioo).ne
      have hnum : Tendsto (fun n ↦ g s + 2 * σ_n n * ε_n n) atTop (𝓝 (g s)) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hσ_lim).mul hε_lim)
      exact hσ_lim.neg.sub (hnum.div (hw_lim s hs_Ioo) hw_ne)
    have hint_eq : ∀ x ∈ Icc a b, w x - w a = ∫ s in a..x, f s := by
      intro x hx
      have hx_Ioo : x ∈ Ioo 0 2 := ⟨ha_pos.trans_le hx.1, hx.2.trans_lt hb_lt2⟩
      have ha_Ioo : a ∈ Ioo 0 2 := ⟨ha_pos, hab.trans hb_lt2⟩
      have hlim_lhs : Tendsto (fun n ↦ w_n n x - w_n n a) atTop (𝓝 (w x - w a)) :=
        (hw_lim x hx_Ioo).sub (hw_lim a ha_Ioo)
      have hlim_rhs : Tendsto (fun n ↦ ∫ s in a..x, F n s) atTop (𝓝 (∫ s in a..x, f s)) := by
        simp_rw [intervalIntegral.integral_of_le hx.1]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ C_bd) ?_ ?_ ?_ ?_
        · refine Eventually.of_forall fun n ↦ ?_
          have hFn_cont : ContinuousOn (F n) (Icc a b) := by
            refine continuousOn_const.sub (((hg_cont.mono fun s (hs : s ∈ Icc a b) ↦
              ⟨ha_pos.le.trans hs.1, hs.2.trans hb_lt2.le⟩).add continuousOn_const).div
              ((hw_cont n).mono fun s (hs : s ∈ Icc a b) ↦
                ⟨ha_pos.le.trans hs.1, hs.2.trans hb_lt2.le⟩) ?_)
            intro s hs
            exact (hw_neg n s ⟨ha_pos.trans_le hs.1, hs.2.trans_lt hb_lt2⟩).ne
          exact (hFn_cont.mono fun s (hs : s ∈ Ioc a x) ↦
            ⟨hs.1.le, hs.2.trans hx.2⟩).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [hF_bd] with n hbd
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hbd s ⟨hs.1.le, hs.2.trans hx.2⟩
        · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hF_lim s ⟨hs.1.le, hs.2.trans hx.2⟩
      have hlim_eq : ∀ n, w_n n x - w_n n a = ∫ s in a..x, F n s := by
        intro n
        have hFn_cont : ContinuousOn (F n) (uIcc a x) := by
          rw [uIcc_of_le hx.1]
          refine continuousOn_const.sub (((hg_cont.mono fun s (hs : s ∈ Icc a x) ↦
            ⟨ha_pos.le.trans hs.1, (hs.2.trans hx.2).trans hb_lt2.le⟩).add
            continuousOn_const).div
            ((hw_cont n).mono fun s (hs : s ∈ Icc a x) ↦
              ⟨ha_pos.le.trans hs.1, (hs.2.trans hx.2).trans hb_lt2.le⟩) ?_)
          intro s hs
          exact (hw_neg n s ⟨ha_pos.trans_le hs.1, (hs.2.trans hx.2).trans_lt hb_lt2⟩).ne
        have hderiv_uIcc : ∀ s ∈ uIcc a x, HasDerivAt (w_n n) (F n s) s := by
          rw [uIcc_of_le hx.1]
          intro s hs
          exact hw_deriv n s ⟨ha_pos.trans_le hs.1, (hs.2.trans hx.2).trans_lt hb_lt2⟩
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uIcc
          hFn_cont.intervalIntegrable).symm
      exact tendsto_nhds_unique hlim_lhs (by simpa only [← hlim_eq] using hlim_rhs)
    have hftc : HasDerivAt (fun x ↦ w a + ∫ s in a..x, f s) (f β₀) β₀ := by
      have hint_f : IntervalIntegrable f volume a β₀ :=
        (hf_cont_ab.mono fun s (hs : s ∈ Icc a β₀) ↦
          ⟨hs.1, hs.2.trans hβ₀_lt_b.le⟩).intervalIntegrable_of_Icc ha_lt_β₀.le
      have hf_at : ContinuousAt f β₀ := hf_cont_ab.continuousAt (Icc_mem_nhds ha_lt_β₀ hβ₀_lt_b)
      have hmeas : StronglyMeasurableAtFilter f (𝓝 β₀) volume :=
        (hf_cont_ab.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo β₀
          ⟨ha_lt_β₀, hβ₀_lt_b⟩
      simpa using (intervalIntegral.integral_hasDerivAt_right hint_f hmeas hf_at).const_add (w a)
    refine hftc.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ha_lt_β₀ hβ₀_lt_b] with x hx
    linarith [hint_eq x hx]
  refine isSingularBVP_iff.mpr ⟨?_, hw0, hw2, hw_neg_Ioo, hw_deriv_Ioo⟩
  intro β hβ
  rcases eq_or_lt_of_le hβ.1 with rfl | h0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (max K 0 + 1)), lt_min zero_lt_one (div_pos hε (by positivity)),
      fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, hw0, sub_zero]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simpa [hw0] using hε
    · rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hdist
      have hs_lt2 : s < 2 := lt_of_lt_of_le (hdist.trans_le (min_le_left _ _)) (by norm_num)
      have hneg : w s < 0 := hw_neg_Ioo s ⟨hs0, hs_lt2⟩
      have hlo : -(max K 0) * s ≤ w s := by
        have h1 := hw_lower s ⟨hs0, hs_lt2⟩
        have h2 : K ≤ max K 0 := le_max_left _ _
        nlinarith
      rw [abs_of_neg hneg]
      have h3 : s < ε / (max K 0 + 1) := hdist.trans_le (min_le_right _ _)
      have h4 : (max K 0 + 1) * s < ε := (lt_div_iff₀' (by positivity)).mp h3
      nlinarith [le_max_right K 0]
  · rcases eq_or_lt_of_le hβ.2 with rfl | h2
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨a, ha, ha_bd⟩ := uniform_tendsto_two (half_pos hσ) (half_pos hε) hg
      have hev_eps : ∀ᶠ n in atTop, ε_n n < (ε / 2) / 4 :=
        hε_lim (Iio_mem_nhds (by positivity))
      refine ⟨2 - a, by linarith [ha.2], fun s hs hdist ↦ ?_⟩
      rw [Real.dist_eq, hw2, sub_zero]
      rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · simpa [hw2] using hε
      · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs2)] at hdist
        have ha_lt_s : a < s := by linarith
        have hs_Ioo : s ∈ Ioo 0 2 := ⟨(zero_lt_one.trans ha.1).trans ha_lt_s, hs2⟩
        have hneg : w s < 0 := hw_neg_Ioo s hs_Ioo
        have hlo : -(ε / 2) ≤ w s := by
          refine ge_of_tendsto (hw_lim s hs_Ioo) ?_
          filter_upwards [hev_σ, hev_eps] with n hσn hεn
          exact (ha_bd hσn.1 (hε_nn n) hεn (hw_cont n) (hw_two n) (hw_neg n) (hw_deriv n)
            s ⟨ha_lt_s, hs.2⟩).le
        rw [abs_of_neg hneg]
        linarith
    · exact (hw_deriv_Ioo β ⟨h0, h2⟩).continuousAt.continuousWithinAt

/-- Limit extraction from a uniform linear-plus-`ε` lower barrier on perturbed solutions. -/
private theorem exists_singularBVP_of_perturbed_lower {D σ ε₀ K C : ℝ} (hD : 0 < D) (hσ : 0 < σ)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) {g : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    (hlower : ∀ ε ∈ Ioc 0 ε₀, ∀ w : ℝ → ℝ, IsPerturbedBVP D g σ ε w →
      ∀ β ∈ Ioo 0 2, -K * β - C * ε ≤ w β) :
    ∃ w : ℝ → ℝ, IsSingularBVP g σ w := by
  let ε_n : ℕ → ℝ := fun n ↦ ε₀ / (n + 1 : ℝ)
  have hε_pos : ∀ n, 0 < ε_n n := fun n ↦ div_pos hε₀ (by positivity)
  have hε_le : ∀ n, ε_n n ≤ ε₀ := fun n ↦ by
    dsimp [ε_n]
    exact div_le_self hε₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_le1 : ∀ n, ε_n n ≤ 1 := fun n ↦ (hε_le n).trans hε₀_le
  have hε_anti : StrictAnti ε_n := by
    intro m n hmn
    dsimp [ε_n]
    exact div_lt_div_of_pos_left hε₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  have hε_lim : Tendsto ε_n atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [ε_n, div_eq_mul_inv] using h1.const_mul ε₀
  have hex : ∀ n, ∃ w : ℝ → ℝ, IsPerturbedBVP D g σ (ε_n n) w := fun n ↦ by
    obtain ⟨w, hc, h2, hup, hlo, hd⟩ := exists_perturbed_singularBVP hD hσ (hε_pos n) (hε_le1 n) hg
    exact ⟨w, hc, h2, hup, hlo, hd⟩
  choose w_n hw_n using hex
  have hmono : ∀ β ∈ Ioo 0 2, Monotone (fun n ↦ w_n n β) := by
    intro β hβ m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact (perturbedBVP_strict_mono_eps hσ (hε_pos n) (hε_anti hlt) (hw_n m) (hw_n n) β
        ⟨hβ.1, hβ.2.le⟩).le
  have hbdd : ∀ β ∈ Ioo 0 2, BddAbove (range (fun n ↦ w_n n β)) := by
    intro β hβ
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (lt_of_le_of_lt ((hw_n n).2.2.1 β (Ioo_subset_Icc_self hβ))
      (neg_lt_zero.mpr (hε_pos n))).le
  classical
  let w : ℝ → ℝ := fun β ↦ if β ∈ Ioo 0 2 then ⨆ n, w_n n β else 0
  have hw_lim : ∀ β ∈ Ioo 0 2, Tendsto (fun n ↦ w_n n β) atTop (𝓝 (w β)) := by
    intro β hβ
    have hweq : w β = ⨆ n, w_n n β := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
    rw [hweq]
    exact tendsto_atTop_ciSup (hmono β hβ) (hbdd β hβ)
  have hw_lower : ∀ β ∈ Ioo 0 2, -K * β ≤ w β := by
    intro β hβ
    have hlim_l : Tendsto (fun n ↦ -K * β - C * ε_n n) atTop (𝓝 (-K * β)) := by
      simpa using tendsto_const_nhds.sub (hε_lim.const_mul C)
    exact le_of_tendsto_of_tendsto hlim_l (hw_lim β hβ)
      (Eventually.of_forall fun n ↦ hlower (ε_n n) ⟨hε_pos n, hε_le n⟩ (w_n n) (hw_n n) β hβ)
  refine ⟨w, isSingularBVP_of_tendsto hD hσ hg tendsto_const_nhds hε_lim
    (fun n ↦ (hε_pos n).le) (fun n ↦ (hw_n n).1) (fun n ↦ (hw_n n).2.1)
    (fun n β hβ ↦ lt_of_le_of_lt ((hw_n n).2.2.1 β (Ioo_subset_Icc_self hβ))
      (neg_lt_zero.mpr (hε_pos n)))
    (fun n ↦ (hw_n n).2.2.2.2) hw_lim (by simp [w]) (by simp [w]) hw_lower⟩

/-- Existence of a solution to the auxiliary singular BVP for every `σ > 2 * √(D * exp D)`. -/
theorem exists_singularBVP_of_gt_two_sqrt {D σ : ℝ} (hD : 0 < D)
    {g : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    (hσ_gt : 2 * Real.sqrt (D * Real.exp D) < σ) :
    ∃ w : ℝ → ℝ, IsSingularBVP g σ w := by
  have hDeD : 0 < D * Real.exp D := mul_pos hD (Real.exp_pos D)
  have hσ_pos : 0 < σ := lt_of_le_of_lt (by positivity) hσ_gt
  have hsq : 4 * (D * Real.exp D) < σ ^ 2 := by
    have h1 : (2 * Real.sqrt (D * Real.exp D)) ^ 2 < σ ^ 2 :=
      pow_lt_pow_left₀ hσ_gt (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt hDeD.le] at h1
    linarith
  set γ : ℝ := σ / 2 - 2 * D * Real.exp D / σ
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    rw [sub_pos, div_lt_div_iff₀ hσ_pos zero_lt_two]
    linarith
  have hγ_lt : γ < σ / 2 := by
    dsimp [γ]
    have : 0 < 2 * D * Real.exp D / σ := by positivity
    linarith
  refine exists_singularBVP_of_perturbed_lower hD hσ_pos zero_lt_one le_rfl hg
    (K := σ / 2) (C := 4 * σ / γ) fun ε hε w hw β hβ ↦ ?_
  let φ : ℝ → ℝ := fun s ↦ -(σ / 2) * s - (4 * σ / γ) * ε
  have hlt : ∀ s ∈ Ioc 0 2, φ s < w s := by
    refine lt_of_deriv_crossing_right hw.1 (by fun_prop)
      (fun s hs ↦ (hw.2.2.2.2 s hs).differentiableAt)
      (fun s _ ↦ (by
        have : HasDerivAt φ (-(σ / 2)) s := by
          simpa [φ] using ((hasDerivAt_id s).const_mul (-(σ / 2))).sub_const ((4 * σ / γ) * ε)
        exact this.differentiableAt))
      ?_ ?_
    · rw [hw.2.1]
      dsimp [φ]
      have hC_gt : 1 < 4 * σ / γ := by
        rw [one_lt_div hγ_pos]
        linarith
      nlinarith [hε.1]
    · intro s hs heq
      have hφ_deriv : HasDerivAt φ (-(σ / 2)) s := by
        simpa [φ] using ((hasDerivAt_id s).const_mul (-(σ / 2))).sub_const ((4 * σ / γ) * ε)
      rw [(hw.2.2.2.2 s hs).deriv, hφ_deriv.deriv, heq]
      have hneg_φ : -φ s = (σ / 2) * s + (4 * σ / γ) * ε := by dsimp [φ]; ring
      have hterm1_pos : 0 < (σ / 2) * s := mul_pos (half_pos hσ_pos) hs.1
      have hterm2_pos : 0 < (4 * σ / γ) * ε := mul_pos (div_pos (by linarith) hγ_pos) hε.1
      have h1 : g s / (-φ s) ≤ 2 * D * Real.exp D / σ := by
        have hgs : g s ≤ D * Real.exp D * s := hg.le_mul hD (Ioo_subset_Icc_self hs)
        calc g s / (-φ s) ≤ (D * Real.exp D * s) / ((σ / 2) * s) :=
              div_le_div₀ (mul_nonneg hDeD.le hs.1.le) hgs hterm1_pos (by linarith)
          _ = 2 * D * Real.exp D / σ := by field_simp [hs.1.ne', hσ_pos.ne']
      have h2 : (2 * σ * ε) / (-φ s) < γ / 2 := by
        have h2a : (2 * σ * ε) / (-φ s) < (2 * σ * ε) / ((4 * σ / γ) * ε) :=
          div_lt_div_of_pos_left (mul_pos (mul_pos zero_lt_two hσ_pos) hε.1) hterm2_pos
            (by linarith)
        have h2b : (2 * σ * ε) / ((4 * σ / γ) * ε) = γ / 2 := by
          field_simp [hσ_pos.ne', hγ_pos.ne', hε.1.ne']
          ring
        linarith
      have hrew : -σ - (g s + 2 * σ * ε) / φ s = -σ + g s / (-φ s) + (2 * σ * ε) / (-φ s) := by
        have hφ_ne : φ s ≠ 0 := by linarith
        field_simp [hφ_ne]
        ring
      dsimp [γ] at hγ_pos h2
      linarith
  exact (hlt β ⟨hβ.1, hβ.2.le⟩).le

/-- Linear lower bound `-σ * β ≤ w β` for any solution `w` of the singular BVP on `[0, 2]`. -/
private theorem singularBVP_ge_neg_mul {D σ : ℝ} (hD : 0 < D) {g w : ℝ → ℝ}
    (hg : IsSingularBVPWeight D g) (hw : IsSingularBVP g σ w) :
    ∀ β ∈ Icc 0 2, -σ * β ≤ w β := by
  obtain ⟨hw_cont, hw0, _, hw_neg, hw_deriv⟩ := isSingularBVP_iff.mp hw
  have hmono : MonotoneOn (fun s ↦ w s + σ * s) (Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (hw_cont.add (by fun_prop)) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have hd : HasDerivAt (fun t ↦ w t + σ * t) (-g s / w s) s := by
        have h1 := (hw_deriv s hs).add ((hasDerivAt_id s).const_mul σ)
        refine h1.congr_deriv ?_
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hd : HasDerivAt (fun t ↦ w t + σ * t) (-g s / w s) s := by
        have h1 := (hw_deriv s hs).add ((hasDerivAt_id s).const_mul σ)
        refine h1.congr_deriv ?_
        ring
      rw [hd.deriv]
      have h1 : 0 < g s / (-w s) := div_pos (hg.pos_on_Ioo hD hs) (neg_pos.mpr (hw_neg s hs))
      have h2 : -g s / w s = g s / (-w s) := by rw [neg_div, div_neg]
      linarith
  intro β hβ
  have hle := hmono ⟨le_rfl, by norm_num⟩ hβ hβ.1
  dsimp only at hle
  rw [hw0] at hle
  linarith

/-- Positive lower bound on admissible parameters: every `σ` admitting a solution to the auxiliary
singular BVP satisfies `√(D * exp D / 6) ≤ σ`. -/
theorem singularBVP_threshold_pos_lower_bound {D σ : ℝ} (hD : 0 < D) {g w : ℝ → ℝ}
    (hg : IsSingularBVPWeight D g) (hw : IsSingularBVP g σ w) :
    Real.sqrt (D * Real.exp D / 6) ≤ σ := by
  obtain ⟨_, hg_sq, _, _⟩ := isSingularBVPWeight_iff.mp hg
  obtain ⟨hw_cont, hw0, hw2, hw_neg, hw_deriv⟩ := isSingularBVP_iff.mp hw
  have hσ_pos : 0 < σ := by
    by_contra! hle
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope w (fun s ↦ -σ - g s / w s)
      (by norm_num : (0 : ℝ) < 2) hw_cont hw_deriv
    rw [hw0, hw2, sub_zero, zero_div] at hslope
    have hpos : 0 < g ξ / (-w ξ) := div_pos (hg.pos_on_Ioo hD hξ) (neg_pos.mpr (hw_neg ξ hξ))
    have hrew : -σ - g ξ / w ξ = -σ + g ξ / (-w ξ) := by rw [div_neg]; ring
    linarith
  have hlin := singularBVP_ge_neg_mul hD hg hw
  have hd_half_sq : ∀ s ∈ Ioo 0 2, HasDerivAt (fun t ↦ w t ^ 2 / 2) (w s * (-σ - g s / w s)) s := by
    intro s hs
    refine (((hw_deriv s hs).pow 2).div_const 2).congr_deriv ?_
    ring
  let F₁ : ℝ → ℝ := fun s ↦ w s ^ 2 / 2 - σ ^ 2 * s ^ 2 / 2 + D * Real.exp D * s ^ 3 / 3
  have hF₁_anti : AntitoneOn F₁ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact (((hw_cont.mono fun _ (hs : _ ∈ Icc 0 1) ↦
        ⟨hs.1, hs.2.trans (by norm_num)⟩).pow 2).div_const 2).sub (by fun_prop) |>.add (by fun_prop)
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨hs.1, hs.2.trans (by norm_num)⟩
      have hd2 : HasDerivAt (fun t ↦ σ ^ 2 * t ^ 2 / 2) (σ ^ 2 * s) s :=
        (((hasDerivAt_pow 2 s).const_mul (σ ^ 2)).div_const 2).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun t ↦ D * Real.exp D * t ^ 3 / 3) (D * Real.exp D * s ^ 2) s :=
        (((hasDerivAt_pow 3 s).const_mul (D * Real.exp D)).div_const 3).congr_deriv (by ring)
      have hdF₁ : HasDerivAt F₁ (w s * (-σ - g s / w s) - σ ^ 2 * s + D * Real.exp D * s ^ 2) s :=
        ((hd_half_sq s hs_Ioo).sub hd2).add hd3
      exact hdF₁.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨hs.1, hs.2.trans (by norm_num)⟩
      have hd2 : HasDerivAt (fun t ↦ σ ^ 2 * t ^ 2 / 2) (σ ^ 2 * s) s :=
        (((hasDerivAt_pow 2 s).const_mul (σ ^ 2)).div_const 2).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun t ↦ D * Real.exp D * t ^ 3 / 3) (D * Real.exp D * s ^ 2) s :=
        (((hasDerivAt_pow 3 s).const_mul (D * Real.exp D)).div_const 3).congr_deriv (by ring)
      have hdF₁ : HasDerivAt F₁ (w s * (-σ - g s / w s) - σ ^ 2 * s + D * Real.exp D * s ^ 2) s :=
        ((hd_half_sq s hs_Ioo).sub hd2).add hd3
      rw [hdF₁.deriv]
      have hws_ne : w s ≠ 0 := (hw_neg s hs_Ioo).ne
      have hgs : g s = D * Real.exp D * s ^ 2 := hg_sq s (Ioo_subset_Icc_self hs)
      have hsimp : w s * (-σ - g s / w s) - σ ^ 2 * s + D * Real.exp D * s ^ 2 =
          -σ * (w s + σ * s) := by
        rw [hgs]
        field_simp [hws_ne]
        ring
      rw [hsimp]
      have hge := hlin s (Ioo_subset_Icc_self hs_Ioo)
      nlinarith
  let F₂ : ℝ → ℝ := fun s ↦ w s ^ 2 / 2 - σ ^ 2 * s ^ 2 / 2
  have hF₂_anti : AntitoneOn F₂ (Icc 1 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 2) ?_ ?_ ?_
    · exact (((hw_cont.mono fun _ (hs : _ ∈ Icc 1 2) ↦
        ⟨zero_le_one.trans hs.1, hs.2⟩).pow 2).div_const 2).sub (by fun_prop)
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨zero_lt_one.trans hs.1, hs.2⟩
      have hd2 : HasDerivAt (fun t ↦ σ ^ 2 * t ^ 2 / 2) (σ ^ 2 * s) s :=
        (((hasDerivAt_pow 2 s).const_mul (σ ^ 2)).div_const 2).congr_deriv (by ring)
      have hdF₂ : HasDerivAt F₂ (w s * (-σ - g s / w s) - σ ^ 2 * s) s :=
        (hd_half_sq s hs_Ioo).sub hd2
      exact hdF₂.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨zero_lt_one.trans hs.1, hs.2⟩
      have hd2 : HasDerivAt (fun t ↦ σ ^ 2 * t ^ 2 / 2) (σ ^ 2 * s) s :=
        (((hasDerivAt_pow 2 s).const_mul (σ ^ 2)).div_const 2).congr_deriv (by ring)
      have hdF₂ : HasDerivAt F₂ (w s * (-σ - g s / w s) - σ ^ 2 * s) s :=
        (hd_half_sq s hs_Ioo).sub hd2
      rw [hdF₂.deriv]
      have hws_ne : w s ≠ 0 := (hw_neg s hs_Ioo).ne
      have hsimp : w s * (-σ - g s / w s) - σ ^ 2 * s = -σ * (w s + σ * s) - g s := by
        field_simp [hws_ne]
        ring
      rw [hsimp]
      have hge := hlin s (Ioo_subset_Icc_self hs_Ioo)
      have hgs_pos : 0 < g s := hg.pos_on_Ioo hD hs_Ioo
      nlinarith
  have h1 := hF₁_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h2 := hF₂_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 : ℝ) ≤ 2)
  dsimp [F₁, F₂] at h1 h2
  rw [hw0] at h1
  rw [hw2] at h2
  have hsq : D * Real.exp D / 6 ≤ σ ^ 2 := by linarith
  exact Real.sqrt_le_iff.mpr ⟨hσ_pos.le, hsq⟩

/-- Upward closure of the admissible parameter set: if `σ₁ < σ₂` and `σ₁` admits a solution,
then so does `σ₂`. -/
private theorem exists_singularBVP_of_lt {D σ₁ σ₂ : ℝ} (hD : 0 < D) (hσ : σ₁ < σ₂)
    {g w₁ : ℝ → ℝ} (hg : IsSingularBVPWeight D g) (hw₁ : IsSingularBVP g σ₁ w₁) :
    ∃ w₂ : ℝ → ℝ, IsSingularBVP g σ₂ w₂ := by
  obtain ⟨hw₁_cont, _, hw₁2, hw₁_neg, hw₁_deriv⟩ := isSingularBVP_iff.mp hw₁
  have hσ₁_pos : 0 < σ₁ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity))
      (singularBVP_threshold_pos_lower_bound hD hg hw₁)
  have hσ₂_pos : 0 < σ₂ := hσ₁_pos.trans hσ
  have hlin := singularBVP_ge_neg_mul hD hg hw₁
  set C : ℝ := 4 * σ₂ / (σ₂ - σ₁)
  have hC_gt : 1 < C := by
    dsimp [C]
    rw [one_lt_div (sub_pos.mpr hσ)]
    linarith
  refine exists_singularBVP_of_perturbed_lower hD hσ₂_pos zero_lt_one le_rfl hg
    (K := σ₁) (C := C) fun ε hε w hw β hβ ↦ ?_
  let v : ℝ → ℝ := fun s ↦ w₁ s - C * ε
  have hlt : ∀ s ∈ Ioc 0 2, v s < w s := by
    refine lt_of_deriv_crossing_right hw.1 (hw₁_cont.sub continuousOn_const)
      (fun s hs ↦ (hw.2.2.2.2 s hs).differentiableAt)
      (fun s hs ↦ ((hw₁_deriv s hs).sub_const (C * ε)).differentiableAt)
      (by rw [hw.2.1]; dsimp [v]; rw [hw₁2]; nlinarith [hε.1]) ?_
    intro s hs heq
    rw [(hw.2.2.2.2 s hs).deriv, ((hw₁_deriv s hs).sub_const (C * ε)).deriv, heq]
    have hw₁_neg_s : w₁ s < 0 := hw₁_neg s hs
    have hCε_pos : 0 < C * ε := mul_pos (zero_lt_one.trans hC_gt) hε.1
    have hneg_v : -v s = -w₁ s + C * ε := by dsimp [v]; ring
    have hv_neg : v s < 0 := by linarith
    have hg_pos : 0 < g s := hg.pos_on_Ioo hD hs
    have h1 : g s / (-v s) ≤ g s / (-w₁ s) :=
      div_le_div_of_nonneg_left hg_pos.le (neg_pos.mpr hw₁_neg_s) (by linarith)
    have h2 : (2 * σ₂ * ε) / (-v s) < (σ₂ - σ₁) / 2 := by
      have h2a : (2 * σ₂ * ε) / (-v s) < (2 * σ₂ * ε) / (C * ε) :=
        div_lt_div_of_pos_left (mul_pos (mul_pos zero_lt_two hσ₂_pos) hε.1) hCε_pos (by linarith)
      have h2b : (2 * σ₂ * ε) / (C * ε) = (σ₂ - σ₁) / 2 := by
        dsimp [C]
        field_simp [hε.1.ne', (sub_pos.mpr hσ).ne', hσ₂_pos.ne']
        ring
      linarith
    have hrew1 : -σ₂ - (g s + 2 * σ₂ * ε) / v s =
        -σ₂ + g s / (-v s) + (2 * σ₂ * ε) / (-v s) := by
      field_simp [hv_neg.ne]
      ring
    have hrew2 : -σ₁ - g s / w₁ s = -σ₁ + g s / (-w₁ s) := by
      rw [div_neg]; ring
    linarith
  have hv_lt := hlt β ⟨hβ.1, hβ.2.le⟩
  have hlo := hlin β (Ioo_subset_Icc_self hβ)
  dsimp [v] at hv_lt
  linarith

/-- Linear backward comparison on `[β₀, a]` between a perturbed solution `w` (parameter `σ₁ < σ*`)
and `w_star` (parameter `σ*`). -/
private theorem perturbedBVP_linear_compare_Icc {D σ₁ σ_star β₀ a η m₀ ε : ℝ}
    (hD : 0 < D) (hσ₁_pos : 0 < σ₁) (hσ₁_lt : σ₁ < σ_star) (hβ₀_pos : 0 < β₀)
    (hβ₀_lt_a : β₀ < a) (ha_lt2 : a < 2) (hη_pos : 0 < η) (hm₀_pos : 0 < m₀) (hε_pos : 0 < ε)
    {g w w_star : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    (hw_star : IsSingularBVP g σ_star w_star) (hw : IsPerturbedBVP D g σ₁ ε w)
    (hwa_gt : -(η / 4) < w a) (hw_neg_ab : ∀ s ∈ Icc β₀ a, w s ≤ -m₀) :
    w_star β₀ - η / 4 - ((σ_star - σ₁) + 2 * σ_star * ε / m₀) * (a - β₀) ≤ w β₀ := by
  obtain ⟨hw_star_cont, _, _, hw_star_neg, hw_star_deriv⟩ := isSingularBVP_iff.mp hw_star
  have hσ_star_pos : 0 < σ_star := hσ₁_pos.trans hσ₁_lt
  set K₀ : ℝ := (σ_star - σ₁) + 2 * σ_star * ε / m₀
  have hK₀_pos : 0 < K₀ :=
    add_pos (sub_pos.mpr hσ₁_lt)
      (div_pos (mul_pos (mul_pos zero_lt_two hσ_star_pos) hε_pos) hm₀_pos)
  let v : ℝ → ℝ := fun s ↦ w_star s - η / 4 - K₀ * (a - s)
  have hsub_β₀a : Icc β₀ a ⊆ Icc 0 2 := fun s hs ↦
    ⟨hβ₀_pos.le.trans hs.1, hs.2.trans ha_lt2.le⟩
  have hv_deriv : ∀ s ∈ Ioo β₀ a, HasDerivAt v (-σ_star - g s / w_star s + K₀) s := by
    intro s hs
    have hs_Ioo : s ∈ Ioo 0 2 := ⟨hβ₀_pos.trans hs.1, hs.2.trans ha_lt2⟩
    have h1 : HasDerivAt (fun t ↦ w_star t - η / 4) (-σ_star - g s / w_star s) s :=
      (hw_star_deriv s hs_Ioo).sub_const (η / 4)
    have h2 : HasDerivAt (fun t ↦ K₀ * (a - t)) (-K₀) s :=
      (((hasDerivAt_id s).const_sub a).const_mul K₀).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hv_lt : ∀ s ∈ Ioc β₀ a, v s < w s := by
    refine lt_of_deriv_crossing_right (hw.1.mono hsub_β₀a)
      (((hw_star_cont.mono hsub_β₀a).sub continuousOn_const).sub (by fun_prop))
      (fun s hs ↦ (hw.2.2.2.2 s ⟨hβ₀_pos.trans hs.1, hs.2.trans ha_lt2⟩).differentiableAt)
      (fun s hs ↦ (hv_deriv s hs).differentiableAt) ?_ ?_
    · dsimp [v]
      have hwa_star_neg : w_star a < 0 := hw_star_neg a ⟨hβ₀_pos.trans hβ₀_lt_a, ha_lt2⟩
      linarith
    · intro s hs heq
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨hβ₀_pos.trans hs.1, hs.2.trans ha_lt2⟩
      rw [(hw.2.2.2.2 s hs_Ioo).deriv, (hv_deriv s hs).deriv]
      have hw_lt_ws : w s < w_star s := by
        rw [heq]; dsimp [v]; nlinarith [hs.2]
      have hws_neg : w_star s < 0 := hw_star_neg s hs_Ioo
      have hw_neg_s : w s < 0 := hw_lt_ws.trans hws_neg
      have hg_pos : 0 < g s := hg.pos_on_Ioo hD hs_Ioo
      have h1 : g s / (-w s) < g s / (-w_star s) :=
        div_lt_div_of_pos_left hg_pos (neg_pos.mpr hws_neg) (neg_lt_neg hw_lt_ws)
      have hm_s : m₀ ≤ -w s := by linarith [hw_neg_ab s (Ioo_subset_Icc_self hs)]
      have h2 : (2 * σ₁ * ε) / (-w s) ≤ 2 * σ_star * ε / m₀ :=
        div_le_div₀ (by nlinarith [hσ_star_pos, hε_pos]) (by nlinarith [hε_pos]) hm₀_pos hm_s
      have hrew1 : -σ₁ - (g s + 2 * σ₁ * ε) / w s =
          -σ₁ + g s / (-w s) + (2 * σ₁ * ε) / (-w s) := by
        field_simp [hw_neg_s.ne]
        ring
      have hrew2 : -σ_star - g s / w_star s = -σ_star + g s / (-w_star s) := by
        rw [div_neg]; ring
      dsimp [K₀]
      linarith
  have hcv : ContinuousWithinAt v (Icc β₀ a) β₀ :=
    (((hw_star_cont.mono hsub_β₀a).sub continuousOn_const).sub (by fun_prop))
      β₀ (left_mem_Icc.mpr hβ₀_lt_a.le)
  have hcw : ContinuousWithinAt w (Icc β₀ a) β₀ :=
    (hw.1.mono hsub_β₀a) β₀ (left_mem_Icc.mpr hβ₀_lt_a.le)
  have htend_v : Tendsto v (𝓝[Ioo β₀ a] β₀) (𝓝 (v β₀)) :=
    hcv.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have htend_w : Tendsto w (𝓝[Ioo β₀ a] β₀) (𝓝 (w β₀)) :=
    hcw.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  rw [nhdsWithin_Ioo_eq_nhdsGT hβ₀_lt_a] at htend_v htend_w
  refine le_of_tendsto_of_tendsto htend_v htend_w ?_
  filter_upwards [Ioo_mem_nhdsGT hβ₀_lt_a] with s hs
  exact (hv_lt s ⟨hs.1, hs.2.le⟩).le

/-- Strict linear lower barrier `-(σ₁ / 2) * s - 8 * ε < w s` on `(0, β₀]` for perturbed solutions
whenever `β₀` is sufficiently small and the barrier holds strictly at `β₀`. -/
private theorem perturbedBVP_origin_barrier {D σ₁ σ_star β₀ ε : ℝ}
    (hD : 0 < D) (hσ_star_pos : 0 < σ_star) (hσ₁_gt : σ_star / 2 < σ₁)
    (hβ₀_lt1 : β₀ < 1) (hβ₀_lt_bd : β₀ < σ_star ^ 2 / (32 * D * Real.exp D))
    (hε_pos : 0 < ε) {g w : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    (hw : IsPerturbedBVP D g σ₁ ε w) (hψ_lt_β₀ : -(σ₁ / 2) * β₀ - 8 * ε < w β₀) :
    ∀ s ∈ Ioc 0 β₀, -(σ₁ / 2) * s - 8 * ε < w s := by
  obtain ⟨_, hg_sq, _, _⟩ := isSingularBVPWeight_iff.mp hg
  have hDeD : 0 < D * Real.exp D := mul_pos hD (Real.exp_pos D)
  have hσ₁_pos : 0 < σ₁ := (half_pos hσ_star_pos).trans hσ₁_gt
  let ψ : ℝ → ℝ := fun s ↦ -(σ₁ / 2) * s - 8 * ε
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (-(σ₁ / 2)) s := fun s ↦
    (((hasDerivAt_id s).const_mul (-(σ₁ / 2))).sub_const (8 * ε)).congr_deriv (by ring)
  have hsub_0β₀ : Icc 0 β₀ ⊆ Icc 0 2 := fun s hs ↦
    ⟨hs.1, hs.2.trans (hβ₀_lt1.le.trans (by norm_num))⟩
  refine lt_of_deriv_crossing_right (hw.1.mono hsub_0β₀) (by fun_prop)
    (fun s hs ↦ (hw.2.2.2.2 s ⟨hs.1, hs.2.trans (hβ₀_lt1.trans (by norm_num))⟩).differentiableAt)
    (fun s _ ↦ (hψ_deriv s).differentiableAt) hψ_lt_β₀ ?_
  intro s hs heq
  have hs_Ioo : s ∈ Ioo 0 2 := ⟨hs.1, hs.2.trans (hβ₀_lt1.trans (by norm_num))⟩
  rw [(hw.2.2.2.2 s hs_Ioo).deriv, (hψ_deriv s).deriv, heq]
  have hneg_ψ : -ψ s = (σ₁ / 2) * s + 8 * ε := by dsimp [ψ]; ring
  have hψ_neg : ψ s < 0 := by nlinarith [hs.1, hε_pos]
  have hgs : g s = D * Real.exp D * s ^ 2 :=
    hg_sq s ⟨hs.1.le, hs.2.le.trans hβ₀_lt1.le⟩
  have h1 : g s / (-ψ s) < σ₁ / 4 := by
    have h1a : g s / (-ψ s) ≤ (D * Real.exp D * s ^ 2) / ((σ₁ / 2) * s) := by
      rw [hgs]
      exact div_le_div_of_nonneg_left (mul_nonneg hDeD.le (sq_nonneg s))
        (mul_pos (half_pos hσ₁_pos) hs.1) (by linarith [hε_pos])
    have h1b : (D * Real.exp D * s ^ 2) / ((σ₁ / 2) * s) = (2 * D * Real.exp D / σ₁) * s := by
      field_simp [hs.1.ne', hσ₁_pos.ne']
    have h1c : 2 * D * Real.exp D / σ₁ < 4 * D * Real.exp D / σ_star := by
      rw [div_lt_div_iff₀ hσ₁_pos hσ_star_pos]
      nlinarith
    have h1d : (4 * D * Real.exp D / σ_star) * s < σ_star / 8 := by
      have hs_bd : s < σ_star ^ 2 / (32 * D * Real.exp D) := hs.2.trans hβ₀_lt_bd
      calc (4 * D * Real.exp D / σ_star) * s
          < (4 * D * Real.exp D / σ_star) * (σ_star ^ 2 / (32 * D * Real.exp D)) := by gcongr
        _ = σ_star / 8 := by field_simp [hσ_star_pos.ne', hDeD.ne']; ring
    have h1e : (2 * D * Real.exp D / σ₁) * s < (4 * D * Real.exp D / σ_star) * s :=
      mul_lt_mul_of_pos_right h1c hs.1
    linarith
  have h2 : (2 * σ₁ * ε) / (-ψ s) < σ₁ / 4 := by
    have h2a : (2 * σ₁ * ε) / (-ψ s) < (2 * σ₁ * ε) / (8 * ε) :=
      div_lt_div_of_pos_left (mul_pos (mul_pos zero_lt_two hσ₁_pos) hε_pos)
        (mul_pos (by norm_num) hε_pos) (by linarith [mul_pos (half_pos hσ₁_pos) hs.1])
    have h2b : (2 * σ₁ * ε) / (8 * ε) = σ₁ / 4 := by
      field_simp [hε_pos.ne']; ring
    linarith
  have hrew : -σ₁ - (g s + 2 * σ₁ * ε) / ψ s =
      -σ₁ + g s / (-ψ s) + (2 * σ₁ * ε) / (-ψ s) := by
    field_simp [hψ_neg.ne]; ring
  linarith

/-- If `w_star` solves the singular BVP at `σ_star > 0` with `w_star β / β → 0` as `β → 0⁺`, then
some strictly smaller parameter `σ₁ < σ_star` also admits a solution. -/
private theorem exists_singularBVP_lt_of_tendsto_zero {D σ_star : ℝ} (hD : 0 < D)
    (hσ_star_pos : 0 < σ_star) {g w_star : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    (hw_star : IsSingularBVP g σ_star w_star)
    (h0 : Tendsto (fun β ↦ w_star β / β) (𝓝[>] 0) (𝓝 0)) :
    ∃ σ₁ < σ_star, ∃ w₁ : ℝ → ℝ, IsSingularBVP g σ₁ w₁ := by
  have hDeD : 0 < D * Real.exp D := mul_pos hD (Real.exp_pos D)
  set b_lim : ℝ := min 1 (σ_star ^ 2 / (32 * D * Real.exp D))
  have hb_lim_pos : 0 < b_lim := lt_min zero_lt_one (by positivity)
  have hev_small : ∀ᶠ β in 𝓝[>] (0 : ℝ), -(σ_star / 8) < w_star β / β :=
    h0 (Ioi_mem_nhds (by linarith))
  obtain ⟨β₀, hβ₀_gt, hβ₀_mem⟩ := (hev_small.and (Ioo_mem_nhdsGT hb_lim_pos)).exists
  have hβ₀_pos : 0 < β₀ := hβ₀_mem.1
  have hβ₀_lt1 : β₀ < 1 := hβ₀_mem.2.trans_le (min_le_left _ _)
  have hβ₀_lt_bd : β₀ < σ_star ^ 2 / (32 * D * Real.exp D) :=
    hβ₀_mem.2.trans_le (min_le_right _ _)
  have hw_star_β₀ : -(σ_star / 8) * β₀ < w_star β₀ := by
    rwa [lt_div_iff₀ hβ₀_pos] at hβ₀_gt
  set η : ℝ := (σ_star / 8) * β₀
  have hη_pos : 0 < η := by positivity
  obtain ⟨a₁, ha₁, ha₁_bd⟩ :=
    uniform_tendsto_two (half_pos hσ_star_pos) (by positivity : 0 < η / 4) hg
  set a : ℝ := (a₁ + 2) / 2
  have ha₁_lt_a : a₁ < a := by dsimp [a]; linarith [ha₁.2]
  have ha_lt2 : a < 2 := by dsimp [a]; linarith [ha₁.2]
  have hβ₀_lt_a : β₀ < a := hβ₀_lt1.trans (ha₁.1.trans ha₁_lt_a)
  have hab_pos : 0 < a - β₀ := sub_pos.mpr hβ₀_lt_a
  obtain ⟨m₀, hm₀_pos, hm₀_bd⟩ := uniform_neg_on_Icc hD hβ₀_pos hβ₀_lt_a.le ha_lt2
    (half_pos hσ_star_pos) (by linarith : σ_star / 2 ≤ σ_star) hg
  set σ₁ : ℝ := max (3 * σ_star / 4) (σ_star - η / (8 * (a - β₀)))
  have hσ₁_gt_half : σ_star / 2 < σ₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hσ₁_lt : σ₁ < σ_star :=
    max_lt (by linarith) (by linarith [div_pos hη_pos (by linarith : 0 < 8 * (a - β₀))])
  have hσ₁_pos : 0 < σ₁ := (half_pos hσ_star_pos).trans hσ₁_gt_half
  have hσ₁_gap : (σ_star - σ₁) * (a - β₀) < η / 4 := by
    have h1 : σ_star - η / (8 * (a - β₀)) ≤ σ₁ := le_max_right _ _
    have h2 : σ_star - σ₁ ≤ η / (8 * (a - β₀)) := by linarith
    have h3 : (σ_star - σ₁) * (a - β₀) ≤ η / 8 := by
      calc (σ_star - σ₁) * (a - β₀) ≤ η / (8 * (a - β₀)) * (a - β₀) :=
            mul_le_mul_of_nonneg_right h2 hab_pos.le
        _ = η / 8 := by field_simp [hab_pos.ne']
    linarith
  set ε₀ : ℝ := min 1 (min (η / 32) (η * m₀ / (16 * σ_star * (a - β₀))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min zero_lt_one (lt_min (by positivity) (div_pos (mul_pos hη_pos hm₀_pos)
      (by nlinarith [hab_pos])))
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  set M_bd : ℝ := 2 * (D * Real.exp D + 2 * σ₁) / σ₁ + 1
  have hM_pos : 0 < M_bd := by positivity
  set K : ℝ := max (σ₁ / 2) (M_bd / β₀)
  refine ⟨σ₁, hσ₁_lt, exists_singularBVP_of_perturbed_lower hD hσ₁_pos hε₀_pos hε₀_le1 hg
    (K := K) (C := 8) fun ε hε w hw β hβ ↦ ?_⟩
  have hε_lt_eta : ε < (η / 4) / 4 :=
    lt_of_le_of_lt (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
  have hε_gap : (2 * σ_star * ε / m₀) * (a - β₀) < η / 4 := by
    have h1 : ε ≤ η * m₀ / (16 * σ_star * (a - β₀)) :=
      hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (2 * σ_star * ε / m₀) * (a - β₀) ≤ η / 8 := by
      calc (2 * σ_star * ε / m₀) * (a - β₀)
          ≤ (2 * σ_star * (η * m₀ / (16 * σ_star * (a - β₀))) / m₀) * (a - β₀) := by gcongr
        _ = η / 8 := by field_simp [hm₀_pos.ne', hσ_star_pos.ne', hab_pos.ne']; ring
    linarith
  have hwa_gt : -(η / 4) < w a :=
    ha₁_bd hσ₁_gt_half.le hε.1.le hε_lt_eta hw.1 hw.2.1
      (fun s hs ↦ lt_of_le_of_lt (hw.2.2.1 s (Ioo_subset_Icc_self hs)) (neg_lt_zero.mpr hε.1))
      hw.2.2.2.2 a ⟨ha₁_lt_a, ha_lt2.le⟩
  have hw_neg_ab : ∀ s ∈ Icc β₀ a, w s ≤ -m₀ :=
    hm₀_bd ⟨hσ₁_gt_half.le, hσ₁_lt.le⟩ hε.1.le hw.1
      (fun s hs ↦ lt_of_le_of_lt (hw.2.2.1 s (Ioo_subset_Icc_self hs)) (neg_lt_zero.mpr hε.1))
      hw.2.2.2.2
  have hv_le_β₀ := perturbedBVP_linear_compare_Icc hD hσ₁_pos hσ₁_lt hβ₀_pos hβ₀_lt_a ha_lt2
    hη_pos hm₀_pos hε.1 hg hw_star hw hwa_gt hw_neg_ab
  have hψ_lt_β₀ : -(σ₁ / 2) * β₀ - 8 * ε < w β₀ := by
    have h1 : w_star β₀ - 3 * η / 4 < w β₀ := by nlinarith [hv_le_β₀, hσ₁_gap, hε_gap]
    dsimp [η] at h1
    nlinarith [hε.1, hσ₁_gt_half]
  rcases le_or_gt β β₀ with hβ_le | hβ_gt
  · have hlt := perturbedBVP_origin_barrier hD hσ_star_pos hσ₁_gt_half hβ₀_lt1
      hβ₀_lt_bd hε.1 hg hw hψ_lt_β₀ β ⟨hβ.1, hβ_le⟩
    have hK_ge : σ₁ / 2 ≤ K := le_max_left _ _
    nlinarith [hβ.1]
  · have hw_global : -M_bd < w β := hw.2.2.2.1 β (Ioo_subset_Icc_self hβ)
    have hK_ge : M_bd / β₀ ≤ K := le_max_right _ _
    have h1 : M_bd ≤ K * β := by
      calc M_bd = (M_bd / β₀) * β₀ := (div_mul_cancel₀ M_bd hβ₀_pos.ne').symm
        _ ≤ K * β₀ := mul_le_mul_of_nonneg_right hK_ge hβ₀_pos.le
        _ ≤ K * β := mul_le_mul_of_nonneg_left hβ_gt.le (le_trans (by positivity) hK_ge)
    linarith [hε.1]

/-- Proposition `p:sistw` (`arXiv:2407.10218v1`, Section 4): there exists a unique threshold
`σ* ∈ (0, 2 * √(D * exp D)]` such that the auxiliary singular BVP on `[0, 2]` has a (unique)
solution if and only if `σ ≥ σ*`, with `w_{σ*}(β) / β → -σ*` and `w_σ(β) / β → 0` for `σ > σ*`
as `β → 0⁺`. -/
theorem exists_unique_singularBVP_threshold {D : ℝ} (hD : 0 < D) {g : ℝ → ℝ}
    (hg : IsSingularBVPWeight D g) :
    ∃! σ_star : ℝ,
      0 < σ_star ∧ σ_star ≤ 2 * Real.sqrt (D * Real.exp D) ∧
      (∀ σ : ℝ, (∃ w : ℝ → ℝ, IsSingularBVP g σ w) ↔ σ_star ≤ σ) ∧
      (∀ σ : ℝ, ∀ w₁ w₂ : ℝ → ℝ, IsSingularBVP g σ w₁ → IsSingularBVP g σ w₂ →
        EqOn w₁ w₂ (Icc 0 2)) ∧
      (∀ w : ℝ → ℝ, IsSingularBVP g σ_star w →
        Tendsto (fun β ↦ w β / β) (𝓝[>] 0) (𝓝 (-σ_star))) ∧
      (∀ σ : ℝ, σ_star < σ → ∀ w : ℝ → ℝ, IsSingularBVP g σ w →
        Tendsto (fun β ↦ w β / β) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨_, hg_sq, _, _⟩ := isSingularBVPWeight_iff.mp hg
  let S : Set ℝ := {σ : ℝ | ∃ w : ℝ → ℝ, IsSingularBVP g σ w}
  have hS_ne : S.Nonempty :=
    ⟨2 * Real.sqrt (D * Real.exp D) + 1,
      exists_singularBVP_of_gt_two_sqrt hD hg (by linarith)⟩
  have hS_bdd : BddBelow S :=
    ⟨Real.sqrt (D * Real.exp D / 6), fun σ ⟨w, hw⟩ ↦
      singularBVP_threshold_pos_lower_bound hD hg hw⟩
  set σ_star : ℝ := sInf S
  have hσ_star_pos : 0 < σ_star :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity))
      (le_csInf hS_ne fun σ ⟨w, hw⟩ ↦ singularBVP_threshold_pos_lower_bound hD hg hw)
  have hσ_star_le : σ_star ≤ 2 * Real.sqrt (D * Real.exp D) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hS_bdd (exists_singularBVP_of_gt_two_sqrt hD hg (by linarith))
  have hgt_mem : ∀ σ : ℝ, σ_star < σ → σ ∈ S := by
    intro σ hσ
    obtain ⟨σ₁, hσ₁_mem, hσ₁_lt⟩ := exists_lt_of_csInf_lt hS_ne hσ
    obtain ⟨w₁, hw₁⟩ := hσ₁_mem
    exact exists_singularBVP_of_lt hD hσ₁_lt hg hw₁
  have hσ_star_mem : σ_star ∈ S := by
    let σ_n : ℕ → ℝ := fun n ↦ σ_star + 1 / (n + 1 : ℝ)
    have hσ_gt : ∀ n, σ_star < σ_n n := fun n ↦ by
      dsimp [σ_n]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    have hσ_anti : StrictAnti σ_n := by
      intro m n hmn
      dsimp [σ_n]
      have : (1 : ℝ) / (n + 1 : ℝ) < 1 / (m + 1 : ℝ) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
      linarith
    have hσ_lim : Tendsto σ_n atTop (𝓝 σ_star) := by
      simpa [σ_n] using
        (tendsto_const_nhds (x := σ_star)).add tendsto_one_div_add_atTop_nhds_zero_nat
    choose w_n hw_n using fun n ↦ hgt_mem (σ_n n) (hσ_gt n)
    have hanti : ∀ β ∈ Ioo 0 2, Antitone (fun n ↦ w_n n β) := by
      intro β hβ m n hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (isSingularBVP_strict_mono_param hD (hσ_anti hlt) hg (hw_n n) (hw_n m) β hβ).le
    have hσ_le1 : ∀ n, σ_n n ≤ σ_star + 1 := fun n ↦ by
      dsimp [σ_n]
      have : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 :=
        div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hbdd : ∀ β ∈ Ioo 0 2, BddBelow (range (fun n ↦ w_n n β)) := by
      intro β hβ
      refine ⟨-(σ_star + 1) * β, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hlin := singularBVP_ge_neg_mul hD hg (hw_n n) β (Ioo_subset_Icc_self hβ)
      nlinarith [hσ_le1 n, hβ.1]
    classical
    let w_star : ℝ → ℝ := fun β ↦ if β ∈ Ioo 0 2 then ⨅ n, w_n n β else 0
    have hw_lim : ∀ β ∈ Ioo 0 2, Tendsto (fun n ↦ w_n n β) atTop (𝓝 (w_star β)) := by
      intro β hβ
      have hweq : w_star β = ⨅ n, w_n n β := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
      rw [hweq]
      exact tendsto_atTop_ciInf (hanti β hβ) (hbdd β hβ)
    have hw_lower : ∀ β ∈ Ioo 0 2, -(σ_star + 1) * β ≤ w_star β := by
      intro β hβ
      refine ge_of_tendsto (hw_lim β hβ) (Eventually.of_forall fun n ↦ ?_)
      have hlin := singularBVP_ge_neg_mul hD hg (hw_n n) β (Ioo_subset_Icc_self hβ)
      nlinarith [hσ_le1 n, hβ.1]
    refine ⟨w_star, isSingularBVP_of_tendsto hD hσ_star_pos hg hσ_lim tendsto_const_nhds
      (fun _ ↦ le_rfl)
      (fun n ↦ (isSingularBVP_iff.mp (hw_n n)).1)
      (fun n ↦ by simp [(isSingularBVP_iff.mp (hw_n n)).2.2.1])
      (fun n ↦ (isSingularBVP_iff.mp (hw_n n)).2.2.2.1)
      (fun n β hβ ↦ by simpa using (isSingularBVP_iff.mp (hw_n n)).2.2.2.2 β hβ)
      hw_lim (by simp [w_star]) (by simp [w_star]) hw_lower⟩
  have hiff : ∀ σ : ℝ, (∃ w : ℝ → ℝ, IsSingularBVP g σ w) ↔ σ_star ≤ σ := by
    intro σ
    constructor
    · exact fun h ↦ csInf_le hS_bdd h
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hσ_star_mem
      · exact hgt_mem σ hlt
  have hdichot : ∀ {σ : ℝ} {w : ℝ → ℝ}, 0 < σ → IsSingularBVP g σ w →
      Tendsto (fun β ↦ w β / β) (𝓝[>] 0) (𝓝 0) ∨
        Tendsto (fun β ↦ w β / β) (𝓝[>] 0) (𝓝 (-σ)) := by
    intro σ w hσ hw
    obtain ⟨hw_cont, hw0, _, hw_neg, hw_deriv⟩ := isSingularBVP_iff.mp hw
    refine tendsto_div_self_zero_or_neg_of_ode hσ zero_lt_one (mul_pos hD (Real.exp_pos D))
      (hw_cont.mono fun _ hs ↦ ⟨hs.1, hs.2.le.trans (by norm_num)⟩) hw0
      (fun β hβ ↦ hw_neg β ⟨hβ.1, hβ.2.trans (by norm_num)⟩)
      (fun β hβ ↦ hw_deriv β ⟨hβ.1, hβ.2.trans (by norm_num)⟩) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    rw [hg_sq β (Ioo_subset_Icc_self hβ)]
    field_simp [hβ.1.ne']
  have hslope_gt : ∀ σ : ℝ, σ_star < σ → ∀ w : ℝ → ℝ, IsSingularBVP g σ w →
      Tendsto (fun β ↦ w β / β) (𝓝[>] 0) (𝓝 0) := by
    intro σ hσ w hw
    obtain ⟨w_star, hw_star⟩ := hσ_star_mem
    rcases hdichot (hσ_star_pos.trans hσ) hw with h0 | hneg
    · exact h0
    · exfalso
      have hge : -σ_star ≤ -σ := by
        refine ge_of_tendsto hneg ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with β hβ
        have hlt := isSingularBVP_strict_mono_param hD hσ hg hw_star hw β hβ
        have hlin := singularBVP_ge_neg_mul hD hg hw_star β (Ioo_subset_Icc_self hβ)
        rw [le_div_iff₀ hβ.1]
        linarith
      linarith
  have hslope_star : ∀ w : ℝ → ℝ, IsSingularBVP g σ_star w →
      Tendsto (fun β ↦ w β / β) (𝓝[>] 0) (𝓝 (-σ_star)) := by
    intro w_star hw_star
    rcases hdichot hσ_star_pos hw_star with h0 | hneg
    · exfalso
      obtain ⟨σ₁, hσ₁_lt, hw₁⟩ :=
        exists_singularBVP_lt_of_tendsto_zero hD hσ_star_pos hg hw_star h0
      have hσ₁_ge : σ_star ≤ σ₁ := csInf_le hS_bdd hw₁
      linarith
    · exact hneg
  refine ⟨σ_star, ⟨hσ_star_pos, hσ_star_le, hiff,
    fun _ _ _ hw₁ hw₂ β hβ ↦ isSingularBVP_unique hD hg hw₁ hw₂ β hβ,
    hslope_star, hslope_gt⟩, ?_⟩
  intro σ' hσ'
  have h1 : σ' ≤ σ_star := (hσ'.2.2.1 σ_star).mp hσ_star_mem
  have h2 : σ_star ≤ σ' := (hiff σ').mp ((hσ'.2.2.1 σ').mpr le_rfl)
  exact le_antisymm h1 h2

end SingularBVPThreshold

end Papers.arxiv_2407_10218
