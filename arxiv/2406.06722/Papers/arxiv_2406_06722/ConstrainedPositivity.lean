module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.LinearStability
public import Papers.arxiv_2406_06722.MassMonotonicity

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Speed Derivative and Constrained Positivity of the Linearized Operator (Lemma 6)

Formalizes Lemma 6 (`lem-stab-2`, lines 717–776) and the wave-speed derivative equations
(`range-1`, eq. 744; `range-2`, eq. 751) of Spencer Locke and Dmitry E. Pelinovsky, *On smooth
and peaked traveling waves in a local model for shallow water waves* (`arXiv:2406.06722`).

## Main declarations
- `smoothWaveSpeedDeriv`, `smoothWaveSpeedDeriv_def`, `hasDerivAt_smoothWave_speed`,
  `smoothWaveSpeedDeriv_props`: speed derivative $\partial_c \eta$ along `smoothWave c` solving
  $\mathcal{L}(\partial_c \eta) = 2c\eta''$ (`range-1`) and
  $\mathcal{L}(c^{-1}\partial_c \eta - 1) = 1$ (`range-2`).
- `constrained_gram_matrix_identities`, `lemma_6_constrained_trichotomy`,
  `lemma_6_constrained_positivity`, `lemma_6_constrained_positivity_of_smooth`: inverse Gram
  matrix determinant $\det A = -rac{\pi}{2c}\mathcal{M}'(c)$, Sylvester inertia trichotomy
  (`lem-stab-2`), and unconditional coercivity on $\mathcal{X}_c \cap \{\eta'\}^\perp$ via Lemma 7.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lem-stab-2` (lines 717–776), `range-1` (eq. 744), `range-2` (eq. 751):
    `smoothWaveSpeedDeriv`, `smoothWaveSpeedDeriv_props`,
    `constrained_gram_matrix_identities`, `lemma_6_constrained_trichotomy`,
    `lemma_6_constrained_positivity`, `lemma_6_constrained_positivity_of_smooth`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

private lemma cd_step {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := hf.deriv'

private lemma cd_top_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr fun n ↦ cd_step (hf.of_le (by simp))

private lemma diff_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Differentiable ℝ f := hf.differentiable (by simp)

/-! ### Speed Derivative $\partial_c \eta$ and Gram Matrix -/

/-- Speed derivative $\partial_c \eta(u; c)$ along the smooth single-lobe traveling wave family
for $c \in (1, c_*)$, obtained by differentiating $\eta(u; c) =
\sqrt{2\mathcal{E}(c)}\cos(\Theta(u; c))$ with respect to $c$. -/
@[expose] noncomputable def smoothWaveSpeedDeriv (c u : ℝ) : ℝ :=
  let E := smoothWaveEnergy c
  let a := Real.sqrt (2 * E)
  let a' := deriv smoothWaveEnergy c / a
  let θ := smoothAngle c E u
  let f : ℝ → ℝ := fun τ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.cos τ)
  a' * Real.cos θ +
    a * Real.sin θ * (∫ τ in (0 : ℝ)..θ, (c - a' * Real.cos τ) / f τ) / f θ

/-- Definitional unfolding of `smoothWaveSpeedDeriv`. -/
theorem smoothWaveSpeedDeriv_def (c u : ℝ) :
    smoothWaveSpeedDeriv c u =
      let E := smoothWaveEnergy c
      let a := Real.sqrt (2 * E)
      let a' := deriv smoothWaveEnergy c / a
      let θ := smoothAngle c E u
      let f : ℝ → ℝ := fun τ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.cos τ)
      a' * Real.cos θ +
        a * Real.sin θ * (∫ τ in (0 : ℝ)..θ, (c - a' * Real.cos τ) / f τ) / f θ := rfl

private lemma smoothWaveEnergy_local_bounds {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 1 cStar) :
    let a : ℝ → ℝ := fun s ↦ Real.sqrt (2 * smoothWaveEnergy s)
    let a' : ℝ → ℝ := fun s ↦ deriv smoothWaveEnergy s / a s
    (∀ s ∈ Ioo 1 cStar, HasDerivAt a (a' s) s) ∧
    ∃ δ > 0, Icc (c₀ - δ) (c₀ + δ) ⊆ Ioo 1 cStar ∧
      ∃ r_min > 0, ∃ M_a ≥ 0, ∃ M_a' ≥ 0, ∃ M_s ≥ 0,
        ∀ s ∈ Icc (c₀ - δ) (c₀ + δ),
          r_min ≤ s ^ 2 - 2 * a s ∧ a s ≤ M_a ∧ |a' s| ≤ M_a' ∧ |s| ≤ M_s := by
  dsimp only
  set a : ℝ → ℝ := fun s ↦ Real.sqrt (2 * smoothWaveEnergy s)
  set a' : ℝ → ℝ := fun s ↦ deriv smoothWaveEnergy s / a s
  have ha_deriv : ∀ s ∈ Ioo 1 cStar, HasDerivAt a (a' s) s := fun s hs ↦ by
    have hE := smoothWaveEnergy_spec hs
    have hdE := (hasDerivAt_smoothWaveEnergy hs).differentiableAt.hasDerivAt
    have ha_pos : 0 < a s := Real.sqrt_pos.mpr (by linarith [hE.1.1])
    refine ((Real.hasDerivAt_sqrt (by linarith [hE.1.1] : 2 * smoothWaveEnergy s ≠ 0)).comp s
      (hdE.const_mul 2)).congr_deriv ?_
    dsimp [a', a]; field_simp [ha_pos.ne']
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo c₀ hc₀
  set δ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  have hK_sub : Icc (c₀ - δ) (c₀ + δ) ⊆ Ioo 1 cStar := fun s hs ↦ by
    refine hball ?_
    have hδ_lt : δ < δ₁ := half_lt_self hδ₁
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have ha_cont : ContinuousOn a (Icc (c₀ - δ) (c₀ + δ)) :=
    (continuousOn_const.mul (continuousOn_smoothWaveEnergy.mono hK_sub)).sqrt
  have ha'_cont : ContinuousOn a' (Icc (c₀ - δ) (c₀ + δ)) :=
    ((contDiffOn_smoothWaveEnergy.continuousOn_deriv_of_isOpen isOpen_Ioo
      (by norm_num)).mono hK_sub).div ha_cont fun s hs ↦
      (Real.sqrt_pos.mpr (by linarith [(smoothWaveEnergy_spec (hK_sub hs)).1.1])).ne'
  have hne : (Icc (c₀ - δ) (c₀ + δ)).Nonempty := ⟨c₀, by linarith, by linarith⟩
  obtain ⟨s₁, hs₁, hmin_rad⟩ := isCompact_Icc.exists_isMinOn hne
    ((continuousOn_id.pow 2).sub (continuousOn_const.mul ha_cont))
  obtain ⟨s₂, _, hmax_a⟩ := isCompact_Icc.exists_isMaxOn hne ha_cont
  obtain ⟨s₃, _, hmax_a'⟩ := isCompact_Icc.exists_isMaxOn hne ha'_cont.abs
  obtain ⟨s₄, _, hmax_s⟩ := isCompact_Icc.exists_isMaxOn hne continuousOn_id.abs
  have hr_min_pos : 0 < s₁ ^ 2 - 2 * a s₁ := by
    have hs1_mem := hK_sub hs₁
    have := sqrt_two_mul_lt_half_sq (by linarith [hs1_mem.1]) (smoothWaveEnergy_spec hs1_mem).1.2
    dsimp [a]; linarith
  refine ⟨ha_deriv, δ, hδ, hK_sub, s₁ ^ 2 - 2 * a s₁, hr_min_pos,
    a s₂, Real.sqrt_nonneg _, |a' s₃|, abs_nonneg _, |s₄|, abs_nonneg _,
    fun s hs ↦ ⟨hmin_rad hs, hmax_a hs, hmax_a' hs, hmax_s hs⟩⟩

private lemma hasDerivAt_smoothAngleMap_speed {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 1 cStar) (θ : ℝ) :
    let a : ℝ → ℝ := fun s ↦ Real.sqrt (2 * smoothWaveEnergy s)
    let a' : ℝ → ℝ := fun s ↦ deriv smoothWaveEnergy s / a s
    HasDerivAt (fun s ↦ smoothAngleMap s (smoothWaveEnergy s) θ)
      (∫ τ in (0 : ℝ)..θ,
        (c₀ - a' c₀ * Real.cos τ) / Real.sqrt (c₀ ^ 2 - 2 * a c₀ * Real.cos τ)) c₀ := by
  dsimp only
  set a : ℝ → ℝ := fun s ↦ Real.sqrt (2 * smoothWaveEnergy s)
  set a' : ℝ → ℝ := fun s ↦ deriv smoothWaveEnergy s / a s
  obtain ⟨ha_deriv, δ, hδ, hK_sub, r_min, hr_min, _, _, M_a', _, M_s, _, hbnds⟩ :=
    smoothWaveEnergy_local_bounds hc₀
  set U := Ioo (c₀ - δ) (c₀ + δ)
  have hU_mem : U ∈ 𝓝 c₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun s τ ↦ Real.sqrt (s ^ 2 - 2 * a s * Real.cos τ)
  let F' : ℝ → ℝ → ℝ := fun s τ ↦ (s - a' s * Real.cos τ) / F s τ
  have hrad_low : ∀ s ∈ U, ∀ τ : ℝ, r_min ≤ s ^ 2 - 2 * a s * Real.cos τ := fun s hs τ ↦ by
    have h1 := (hbnds s (Ioo_subset_Icc_self hs)).1
    have ha_nn : 0 ≤ a s := Real.sqrt_nonneg _
    nlinarith [Real.cos_le_one τ]
  have hF_pos : ∀ s ∈ U, ∀ τ : ℝ, Real.sqrt r_min ≤ F s τ := fun s hs τ ↦
    Real.sqrt_le_sqrt (hrad_low s hs τ)
  have hF_cont : ∀ s ∈ U, Continuous (F s) := fun s hs ↦
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).sqrt)
  have hF'_cont : ∀ s ∈ U, Continuous (F' s) := fun s hs ↦
    (continuous_const.sub (continuous_const.mul Real.continuous_cos)).div (hF_cont s hs)
      fun τ ↦ lt_of_lt_of_le (Real.sqrt_pos.mpr hr_min) (hF_pos s hs τ) |>.ne'
  have hF_diff : ∀ s ∈ U, ∀ τ : ℝ, HasDerivAt (F · τ) (F' s τ) s := fun s hs τ ↦ by
    have hrad_pos : 0 < s ^ 2 - 2 * a s * Real.cos τ := lt_of_lt_of_le hr_min (hrad_low s hs τ)
    have hd0 : HasDerivAt (fun r ↦ r ^ 2 - 2 * a r * Real.cos τ)
        (2 * s - 2 * a' s * Real.cos τ) s := by
      refine ((hasDerivAt_pow 2 s).sub
        (((ha_deriv s (hK_sub (Ioo_subset_Icc_self hs))).const_mul 2).mul_const
          (Real.cos τ))).congr_deriv ?_
      dsimp [a', a]
      simp only [pow_one]
    refine ((Real.hasDerivAt_sqrt hrad_pos.ne').comp s hd0).congr_deriv ?_
    dsimp [F', F]; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']
  have hF'_bound : ∀ s ∈ U, ∀ τ : ℝ, |F' s τ| ≤ (M_s + M_a') / Real.sqrt r_min := fun s hs τ ↦ by
    have hb := hbnds s (Ioo_subset_Icc_self hs)
    have hnum : |s - a' s * Real.cos τ| ≤ M_s + M_a' := by
      calc |s - a' s * Real.cos τ| ≤ |s| + |a' s * Real.cos τ| := abs_sub _ _
        _ = |s| + |a' s| * |Real.cos τ| := by rw [abs_mul]
        _ ≤ M_s + M_a' * 1 := by
          gcongr
          · exact hb.2.2.2
          · exact hb.2.2.1
          · exact Real.abs_cos_le_one τ
        _ = M_s + M_a' := by ring
    dsimp [F']; rw [abs_div, abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hr_min) (hF_pos s hs τ))]
    exact div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr hr_min) (hF_pos s hs τ)
  have hdom_le : ∀ {p q : ℝ}, p ≤ q →
      HasDerivAt (fun s ↦ ∫ τ in p..q, F s τ) (∫ τ in p..q, F' c₀ τ) c₀ := fun {p q} hpq ↦ by
    have hc₀_U : c₀ ∈ U := ⟨by linarith, by linarith⟩
    simpa only [intervalIntegral.integral_of_le hpq] using
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioc p q)) (s := U)
        (bound := fun _ ↦ (M_s + M_a') / Real.sqrt r_min) hU_mem
        (by filter_upwards [hU_mem] with s hs; exact (hF_cont s hs).aestronglyMeasurable)
        ((hF_cont c₀ hc₀_U).intervalIntegrable p q).1
        (hF'_cont c₀ hc₀_U).aestronglyMeasurable
        (Filter.Eventually.of_forall fun τ s hs ↦ by
          rw [Real.norm_eq_abs]; exact hF'_bound s hs τ)
        (integrableOn_const (C := (M_s + M_a') / Real.sqrt r_min) (hs := measure_Ioc_lt_top.ne))
        (Filter.Eventually.of_forall fun τ s hs ↦ hF_diff s hs τ)).2
  rcases le_total 0 θ with hθ | hθ
  · exact hdom_le hθ
  · have h1 := hdom_le hθ
    have hrew : (fun s ↦ smoothAngleMap s (smoothWaveEnergy s) θ) =
        fun s ↦ -(∫ τ in θ..0, F s τ) := funext fun s ↦ by
      rw [smoothAngleMap_def, intervalIntegral.integral_symm]
    rw [hrew, intervalIntegral.integral_symm]; exact h1.neg

/-- Differentiability in wave speed $c$ of the smooth single-lobe wave profile
$c \mapsto \mathrm{smoothWave}\,c\,u$ for every $c \in (1, c_*)$ and $u \in \mathbb{R}$. -/
theorem hasDerivAt_smoothWave_speed {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo 1 cStar) (u : ℝ) :
    HasDerivAt (fun s ↦ smoothWave s u) (smoothWaveSpeedDeriv c₀ u) c₀ := by
  have hc₀_pos : 0 < c₀ := by linarith [hc₀.1]
  set a : ℝ → ℝ := fun s ↦ Real.sqrt (2 * smoothWaveEnergy s)
  set a' : ℝ → ℝ := fun s ↦ deriv smoothWaveEnergy s / a s
  obtain ⟨ha_deriv, δ, hδ, hK_sub, r_min, hr_min, _, _, _, _, _, _, hbnds⟩ :=
    smoothWaveEnergy_local_bounds hc₀
  set U := Ioo (c₀ - δ) (c₀ + δ)
  have hU_mem : U ∈ 𝓝 c₀ := Ioo_mem_nhds (by linarith) (by linarith)
  set θ₀ := smoothAngle c₀ (smoothWaveEnergy c₀) u
  set θ : ℝ → ℝ := fun s ↦ smoothAngle s (smoothWaveEnergy s) u
  let f : ℝ → ℝ → ℝ := fun s τ ↦ Real.sqrt (s ^ 2 - 2 * a s * Real.cos τ)
  have hf_low : ∀ s ∈ U, ∀ τ : ℝ, Real.sqrt r_min ≤ f s τ := fun s hs τ ↦
    Real.sqrt_le_sqrt (by
      have := (hbnds s (Ioo_subset_Icc_self hs)).1
      have ha_nn : 0 ≤ a s := Real.sqrt_nonneg _; nlinarith [Real.cos_le_one τ])
  have hf_pos : ∀ s ∈ U, ∀ τ : ℝ, 0 < f s τ := fun s hs τ ↦
    lt_of_lt_of_le (Real.sqrt_pos.mpr hr_min) (hf_low s hs τ)
  have hΦ_eq : ∀ s ∈ U, smoothAngleMap s (smoothWaveEnergy s) (θ s) = u := fun s hs ↦ by
    have hs_mem := hK_sub (Ioo_subset_Icc_self hs)
    exact (smoothAngle_props (by linarith [hs_mem.1]) (smoothWaveEnergy_spec hs_mem).1).2.2.2.1 u
  have hc₀_U : c₀ ∈ U := ⟨by linarith, by linarith⟩
  have hΦ₀_eq : smoothAngleMap c₀ (smoothWaveEnergy c₀) θ₀ = u := hΦ_eq c₀ hc₀_U
  have hΦ_s := hasDerivAt_smoothAngleMap_speed hc₀ θ₀
  set Φ_c := ∫ τ in (0 : ℝ)..θ₀, (c₀ - a' c₀ * Real.cos τ) / f c₀ τ
  have hξ_ex : ∀ s ∈ U, ∃ ξ ∈ Icc (min θ₀ (θ s)) (max θ₀ (θ s)),
      smoothAngleMap s (smoothWaveEnergy s) (θ s) -
        smoothAngleMap s (smoothWaveEnergy s) θ₀ = f s ξ * (θ s - θ₀) := fun s hs ↦ by
    have hs_mem := hK_sub (Ioo_subset_Icc_self hs)
    obtain ⟨_, hΦ_der, _, _, _, _, _, _, _, _⟩ :=
      smoothAngle_props (by linarith [hs_mem.1]) (smoothWaveEnergy_spec hs_mem).1
    rcases lt_trichotomy (θ s) θ₀ with hlt | heq | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
        (smoothAngleMap s (smoothWaveEnergy s)) (f s) hlt
        (continuous_iff_continuousAt.mpr fun τ ↦ (hΦ_der τ).continuousAt).continuousOn
        (fun τ _ ↦ hΦ_der τ)
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_eq
      exact ⟨ξ, Ioo_subset_Icc_self hξ, by linarith⟩
    · refine ⟨θ₀, ⟨by simp [heq], by simp [heq]⟩, by simp [heq]⟩
    · rw [min_eq_left hgt.le, max_eq_right hgt.le]
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
        (smoothAngleMap s (smoothWaveEnergy s)) (f s) hgt
        (continuous_iff_continuousAt.mpr fun τ ↦ (hΦ_der τ).continuousAt).continuousOn
        (fun τ _ ↦ hΦ_der τ)
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hξ_eq
      exact ⟨ξ, Ioo_subset_Icc_self hξ, by linarith⟩
  choose ξ hξ_mem hξ_eq using hξ_ex
  have hθ_tendsto : Tendsto θ (𝓝 c₀) (𝓝 θ₀) := by
    rw [Metric.tendsto_nhds]
    have hΦ_cont := (hasDerivAt_smoothAngleMap_speed hc₀ θ₀).continuousAt
    rw [Metric.continuousAt_iff] at hΦ_cont
    intro ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := hΦ_cont (ε * Real.sqrt r_min)
      (mul_pos hε (Real.sqrt_pos.mpr hr_min))
    filter_upwards [hU_mem, Metric.ball_mem_nhds c₀ hδ₂] with s hs hs2
    have hφ_s := h2 hs2
    rw [Real.dist_eq, hΦ₀_eq] at hφ_s
    have heq_s := hξ_eq s hs; rw [hΦ_eq s hs] at heq_s
    have hfs_pos := hf_pos s hs (ξ s hs)
    have habs : |u - smoothAngleMap s (smoothWaveEnergy s) θ₀| = f s (ξ s hs) * |θ s - θ₀| := by
      rw [heq_s, abs_mul, abs_of_pos hfs_pos]
    rw [Real.dist_eq]
    have hmul : Real.sqrt r_min * |θ s - θ₀| ≤ f s (ξ s hs) * |θ s - θ₀| :=
      mul_le_mul_of_nonneg_right (hf_low s hs (ξ s hs)) (abs_nonneg _)
    have hlt : f s (ξ s hs) * |θ s - θ₀| < Real.sqrt r_min * ε := by
      rw [← habs, abs_sub_comm, mul_comm (Real.sqrt r_min) ε]; exact hφ_s
    exact lt_of_mul_lt_mul_left (hmul.trans_lt hlt) (Real.sqrt_nonneg _)
  have hξ_tendsto : Tendsto (fun s ↦ if hs : s ∈ U then ξ s hs else θ₀) (𝓝 c₀) (𝓝 θ₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := θ₀)).min hθ_tendsto)
      (by simpa using (tendsto_const_nhds (x := θ₀)).max hθ_tendsto) ?_ ?_
    · filter_upwards [hU_mem] with s hs; simp only [hs, ↓reduceDIte]; exact (hξ_mem s hs).1
    · filter_upwards [hU_mem] with s hs; simp only [hs, ↓reduceDIte]; exact (hξ_mem s hs).2
  have hf_joint : ContinuousAt (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 - 2 * a p.1 * Real.cos p.2))
      (c₀, θ₀) := by
    have ha_cont : ContinuousAt (fun p : ℝ × ℝ ↦ a p.1) (c₀, θ₀) :=
      ContinuousAt.comp (f := Prod.fst) (g := a) (ha_deriv c₀ hc₀).continuousAt continuousAt_fst
    have hcos_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Real.cos p.2) (c₀, θ₀) :=
      Real.continuous_cos.continuousAt.comp continuousAt_snd
    exact (((continuousAt_fst.pow 2).sub
      ((continuousAt_const (y := (2 : ℝ)).mul ha_cont).mul hcos_cont)).sqrt)
  have hf_ξ_tendsto :
      Tendsto (fun s ↦ f s (if hs : s ∈ U then ξ s hs else θ₀)) (𝓝 c₀) (𝓝 (f c₀ θ₀)) := by
    have hpair : Tendsto (fun s ↦ (s, if hs : s ∈ U then ξ s hs else θ₀))
        (𝓝 c₀) (𝓝 (c₀, θ₀)) := by
      rw [nhds_prod_eq]; exact tendsto_id.prodMk hξ_tendsto
    exact hf_joint.tendsto.comp hpair
  have hθ_deriv : HasDerivAt θ (-Φ_c / f c₀ θ₀) c₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_Φ := hasDerivAt_iff_tendsto_slope.mp hΦ_s
    have hlim_div := (hslope_Φ.neg.div (hf_ξ_tendsto.mono_left nhdsWithin_le_nhds)
      (hf_pos c₀ hc₀_U θ₀).ne')
    refine hlim_div.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hU_mem, self_mem_nhdsWithin] with s hs (hs_ne : s ≠ c₀)
    have hs_sub : s - c₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have heq_s := hξ_eq s hs; rw [hΦ_eq s hs, ← hΦ₀_eq] at heq_s
    simp only [hs, ↓reduceDIte, slope_def_field, Pi.div_apply]
    have hf_ne : f s (ξ s hs) ≠ 0 := (hf_pos s hs (ξ s hs)).ne'
    have hdiff_θ : θ s - θ₀ =
        -(smoothAngleMap s (smoothWaveEnergy s) θ₀ -
          smoothAngleMap c₀ (smoothWaveEnergy c₀) θ₀) / f s (ξ s hs) := by
      rw [eq_div_iff hf_ne]; linarith
    rw [hdiff_θ]; field_simp [hs_sub, hf_ne]
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin θ₀ * (-Φ_c / f c₀ θ₀)) c₀ :=
    (Real.hasDerivAt_cos (θ c₀)).comp c₀ hθ_deriv
  have hwave_deriv : HasDerivAt (fun s ↦ a s * Real.cos (θ s))
      (a' c₀ * Real.cos θ₀ + a c₀ * (-Real.sin θ₀ * (-Φ_c / f c₀ θ₀))) c₀ :=
    (ha_deriv c₀ hc₀).mul hcos
  refine hwave_deriv.congr_deriv ?_
  rw [smoothWaveSpeedDeriv_def]; dsimp only [a, a', θ₀, f, Φ_c]; ring

private lemma periodFunction_smoothWaveEnergy_deriv_zero {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let a := Real.sqrt (2 * smoothWaveEnergy c)
    let a' := deriv smoothWaveEnergy c / a
    let f : ℝ → ℝ := fun τ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.cos τ)
    ∫ τ in (0 : ℝ)..Real.pi, (c - a' * Real.cos τ) / f τ = 0 := by
  dsimp only
  have hconst : (fun s ↦ smoothAngleMap s (smoothWaveEnergy s) Real.pi) =ᶠ[𝓝 c]
      fun _ ↦ Real.pi := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with s hs
    have hspec := smoothWaveEnergy_spec hs
    have hhalf : halfPeriodIntegral (smoothWaveEnergy s) s = Real.pi := by
      have h1 := hspec.2; rw [periodFunction_def] at h1
      split_ifs at h1 with h0
      · exact absurd h0 hspec.1.1.ne'
      · linarith
    have hsp := smoothAngle_props (by linarith [hs.1]) hspec.1
    have hpi := hsp.2.2.2.1 (halfPeriodIntegral (smoothWaveEnergy s) s)
    rw [hsp.2.2.2.2.2.2.1] at hpi
    exact hpi.trans hhalf
  have hd := (hasDerivAt_smoothAngleMap_speed hc Real.pi).congr_of_eventuallyEq hconst.symm
  have hd0 := hd.unique (hasDerivAt_const c Real.pi)
  exact hd0

/-- Regularity, parity, $2\pi$-periodicity, range equations (`range-1`, eq. 744; `range-2`,
eq. 751), and mass-derivative pairing $\langle 1, \partial_c \eta \rangle = \mathcal{M}'(c)$
for `smoothWaveSpeedDeriv c`. -/
theorem smoothWaveSpeedDeriv_props {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    let y := smoothWaveSpeedDeriv c
    Function.Periodic y (2 * Real.pi) ∧ (∀ u, y (-u) = y u) ∧ ContDiff ℝ 2 y ∧
      (∀ u, linOp c η y u = 2 * c * deriv (deriv η) u) ∧
      (∀ u, linOp c η (fun t ↦ c⁻¹ * y t - 1) u = 1) ∧
      l2InnerPer (fun _ ↦ 1) y = deriv waveMass c := by
  dsimp only
  have hc0 : 0 < c := by linarith [hc.1]
  have hspec := smoothWaveEnergy_spec hc
  set E := smoothWaveEnergy c; set a := Real.sqrt (2 * E)
  set a' := deriv smoothWaveEnergy c / a
  set η := smoothWave c; set y := smoothWaveSpeedDeriv c
  have hE_pos : 0 < E := hspec.1.1
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  have ha_lt := sqrt_two_mul_lt_half_sq hc0 hspec.1.2
  have hhalf : halfPeriodIntegral E c = Real.pi := by
    have h1 := hspec.2; rw [periodFunction_def] at h1
    split_ifs at h1 with h0
    · exact absurd h0 hE_pos.ne'
    · linarith
  obtain ⟨hf_pos, hΦ_deriv, _, hΦΘ, _, _, _, hΘ_neg, hΘ_per, hΘ_deriv⟩ :=
    smoothAngle_props hc0 hspec.1
  rw [hhalf] at hΘ_per
  let f : ℝ → ℝ := fun τ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.cos τ)
  let g : ℝ → ℝ := fun τ ↦ (c - a' * Real.cos τ) / f τ
  let P : ℝ → ℝ := fun θ ↦ ∫ τ in (0 : ℝ)..θ, g τ
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).sqrt
      fun τ ↦ by dsimp [a]; nlinarith [Real.cos_le_one τ])
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).div hf_smooth
      fun τ ↦ (hf_pos τ).ne'
  have hP_deriv : ∀ θ : ℝ, HasDerivAt P (g θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hg_smooth.continuous.intervalIntegrable 0 θ)
      hg_smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg_smooth.continuous.continuousAt
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    refine contDiff_infty.mpr fun n ↦ ?_
    induction n with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun θ ↦ (hP_deriv θ).continuousAt)
    | succ n ih =>
      refine (contDiff_succ_iff_deriv (n := n)).mpr
        ⟨fun θ ↦ (hP_deriv θ).differentiableAt,
          fun htop ↦ absurd htop (WithTop.natCast_ne_top n), ?_⟩
      rw [show deriv P = g from funext fun θ ↦ (hP_deriv θ).deriv]
      exact hg_smooth.of_le (by simp)
  have hP_neg : ∀ θ : ℝ, P (-θ) = -P θ := fun θ ↦ by
    have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := θ) (f := g)
    simp only [neg_zero] at hcomp
    have hge : ∀ τ, g (-τ) = g τ := fun τ ↦ by dsimp [g, f]; rw [Real.cos_neg]
    simp_rw [hge] at hcomp
    rw [intervalIntegral.integral_symm 0 (-θ)] at hcomp
    dsimp [P]; linarith
  have hP_per : ∀ θ : ℝ, P (θ + 2 * Real.pi) = P θ := fun θ ↦ by
    dsimp [P]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_smooth.continuous.intervalIntegrable 0 θ)
      (hg_smooth.continuous.intervalIntegrable θ (θ + 2 * Real.pi))]
    have hg_per : Function.Periodic g (2 * Real.pi) := fun τ ↦ by
      dsimp [g, f]; rw [Real.cos_add_two_pi]
    have hshift : ∫ τ in θ..(θ + 2 * Real.pi), g τ = ∫ τ in (-Real.pi)..Real.pi, g τ := by
      have h1 := hg_per.intervalIntegral_add_eq θ (-Real.pi)
      have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [h2] at h1; exact h1
    have hzero : ∫ τ in (-Real.pi)..Real.pi, g τ = 0 := by
      rw [integral_neg_pi_pi_eq_two_mul_of_even hg_smooth.continuous
        (fun τ ↦ by dsimp [g, f]; rw [Real.cos_neg]),
        periodFunction_smoothWaveEnergy_deriv_zero hc, mul_zero]
    rw [hshift, hzero, add_zero]
  have hy_per : Function.Periodic y (2 * Real.pi) := fun u ↦ by
    dsimp [y, smoothWaveSpeedDeriv]
    rw [hΘ_per u, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hPE : ∫ τ in (0 : ℝ)..smoothAngle c E u + 2 * Real.pi,
        (c - deriv smoothWaveEnergy c / Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ) /
          Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ) =
        ∫ τ in (0 : ℝ)..smoothAngle c E u,
          (c - deriv smoothWaveEnergy c / Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ) /
            Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ) :=
      hP_per (smoothAngle c E u)
    rw [hPE]
  have hy_even : ∀ u, y (-u) = y u := fun u ↦ by
    dsimp [y, smoothWaveSpeedDeriv]
    rw [hΘ_neg u, Real.cos_neg, Real.sin_neg]
    have hPE : ∫ τ in (0 : ℝ)..-smoothAngle c E u,
        (c - deriv smoothWaveEnergy c / Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ) /
          Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ) =
        -(∫ τ in (0 : ℝ)..smoothAngle c E u,
          (c - deriv smoothWaveEnergy c / Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ) /
            Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy c) * Real.cos τ)) :=
      hP_neg (smoothAngle c E u)
    rw [hPE]; dsimp [E]; ring
  set Θ := smoothAngle c E
  have hΘ_smooth : ContDiff ℝ (⊤ : ℕ∞) Θ := by
    refine contDiff_infty.mpr fun n ↦ ?_
    induction n with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u ↦ (hΘ_deriv u).continuousAt)
    | succ n ih =>
      refine (contDiff_succ_iff_deriv (n := n)).mpr
        ⟨fun u ↦ (hΘ_deriv u).differentiableAt,
          fun htop ↦ absurd htop (WithTop.natCast_ne_top n), ?_⟩
      rw [show deriv Θ = fun u ↦ (f (Θ u))⁻¹ from
        funext fun u ↦ by rw [(hΘ_deriv u).deriv, one_div]]
      exact ((hf_smooth.of_le (by simp)).comp ih).inv fun u ↦ (hf_pos _).ne'
  let G : ℝ → ℝ := fun θ ↦ a' * Real.cos θ + a * Real.sin θ * P θ / f θ
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
    (contDiff_const.mul Real.contDiff_cos).add
      (((contDiff_const.mul Real.contDiff_sin).mul hP_smooth).div hf_smooth fun θ ↦ (hf_pos θ).ne')
  have hy_eq_G : y = fun u ↦ G (Θ u) := rfl
  have hy_smooth : ContDiff ℝ (⊤ : ℕ∞) y := hG_smooth.comp hΘ_smooth
  -- ODE check: linOp c η y u = 2 * c * deriv (deriv η) u
  have hy_ode : ∀ u, linOp c η y u = 2 * c * deriv (deriv η) u := fun u ↦ by
    have hη_eq : η = fun t ↦ a * Real.cos (Θ t) := rfl
    have hf_sq : ∀ θ, f θ ^ 2 = c ^ 2 - 2 * a * Real.cos θ := fun θ ↦
      Real.sq_sqrt (by nlinarith [Real.cos_le_one θ])
    have hf_d : ∀ θ, HasDerivAt f (a * Real.sin θ / f θ) θ := fun θ ↦ by
      have hr : HasDerivAt (fun τ ↦ c ^ 2 - 2 * a * Real.cos τ) (2 * a * Real.sin θ) θ := by
        convert (hasDerivAt_const θ (c ^ 2)).sub ((Real.hasDerivAt_cos θ).const_mul (2 * a)) using 1
        ring
      refine (hr.sqrt (by nlinarith [Real.cos_le_one θ])).congr_deriv ?_
      dsimp [f]; field_simp [(hf_pos θ).ne']
    have hdη : ∀ t, deriv η t = -a * Real.sin (Θ t) / f (Θ t) := fun t ↦ by
      have hd : HasDerivAt η (a * (-Real.sin (Θ t) * (1 / f (Θ t)))) t := by
        rw [hη_eq]; exact ((Real.hasDerivAt_cos (Θ t)).comp t (hΘ_deriv t)).const_mul a
      rw [hd.deriv]; ring
    have hd2η : deriv (deriv η) u =
        (a ^ 2 * Real.sin (Θ u) ^ 2 - a * Real.cos (Θ u) * f (Θ u) ^ 2) / f (Θ u) ^ 4 := by
      rw [show deriv η = fun t ↦ -a * Real.sin (Θ t) / f (Θ t) from funext hdη]
      have hnum : HasDerivAt (fun t ↦ -a * Real.sin (Θ t))
          (-a * Real.cos (Θ u) * (1 / f (Θ u))) u :=
        (((Real.hasDerivAt_sin (Θ u)).comp u (hΘ_deriv u)).const_mul (-a)).congr_deriv (by ring)
      have hden : HasDerivAt (fun t ↦ f (Θ t)) (a * Real.sin (Θ u) / f (Θ u) * (1 / f (Θ u))) u :=
        (hf_d (Θ u)).comp u (hΘ_deriv u)
      have hquot := (hnum.div hden (hf_pos (Θ u)).ne').deriv
      exact hquot.trans (by field_simp [(hf_pos (Θ u)).ne']; ring)
    let H : ℝ → ℝ := fun θ ↦
      -a' * f θ * Real.sin θ + a * Real.sin θ * (c - a' * Real.cos θ) / f θ +
        (a * Real.cos θ - a ^ 2 * Real.sin θ ^ 2 / f θ ^ 2) * P θ
    have hH_eq : ∀ t, (c ^ 2 - 2 * η t) * deriv y t = H (Θ t) := fun t ↦ by
      set θ := Θ t
      have hp_eq : c ^ 2 - 2 * η t = f θ ^ 2 := by
        rw [hf_sq θ]; change c ^ 2 - 2 * (a * Real.cos θ) = c ^ 2 - 2 * a * Real.cos θ; ring
      have hG_d : HasDerivAt G
          (-a' * Real.sin θ +
            ((a * Real.cos θ * P θ + a * Real.sin θ * g θ) * f θ -
              a * Real.sin θ * P θ * (a * Real.sin θ / f θ)) / f θ ^ 2) θ := by
        have h1 := (Real.hasDerivAt_cos θ).const_mul a'
        have h2 := (((Real.hasDerivAt_sin θ).const_mul a).mul (hP_deriv θ)).div
          (hf_d θ) (hf_pos θ).ne'
        exact (h1.add h2).congr_deriv (by simp only [Pi.mul_apply]; ring)
      have hy_d : deriv y t =
          (-a' * Real.sin θ +
            ((a * Real.cos θ * P θ + a * Real.sin θ * g θ) * f θ -
              a * Real.sin θ * P θ * (a * Real.sin θ / f θ)) / f θ ^ 2) * (1 / f θ) := by
        rw [hy_eq_G]; exact (hG_d.comp t (hΘ_deriv t)).deriv
      rw [hp_eq, hy_d]; dsimp [H, g]
      have hf_ne : f θ ≠ 0 := (hf_pos θ).ne'
      field_simp [hf_ne]; ring
    have hH_d : ∀ θ, HasDerivAt H
        (-(f θ * (G θ - 2 * ((a ^ 2 * Real.sin θ ^ 2 - a * Real.cos θ * f θ ^ 2) /
          f θ ^ 4) * G θ +
          2 * c * ((a ^ 2 * Real.sin θ ^ 2 - a * Real.cos θ * f θ ^ 2) / f θ ^ 4)))) θ := fun θ ↦ by
      have hf2_d : HasDerivAt (fun τ ↦ f τ ^ 2) (2 * a * Real.sin θ) θ := by
        convert (hasDerivAt_const θ (c ^ 2)).sub ((Real.hasDerivAt_cos θ).const_mul (2 * a)) using 1
        · ext τ; exact hf_sq τ
        · ring
      have hd_t1 : HasDerivAt (fun τ ↦ -a' * f τ * Real.sin τ)
          (-a' * (a * Real.sin θ / f θ) * Real.sin θ + -a' * f θ * Real.cos θ) θ :=
        (((hf_d θ).const_mul (-a')).mul (Real.hasDerivAt_sin θ))
      have hd_t2 : HasDerivAt (fun τ ↦ a * Real.sin τ * (c - a' * Real.cos τ) / f τ)
          (((a * Real.cos θ * (c - a' * Real.cos θ) + a * Real.sin θ * (a' * Real.sin θ)) * f θ -
            a * Real.sin θ * (c - a' * Real.cos θ) * (a * Real.sin θ / f θ)) / f θ ^ 2) θ := by
        have hnum := ((Real.hasDerivAt_sin θ).const_mul a).mul
          ((hasDerivAt_const θ c).sub ((Real.hasDerivAt_cos θ).const_mul a'))
        exact (hnum.div (hf_d θ) (hf_pos θ).ne').congr_deriv
          (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
      have hcoef : HasDerivAt (fun τ ↦ a * Real.cos τ - a ^ 2 * Real.sin τ ^ 2 / f τ ^ 2)
          (-a * Real.sin θ -
            ((2 * a ^ 2 * Real.sin θ * Real.cos θ) * f θ ^ 2 -
              a ^ 2 * Real.sin θ ^ 2 * (2 * a * Real.sin θ)) / f θ ^ 4) θ := by
        have hnum_s : HasDerivAt (fun τ ↦ a ^ 2 * Real.sin τ ^ 2)
            (2 * a ^ 2 * Real.sin θ * Real.cos θ) θ := by
          convert (((Real.hasDerivAt_sin θ).pow 2).const_mul (a ^ 2)) using 1; norm_num; ring
        have hq_s := hnum_s.div hf2_d (pow_ne_zero 2 (hf_pos θ).ne')
        exact (((Real.hasDerivAt_cos θ).const_mul a).sub hq_s).congr_deriv (by ring)
      have hd_t3 := hcoef.mul (hP_deriv θ)
      refine ((hd_t1.add hd_t2).add hd_t3).congr_deriv ?_
      dsimp [G, g]
      have hf_ne : f θ ≠ 0 := (hf_pos θ).ne'
      field_simp [hf_ne]; ring
    have hcomp_d : deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u =
        (-(f (Θ u) * (G (Θ u) - 2 * deriv (deriv η) u * G (Θ u) +
          2 * c * deriv (deriv η) u))) * (1 / f (Θ u)) := by
      rw [show (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) = fun t ↦ H (Θ t) from funext hH_eq]
      exact ((hH_d (Θ u)).comp u (hΘ_deriv u)).deriv.trans (by rw [hd2η])
    rw [linOp_def, hcomp_d]; change _ = 2 * c * deriv (deriv η) u
    have hf_ne : f (Θ u) ≠ 0 := (hf_pos (Θ u)).ne'
    have hyu : y u = G (Θ u) := rfl
    rw [hyu]; field_simp [hf_ne]; ring
  have hy_range2 : ∀ u, linOp c η (fun t ↦ c⁻¹ * y t - 1) u = 1 := fun u ↦ by
    have h1 : deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv (fun s ↦ c⁻¹ * y s - 1) t) u =
        c⁻¹ * deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u := by
      have hp_c1 : ContDiff ℝ 1 (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) :=
        (contDiff_const.sub (contDiff_const.mul
          ((smoothWave_sl_coeff_props hc).2.2.1.of_le (by norm_num)))).mul
          ((hy_smooth.of_le (by norm_num)).deriv' (n := 1))
      have hfun : (fun t ↦ (c ^ 2 - 2 * η t) * deriv (fun s ↦ c⁻¹ * y s - 1) t) =
          fun t ↦ c⁻¹ * ((c ^ 2 - 2 * η t) * deriv y t) := funext fun t ↦ by
        have hd :=
          ((((hy_smooth.of_le (by norm_num)).differentiable one_ne_zero t).hasDerivAt.const_mul
            c⁻¹).sub_const 1).deriv
        rw [hd]; ring
      rw [hfun]
      exact ((hp_c1.differentiable one_ne_zero u).hasDerivAt.const_mul c⁻¹).deriv
    rw [linOp_def, h1]
    have h0 := hy_ode u; rw [linOp_def] at h0
    have hc_ne : c ≠ 0 := hc0.ne'
    calc -(c⁻¹ * deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u) - (c⁻¹ * y u - 1) +
            2 * deriv (deriv η) u * (c⁻¹ * y u - 1)
        = c⁻¹ * (-deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u - y u +
            2 * deriv (deriv η) u * y u) + (1 - 2 * deriv (deriv η) u) := by ring
      _ = c⁻¹ * (2 * c * deriv (deriv η) u) + (1 - 2 * deriv (deriv η) u) := by rw [h0]
      _ = 1 := by field_simp [hc_ne]; ring
  -- Pairing <1, y> = deriv waveMass c via Dominated Convergence
  have hmass_int : l2InnerPer (fun _ ↦ 1) y = deriv waveMass c := by
    obtain ⟨_, δ, hδ, hK_sub, r_min, hr_min, M_a, _, M_a', _, _, _, hbnds⟩ :=
      smoothWaveEnergy_local_bounds hc
    set U := Ioo (c - δ) (c + δ)
    have hU_mem : U ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
    set B := M_a' + M_a * (Real.pi * (c + δ + M_a') / Real.sqrt r_min) / Real.sqrt r_min
    have hB_nn : 0 ≤ B := by positivity
    have hbound : ∀ u ∈ Ioo (-Real.pi) Real.pi, ∀ s ∈ U, |smoothWaveSpeedDeriv s u| ≤ B :=
      fun u hu s hs ↦ by
        have hs_mem := hK_sub (Ioo_subset_Icc_self hs)
        have hspec_s := smoothWaveEnergy_spec hs_mem
        have hhalf_s : halfPeriodIntegral (smoothWaveEnergy s) s = Real.pi := by
          have h1 := hspec_s.2
          rw [periodFunction_def] at h1
          split_ifs at h1 with h0
          · exact absurd h0 hspec_s.1.1.ne'
          · linarith
        obtain ⟨_, _, hΦ_mono_s, hΦΘ_s, _, _, hΘ_pi_s, hΘ_neg_s, _, _⟩ :=
          smoothAngle_props (by linarith [hs_mem.1]) hspec_s.1
        rw [hhalf_s] at hΘ_pi_s
        have hΘ_neg_pi_s : smoothAngle s (smoothWaveEnergy s) (-Real.pi) = -Real.pi := by
          rw [hΘ_neg_s, hΘ_pi_s]
        set θs := smoothAngle s (smoothWaveEnergy s) u
        have hθs_le : |θs| ≤ Real.pi := by
          refine abs_le.mpr ⟨?_, ?_⟩
          · rw [← hΘ_neg_pi_s]
            exact hΦ_mono_s.le_iff_le.mp (by rw [hΦΘ_s, hΦΘ_s]; exact hu.1.le)
          · rw [← hΘ_pi_s]
            exact hΦ_mono_s.le_iff_le.mp (by rw [hΦΘ_s, hΦΘ_s]; exact hu.2.le)
        have hb := hbnds s (Ioo_subset_Icc_self hs)
        have ha'_b : |deriv smoothWaveEnergy s| / Real.sqrt (2 * smoothWaveEnergy s) ≤ M_a' := by
          have h1 := hb.2.2.1
          rwa [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        have hrad_low : ∀ τ, Real.sqrt r_min ≤
            Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ) := fun τ ↦
          Real.sqrt_le_sqrt (by
            have ha_nn : 0 ≤ Real.sqrt (2 * smoothWaveEnergy s) := Real.sqrt_nonneg _
            nlinarith [Real.cos_le_one τ, hb.1])
        have hfs_pos :
            0 < Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos θs) :=
          lt_of_lt_of_le (Real.sqrt_pos.mpr hr_min) (hrad_low θs)
        have hMs : |s| ≤ c + δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h_integrand : ∀ τ : ℝ,
            ‖(s - (deriv smoothWaveEnergy s / Real.sqrt (2 * smoothWaveEnergy s)) * Real.cos τ) /
              Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ)‖ ≤
            (c + δ + M_a') / Real.sqrt r_min := fun τ ↦ by
          have hden_pos :
              0 < Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ) :=
            lt_of_lt_of_le (Real.sqrt_pos.mpr hr_min) (hrad_low τ)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
          have hnum_le : |s - (deriv smoothWaveEnergy s /
              Real.sqrt (2 * smoothWaveEnergy s)) * Real.cos τ| ≤ c + δ + M_a' := by
            calc |s - (deriv smoothWaveEnergy s /
                  Real.sqrt (2 * smoothWaveEnergy s)) * Real.cos τ|
                ≤ |s| + |(deriv smoothWaveEnergy s /
                    Real.sqrt (2 * smoothWaveEnergy s)) * Real.cos τ| :=
                  abs_sub _ _
              _ = |s| + |deriv smoothWaveEnergy s /
                    Real.sqrt (2 * smoothWaveEnergy s)| * |Real.cos τ| := by
                  rw [abs_mul]
              _ ≤ (c + δ) + M_a' * 1 := by
                  gcongr
                  · exact hb.2.2.1
                  · exact Real.abs_cos_le_one τ
              _ = c + δ + M_a' := by ring
          exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hr_min) (hrad_low τ))
        have hint_b : |∫ τ in (0 : ℝ)..θs,
            (s - (deriv smoothWaveEnergy s / Real.sqrt (2 * smoothWaveEnergy s)) * Real.cos τ) /
              Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ)| ≤
            |θs - 0| * ((c + δ + M_a') / Real.sqrt r_min) := by
          simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_of_norm_le_const
              (fun τ _ ↦ h_integrand τ)).trans_eq (mul_comm _ _)
        rw [sub_zero] at hint_b
        rw [smoothWaveSpeedDeriv_def]; dsimp only
        calc |deriv smoothWaveEnergy s / Real.sqrt (2 * smoothWaveEnergy s) * Real.cos θs +
                Real.sqrt (2 * smoothWaveEnergy s) * Real.sin θs *
                  (∫ τ in (0 : ℝ)..θs,
                    (s - deriv smoothWaveEnergy s /
                      Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ) /
                      Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ)) /
                  Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos θs)|
            ≤ |deriv smoothWaveEnergy s / Real.sqrt (2 * smoothWaveEnergy s) * Real.cos θs| +
                |Real.sqrt (2 * smoothWaveEnergy s) * Real.sin θs *
                  (∫ τ in (0 : ℝ)..θs,
                    (s - deriv smoothWaveEnergy s /
                      Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ) /
                      Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos τ)) /
                  Real.sqrt (s ^ 2 - 2 * Real.sqrt (2 * smoothWaveEnergy s) * Real.cos θs)| :=
              abs_add_le _ _
          _ ≤ M_a' * 1 + M_a * 1 *
                (Real.pi * ((c + δ + M_a') / Real.sqrt r_min)) / Real.sqrt r_min := by
              simp only [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
              gcongr
              · exact Real.abs_cos_le_one θs
              · exact hb.2.1
              · exact Real.abs_sin_le_one θs
              · exact hint_b.trans (mul_le_mul_of_nonneg_right hθs_le (by positivity))
              · have ha_nn : 0 ≤ Real.sqrt (2 * smoothWaveEnergy s) := Real.sqrt_nonneg _
                nlinarith [Real.cos_le_one θs, hb.1]
          _ = B := by dsimp [B]; ring
    have hd_mass :
        HasDerivAt waveMass (∫ u in (-Real.pi)..Real.pi, smoothWaveSpeedDeriv c u) c := by
      have hwave_eq : waveMass = fun n ↦ ∫ a in Ioc (-Real.pi) Real.pi, smoothWave n a :=
        funext fun n ↦ by
          rw [waveMass_def, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [hwave_eq, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioc (-Real.pi) Real.pi)) (s := U)
        (bound := fun _ ↦ B) hU_mem
        (by filter_upwards [hU_mem] with s hs
            exact (smoothWave_sl_coeff_props
              (hK_sub (Ioo_subset_Icc_self hs))).2.2.1.continuous.aestronglyMeasurable)
        ((smoothWave_sl_coeff_props hc).2.2.1.continuous.intervalIntegrable (-Real.pi) Real.pi).1
        hy_smooth.continuous.aestronglyMeasurable
        (by
          have hae : ∀ᵐ u ∂(volume.restrict (Ioc (-Real.pi) Real.pi)),
              u ∈ Ioo (-Real.pi) Real.pi := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc,
              ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton Real.pi))] with u hu hne
            exact ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
          exact hae.mono fun u hu s hs ↦ by rw [Real.norm_eq_abs]; exact hbound u hu s hs)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Filter.Eventually.of_forall fun u s hs ↦
          hasDerivAt_smoothWave_speed (hK_sub (Ioo_subset_Icc_self hs)) u)).2
    rw [l2InnerPer_def, hd_mass.deriv]; exact integral_congr fun u _ ↦ one_mul _
  exact ⟨hy_per, hy_even, hy_smooth.of_le (by norm_num), hy_ode, hy_range2, hmass_int⟩

/-- Exact $2 \times 2$ inverse Gram matrix entries and determinant
$\det A = -\frac{\pi}{2c}\mathcal{M}'(c)$ for the two linear constraints
$\langle 1, v \rangle = \langle \eta'', v \rangle = 0$ (eqs. 755–765). -/
theorem constrained_gram_matrix_identities {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    let y := smoothWaveSpeedDeriv c
    let B := slBilinearForm (slCoeffP c η) (slCoeffQ η)
    let ψ₁ : ℝ → ℝ := fun u ↦ c⁻¹ * y u - 1
    let ψ₂ : ℝ → ℝ := fun u ↦ (2 * c)⁻¹ * y u
    l2InnerPer (fun _ ↦ 1) y = 2 * l2InnerPer (deriv (deriv η)) y ∧
      B ψ₁ ψ₁ = c⁻¹ * deriv waveMass c - 2 * Real.pi ∧
      B ψ₁ ψ₂ = (2 * c)⁻¹ * deriv waveMass c ∧
      B ψ₂ ψ₁ = (2 * c)⁻¹ * deriv waveMass c ∧
      B ψ₂ ψ₂ = (4 * c)⁻¹ * deriv waveMass c ∧
      B ψ₁ ψ₁ + B ψ₂ ψ₂ = 5 / (4 * c) * deriv waveMass c - 2 * Real.pi ∧
      B ψ₁ ψ₁ * B ψ₂ ψ₂ - B ψ₁ ψ₂ ^ 2 = -(Real.pi / (2 * c)) * deriv waveMass c := by
  dsimp only
  have hc0 : 0 < c := by linarith [hc.1]
  have hc_ne : c ≠ 0 := hc0.ne'
  set η := smoothWave c; set y := smoothWaveSpeedDeriv c
  set B := slBilinearForm (slCoeffP c η) (slCoeffQ η)
  let ψ₁ : ℝ → ℝ := fun u ↦ c⁻¹ * y u - 1
  let ψ₂ : ℝ → ℝ := fun u ↦ (2 * c)⁻¹ * y u
  obtain ⟨hper, _, hsm, _, _, _, _, _, _, _, _, _⟩ := smoothWave_sl_coeff_props hc
  obtain ⟨hd1_per, _, hd1_sm, _, _, _⟩ := deriv_smoothWave_props hc
  obtain ⟨hy_per, _, hy_c2, hy_ode, hy_range2, hmass_int⟩ := smoothWaveSpeedDeriv_props hc
  have hψ₁_per : Function.Periodic ψ₁ (2 * Real.pi) := fun u ↦ by
    dsimp [ψ₁, y]; rw [hy_per u]
  have hψ₂_per : Function.Periodic ψ₂ (2 * Real.pi) := fun u ↦ by
    dsimp [ψ₂, y]; rw [hy_per u]
  have hψ₁_c2 : ContDiff ℝ 2 ψ₁ := (contDiff_const.mul hy_c2).sub contDiff_const
  have hψ₂_c2 : ContDiff ℝ 2 ψ₂ := contDiff_const.mul hy_c2
  have hLψ₂ : ∀ u, linOp c η ψ₂ u = deriv (deriv η) u := fun u ↦ by
    have hp_c1 : ContDiff ℝ 1 (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) :=
      (contDiff_const.sub (contDiff_const.mul (hsm.of_le (by norm_num)))).mul (cd_step hy_c2)
    have hfun : (fun t ↦ (c ^ 2 - 2 * η t) * deriv ψ₂ t) =
        fun t ↦ (2 * c)⁻¹ * ((c ^ 2 - 2 * η t) * deriv y t) := funext fun t ↦ by
      have hd := (((hy_c2.differentiable (by norm_num) t).hasDerivAt.const_mul (2 * c)⁻¹)).deriv
      dsimp [ψ₂]; rw [hd]; ring
    rw [linOp_def, hfun,
      ((hp_c1.differentiable one_ne_zero u).hasDerivAt.const_mul (2 * c)⁻¹).deriv]
    have h0 := hy_ode u; rw [linOp_def] at h0
    calc -((2 * c)⁻¹ * deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u) - (2 * c)⁻¹ * y u +
            2 * deriv (deriv η) u * ((2 * c)⁻¹ * y u)
        = (2 * c)⁻¹ * (-deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u - y u +
            2 * deriv (deriv η) u * y u) := by ring
      _ = (2 * c)⁻¹ * (2 * c * deriv (deriv η) u) := by rw [h0]
      _ = deriv (deriv η) u := by field_simp [hc_ne]
  have hd2_mean0 : ∫ u in (-Real.pi)..Real.pi, deriv (deriv η) u = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
      (fun u _ ↦ (diff_of_top hd1_sm u).hasDerivAt)
      ((cd_top_deriv hd1_sm).continuous.intervalIntegrable _ _)
    have hper_d := hd1_per (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_d
    linarith
  have hB11 : B ψ₁ ψ₁ = c⁻¹ * deriv waveMass c - 2 * Real.pi := by
    dsimp [B]
    rw [← l2Inner_linOp_eq_slBilinearForm hper hψ₁_per hψ₁_per (hsm.of_le (by norm_num)) hψ₁_c2
      (hψ₁_c2.of_le (by norm_num)), l2InnerPer_def]
    have hLψ₁ : ∀ u, linOp c (smoothWave c) (fun t ↦ c⁻¹ * smoothWaveSpeedDeriv c t - 1) u = 1 :=
      hy_range2
    change ∫ u in (-Real.pi)..Real.pi,
      linOp c (smoothWave c) (fun t ↦ c⁻¹ * smoothWaveSpeedDeriv c t - 1) u * ψ₁ u = _
    simp_rw [hLψ₁, one_mul]
    rw [show (fun u ↦ ψ₁ u) = fun u ↦ c⁻¹ * smoothWaveSpeedDeriv c u - 1 from rfl,
      intervalIntegral.integral_sub ((contDiff_const.mul hy_c2).continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul, mul_one]
    have hy_int : ∫ u in (-Real.pi)..Real.pi, smoothWaveSpeedDeriv c u = deriv waveMass c := by
      simpa [l2InnerPer_def] using hmass_int
    rw [hy_int]
  have hB12 : B ψ₁ ψ₂ = (2 * c)⁻¹ * deriv waveMass c := by
    dsimp [B]
    rw [← l2Inner_linOp_eq_slBilinearForm hper hψ₁_per hψ₂_per (hsm.of_le (by norm_num)) hψ₁_c2
      (hψ₂_c2.of_le (by norm_num)), l2InnerPer_def]
    have hLψ₁ : ∀ u, linOp c (smoothWave c) (fun t ↦ c⁻¹ * smoothWaveSpeedDeriv c t - 1) u = 1 :=
      hy_range2
    change ∫ u in (-Real.pi)..Real.pi,
      linOp c (smoothWave c) (fun t ↦ c⁻¹ * smoothWaveSpeedDeriv c t - 1) u * ψ₂ u = _
    simp_rw [hLψ₁, one_mul]
    rw [show (fun u ↦ ψ₂ u) = fun u ↦ (2 * c)⁻¹ * smoothWaveSpeedDeriv c u from rfl,
      intervalIntegral.integral_const_mul]
    have hy_int : ∫ u in (-Real.pi)..Real.pi, smoothWaveSpeedDeriv c u = deriv waveMass c := by
      simpa [l2InnerPer_def] using hmass_int
    rw [hy_int]
  have hB21 : B ψ₂ ψ₁ = (2 * c)⁻¹ * deriv waveMass c := by
    dsimp [B]; rw [slBilinearForm_symm]; exact hB12
  have hB21_alt : B ψ₂ ψ₁ = c⁻¹ * l2InnerPer (deriv (deriv η)) y := by
    dsimp [B]
    rw [← l2Inner_linOp_eq_slBilinearForm hper hψ₂_per hψ₁_per (hsm.of_le (by norm_num)) hψ₂_c2
      (hψ₁_c2.of_le (by norm_num)), l2InnerPer_def]
    have hLψ₂' : ∀ u, linOp c (smoothWave c) ψ₂ u = deriv (deriv (smoothWave c)) u := hLψ₂
    change ∫ u in (-Real.pi)..Real.pi, linOp c (smoothWave c) ψ₂ u * ψ₁ u = _
    simp_rw [hLψ₂']
    rw [show (fun u ↦ deriv (deriv (smoothWave c)) u * ψ₁ u) =
        fun u ↦ c⁻¹ * (deriv (deriv (smoothWave c)) u * y u) - deriv (deriv (smoothWave c)) u from
      funext fun u ↦ by dsimp [ψ₁]; ring,
      intervalIntegral.integral_sub
        (f := fun u ↦ c⁻¹ * (deriv (deriv (smoothWave c)) u * y u))
        (g := fun u ↦ deriv (deriv (smoothWave c)) u)
        (((cd_top_deriv hd1_sm).continuous.mul hy_c2.continuous).const_mul c⁻¹
          |>.intervalIntegrable _ _)
        ((cd_top_deriv hd1_sm).continuous.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hd2_mean0, sub_zero, ← l2InnerPer_def]
  have hsymm_pair : l2InnerPer (fun _ ↦ 1) y = 2 * l2InnerPer (deriv (deriv η)) y := by
    have h1 : (2 * c)⁻¹ * l2InnerPer (fun _ ↦ 1) y = c⁻¹ * l2InnerPer (deriv (deriv η)) y := by
      rw [hmass_int, ← hB21, hB21_alt]
    field_simp [hc_ne] at h1 ⊢; linarith
  have hB22 : B ψ₂ ψ₂ = (4 * c)⁻¹ * deriv waveMass c := by
    dsimp [B]
    rw [← l2Inner_linOp_eq_slBilinearForm hper hψ₂_per hψ₂_per (hsm.of_le (by norm_num)) hψ₂_c2
      (hψ₂_c2.of_le (by norm_num)), l2InnerPer_def]
    have hLψ₂' : ∀ u, linOp c (smoothWave c) ψ₂ u = deriv (deriv (smoothWave c)) u := hLψ₂
    change ∫ u in (-Real.pi)..Real.pi, linOp c (smoothWave c) ψ₂ u * ψ₂ u = _
    simp_rw [hLψ₂']
    rw [show (fun u ↦ deriv (deriv (smoothWave c)) u * ψ₂ u) =
        fun u ↦ (2 * c)⁻¹ * (deriv (deriv (smoothWave c)) u * y u) from
      funext fun u ↦ by dsimp [ψ₂]; ring,
      intervalIntegral.integral_const_mul, ← l2InnerPer_def]
    have hhalf_pair : l2InnerPer (deriv (deriv η)) y = deriv waveMass c / 2 := by
      linarith [hmass_int, hsymm_pair]
    rw [hhalf_pair]; field_simp [hc_ne]; ring
  refine ⟨hsymm_pair, hB11, hB12, hB21, hB22, ?_, ?_⟩
  · rw [hB11, hB22]; field_simp [hc_ne]; ring
  · rw [hB11, hB22, hB12]; field_simp [hc_ne]; ring

/-! ### Lemma 6: Sylvester Constrained Positivity Criterion (`lem-stab-2`) -/

private def perC1OrthSubmodule (η : ℝ → ℝ) (hη : ContDiff ℝ 2 η) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Function.Periodic f (2 * Real.pi) ∧ ContDiff ℝ 1 f ∧
    l2InnerPer (deriv η) f = 0}
  zero_mem' := ⟨fun _ ↦ rfl, contDiff_zero_fun, by simp [l2InnerPer_def]⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, by
    have hdη_c : Continuous (deriv η) := (cd_step hη).continuous
    rw [l2InnerPer_def, show (fun u ↦ deriv η u * (f + g) u) =
      fun u ↦ deriv η u * f u + deriv η u * g u from funext fun u ↦ by simp [Pi.add_apply]; ring,
      intervalIntegral.integral_add (f := fun u ↦ deriv η u * f u) (g := fun u ↦ deriv η u * g u)
        ((hdη_c.mul hf.2.1.continuous).intervalIntegrable _ _)
        ((hdη_c.mul hg.2.1.continuous).intervalIntegrable _ _),
      ← l2InnerPer_def, ← l2InnerPer_def, hf.2.2, hg.2.2, add_zero]⟩
  smul_mem' r {f} hf := ⟨fun u ↦ by simp [hf.1 u], contDiff_const.mul hf.2.1, by
    rw [l2InnerPer_def, show (fun u ↦ deriv η u * (r • f) u) =
      fun u ↦ r * (deriv η u * f u) from funext fun u ↦ by simp; ring,
      intervalIntegral.integral_const_mul, ← l2InnerPer_def, hf.2.2, mul_zero]⟩

private noncomputable def slBilinearOnSub (p q : ℝ → ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ 2 η)
    (hp : Continuous p) (hq : Continuous q) :
    perC1OrthSubmodule η hη →ₗ[ℝ] perC1OrthSubmodule η hη →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ slBilinearForm p q u.1 v.1
      map_add' := fun v w ↦ slBilinearForm_add_right hp hq u.2.2.1 v.2.2.1 w.2.2.1
      map_smul' := fun r v ↦ slBilinearForm_smul_right (p := p) (q := q) (u := u.1) v.2.2.1 r }
  map_add' u v := by
    ext w; exact slBilinearForm_add_left hp hq u.2.2.1 v.2.2.1 w.2.2.1
  map_smul' r u := by
    ext w; exact slBilinearForm_smul_left (p := p) (q := q) u.2.2.1 (v := w.1) r

/-- **Lemma 6, Trichotomy** (`lem-stab-2`, lines 717–776): for $c \in (1, c_*)$, the Sylvester
inertia of $\mathcal{L}|_{\mathcal{X}_c \cap \{\eta'\}^\perp}$ is governed by the sign of
$\mathcal{M}'(c)$:
1. $\mathcal{M}'(c) > 0 \implies \det A < 0$, so $\mathcal{L}$ admits a negative direction in
   $\mathcal{X}_c$;
2. $\mathcal{M}'(c) = 0 \implies \det A = 0$ and $\mathrm{tr}\,A < 0$, so
   $\mathcal{L}|_{\mathcal{X}_c}$ admits an additional zero mode
   $v_0 \in \mathcal{X}_c \setminus \{0\}$ orthogonal to $\eta'$;
3. $\mathcal{M}'(c) < 0 \implies \det A > 0$ and $\mathrm{tr}\,A < 0$, so $\mathcal{L}$ is
   uniformly coercive on $\mathcal{X}_c \cap \{\eta'\}^\perp$. -/
theorem lemma_6_constrained_trichotomy {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    (0 < deriv waveMass c →
      ∃ v : ℝ → ℝ, Function.Periodic v (2 * Real.pi) ∧ ContDiff ℝ 1 v ∧
        ConstrainedSpace η v ∧ slQuadForm (slCoeffP c η) (slCoeffQ η) v < 0) ∧
    (deriv waveMass c = 0 →
      ∃ v₀ : ℝ → ℝ, Function.Periodic v₀ (2 * Real.pi) ∧ ContDiff ℝ 2 v₀ ∧
        ConstrainedSpace η v₀ ∧ v₀ ≠ 0 ∧ l2InnerPer (deriv η) v₀ = 0 ∧
        slQuadForm (slCoeffP c η) (slCoeffQ η) v₀ = 0 ∧
        ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → ContDiff ℝ 1 w →
          ConstrainedSpace η w → l2InnerPer (linOp c η v₀) w = 0) ∧
    (deriv waveMass c < 0 →
      ∃ α > 0, ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → ContDiff ℝ 1 w →
        ConstrainedSpace η w → l2InnerPer (deriv η) w = 0 →
        α * h1PerNormSq w ≤ slQuadForm (slCoeffP c η) (slCoeffQ η) w) := by
  dsimp only
  have hc0 : 0 < c := by linarith [hc.1]
  have hc_ne : c ≠ 0 := hc0.ne'
  set η := smoothWave c; set p := slCoeffP c η; set q := slCoeffQ η
  set y := smoothWaveSpeedDeriv c
  obtain ⟨hper, _, hsm, _, _, hp_sm, _, _, _, _, hq_sm, _⟩ := smoothWave_sl_coeff_props hc
  obtain ⟨_, hd1_odd, _, _, _, _⟩ := deriv_smoothWave_props hc
  obtain ⟨μ₀, μ₁, e₀, e₁, _, hμ₁_neg, _, _, he₀_norm_pos, he₁_norm_pos,
    he₀_per, he₀_even, he₀_c2, he₀_eig, he₁_per, he₁_even, he₁_c2, he₁_eig,
    he_orth, _, α_gap, hα_pos, hgap⟩ := lemma_5_spectral_inertia hc
  obtain ⟨hy_per, hy_even, hy_c2, hy_ode, hy_range2, hmass_int⟩ := smoothWaveSpeedDeriv_props hc
  obtain ⟨_, hB11, hB12, hB21, hB22, htr_eq, hdet_eq⟩ := constrained_gram_matrix_identities hc
  let E := perC1OrthSubmodule η (hsm.of_le (by norm_num))
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    slBilinearOnSub p q η (hsm.of_le (by norm_num)) hp_sm.continuous hq_sm.continuous
  have hB_symm : ∀ u v : E, B u v = B v u := fun u v ↦ slBilinearForm_symm p q u.1 v.1
  have horth_even : ∀ f : ℝ → ℝ, (∀ x, f (-x) = f x) → l2InnerPer (deriv η) f = 0 :=
    fun f hf_ev ↦ integral_neg_pi_pi_eq_zero_of_odd fun x ↦ by rw [hd1_odd x, hf_ev x]; ring
  set n₀ := (Real.sqrt (l2InnerPer e₀ e₀))⁻¹
  set n₁ := (Real.sqrt (l2InnerPer e₁ e₁))⁻¹
  have hn₀_pos : 0 < n₀ := inv_pos.mpr (Real.sqrt_pos.mpr he₀_norm_pos)
  have hn₁_pos : 0 < n₁ := inv_pos.mpr (Real.sqrt_pos.mpr he₁_norm_pos)
  have hn₀_sq : n₀ ^ 2 * l2InnerPer e₀ e₀ = 1 := by
    dsimp [n₀]; rw [inv_pow, Real.sq_sqrt he₀_norm_pos.le, inv_mul_cancel₀ he₀_norm_pos.ne']
  have hn₁_sq : n₁ ^ 2 * l2InnerPer e₁ e₁ = 1 := by
    dsimp [n₁]; rw [inv_pow, Real.sq_sqrt he₁_norm_pos.le, inv_mul_cancel₀ he₁_norm_pos.ne']
  let e₀_hat : ℝ → ℝ := fun u ↦ n₀ * e₀ u
  let e₁_hat : ℝ → ℝ := fun u ↦ n₁ * e₁ u
  have he₀_hat_per : Function.Periodic e₀_hat (2 * Real.pi) := fun u ↦ by
    dsimp [e₀_hat]; rw [he₀_per u]
  have he₁_hat_per : Function.Periodic e₁_hat (2 * Real.pi) := fun u ↦ by
    dsimp [e₁_hat]; rw [he₁_per u]
  have he₀_hat_even : ∀ u, e₀_hat (-u) = e₀_hat u := fun u ↦ by
    dsimp [e₀_hat]; rw [he₀_even u]
  have he₁_hat_even : ∀ u, e₁_hat (-u) = e₁_hat u := fun u ↦ by
    dsimp [e₁_hat]; rw [he₁_even u]
  have he₀_hat_c2 : ContDiff ℝ 2 e₀_hat := contDiff_const.mul he₀_c2
  have he₁_hat_c2 : ContDiff ℝ 2 e₁_hat := contDiff_const.mul he₁_c2
  have he₀_hat_eig : ∀ u, linOp c η e₀_hat u = μ₀ * e₀_hat u := fun u ↦ by
    have hp_c1 : ContDiff ℝ 1 (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₀ t) :=
      (contDiff_const.sub (contDiff_const.mul (hsm.of_le (by norm_num)))).mul (cd_step he₀_c2)
    have hfun : (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₀_hat t) =
        fun t ↦ n₀ * ((c ^ 2 - 2 * η t) * deriv e₀ t) := funext fun t ↦ by
      have hd := (((he₀_c2.differentiable (by norm_num) t).hasDerivAt.const_mul n₀)).deriv
      dsimp [e₀_hat]; rw [hd]; ring
    rw [linOp_def, hfun, ((hp_c1.differentiable one_ne_zero u).hasDerivAt.const_mul n₀).deriv]
    have h0 := he₀_eig u; rw [linOp_def] at h0
    dsimp [e₀_hat]
    calc -(n₀ * deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₀ t) u) - n₀ * e₀ u +
            2 * deriv (deriv η) u * (n₀ * e₀ u)
        = n₀ * (-deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₀ t) u - e₀ u +
            2 * deriv (deriv η) u * e₀ u) := by ring
      _ = n₀ * (μ₀ * e₀ u) := by rw [h0]
      _ = μ₀ * (n₀ * e₀ u) := by ring
  have he₁_hat_eig : ∀ u, linOp c η e₁_hat u = μ₁ * e₁_hat u := fun u ↦ by
    have hp_c1 : ContDiff ℝ 1 (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₁ t) :=
      (contDiff_const.sub (contDiff_const.mul (hsm.of_le (by norm_num)))).mul (cd_step he₁_c2)
    have hfun : (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₁_hat t) =
        fun t ↦ n₁ * ((c ^ 2 - 2 * η t) * deriv e₁ t) := funext fun t ↦ by
      have hd := (((he₁_c2.differentiable (by norm_num) t).hasDerivAt.const_mul n₁)).deriv
      dsimp [e₁_hat]; rw [hd]; ring
    rw [linOp_def, hfun, ((hp_c1.differentiable one_ne_zero u).hasDerivAt.const_mul n₁).deriv]
    have h0 := he₁_eig u; rw [linOp_def] at h0
    dsimp [e₁_hat]
    calc -(n₁ * deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₁ t) u) - n₁ * e₁ u +
            2 * deriv (deriv η) u * (n₁ * e₁ u)
        = n₁ * (-deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv e₁ t) u - e₁ u +
            2 * deriv (deriv η) u * e₁ u) := by ring
      _ = n₁ * (μ₁ * e₁ u) := by rw [h0]
      _ = μ₁ * (n₁ * e₁ u) := by ring
  let e₀' : E := ⟨e₀_hat, he₀_hat_per, he₀_hat_c2.of_le (by norm_num),
    horth_even e₀_hat he₀_hat_even⟩
  let e₁' : E := ⟨e₁_hat, he₁_hat_per, he₁_hat_c2.of_le (by norm_num),
    horth_even e₁_hat he₁_hat_even⟩
  let ψ₁ : ℝ → ℝ := fun u ↦ c⁻¹ * y u - 1
  let ψ₂ : ℝ → ℝ := fun u ↦ (2 * c)⁻¹ * y u
  have hψ₁_per : Function.Periodic ψ₁ (2 * Real.pi) := fun u ↦ by
    dsimp [ψ₁, y]; rw [hy_per u]
  have hψ₂_per : Function.Periodic ψ₂ (2 * Real.pi) := fun u ↦ by
    dsimp [ψ₂, y]; rw [hy_per u]
  have hψ₁_c2 : ContDiff ℝ 2 ψ₁ := (contDiff_const.mul hy_c2).sub contDiff_const
  have hψ₂_c2 : ContDiff ℝ 2 ψ₂ := contDiff_const.mul hy_c2
  let ψ₁' : E := ⟨ψ₁, hψ₁_per, hψ₁_c2.of_le (by norm_num),
    horth_even ψ₁ fun x ↦ by dsimp [ψ₁, y]; rw [hy_even x]⟩
  let ψ₂' : E := ⟨ψ₂, hψ₂_per, hψ₂_c2.of_le (by norm_num),
    horth_even ψ₂ fun x ↦ by dsimp [ψ₂, y]; rw [hy_even x]⟩
  have hμ₀_neg : μ₀ < 0 := ‹μ₀ < μ₁›.trans hμ₁_neg
  have hBe₀_norm : B e₀' e₀' = μ₀ := by
    change slBilinearForm p q e₀_hat e₀_hat = μ₀
    rw [← l2Inner_linOp_eq_slBilinearForm hper he₀_hat_per he₀_hat_per (hsm.of_le (by norm_num))
      he₀_hat_c2 (he₀_hat_c2.of_le (by norm_num)), l2InnerPer_def]
    change ∫ u in (-Real.pi)..Real.pi, linOp c η e₀_hat u * e₀_hat u = μ₀
    simp_rw [he₀_hat_eig]
    rw [show (fun u ↦ μ₀ * e₀_hat u * e₀_hat u) =
      fun u ↦ (μ₀ * n₀ ^ 2) * (e₀ u * e₀ u) from funext fun u ↦ by dsimp [e₀_hat]; ring,
      intervalIntegral.integral_const_mul, ← l2InnerPer_def,
      show μ₀ * n₀ ^ 2 * l2InnerPer e₀ e₀ = μ₀ * (n₀ ^ 2 * l2InnerPer e₀ e₀) by ring,
      hn₀_sq, mul_one]
  have hBe₁_norm : B e₁' e₁' = μ₁ := by
    change slBilinearForm p q e₁_hat e₁_hat = μ₁
    rw [← l2Inner_linOp_eq_slBilinearForm hper he₁_hat_per he₁_hat_per (hsm.of_le (by norm_num))
      he₁_hat_c2 (he₁_hat_c2.of_le (by norm_num)), l2InnerPer_def]
    change ∫ u in (-Real.pi)..Real.pi, linOp c η e₁_hat u * e₁_hat u = μ₁
    simp_rw [he₁_hat_eig]
    rw [show (fun u ↦ μ₁ * e₁_hat u * e₁_hat u) =
      fun u ↦ (μ₁ * n₁ ^ 2) * (e₁ u * e₁ u) from funext fun u ↦ by dsimp [e₁_hat]; ring,
      intervalIntegral.integral_const_mul, ← l2InnerPer_def,
      show μ₁ * n₁ ^ 2 * l2InnerPer e₁ e₁ = μ₁ * (n₁ ^ 2 * l2InnerPer e₁ e₁) by ring,
      hn₁_sq, mul_one]
  have hBe₀₁ : B e₀' e₁' = 0 := by
    change slBilinearForm p q e₀_hat e₁_hat = 0
    rw [← l2Inner_linOp_eq_slBilinearForm hper he₀_hat_per he₁_hat_per (hsm.of_le (by norm_num))
      he₀_hat_c2 (he₁_hat_c2.of_le (by norm_num)), l2InnerPer_def]
    change ∫ u in (-Real.pi)..Real.pi, linOp c η e₀_hat u * e₁_hat u = 0
    simp_rw [he₀_hat_eig]
    rw [show (fun u ↦ μ₀ * e₀_hat u * e₁_hat u) =
      fun u ↦ (μ₀ * n₀ * n₁) * (e₀ u * e₁ u) from funext fun u ↦ by dsimp [e₀_hat, e₁_hat]; ring,
      intervalIntegral.integral_const_mul, ← l2InnerPer_def, he_orth, mul_zero]
  have hcoerc_E : ∀ u : E, B e₀' u = 0 → B e₁' u = 0 → α_gap * h1PerNormSq u.1 ≤ B u u :=
    fun u hu0 hu1 ↦ by
      have ho0 : l2InnerPer u.1 e₀ = 0 := by
        have h1 : B e₀' u = (μ₀ * n₀) * l2InnerPer e₀ u.1 := by
          change slBilinearForm p q e₀_hat u.1 = _
          rw [← l2Inner_linOp_eq_slBilinearForm hper he₀_hat_per u.2.1 (hsm.of_le (by norm_num))
            he₀_hat_c2 u.2.2.1, l2InnerPer_def]
          change ∫ t in (-Real.pi)..Real.pi, linOp c η e₀_hat t * u.1 t = _
          simp_rw [he₀_hat_eig]
          rw [show (fun t ↦ μ₀ * e₀_hat t * u.1 t) =
            fun t ↦ (μ₀ * n₀) * (e₀ t * u.1 t) from funext fun t ↦ by dsimp [e₀_hat]; ring,
            intervalIntegral.integral_const_mul, ← l2InnerPer_def]
        rw [hu0] at h1
        have h2 := (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hμ₀_neg.ne hn₀_pos.ne')
        rw [l2InnerPer_def] at h2 ⊢; simpa [mul_comm] using h2
      have ho1 : l2InnerPer u.1 e₁ = 0 := by
        have h1 : B e₁' u = (μ₁ * n₁) * l2InnerPer e₁ u.1 := by
          change slBilinearForm p q e₁_hat u.1 = _
          rw [← l2Inner_linOp_eq_slBilinearForm hper he₁_hat_per u.2.1 (hsm.of_le (by norm_num))
            he₁_hat_c2 u.2.2.1, l2InnerPer_def]
          change ∫ t in (-Real.pi)..Real.pi, linOp c η e₁_hat t * u.1 t = _
          simp_rw [he₁_hat_eig]
          rw [show (fun t ↦ μ₁ * e₁_hat t * u.1 t) =
            fun t ↦ (μ₁ * n₁) * (e₁ t * u.1 t) from funext fun t ↦ by dsimp [e₁_hat]; ring,
            intervalIntegral.integral_const_mul, ← l2InnerPer_def]
        rw [hu1] at h1
        have h2 := (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hμ₁_neg.ne hn₁_pos.ne')
        rw [l2InnerPer_def] at h2 ⊢; simpa [mul_comm] using h2
      have hod : l2InnerPer u.1 (deriv (smoothWave c)) = 0 := by
        have h := u.2.2.2; rw [l2InnerPer_def] at h ⊢; simpa [mul_comm] using h
      exact hgap u.1 u.2.1 u.2.2.1 ho0 ho1 hod
  have hLψ₂ : ∀ u, linOp c η ψ₂ u = deriv (deriv η) u := fun u ↦ by
    have hp_c1 : ContDiff ℝ 1 (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) :=
      (contDiff_const.sub (contDiff_const.mul (hsm.of_le (by norm_num)))).mul (cd_step hy_c2)
    have hfun : (fun t ↦ (c ^ 2 - 2 * η t) * deriv ψ₂ t) =
        fun t ↦ (2 * c)⁻¹ * ((c ^ 2 - 2 * η t) * deriv y t) := funext fun t ↦ by
      have hd := (((hy_c2.differentiable (by norm_num) t).hasDerivAt.const_mul (2 * c)⁻¹)).deriv
      dsimp [ψ₂]; rw [hd]; ring
    rw [linOp_def, hfun,
      ((hp_c1.differentiable one_ne_zero u).hasDerivAt.const_mul (2 * c)⁻¹).deriv]
    have h0 := hy_ode u; rw [linOp_def] at h0
    calc -((2 * c)⁻¹ * deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u) - (2 * c)⁻¹ * y u +
            2 * deriv (deriv η) u * ((2 * c)⁻¹ * y u)
        = (2 * c)⁻¹ * (-deriv (fun t ↦ (c ^ 2 - 2 * η t) * deriv y t) u - y u +
            2 * deriv (deriv η) u * y u) := by ring
      _ = (2 * c)⁻¹ * (2 * c * deriv (deriv η) u) := by rw [h0]
      _ = deriv (deriv η) u := by field_simp [hc_ne]
  have hBψ₁_pair : ∀ v : E, B ψ₁' v = l2InnerPer (fun _ ↦ 1) v.1 := fun v ↦ by
    change slBilinearForm p q ψ₁ v.1 = _
    rw [← l2Inner_linOp_eq_slBilinearForm hper hψ₁_per v.2.1 (hsm.of_le (by norm_num))
      hψ₁_c2 v.2.2.1, l2InnerPer_def, l2InnerPer_def]
    exact integral_congr fun u _ ↦ by rw [hy_range2 u]
  have hBψ₂_pair : ∀ v : E, B ψ₂' v = l2InnerPer (deriv (deriv η)) v.1 := fun v ↦ by
    change slBilinearForm p q ψ₂ v.1 = _
    rw [← l2Inner_linOp_eq_slBilinearForm hper hψ₂_per v.2.1 (hsm.of_le (by norm_num))
      hψ₂_c2 v.2.2.1, l2InnerPer_def, l2InnerPer_def]
    exact integral_congr fun u _ ↦ by rw [hLψ₂ u]
  refine ⟨fun hm_pos ↦ ?_, fun hm_zero ↦ ?_, fun hm_neg ↦ ?_⟩
  · have hdet_neg : B ψ₁' ψ₁' * B ψ₂' ψ₂' - B ψ₁' ψ₂' ^ 2 < 0 := by
      change slBilinearForm p q ψ₁ ψ₁ * slBilinearForm p q ψ₂ ψ₂ -
        slBilinearForm p q ψ₁ ψ₂ ^ 2 < 0
      rw [hdet_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hm_pos
    obtain ⟨v₀, hv₁, hv₂, hneg⟩ := sylvester_inertia_neg_det B hB_symm hμ₀_neg hμ₁_neg
      hBe₀_norm hBe₁_norm hBe₀₁
      (fun u hu0 hu1 ↦ (mul_nonneg hα_pos.le (intervalIntegral.integral_nonneg
        (by linarith [Real.pi_pos]) fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
        (hcoerc_E u hu0 hu1))
      hdet_neg
    refine ⟨v₀.1, v₀.2.1, v₀.2.2.1,
      (constrainedSpace_iff _ _).mpr
        ⟨(hBψ₁_pair v₀).symm.trans hv₁, (hBψ₂_pair v₀).symm.trans hv₂⟩,
      hneg⟩
  · refine ⟨ψ₂, hψ₂_per, hψ₂_c2, ?_, ?_, ψ₂'.2.2.2, ?_, fun w hw_per hw_c1 hcon ↦ ?_⟩
    · refine (constrainedSpace_iff _ _).mpr ⟨?_, ?_⟩
      · rw [← hBψ₁_pair ψ₂']; change slBilinearForm p q ψ₁ ψ₂ = 0; rw [hB12, hm_zero, mul_zero]
      · rw [← hBψ₂_pair ψ₂']; change slBilinearForm p q ψ₂ ψ₂ = 0; rw [hB22, hm_zero, mul_zero]
    · intro h0
      have h1 := hLψ₂ Real.pi
      have hzero : linOp c η ψ₂ Real.pi = 0 := by
        rw [show ψ₂ = fun _ ↦ 0 from h0, linOp_def]; simp
      obtain ⟨_, hd2_pi⟩ := smoothWave_d2_endpoints hc
      change (c ^ 2 + 2 * Real.sqrt (2 * smoothWaveEnergy c)) * deriv (deriv η) Real.pi =
        Real.sqrt (2 * smoothWaveEnergy c) at hd2_pi
      have hd2_pi_pos : 0 < deriv (deriv η) Real.pi := by
        have hden_pos : 0 < c ^ 2 + 2 * Real.sqrt (2 * smoothWaveEnergy c) := by positivity
        have hsq_pos : 0 < Real.sqrt (2 * smoothWaveEnergy c) :=
          Real.sqrt_pos.mpr (mul_pos two_pos (smoothWaveEnergy_spec hc).1.1)
        nlinarith
      linarith
    · rw [slQuadForm_def, hB22, hm_zero, mul_zero]
    · rw [l2InnerPer_def]; simp_rw [hLψ₂]; exact ((constrainedSpace_iff _ _).mp hcon).2
  · have hdet_pos : 0 < B ψ₁' ψ₁' * B ψ₂' ψ₂' - B ψ₁' ψ₂' ^ 2 := by
      change 0 < slBilinearForm p q ψ₁ ψ₁ * slBilinearForm p q ψ₂ ψ₂ -
        slBilinearForm p q ψ₁ ψ₂ ^ 2
      rw [hdet_eq]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) hm_neg
    have htr_neg : B ψ₁' ψ₁' + B ψ₂' ψ₂' < 0 := by
      change slBilinearForm p q ψ₁ ψ₁ + slBilinearForm p q ψ₂ ψ₂ < 0
      rw [htr_eq]
      have h1 : 5 / (4 * c) * deriv waveMass c < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hm_neg
      linarith [Real.pi_pos]
    let N : E → ℝ := fun u ↦ h1PerNormSq u.1
    obtain ⟨α, hα, hcoerc_con⟩ := sylvester_inertia_pos_det_neg_trace B hB_symm N
      (fun u ↦ intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun r u ↦ by
        dsimp [N]; simp_rw [h1PerNormSq_def]
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun t _ ↦ ?_
        have hd := (((u.2.2.1.differentiable one_ne_zero t).hasDerivAt.const_mul r)).deriv
        change (r * u.1 t) ^ 2 + deriv (fun s ↦ r * u.1 s) t ^ 2 = _
        rw [hd]; ring)
      (fun u v ↦ by
        dsimp [N]; simp_rw [h1PerNormSq_def]
        have hu_c : Continuous fun x ↦ (u : ℝ → ℝ) x ^ 2 + deriv (u : ℝ → ℝ) x ^ 2 :=
          (u.2.2.1.continuous.pow 2).add ((cd_step u.2.2.1).continuous.pow 2)
        have hv_c : Continuous fun x ↦ (v : ℝ → ℝ) x ^ 2 + deriv (v : ℝ → ℝ) x ^ 2 :=
          (v.2.2.1.continuous.pow 2).add ((cd_step v.2.2.1).continuous.pow 2)
        have huv_c : Continuous fun x ↦
            ((u : ℝ → ℝ) x + (v : ℝ → ℝ) x) ^ 2 +
              deriv (fun s ↦ (u : ℝ → ℝ) s + (v : ℝ → ℝ) s) x ^ 2 :=
          ((u.2.2.1.continuous.add v.2.2.1.continuous).pow 2).add
            ((cd_step (u.2.2.1.add v.2.2.1)).continuous.pow 2)
        rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hu_c.const_mul 2).intervalIntegrable _ _)
            ((hv_c.const_mul 2).intervalIntegrable _ _)]
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (huv_c.intervalIntegrable _ _)
          (((hu_c.const_mul 2).add (hv_c.const_mul 2)).intervalIntegrable _ _) fun t _ ↦ ?_
        have hd : deriv (fun s ↦ (u : ℝ → ℝ) s + (v : ℝ → ℝ) s) t =
            deriv (u : ℝ → ℝ) t + deriv (v : ℝ → ℝ) t :=
          ((u.2.2.1.differentiable one_ne_zero t).hasDerivAt.add
            (v.2.2.1.differentiable one_ne_zero t).hasDerivAt).deriv
        change ((u : ℝ → ℝ) t + (v : ℝ → ℝ) t) ^ 2 +
          deriv (fun s ↦ (u : ℝ → ℝ) s + (v : ℝ → ℝ) s) t ^ 2 ≤ _
        rw [hd]
        nlinarith [sq_nonneg (u.1 t - v.1 t), sq_nonneg (deriv u.1 t - deriv v.1 t)])
      hμ₀_neg hμ₁_neg hα_pos hBe₀_norm hBe₁_norm hBe₀₁ hcoerc_E hdet_pos htr_neg
    refine ⟨α, hα, fun w hw_per hw_c1 hcon hod ↦ ?_⟩
    let w' : E := ⟨w, hw_per, hw_c1, hod⟩
    have hcon' := (constrainedSpace_iff _ _).mp hcon
    exact hcoerc_con w' ((hBψ₁_pair w').trans hcon'.1) ((hBψ₂_pair w').trans hcon'.2)

/-- **Lemma 6** (`lem-stab-2`, lines 717–776): for $c \in (1, c_*)$, the constrained quadratic form
of $\mathcal{L}$ on $\mathcal{X}_c \cap \{\eta'\}^\perp$ is uniformly $H^1_{\mathrm{per}}$-coercive
if and only if $\mathcal{M}'(c) < 0$. -/
theorem lemma_6_constrained_positivity {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    (∃ α > 0, ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → ContDiff ℝ 1 w →
      ConstrainedSpace η w → l2InnerPer (deriv η) w = 0 →
      α * h1PerNormSq w ≤ slQuadForm (slCoeffP c η) (slCoeffQ η) w) ↔
    deriv waveMass c < 0 := by
  dsimp only
  set η := smoothWave c; set p := slCoeffP c η; set q := slCoeffQ η
  obtain ⟨hper, _, _, _, _, hp_sm, _, _, _, _, hq_sm, _⟩ := smoothWave_sl_coeff_props hc
  obtain ⟨hd1_per, _, hd1_sm, _, hd1_norm_pos, hd1_con⟩ := deriv_smoothWave_props hc
  have hd2_cont : Continuous (deriv (deriv η)) := (cd_top_deriv hd1_sm).continuous
  obtain ⟨hpos, hzero, hneg⟩ := lemma_6_constrained_trichotomy hc
  refine ⟨fun ⟨α, hα, hcoerc⟩ ↦ ?_, hneg⟩
  rcases lt_trichotomy (deriv waveMass c) 0 with hlt | heq | hgt
  · exact hlt
  · obtain ⟨v₀, hv₀_per, hv₀_c2, hv₀_con, hv₀_ne, hv₀_od, hv₀_q0, _⟩ := hzero heq
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv₀_ne
    obtain ⟨hy₀_mem, _, hy₀_eq⟩ := toIocMod_symm_Ioc Real.pi_pos x₀
    have hv₀_y0 : v₀ (toIocMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) x₀) ≠ 0 := by
      rwa [hy₀_eq, hv₀_per.zsmul] at hx₀
    have hnorm_pos : 0 < h1PerNormSq v₀ := by
      refine lt_of_lt_of_le
        (l2InnerPer_self_pos_of_ne_zero hv₀_c2.continuous (Ioc_subset_Icc_self hy₀_mem) hv₀_y0)
        (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hv₀_c2.continuous.mul hv₀_c2.continuous).intervalIntegrable _ _)
          (((hv₀_c2.continuous.pow 2).add
            ((cd_step hv₀_c2).continuous.pow 2)).intervalIntegrable _ _)
          fun t _ ↦ by linarith [sq_nonneg (deriv v₀ t)])
    have := hcoerc v₀ hv₀_per (hv₀_c2.of_le (by norm_num)) hv₀_con hv₀_od
    nlinarith
  · obtain ⟨v, hv_per, hv_c1, hv_con, hv_neg⟩ := hpos hgt
    set β := l2InnerPer (deriv η) v / l2InnerPer (deriv η) (deriv η)
    let v_perp : ℝ → ℝ := fun u ↦ v u - β * deriv η u
    have hv_perp_per : Function.Periodic v_perp (2 * Real.pi) := fun u ↦ by
      dsimp [v_perp]; rw [hv_per u, hd1_per u]
    have hv_perp_c1 : ContDiff ℝ 1 v_perp :=
      hv_c1.sub (contDiff_const.mul (hd1_sm.of_le (by norm_num)))
    have hv_perp_od : l2InnerPer (deriv η) v_perp = 0 := by
      rw [l2InnerPer_def, show (fun u ↦ deriv η u * v_perp u) =
        fun u ↦ deriv η u * v u - β * (deriv η u * deriv η u) from funext fun u ↦ by
          dsimp [v_perp]; ring,
        intervalIntegral.integral_sub (f := fun u ↦ deriv η u * v u)
          (g := fun u ↦ β * (deriv η u * deriv η u))
          ((hd1_sm.continuous.mul hv_c1.continuous).intervalIntegrable _ _)
          ((continuous_const.mul (hd1_sm.continuous.mul hd1_sm.continuous)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul (r := β), ← l2InnerPer_def, ← l2InnerPer_def]
      dsimp [β]; rw [div_mul_cancel₀ _ hd1_norm_pos.ne', sub_self]
    have hv_con' := (constrainedSpace_iff _ _).mp hv_con
    have hd1_con' := (constrainedSpace_iff _ _).mp hd1_con
    have hv_perp_con : ConstrainedSpace η v_perp := by
      refine (constrainedSpace_iff _ _).mpr ⟨?_, ?_⟩
      · rw [l2InnerPer_def, show (fun u ↦ (1 : ℝ) * v_perp u) =
          fun u ↦ 1 * v u - β * (1 * deriv η u) from funext fun u ↦ by dsimp [v_perp]; ring,
          intervalIntegral.integral_sub (f := fun u ↦ 1 * v u)
            (g := fun u ↦ β * (1 * deriv η u))
            ((continuous_const.mul hv_c1.continuous).intervalIntegrable _ _)
            ((continuous_const.mul (continuous_const.mul hd1_sm.continuous)).intervalIntegrable
              _ _),
          intervalIntegral.integral_const_mul (r := β), ← l2InnerPer_def, ← l2InnerPer_def,
          hv_con'.1, hd1_con'.1]; ring
      · rw [l2InnerPer_def, show (fun u ↦ deriv (deriv η) u * v_perp u) =
          fun u ↦ deriv (deriv η) u * v u - β * (deriv (deriv η) u * deriv η u) from
            funext fun u ↦ by dsimp [v_perp]; ring,
          intervalIntegral.integral_sub (f := fun u ↦ deriv (deriv η) u * v u)
            (g := fun u ↦ β * (deriv (deriv η) u * deriv η u))
            ((hd2_cont.mul hv_c1.continuous).intervalIntegrable _ _)
            ((continuous_const.mul (hd2_cont.mul hd1_sm.continuous)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul (r := β), ← l2InnerPer_def, ← l2InnerPer_def,
          hv_con'.2, hd1_con'.2]; ring
    have hq_eq : slQuadForm p q v_perp = slQuadForm p q v := by
      rw [show v_perp = fun u ↦ v u + (-β * deriv η u) from funext fun u ↦ by dsimp [v_perp]; ring,
        slQuadForm_add hp_sm.continuous hq_sm.continuous hv_c1
          (contDiff_const.mul (hd1_sm.of_le (by norm_num))),
        slBilinearForm_symm p q v _,
        slBilinearForm_smul_left (hd1_sm.of_le (by norm_num)) (-β),
        slQuadForm_smul (hd1_sm.of_le (by norm_num)) (-β),
        slQuadForm_def p q (deriv η)]
      have hd1_sl : ∀ x, -deriv (fun t ↦ p t * deriv (deriv η) t) x + q x * deriv η x = 0 :=
        fun x ↦ by rw [← linOp_eq_slOp]; exact linOp_deriv_smoothWave_eq_zero hc x
      have hB_d1 : ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → ContDiff ℝ 1 w →
          slBilinearForm p q (deriv η) w = 0 := fun w hw_p hw_c ↦ by
        rw [slBilinearForm_eq_integral_op
          (fun u ↦ by rw [slCoeffP_def, slCoeffP_def, hper u])
          hd1_per hw_p (hp_sm.of_le (by norm_num)) hq_sm.continuous
          (hd1_sm.of_le (by norm_num)) hw_c]
        have hd1_sl' : ∀ x,
            -deriv (fun t ↦ slCoeffP c (smoothWave c) t * deriv (deriv (smoothWave c)) t) x +
              slCoeffQ (smoothWave c) x * deriv (smoothWave c) x = 0 := hd1_sl
        simp_rw [hd1_sl']; simp
      rw [hB_d1 v hv_per hv_c1, hB_d1 (deriv η) hd1_per (hd1_sm.of_le (by norm_num))]; ring
    have hnn : 0 ≤ α * h1PerNormSq v_perp := mul_nonneg hα.le
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
        fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hcoerc_v := hcoerc v_perp hv_perp_per hv_perp_c1 hv_perp_con hv_perp_od
    change α * h1PerNormSq v_perp ≤ slQuadForm p q v_perp at hcoerc_v
    change slQuadForm p q v < 0 at hv_neg
    linarith

/-- Unconditional constrained coercivity of $\mathcal{L}|_{\mathcal{X}_c \cap \{\eta'\}^\perp}$
for every smooth single-lobe wave speed $c \in (1, c_*)$, combining Lemma 6 (`lem-stab-2`) with
Lemma 7 (`lem-stab-3`, `deriv_waveMass_neg`). -/
theorem lemma_6_constrained_positivity_of_smooth {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    let η := smoothWave c
    ∃ α > 0, ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → ContDiff ℝ 1 w →
      ConstrainedSpace η w → l2InnerPer (deriv η) w = 0 →
      α * h1PerNormSq w ≤ slQuadForm (slCoeffP c η) (slCoeffQ η) w :=
  (lemma_6_constrained_positivity hc).mpr (deriv_waveMass_neg hc)

end Papers.arxiv_2406_06722
