module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.BilevelSmoothingConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Concrete Non-Vacuity Witnesses for Entropic and Bilevel Smoothing

Joint non-vacuity witnesses on `ℝ` verifying that all hypotheses of the unbounded entropic gradient
consistency framework (`witness_entropicUnbounded_gradConsistent`) and the compact entropic bilevel
stationarity convergence theorems under bounded multipliers
(`witness_entropicCompact_bilevel_stationary`) and `ENNAMCQ`
(`witness_entropicCompact_bilevel_stationary_ennamcq`) hold simultaneously on non-degenerate
concrete problems.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma hasStrictFDerivAt_of_contDiff_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) (z₀ : H) :
    HasStrictFDerivAt φ (innerSL ℝ (gradient φ z₀)) z₀ := by
  have hgrad : ∀ z : H, HasGradientAt φ (gradient φ z) z :=
    fun z ↦ (hφ.differentiable one_ne_zero z).hasGradientAt
  have hgrad_cont : Continuous (gradient φ) :=
    continuousOn_univ.1 (continuousOn_gradient_of_contDiffOn isOpen_univ hφ.contDiffOn)
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall fun z ↦ (hgrad z).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp))
    ((innerSL ℝ).continuous.continuousAt.comp hgrad_cont.continuousAt)

private lemma isGradientConsistentOn_const_of_contDiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsGradientConsistentOn Set.univ φ (fun _ ↦ φ) := by
  have hgrad_cont : Continuous (gradient φ) :=
    continuousOn_univ.1 (continuousOn_gradient_of_contDiffOn isOpen_univ hφ.contDiffOn)
  refine ⟨isOpen_univ, hφ.continuous.continuousOn,
    ⟨fun _ _ ↦ hφ.contDiffOn, fun z₀ _ ↦ (hφ.continuous.continuousAt.tendsto).comp tendsto_fst⟩,
    fun z₀ _ ↦ ?_⟩
  refine ⟨⟨gradient φ z₀, mem_gradOuterLimit_iff.2
    ⟨fun _ ↦ z₀, fun k ↦ 1 / ((k : ℝ) + 1), tendsto_const_nhds,
      fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds⟩⟩, ?_⟩
  intro ξ hξ
  obtain ⟨z, _, hz_lim, _, _, hgrad_lim⟩ := mem_gradOuterLimit_iff.1 hξ
  have heq : ξ = gradient φ z₀ :=
    tendsto_nhds_unique hgrad_lim (hgrad_cont.continuousAt.tendsto.comp hz_lim)
  rw [heq, (hasStrictFDerivAt_of_contDiff_one hφ z₀).clarkeGradSubdiff_eq_singleton]
  exact mem_singleton _

private lemma integrableOn_add_one_rpow_Ici {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun y : ℝ ↦ (y + 1) ^ p) (Ici 0) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ (y + 1) ^ p) (Icc 0 1) :=
    (ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ Or.inl (by change y + 1 ≠ 0; linarith [hy.1])).integrableOn_Icc
  have h2 : IntegrableOn (fun y : ℝ ↦ (y + 1) ^ p) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).mono' ?_ ?_
    · exact ((ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn
        fun y hy ↦ Or.inl (by change y + 1 ≠ 0; linarith [mem_Ioi.1 hy])).aestronglyMeasurable
        measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy1 : 1 < y := hy
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hy1) (by linarith) (by linarith)
  refine (h1.union h2).mono_set fun y hy ↦ ?_
  rcases le_or_gt y 1 with hle | hgt
  · exact Or.inl ⟨hy, hle⟩
  · exact Or.inr hgt

private lemma quad_hasGradientAt_slice_fst (x y : ℝ) :
    HasGradientAt (fun x' ↦ (x' - y) ^ 2) (2 * (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasDerivAt_id x).sub_const y).mul ((hasDerivAt_id x).sub_const y)
  convert h1.hasFDerivAt using 1
  · ext x'; simp [sq]
  · ext; simp [InnerProductSpace.toDual_apply_apply]; ring

private lemma quad_hasGradientAt (z : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (w.fst - w.snd) ^ 2)
      (WithLp.toLp 2 (2 * (z.fst - z.snd), -2 * (z.fst - z.snd))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have hd := (L.hasFDerivAt (x := z)).mul (L.hasFDerivAt (x := z))
  convert hd using 1
  · ext v; simp only [L, sq]; rfl
  · ext v; simp [L, InnerProductSpace.toDual_apply_apply]; ring

private lemma quad_isUniformPartialGradConsistentOn (Y : Set ℝ) :
    IsUniformPartialGradConsistentOn Set.univ Y
      (fun z : WithLp 2 (ℝ × ℝ) ↦ (z.fst - z.snd) ^ 2)
      (fun _ (z : WithLp 2 (ℝ × ℝ)) ↦ (z.fst - z.snd) ^ 2) := by
  intro x₀ _ ε hε
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ μ _ y _ ↦ ?_⟩
  have hstrict : HasStrictFDerivAt (fun x' ↦ (x' - y) ^ 2) (innerSL ℝ (2 * (x - y))) x :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall fun x' ↦
        (quad_hasGradientAt_slice_fst x' y).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp))
      ((innerSL ℝ).continuous.continuousAt.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt))
  refine ⟨2 * (x - y), mem_partialClarkeGradX_iff.2
    (hstrict.clarkeGradSubdiff_eq_singleton.symm ▸ mem_singleton _), ?_⟩
  change dist (gradient (fun x' ↦ (x' - y) ^ 2) x) (2 * (x - y)) < ε
  rw [(quad_hasGradientAt_slice_fst x y).gradient, dist_self]
  exact hε

private lemma quad_gibbs_bound_at (x₀ : ℝ) :
    let Y : Set ℝ := Ici 0
    let Yμ : ℝ → Set ℝ := fun μ ↦ Icc 0 μ⁻¹
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
    HasGibbsDominatingOnClosed volume Y Yμ g gμ x₀ ∧
      HasGibbsGradDominatingOnClosed volume Y Yμ g gμ x₀ := by
  dsimp only
  let Y : Set ℝ := Ici (0 : ℝ)
  let Yμ : ℝ → Set ℝ := fun μ ↦ Icc (0 : ℝ) μ⁻¹
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  let y₀ : ℝ := max x₀ 0
  have hy₀_Y : y₀ ∈ Y := le_max_right x₀ 0
  have hy₀_abs : y₀ ≤ |x₀| := max_le (le_abs_self x₀) (abs_nonneg x₀)
  have hy₀_sub_abs : |y₀ - x₀| ≤ |x₀| := by
    rcases le_or_gt 0 x₀ with hx₀ | hx₀
    · simp [y₀, max_eq_left hx₀]
    · simp [y₀, max_eq_right hx₀.le]
  have hy₀_min : y₀ ∈ bilevelArgminSet Y g x₀ := by
    refine mem_bilevelArgminSet_iff.2 ⟨hy₀_Y, fun y hy ↦ ?_⟩
    change (x₀ - y₀) ^ 2 ≤ (x₀ - y) ^ 2
    rcases le_or_gt 0 x₀ with hx₀ | hx₀
    · have : y₀ = x₀ := max_eq_left hx₀
      rw [this, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · have : y₀ = 0 := max_eq_right hx₀.le
      have hy0 : 0 ≤ y := hy
      rw [this]; nlinarith
  have hgap : ∀ y ∈ Y, (y - y₀) ^ 2 ≤ (x₀ - y) ^ 2 - (x₀ - y₀) ^ 2 := by
    intro y hy
    rcases le_or_gt 0 x₀ with hx₀ | hx₀
    · have : y₀ = x₀ := max_eq_left hx₀
      rw [this, sub_self, zero_pow two_ne_zero, sub_zero]
      have : (x₀ - y) ^ 2 = (y - x₀) ^ 2 := by ring
      rw [this]
    · have : y₀ = 0 := max_eq_right hx₀.le
      have hy0 : 0 ≤ y := hy
      rw [this]; nlinarith
  have hα_ub : ∀ (Z : Set ℝ), IsClosed Z → Z ⊆ Y \ bilevelArgminSet Y g x₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ y ∈ Z,
        entropicUnboundedGibbs volume Yμ gμ p.2 p.1 y ≤ C * (y + 1) ^ (-4 : ℝ) := by
    intro Z hZ_cl hZ_sub
    have hy₀_not : y₀ ∉ Z := fun h ↦ (hZ_sub h).2 hy₀_min
    obtain ⟨rZ, hrZ_pos, hrZ_disj⟩ := Metric.isOpen_iff.1 hZ_cl.isOpen_compl y₀ hy₀_not
    have hrZ : ∀ y ∈ Z, rZ ≤ |y - y₀| := fun y hyZ ↦ by
      by_contra hlt
      push Not at hlt
      exact hrZ_disj (by simpa [Metric.mem_ball, Real.dist_eq] using hlt) hyZ
    let r₁ : ℝ := min rZ 1
    have hr₁_pos : 0 < r₁ := lt_min hrZ_pos zero_lt_one
    have hr₁_le : r₁ ≤ 1 := min_le_right rZ 1
    let κ : ℝ := min (1 / 2) (r₁ / (2 * |x₀| + 1))
    have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
    let c₁ : ℝ := min (r₁ ^ 2 / 4) (κ ^ 2 / 4)
    have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
    let c₀ : ℝ := min (r₁ / 4) (1 / (4 * (|x₀| + 1)))
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    let δx : ℝ := min (r₁ / 4) (1 / 2)
    let δμ : ℝ := min 1 (1 / (y₀ + 1))
    have hδx_pos : 0 < δx := lt_min (by positivity) (by norm_num)
    have hδμ_pos : 0 < δμ := lt_min zero_lt_one (by positivity)
    let C : ℝ := 8 * Real.exp (1 / 2) / (c₀ * c₁ ^ 2)
    refine ⟨C, by positivity, Filter.mem_prod_iff.2 ⟨Metric.ball x₀ δx,
      Metric.ball_mem_nhds x₀ hδx_pos, Ioo 0 δμ, Ioo_mem_nhdsGT hδμ_pos, ?_⟩⟩
    rintro ⟨x, μ⟩ ⟨hx, hμ⟩ y hyZ
    dsimp only
    have hy0 : 0 ≤ y := (hZ_sub hyZ).1
    have hy_ge : r₁ ≤ |y - y₀| := (min_le_left rZ 1).trans (hrZ y hyZ)
    have hy_κ : κ * y ≤ |y - y₀| := by
      rcases le_or_gt y (2 * |x₀| + 1) with hle | hgt
      · calc κ * y ≤ (r₁ / (2 * |x₀| + 1)) * (2 * |x₀| + 1) :=
            mul_le_mul (min_le_right _ _) hle hy0 (by positivity)
          _ = r₁ := div_mul_cancel₀ _ (by positivity)
          _ ≤ |y - y₀| := hy_ge
      · have hsub : y / 2 ≤ y - y₀ := by linarith
        calc κ * y ≤ (1 / 2) * y := mul_le_mul_of_nonneg_right (min_le_left _ _) hy0
          _ = y / 2 := by ring
          _ ≤ y - y₀ := hsub
          _ ≤ |y - y₀| := le_abs_self _
    have hc₁_sq : c₁ * (y + 1) ^ 2 ≤ (y - y₀) ^ 2 := by
      have h1 : (y + 1) ^ 2 ≤ 2 * y ^ 2 + 2 := by nlinarith [sq_nonneg (y - 1)]
      have h2 : 2 * c₁ ≤ r₁ ^ 2 / 2 := by linarith [min_le_left (r₁ ^ 2 / 4) (κ ^ 2 / 4)]
      have h3 : 2 * c₁ ≤ κ ^ 2 / 2 := by linarith [min_le_right (r₁ ^ 2 / 4) (κ ^ 2 / 4)]
      have h4 : (κ * y) ^ 2 ≤ (y - y₀) ^ 2 := by
        rw [← sq_abs (y - y₀)]; nlinarith [abs_nonneg (y - y₀), mul_nonneg hκ_pos.le hy0]
      have h5 : r₁ ^ 2 ≤ (y - y₀) ^ 2 := by
        rw [← sq_abs (y - y₀)]; nlinarith [abs_nonneg (y - y₀), hr₁_pos.le]
      calc c₁ * (y + 1) ^ 2 ≤ c₁ * (2 * y ^ 2 + 2) := mul_le_mul_of_nonneg_left h1 hc₁_pos.le
        _ = (2 * c₁) * y ^ 2 + 2 * c₁ := by ring
        _ ≤ (κ ^ 2 / 2) * y ^ 2 + r₁ ^ 2 / 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h3 (sq_nonneg y)) h2
        _ = (κ * y) ^ 2 / 2 + r₁ ^ 2 / 2 := by ring
        _ ≤ (y - y₀) ^ 2 / 2 + (y - y₀) ^ 2 / 2 := by linarith
        _ = (y - y₀) ^ 2 := by ring
    have hx_r₁ : |x - x₀| < r₁ / 4 := by
      have h := Metric.mem_ball.1 hx
      rw [Real.dist_eq] at h
      exact h.trans_le (min_le_left _ _)
    have hμ_lt_one : μ < 1 := hμ.2.trans_le (min_le_left _ _)
    have hμ_inv : y₀ + 1 ≤ μ⁻¹ := by
      have hle : μ ≤ 1 / (y₀ + 1) := hμ.2.le.trans (min_le_right _ _)
      rw [← one_div, le_div_iff₀ hμ.1]
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ y₀ + 1)
      rw [mul_one_div_cancel (by positivity)] at hmul
      linarith
    let w : ℝ := μ * c₀
    have hw_pos : 0 < w := mul_pos hμ.1 hc₀_pos
    have hsub_Icc : Icc y₀ (y₀ + w) ⊆ Yμ μ := fun y' hy' ↦ by
      refine ⟨hy₀_Y.trans hy'.1, hy'.2.trans ?_⟩
      have hw_le : w ≤ 1 / 4 := by
        have h1 : c₀ ≤ 1 / 4 := (min_le_left _ _).trans (by linarith)
        nlinarith [hμ.1, hμ_lt_one]
      linarith
    have hIcc_int : IntegrableOn (fun y' : ℝ ↦ Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y'))))
        (Icc y₀ (y₀ + w)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))
        ).continuousOn.integrableOn_Icc
    have hdiff_sq : ∀ y' ∈ Icc y₀ (y₀ + w),
        c₁ / 2 * (y + 1) ^ 2 - μ / 2 ≤ (x - y) ^ 2 - (x - y') ^ 2 := fun y' hy' ↦ by
      have hpart1 : (y - y₀) ^ 2 / 2 ≤ (x - y) ^ 2 - (x - y₀) ^ 2 := by
        have hid1 : (x - y) ^ 2 - (x - y₀) ^ 2 =
            ((x₀ - y) ^ 2 - (x₀ - y₀) ^ 2) - 2 * (x - x₀) * (y - y₀) := by ring
        have hbd1 : |2 * (x - x₀) * (y - y₀)| ≤ (y - y₀) ^ 2 / 2 := by
          rw [abs_mul, abs_mul, Nat.abs_ofNat]
          have h1 : 2 * |x - x₀| ≤ r₁ / 2 := by linarith
          calc 2 * |x - x₀| * |y - y₀| ≤ (r₁ / 2) * |y - y₀| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ (|y - y₀| / 2) * |y - y₀| :=
                mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ = (y - y₀) ^ 2 / 2 := by rw [div_mul_eq_mul_div, ← sq, sq_abs]
        have h1 := (le_abs_self (2 * (x - x₀) * (y - y₀))).trans hbd1
        have h2 := hgap y hy0
        rw [hid1]
        linarith
      have hpart2 : |(x - y') ^ 2 - (x - y₀) ^ 2| ≤ μ / 2 := by
        have hid2 : (x - y') ^ 2 - (x - y₀) ^ 2 =
            (y' - y₀) * ((y' - y₀) + 2 * (y₀ - x₀) - 2 * (x - x₀)) := by ring
        have hy'_sub : 0 ≤ y' - y₀ := sub_nonneg.2 hy'.1
        have hy'_le_μ : y' - y₀ ≤ μ / (4 * (|x₀| + 1)) := by
          have h1 : c₀ ≤ 1 / (4 * (|x₀| + 1)) := min_le_right _ _
          have h2 : μ * c₀ ≤ μ * (1 / (4 * (|x₀| + 1))) := mul_le_mul_of_nonneg_left h1 hμ.1.le
          have h3 : μ * (1 / (4 * (|x₀| + 1))) = μ / (4 * (|x₀| + 1)) := by ring
          linarith [hy'.2]
        have hy'_le_q : y' - y₀ ≤ 1 / 4 := by
          have h1 : c₀ ≤ 1 / 4 := (min_le_left _ _).trans (by linarith)
          nlinarith [hy'.2, hμ_lt_one]
        have hfac : |(y' - y₀) + 2 * (y₀ - x₀) - 2 * (x - x₀)| ≤ 2 * (|x₀| + 1) := by
          have htri := (abs_sub ((y' - y₀) + 2 * (y₀ - x₀)) (2 * (x - x₀))).trans
            (add_le_add (abs_add_le (y' - y₀) (2 * (y₀ - x₀))) le_rfl)
          rw [abs_of_nonneg hy'_sub, abs_mul, Nat.abs_ofNat, abs_mul, Nat.abs_ofNat] at htri
          linarith
        rw [hid2, abs_mul, abs_of_nonneg hy'_sub]
        calc (y' - y₀) * |(y' - y₀) + 2 * (y₀ - x₀) - 2 * (x - x₀)|
            ≤ (μ / (4 * (|x₀| + 1))) * (2 * (|x₀| + 1)) :=
              mul_le_mul hy'_le_μ hfac (abs_nonneg _) (div_nonneg hμ.1.le (by positivity))
          _ = μ / 2 := by field_simp [show (|x₀| + 1 : ℝ) ≠ 0 by positivity]; norm_num
      have h2 := (le_abs_self ((x - y') ^ 2 - (x - y₀) ^ 2)).trans hpart2
      linarith
    have hpt : ∀ y' ∈ Icc y₀ (y₀ + w),
        Real.exp (-μ⁻¹ * (x - y) ^ 2) * Real.exp (-1 / 2) *
            Real.exp (c₁ / 2 * (y + 1) ^ 2 / μ) ≤
          Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y'))) := fun y' hy' ↦ by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left (hdiff_sq y' hy') (inv_nonneg.2 hμ.1.le)
      change μ⁻¹ * (c₁ / 2 * (y + 1) ^ 2 - μ / 2) ≤ μ⁻¹ * ((x - y) ^ 2 - (x - y') ^ 2) at h1
      change -μ⁻¹ * (x - y) ^ 2 + (-1 / 2) + c₁ / 2 * (y + 1) ^ 2 / μ ≤
        -μ⁻¹ * (x - y') ^ 2
      have hid : μ⁻¹ * (c₁ / 2 * (y + 1) ^ 2 - μ / 2) =
          -1 / 2 + c₁ / 2 * (y + 1) ^ 2 / μ := by field_simp [hμ.1.ne']; ring
      linarith
    have hge := setIntegral_ge_of_const_le measurableSet_Icc (by simp) hpt hIcc_int
    rw [smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)] at hge
    have hYμ_int : IntegrableOn (fun y' : ℝ ↦ Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y'))))
        (Yμ μ) volume :=
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))
        ).continuousOn.integrableOn_Icc
    have hmono := setIntegral_mono_set hYμ_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hsub_Icc.eventuallySubset
    have hpart_ge : w * Real.exp (-μ⁻¹ * (x - y) ^ 2) * Real.exp (-1 / 2) *
          Real.exp (c₁ / 2 * (y + 1) ^ 2 / μ) ≤
        entropicPartitionIntegral volume (Yμ μ) gμ μ x := by
      rw [entropicPartitionIntegral_apply]
      linarith [hge.trans hmono]
    rw [entropicUnboundedGibbs_apply, entropicCompactGibbs_apply]
    have hnum_eq : Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) =
        Real.exp (-μ⁻¹ * (x - y) ^ 2) := by simp [gμ, g]
    rw [hnum_eq]
    have hstep1 : Real.exp (-μ⁻¹ * (x - y) ^ 2) /
          entropicPartitionIntegral volume (Yμ μ) gμ μ x ≤
        Real.exp (-μ⁻¹ * (x - y) ^ 2) /
          (w * Real.exp (-μ⁻¹ * (x - y) ^ 2) * Real.exp (-1 / 2) *
            Real.exp (c₁ / 2 * (y + 1) ^ 2 / μ)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos (mul_pos (mul_pos hw_pos (Real.exp_pos _)) (Real.exp_pos _))
          (Real.exp_pos _)) hpart_ge
    have hcancel : Real.exp (-μ⁻¹ * (x - y) ^ 2) /
          (w * Real.exp (-μ⁻¹ * (x - y) ^ 2) * Real.exp (-1 / 2) *
            Real.exp (c₁ / 2 * (y + 1) ^ 2 / μ)) =
        (w * Real.exp (-1 / 2) * Real.exp (c₁ / 2 * (y + 1) ^ 2 / μ))⁻¹ := by
      have hexp_ne : Real.exp (-μ⁻¹ * (x - y) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hw_pos.ne', hexp_ne, (Real.exp_pos (-1 / 2 : ℝ)).ne',
        (Real.exp_pos (c₁ / 2 * (y + 1) ^ 2 / μ)).ne']
    have hexp_u : (c₁ / 2 * (y + 1) ^ 2 / μ) ^ 2 ≤
        2 * Real.exp (c₁ / 2 * (y + 1) ^ 2 / μ) := by
      have hnn : 0 ≤ c₁ / 2 * (y + 1) ^ 2 / μ :=
        div_nonneg (mul_nonneg (div_nonneg hc₁_pos.le (by norm_num)) (sq_nonneg _)) hμ.1.le
      have h1 := Real.sum_le_exp_of_nonneg hnn 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      norm_num at h1
      linarith
    have hy1_pos : 0 < y + 1 := by linarith
    have hrpow : (y + 1) ^ (-4 : ℝ) = ((y + 1) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy1_pos.le,
        Real.rpow_natCast]
    refine hstep1.trans (hcancel.le.trans ?_)
    rw [hrpow, inv_le_iff_one_le_mul₀ (by positivity)]
    have hprod_ge : ((μ * c₀) * Real.exp (-1 / 2) *
          ((c₁ / 2 * (y + 1) ^ 2 / μ) ^ 2 / 2)) * (C * ((y + 1) ^ 4)⁻¹) ≤
        (w * Real.exp (-1 / 2) * Real.exp (c₁ / 2 * (y + 1) ^ 2 / μ)) *
          (C * ((y + 1) ^ 4)⁻¹) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hid_alg : ((μ * c₀) * Real.exp (-1 / 2) * ((c₁ / 2 * (y + 1) ^ 2 / μ) ^ 2 / 2)) *
          (C * ((y + 1) ^ 4)⁻¹) = μ⁻¹ := by
      have hexp_inv : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      dsimp only [C]
      calc ((μ * c₀) * Real.exp (-1 / 2) * ((c₁ / 2 * (y + 1) ^ 2 / μ) ^ 2 / 2)) *
            (8 * Real.exp (1 / 2) / (c₀ * c₁ ^ 2) * ((y + 1) ^ 4)⁻¹)
          = (Real.exp (-1 / 2) * Real.exp (1 / 2)) *
              (c₀ * c₁ ^ 2 / (c₀ * c₁ ^ 2)) * ((y + 1) ^ 4 * ((y + 1) ^ 4)⁻¹) * μ⁻¹ := by
              field_simp [hμ.1.ne', hc₀_pos.ne', hc₁_pos.ne', hy1_pos.ne']; ring
        _ = μ⁻¹ := by
              rw [hexp_inv, div_self (by positivity), mul_inv_cancel₀ (by positivity)]; ring
    rw [hid_alg] at hprod_ge
    have h1_le : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ.1).2 hμ_lt_one.le
    linarith
  refine ⟨hasGibbsDominatingOnClosed_iff.2 fun Z hZ_cl hZ_sub ↦ ?_,
    hasGibbsGradDominatingOnClosed_iff.2 fun Z hZ_cl hZ_sub ↦ ?_⟩
  · obtain ⟨C, _, hα_ev⟩ := hα_ub Z hZ_cl hZ_sub
    refine ⟨fun y ↦ C * (y + 1) ^ (-4 : ℝ), ?_, hα_ev⟩
    exact ((integrableOn_add_one_rpow_Ici (by norm_num : (-4 : ℝ) < -1)).mono_set
      fun y hyZ ↦ (hZ_sub hyZ).1).const_mul C
  · obtain ⟨C, hC_pos, hα_ev⟩ := hα_ub Z hZ_cl hZ_sub
    refine ⟨fun y ↦ (2 * C * (|x₀| + 1)) * (y + 1) ^ (-3 : ℝ), ?_, ?_⟩
    · exact ((integrableOn_add_one_rpow_Ici (by norm_num : (-3 : ℝ) < -1)).mono_set
        fun y hyZ ↦ (hZ_sub hyZ).1).const_mul (2 * C * (|x₀| + 1))
    · filter_upwards [hα_ev,
        tendsto_fst.eventually (Metric.ball_mem_nhds x₀ one_half_pos)] with p hp hx y hyZ
      have hy0 : 0 ≤ y := (hZ_sub hyZ).1
      have hy1_pos : 0 < y + 1 := by linarith
      have hx_abs : |p.1 - x₀| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hgrad_eq : (gradient (gμ p.2) (WithLp.toLp 2 (p.1, y))).fst = 2 * (p.1 - y) := by
        rw [(quad_hasGradientAt (WithLp.toLp 2 (p.1, y))).gradient]; rfl
      have hnorm_le : ‖(gradient (gμ p.2) (WithLp.toLp 2 (p.1, y))).fst‖ ≤
          2 * (|x₀| + 1) * (y + 1) := by
        rw [hgrad_eq, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
        have hx_le : |p.1| ≤ |x₀| + 1 := by
          have := abs_add_le (p.1 - x₀) x₀
          have heq : p.1 - x₀ + x₀ = p.1 := by ring
          rw [heq] at this; linarith
        have hsub : |p.1 - y| ≤ |p.1| + |y| := abs_sub _ _
        rw [abs_of_nonneg hy0] at hsub
        nlinarith [abs_nonneg x₀]
      have hrpow_rel : (y + 1) ^ (-4 : ℝ) * (y + 1) = (y + 1) ^ (-3 : ℝ) := by
        have hr4 : (y + 1) ^ (-4 : ℝ) = ((y + 1) ^ 4)⁻¹ := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy1_pos.le,
            Real.rpow_natCast]
        have hr3 : (y + 1) ^ (-3 : ℝ) = ((y + 1) ^ 3)⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy1_pos.le,
            Real.rpow_natCast]
        rw [hr4, hr3]; field_simp [hy1_pos.ne']
      calc entropicUnboundedGibbs volume Yμ gμ p.2 p.1 y *
            ‖(gradient (gμ p.2) (WithLp.toLp 2 (p.1, y))).fst‖
          ≤ (C * (y + 1) ^ (-4 : ℝ)) * (2 * (|x₀| + 1) * (y + 1)) :=
            mul_le_mul (hp y hyZ) hnorm_le (norm_nonneg _) (by positivity)
        _ = (2 * C * (|x₀| + 1)) * ((y + 1) ^ (-4 : ℝ) * (y + 1)) := by ring
        _ = (2 * C * (|x₀| + 1)) * (y + 1) ^ (-3 : ℝ) := by rw [hrpow_rel]

private lemma compact_quad_entropicValue_nonneg (k : ℕ) :
    0 ≤ entropicCompactValueFun volume (Icc (0 : ℝ) 1)
      (fun _ (z : WithLp 2 (ℝ × ℝ)) ↦ (z.fst - z.snd) ^ 2) (1 / ((k : ℝ) + 1)) 0 := by
  let Y : Set ℝ := Icc 0 1
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_fst.sub contDiff_snd).pow 2).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hμ_pos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
  have hZg_le : entropicPartitionIntegral volume Y gμ (1 / ((k : ℝ) + 1)) 0 ≤ 1 := by
    have hpt : ∀ y ∈ Y,
        Real.exp (-(1 / ((k : ℝ) + 1))⁻¹ * gμ (1 / ((k : ℝ) + 1)) (WithLp.toLp 2 (0, y))) ≤ 1 :=
      fun y _ ↦ by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_nonneg.2 hμ_pos.le)) (sq_nonneg _)
    have hint_le := setIntegral_mono_on
      (integrableOn_exp_slice (ν := volume) isCompact_Icc measurableSet_Icc (by simp) _
        (hg_cd.continuous.continuousOn.comp
          (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun _ _ ↦ mem_univ _))
      (integrableOn_const (μ := volume) (by simp)) measurableSet_Icc hpt
    simpa [entropicPartitionIntegral_apply, Y, Real.volume_real_Icc] using hint_le
  have hZ_pos : 0 < entropicPartitionIntegral volume Y gμ (1 / ((k : ℝ) + 1)) 0 :=
    entropicPartitionIntegral_pos (ν := volume) isCompact_Icc
      (hasFullMeasureSupport_Icc zero_lt_one).measure_pos (by simp) hμ_pos
      (hg_cd.continuous.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun _ _ ↦ mem_univ _)
  rw [entropicCompactValueFun_apply]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hμ_pos.le) (Real.log_nonpos hZ_pos.le hZg_le)

private lemma compact_quad_bilevelValue_zero :
    bilevelValueFun (Icc (0 : ℝ) 1) (fun z : WithLp 2 (ℝ × ℝ) ↦ (z.fst - z.snd) ^ 2) 0 = 0 := by
  have hmin : (0 : ℝ) ∈ bilevelArgminSet (Icc (0 : ℝ) 1)
      (fun z : WithLp 2 (ℝ × ℝ) ↦ (z.fst - z.snd) ^ 2) 0 :=
    mem_bilevelArgminSet_iff.2 ⟨⟨le_rfl, zero_le_one⟩, fun y _ ↦ by
      change ((0 : ℝ) - 0) ^ 2 ≤ ((0 : ℝ) - y) ^ 2; simp [sq_nonneg]⟩
  simpa using bilevelValueFun_eq_of_mem_bilevelArgminSet hmin

private lemma compact_quad_bilevelValue_isLocallyLipschitzAt_zero :
    VariationalAnalysis.IsLocallyLipschitzAt
      (bilevelValueFun (Icc (0 : ℝ) 1) (fun z : WithLp 2 (ℝ × ℝ) ↦ (z.fst - z.snd) ^ 2)) 0 := by
  let Y : Set ℝ := Icc 0 1
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_fst.sub contDiff_snd).pow 2).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hlip_ball : LipschitzOnWith 4 (bilevelValueFun Y g) (Metric.ball (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have hx1_abs : |x₁| < 1 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hx₁
    have hx2_abs : |x₂| < 1 := by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hx₂
    have hbound : ∀ a b : ℝ, |a| < 1 → |b| < 1 →
        bilevelValueFun Y g a ≤ bilevelValueFun Y g b + 4 * |a - b| := fun a b ha hb ↦ by
      obtain ⟨y_b, hy_b, hmin_b⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩
          (hg_cd.continuous.continuousOn.comp
            (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
            fun _ _ ↦ mem_univ _)
      have hv_b : bilevelValueFun Y g b = g (WithLp.toLp 2 (b, y_b)) :=
        bilevelValueFun_eq_of_mem_bilevelArgminSet
          (mem_bilevelArgminSet_iff.2 ⟨hy_b, fun y' hy' ↦ hmin_b hy'⟩)
      have hstep1 : bilevelValueFun Y g a ≤ g (WithLp.toLp 2 (a, y_b)) :=
        bilevelValueFun_le_of_mem (⟨0, by rintro _ ⟨y, _, rfl⟩; exact sq_nonneg _⟩) hy_b
      have hdiff : g (WithLp.toLp 2 (a, y_b)) - g (WithLp.toLp 2 (b, y_b)) ≤ 4 * |a - b| := by
        change (a - y_b) ^ 2 - (b - y_b) ^ 2 ≤ 4 * |a - b|
        have hid : (a - y_b) ^ 2 - (b - y_b) ^ 2 = (a - b) * (a + b - 2 * y_b) := by ring
        rw [hid]
        calc (a - b) * (a + b - 2 * y_b)
            ≤ |(a - b) * (a + b - 2 * y_b)| := le_abs_self _
          _ = |a - b| * |a + b - 2 * y_b| := abs_mul _ _
          _ ≤ |a - b| * 4 := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hy0 : 0 ≤ y_b := hy_b.1
              have hy1 : y_b ≤ 1 := hy_b.2
              have ha1 := abs_lt.1 ha
              have hb1 := abs_lt.1 hb
              rw [abs_le]; constructor <;> linarith
          _ = 4 * |a - b| := mul_comm _ _
      linarith
    rw [Real.dist_eq, NNReal.coe_ofNat, Real.dist_eq, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := hbound x₂ x₁ hx2_abs hx1_abs
      rw [abs_sub_comm] at h1
      linarith
    · linarith [hbound x₁ x₂ hx1_abs hx2_abs]
  exact ⟨4, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, hlip_ball⟩⟩

/-! ### Concrete Non-Vacuity Witnesses on `ℝ` -/

section NonVacuityWitnesses

/-- **Non-vacuity witness for unbounded entropic smoothing**:
for `Y = [0, ∞)`, `Y_μ = [0, μ⁻¹]`, and `g(x, y) = (x - y)^2` (`g_μ = g`), all joint hypotheses
of Theorem 4.23 (`IsCompactExhaustion`, `HasFullMeasureSupport`, `SatisfiesControlledVolume`,
`IsSmoothApproxFamilyOn`, `IsUniformSmoothApproxOn`, `IsLevelBoundedOn`,
`IsUniformPartialGradConsistentAt`, `IsSetUpperSemicontinuousOn`, `HasGibbsDominatingOnClosed`,
`HasGibbsGradDominatingOnClosed`) hold simultaneously, and `entropicUnboundedValueFun volume Yμ gμ`
is domain-level gradient consistent on `Set.univ`. -/
theorem witness_entropicUnbounded_gradConsistent :
    let Y : Set ℝ := Ici 0
    let Yμ : ℝ → Set ℝ := fun μ ↦ Icc 0 μ⁻¹
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
    IsCompactExhaustion Y Yμ ∧
      (∀ μ > 0, HasFullMeasureSupport volume (Yμ μ) ∧ volume (Yμ μ) ≠ ⊤) ∧
      SatisfiesControlledVolume volume Yμ ∧
      IsSmoothApproxFamilyOn (prodLpSet Set.univ Set.univ) g gμ ∧
      IsUniformSmoothApproxOn Set.univ Y g gμ ∧
      IsLevelBoundedOn Y g ∧
      IsUniformPartialGradConsistentAt Y g gμ 0 ∧
      IsSetUpperSemicontinuousOn (fun p : ℝ × ℝ ↦ partialClarkeGradX g p.1 p.2) (Set.univ ×ˢ Y) ∧
      HasGibbsDominatingOnClosed volume Y Yμ g gμ 0 ∧
      HasGibbsGradDominatingOnClosed volume Y Yμ g gμ 0 ∧
      IsGradientConsistentOn Set.univ (bilevelValueFun Y g)
        (entropicUnboundedValueFun volume Yμ gμ) := by
  dsimp only
  let Y : Set ℝ := Ici (0 : ℝ)
  let Yμ : ℝ → Set ℝ := fun μ ↦ Icc (0 : ℝ) μ⁻¹
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  have hexh : IsCompactExhaustion Y Yμ := by
    have h1 := isCompactExhaustion_inter_closedBall (isClosed_Ici (a := (0 : ℝ)))
      (fun {μ₁ μ₂} hμ₁ hle ↦ inv_anti₀ hμ₁ hle) tendsto_inv_nhdsGT_zero
    have heq : (fun μ : ℝ ↦ Y ∩ Metric.closedBall (0 : ℝ) μ⁻¹) = Yμ := by
      ext μ y
      simp only [Y, Yμ, mem_inter_iff, mem_Ici, Metric.mem_closedBall, Real.dist_0_eq_abs, mem_Icc]
      constructor
      · rintro ⟨hy0, hyabs⟩; exact ⟨hy0, (le_abs_self y).trans hyabs⟩
      · rintro ⟨hy0, hyinv⟩; exact ⟨hy0, by rwa [abs_of_nonneg hy0]⟩
    rwa [heq] at h1
  have hsupp : ∀ μ > 0, HasFullMeasureSupport volume (Yμ μ) ∧ volume (Yμ μ) ≠ ⊤ := fun μ hμ ↦
    ⟨hasFullMeasureSupport_Icc (inv_pos.2 hμ), by simp [Yμ]⟩
  have hvol : SatisfiesControlledVolume volume Yμ := by
    refine satisfiesControlledVolume_of_poly_bound zero_lt_one zero_lt_one zero_lt_one
      fun μ hμ ↦ ?_
    have hvol_eq : (volume : Measure ℝ).real (Yμ μ) = μ⁻¹ := by
      simp [Yμ, Real.volume_real_Icc, (inv_pos.2 hμ.1).le]
    rw [hvol_eq, Real.rpow_neg_one, one_mul]
    exact ⟨(one_le_inv₀ hμ.1).2 hμ.2.le, le_rfl⟩
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_fst.sub contDiff_snd).pow 2).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hsm : IsSmoothApproxFamilyOn (prodLpSet Set.univ Set.univ) g gμ :=
    ⟨fun _ _ ↦ hg_cd.contDiffOn,
      fun _ _ ↦ (hg_cd.continuous.continuousAt.tendsto).comp tendsto_fst⟩
  have hunif : IsUniformSmoothApproxOn Set.univ Y g gμ :=
    fun _ _ _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa [gμ] using hε⟩
  have hlb : IsLevelBoundedOn Y g := by
    rw [isLevelBoundedOn_iff]
    intro x₀ c
    refine ⟨1, zero_lt_one, ?_⟩
    refine ((isCompact_Icc (a := 0) (b := |x₀| + 1 + Real.sqrt (max c 0))).prod
      (isCompact_closedBall x₀ 1)).isBounded.subset fun p hp ↦ ?_
    obtain ⟨hy0, hball, hle⟩ := hp
    refine ⟨⟨hy0, ?_⟩, Metric.ball_subset_closedBall hball⟩
    have hle' : (p.2 - p.1) ^ 2 ≤ max c 0 := hle.trans (le_max_left c 0)
    have habs : |p.2 - p.1| ≤ Real.sqrt (max c 0) :=
      Real.le_sqrt_of_sq_le (x := |p.2 - p.1|) (by rw [sq_abs]; exact hle')
    have hx1 : |p.2| ≤ |x₀| + 1 := by
      have hd : |p.2 - x₀| ≤ 1 := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using Metric.ball_subset_closedBall hball
      calc |p.2| = |(p.2 - x₀) + x₀| := by ring_nf
        _ ≤ |p.2 - x₀| + |x₀| := abs_add_le _ _
        _ ≤ 1 + |x₀| := add_le_add_left hd _
        _ = |x₀| + 1 := add_comm _ _
    calc p.1 = (p.1 - p.2) + p.2 := by ring
      _ ≤ |p.1 - p.2| + |p.2| := add_le_add (le_abs_self _) (le_abs_self _)
      _ = |p.2 - p.1| + |p.2| := by rw [abs_sub_comm]
      _ ≤ Real.sqrt (max c 0) + (|x₀| + 1) := add_le_add habs hx1
      _ = |x₀| + 1 + Real.sqrt (max c 0) := by ring
  have hgrad_unif_on : IsUniformPartialGradConsistentOn Set.univ Y g gμ :=
    quad_isUniformPartialGradConsistentOn Y
  have hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ 0 := hgrad_unif_on 0 (mem_univ 0)
  have husc : IsSetUpperSemicontinuousOn (fun p : ℝ × ℝ ↦ partialClarkeGradX g p.1 p.2)
      (Set.univ ×ˢ Y) :=
    isSetUpperSemicontinuousOn_partialClarkeGradX_of_hasGradientAt isOpen_univ
      (fun x _ y _ ↦ quad_hasGradientAt_slice_fst x y) (by fun_prop)
  have hdom_all : ∀ x₀ : ℝ, HasGibbsDominatingOnClosed volume Y Yμ g gμ x₀ :=
    fun x₀ ↦ (quad_gibbs_bound_at x₀).1
  have hgrad_dom_all : ∀ x₀ : ℝ, HasGibbsGradDominatingOnClosed volume Y Yμ g gμ x₀ :=
    fun x₀ ↦ (quad_gibbs_bound_at x₀).2
  have hgc : IsGradientConsistentOn Set.univ (bilevelValueFun Y g)
      (entropicUnboundedValueFun volume Yμ gμ) :=
    isGradientConsistentOn_entropicUnboundedValueFun_of_hasGradientAt
      isOpen_univ isOpen_univ ⟨0, le_rfl⟩ isClosed_Ici (subset_univ Y) hexh
      (fun μ hμ ↦ (hsupp μ hμ).1) (fun μ hμ ↦ (hsupp μ hμ).2) hvol hsm
      hg_cd.continuous.continuousOn hunif hlb hgrad_unif_on
      (fun x₀ _ ↦ hdom_all x₀) (fun x₀ _ ↦ hgrad_dom_all x₀)
      (fun x _ y _ ↦ quad_hasGradientAt_slice_fst x y) (by fun_prop)
  exact ⟨hexh, hsupp, hvol, hsm, hunif, hlb, hgrad_unif, husc,
    hdom_all 0, hgrad_dom_all 0, hgc⟩

/-- **Non-vacuity witness for compact entropic bilevel convergence (bounded multipliers)**:
for `X = [-1, 1]`, `Y = [0, 1]`, `f(x, y) = x^2`, `g(x, y) = (x - y)^2` (`f_μ = f`, `g_μ = g`), and
`ε = 0`, all joint hypotheses of `isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicCompact_bounded`
hold simultaneously and `z₀ = (0, 0)` satisfies `IsVFPStationaryAt X Y f g 0 z₀`. -/
theorem witness_entropicCompact_bilevel_stationary :
    let X : Set ℝ := Icc (-1) 1
    let Y : Set ℝ := Icc 0 1
    let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst ^ 2
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
    let fμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ f
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
    IsClosed X ∧ IsCompact Y ∧ HasFullMeasureSupport volume Y ∧ volume Y ≠ ⊤ ∧
      IsGradientConsistentOn (prodLpSet Set.univ Set.univ) f fμ ∧
      IsSmoothApproxFamilyOn (prodLpSet Set.univ Set.univ) g gμ ∧
      IsGradientConsistentOn (prodLpSet Set.univ Set.univ) g gμ ∧
      ContinuousOn g (prodLpSet Set.univ Y) ∧
      IsUniformSmoothApproxOn Set.univ Y g gμ ∧
      IsUniformPartialGradConsistentOn Set.univ Y g gμ ∧
      VariationalAnalysis.IsLocallyLipschitzAt f z₀ ∧
      VariationalAnalysis.IsLocallyLipschitzAt g z₀ ∧
      VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst ∧
      (∀ k : ℕ, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicCompactValueFun volume Y gμ) 0
        (1 / ((k : ℝ) + 1)) z₀ 0 0 0 0) ∧
      IsVFPStationaryAt X Y f g 0 z₀ := by
  dsimp only
  let X : Set ℝ := Icc (-1 : ℝ) 1
  let Y : Set ℝ := Icc (0 : ℝ) 1
  let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst ^ 2
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  let fμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ f
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
  have hf_cd : ContDiff ℝ 1 f :=
    (contDiff_fst.pow 2).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_fst.sub contDiff_snd).pow 2).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hf_gc : IsGradientConsistentOn (prodLpSet Set.univ Set.univ) f fμ :=
    (isGradientConsistentOn_const_of_contDiff hf_cd).mono
      (isOpen_prodLpSet isOpen_univ isOpen_univ) (subset_univ _)
  have hg_sm : IsSmoothApproxFamilyOn (prodLpSet Set.univ Set.univ) g gμ :=
    ⟨fun _ _ ↦ hg_cd.contDiffOn,
      fun _ _ ↦ (hg_cd.continuous.continuousAt.tendsto).comp tendsto_fst⟩
  have hg_gc : IsGradientConsistentOn (prodLpSet Set.univ Set.univ) g gμ :=
    (isGradientConsistentOn_const_of_contDiff hg_cd).mono
      (isOpen_prodLpSet isOpen_univ isOpen_univ) (subset_univ _)
  have hg_cont : ContinuousOn g (prodLpSet Set.univ Y) := hg_cd.continuous.continuousOn
  have hunif : IsUniformSmoothApproxOn Set.univ Y g gμ :=
    fun _ _ _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa [gμ] using hε⟩
  have hunif_grad : IsUniformPartialGradConsistentOn Set.univ Y g gμ :=
    quad_isUniformPartialGradConsistentOn Y
  have hgrad_f0 : gradient f z₀ = 0 := by
    have h1 : HasGradientAt f 0 z₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
      have hd := (L.hasFDerivAt (x := z₀)).mul (L.hasFDerivAt (x := z₀))
      convert hd using 1
      · ext v; simp only [f, L, sq]; rfl
      · ext; simp [L, z₀]
    exact h1.gradient
  have hgrad_g0 : gradient g z₀ = 0 := by
    have h := (quad_hasGradientAt z₀).gradient
    change gradient g z₀ = WithLp.toLp 2 (2 * (z₀.fst - z₀.snd), -2 * (z₀.fst - z₀.snd)) at h
    rw [h]
    apply WithLp.ofLp_injective 2
    ext <;> simp [z₀]
  have hkkt : ∀ k : ℕ, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicCompactValueFun volume Y gμ) 0
      (1 / ((k : ℝ) + 1)) z₀ 0 0 0 0 := fun k ↦ by
    have hz₀_mem : z₀ ∈ prodLpSet X Y := by
      refine mem_prodLpSet_iff.2 ?_
      simp only [X, Y, z₀, WithLp.toLp_fst, WithLp.toLp_snd, mem_Icc]
      norm_num
    refine ⟨hz₀_mem, by norm_num, ?_, zero_mul _, ?_⟩
    · have hv_ge0 := compact_quad_entropicValue_nonneg k
      have hg0 : gμ (1 / ((k : ℝ) + 1)) z₀ = 0 := by simp [gμ, g, z₀]
      change gμ (1 / ((k : ℝ) + 1)) z₀ -
        entropicCompactValueFun volume Y gμ (1 / ((k : ℝ) + 1)) 0 - 0 ≤ 0
      linarith
    · simp only [fμ, gμ, hgrad_f0, hgrad_g0, zero_smul, add_zero, sub_zero, neg_zero]
      rw [Metric.infDist_zero_of_mem (VariationalAnalysis.zero_mem_convexNormalCone hz₀_mem)]
  have hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀ := by
    obtain ⟨K, U, hU, hlip⟩ := (hasStrictFDerivAt_of_contDiff_one hf_cd z₀).exists_lipschitzOnWith
    exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hlip⟩⟩
  have hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀ := by
    obtain ⟨K, U, hU, hlip⟩ := (hasStrictFDerivAt_of_contDiff_one hg_cd z₀).exists_lipschitzOnWith
    exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hlip⟩⟩
  have hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst :=
    compact_quad_bilevelValue_isLocallyLipschitzAt_zero
  have hclust : MapClusterPt z₀ atTop (fun _ : ℕ ↦ z₀) :=
    clusterPt_iff_frequently.2 fun U hU ↦
      Filter.frequently_map.2 (Filter.Eventually.frequently
        (Filter.Eventually.of_forall fun _ ↦ mem_of_mem_nhds hU))
  have hstat : IsVFPStationaryAt X Y f g 0 z₀ :=
    isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicCompact_bounded
      isClosed_Icc isOpen_univ isOpen_univ isCompact_Icc (subset_univ Y)
      (hasFullMeasureSupport_Icc zero_lt_one) (by simp)
      hf_gc hg_sm hg_gc hg_cont hunif hunif_grad
      (fun x _ y _ ↦ quad_hasGradientAt_slice_fst x y) (by fun_prop)
      (mem_univ _) (mem_univ _) hf_lip hg_lip hv_lip
      (fun k ↦ by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      hkkt tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      ((Bornology.isBounded_singleton (x := (0 : ℝ))).subset
        (Set.range_subset_iff.2 fun _ ↦ rfl)) hclust
  exact ⟨isClosed_Icc, isCompact_Icc, hasFullMeasureSupport_Icc zero_lt_one, by simp,
    hf_gc, hg_sm, hg_gc, hg_cont, hunif, hunif_grad, hf_lip, hg_lip, hv_lip, hkkt, hstat⟩

/-- **Non-vacuity witness for compact entropic bilevel convergence under `ENNAMCQ` (`ε = 1 > 0`)**:
for `X = [-1, 1]`, `Y = [0, 1]`, `f(x, y) = x^2`, `g(x, y) = (x - y)^2` (`f_μ = f`, `g_μ = g`), and
`ε = 1 > 0` at `z₀ = (0, 1)`, the constraint `g z₀ - bilevelValueFun Y g z₀.fst = 1 = ε` is active
and non-degenerate, `SatisfiesVFPsENNAMCQAt X Y g 1 z₀` holds non-trivially (since
`∇_y g(0, 1) = 2 ∉ -N_Y(1) = (-∞, 0]`), and
`isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicCompact_ennamcq` yields
`IsVFPStationaryAt X Y f g 1 z₀`. -/
theorem witness_entropicCompact_bilevel_stationary_ennamcq :
    let X : Set ℝ := Icc (-1) 1
    let Y : Set ℝ := Icc 0 1
    let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst ^ 2
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
    let fμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ f
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
    g z₀ - bilevelValueFun Y g z₀.fst = 1 ∧
      IsClosed X ∧ IsCompact Y ∧ HasFullMeasureSupport volume Y ∧ volume Y ≠ ⊤ ∧
      IsGradientConsistentOn (prodLpSet Set.univ Set.univ) f fμ ∧
      IsSmoothApproxFamilyOn (prodLpSet Set.univ Set.univ) g gμ ∧
      IsGradientConsistentOn (prodLpSet Set.univ Set.univ) g gμ ∧
      ContinuousOn g (prodLpSet Set.univ Y) ∧
      IsUniformSmoothApproxOn Set.univ Y g gμ ∧
      IsUniformPartialGradConsistentOn Set.univ Y g gμ ∧
      VariationalAnalysis.IsLocallyLipschitzAt f z₀ ∧
      VariationalAnalysis.IsLocallyLipschitzAt g z₀ ∧
      VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst ∧
      SatisfiesVFPsENNAMCQAt X Y g 1 z₀ ∧
      (∀ k : ℕ, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicCompactValueFun volume Y gμ) 1
        (1 / ((k : ℝ) + 1)) z₀ 0 0 0 0) ∧
      IsVFPStationaryAt X Y f g 1 z₀ := by
  dsimp only
  let X : Set ℝ := Icc (-1 : ℝ) 1
  let Y : Set ℝ := Icc (0 : ℝ) 1
  let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst ^ 2
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  let fμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ f
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ g
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
  have hf_cd : ContDiff ℝ 1 f :=
    (contDiff_fst.pow 2).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_fst.sub contDiff_snd).pow 2).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hf_gc : IsGradientConsistentOn (prodLpSet Set.univ Set.univ) f fμ :=
    (isGradientConsistentOn_const_of_contDiff hf_cd).mono
      (isOpen_prodLpSet isOpen_univ isOpen_univ) (subset_univ _)
  have hg_sm : IsSmoothApproxFamilyOn (prodLpSet Set.univ Set.univ) g gμ :=
    ⟨fun _ _ ↦ hg_cd.contDiffOn,
      fun _ _ ↦ (hg_cd.continuous.continuousAt.tendsto).comp tendsto_fst⟩
  have hg_gc : IsGradientConsistentOn (prodLpSet Set.univ Set.univ) g gμ :=
    (isGradientConsistentOn_const_of_contDiff hg_cd).mono
      (isOpen_prodLpSet isOpen_univ isOpen_univ) (subset_univ _)
  have hg_cont : ContinuousOn g (prodLpSet Set.univ Y) := hg_cd.continuous.continuousOn
  have hunif : IsUniformSmoothApproxOn Set.univ Y g gμ :=
    fun _ _ _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simpa [gμ] using hε⟩
  have hunif_grad : IsUniformPartialGradConsistentOn Set.univ Y g gμ :=
    quad_isUniformPartialGradConsistentOn Y
  have hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀ := by
    obtain ⟨K, U, hU, hlip⟩ := (hasStrictFDerivAt_of_contDiff_one hf_cd z₀).exists_lipschitzOnWith
    exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hlip⟩⟩
  have hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀ := by
    obtain ⟨K, U, hU, hlip⟩ := (hasStrictFDerivAt_of_contDiff_one hg_cd z₀).exists_lipschitzOnWith
    exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U, hU, hlip⟩⟩
  have hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst :=
    compact_quad_bilevelValue_isLocallyLipschitzAt_zero
  have hz₀_mem : z₀ ∈ prodLpSet X Y := by
    refine mem_prodLpSet_iff.2 ?_
    simp only [X, Y, z₀, WithLp.toLp_fst, WithLp.toLp_snd, mem_Icc]
    norm_num
  have heq_active : g z₀ - bilevelValueFun Y g z₀.fst = 1 := by
    have hv0 : bilevelValueFun Y g 0 = 0 := compact_quad_bilevelValue_zero
    have hg1 : g z₀ = 1 := by simp [g, z₀]
    change g z₀ - bilevelValueFun Y g 0 = 1
    rw [hv0, hg1, sub_zero]
  have henn : SatisfiesVFPsENNAMCQAt X Y g 1 z₀ := by
    rw [satisfiesVFPsENNAMCQAt_iff]
    refine ⟨hz₀_mem, Or.inr ⟨by linarith [heq_active], fun habn ↦ ?_⟩⟩
    obtain ⟨ζg, hζg, ξv, _, ν, hν, hsum⟩ := isAbnormalVFPZeroAt_iff_exists.1 habn
    have hg_grad : HasGradientAt g (WithLp.toLp 2 (-2, 2)) z₀ := by
      convert quad_hasGradientAt z₀ using 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [z₀]
    have hg_strict : HasStrictFDerivAt g (innerSL ℝ (WithLp.toLp 2 (-2, 2))) z₀ := by
      convert hasStrictFDerivAt_of_contDiff_one hg_cd z₀ using 2
      exact hg_grad.gradient.symm
    have hζg_eq : ζg = WithLp.toLp 2 (-2, 2) := by
      rw [hg_strict.clarkeGradSubdiff_eq_singleton] at hζg
      exact mem_singleton_iff.1 hζg
    have hν_snd : 0 ≤ ν.snd := by
      have hνY := (mem_convexNormalCone_prodLpSet_iff.1 hν).2
      have hle := (VariationalAnalysis.mem_convexNormalCone_iff.1 hνY).2 0 ⟨le_rfl, zero_le_one⟩
      change ⟪ν.snd, (0 : ℝ) - 1⟫_ℝ ≤ 0 at hle
      simp only [zero_sub, inner_neg_right, neg_nonpos] at hle
      simpa [RCLike.inner_apply] using hle
    have hsnd : ζg.snd + ν.snd = 0 := by
      have h := congr_arg WithLp.snd hsum
      simpa using h
    rw [hζg_eq] at hsnd
    change (2 : ℝ) + ν.snd = 0 at hsnd
    linarith
  have hgrad_f0 : gradient f z₀ = 0 := by
    have h1 : HasGradientAt f 0 z₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
      have hd := (L.hasFDerivAt (x := z₀)).mul (L.hasFDerivAt (x := z₀))
      convert hd using 1
      · ext v; simp only [f, L, sq]; rfl
      · ext; simp [L, z₀]
    exact h1.gradient
  have hkkt : ∀ k : ℕ, IsApproxSmoothedVFPKKTAt X Y fμ gμ (entropicCompactValueFun volume Y gμ) 1
      (1 / ((k : ℝ) + 1)) z₀ 0 0 0 0 := fun k ↦ by
    refine ⟨hz₀_mem, by norm_num, ?_, zero_mul _, ?_⟩
    · have hv_ge0 := compact_quad_entropicValue_nonneg k
      have hg1 : gμ (1 / ((k : ℝ) + 1)) z₀ = 1 := by simp [gμ, g, z₀]
      change gμ (1 / ((k : ℝ) + 1)) z₀ -
        entropicCompactValueFun volume Y gμ (1 / ((k : ℝ) + 1)) 0 - 1 ≤ 0
      linarith
    · simp only [fμ, hgrad_f0, zero_smul, add_zero, sub_zero, neg_zero]
      rw [Metric.infDist_zero_of_mem (VariationalAnalysis.zero_mem_convexNormalCone hz₀_mem)]
  have hclust : MapClusterPt z₀ atTop (fun _ : ℕ ↦ z₀) :=
    clusterPt_iff_frequently.2 fun U hU ↦
      Filter.frequently_map.2 (Filter.Eventually.frequently
        (Filter.Eventually.of_forall fun _ ↦ mem_of_mem_nhds hU))
  have hstat : IsVFPStationaryAt X Y f g 1 z₀ :=
    isVFPStationaryAt_of_approxSmoothedVFPKKT_entropicCompact_ennamcq
      isClosed_Icc isOpen_univ isOpen_univ isCompact_Icc (subset_univ Y)
      (hasFullMeasureSupport_Icc zero_lt_one) (by simp)
      hf_gc hg_sm hg_gc hg_cont hunif hunif_grad
      (fun x _ y _ ↦ quad_hasGradientAt_slice_fst x y) (by fun_prop)
      (mem_univ _) (mem_univ _) hf_lip hg_lip hv_lip henn
      (fun k ↦ by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      hkkt tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hclust
  exact ⟨heq_active, isClosed_Icc, isCompact_Icc, hasFullMeasureSupport_Icc zero_lt_one, by simp,
    hf_gc, hg_sm, hg_gc, hg_cont, hunif, hunif_grad, hf_lip, hg_lip, hv_lip, henn, hkkt, hstat⟩

end NonVacuityWitnesses

end Papers.arxiv_2401_17852
