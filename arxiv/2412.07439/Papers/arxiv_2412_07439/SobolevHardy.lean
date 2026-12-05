module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439,
   https://arxiv.org/abs/2412.07439, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07439.HalfSpaceHardy
public import Papers.arxiv_2412_07439.WholeSpaceHardy

import PaperLib.Analysis.HeisenbergHeat.WeightConvolution
import PaperLib.Analysis.MetricMeasure.RieszPotential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Finite Energy for Lipschitz Functions, Smooth Bump Witnesses, and $W_0^{s,p,\alpha}$ Closure

Establishes three foundational closure and density properties for the horizontal-singular
fractional Sobolev spaces $W_0^{s,p,\alpha}(\Omega)$ on the Heisenberg group $\mathbb{H}^n$:
1. Every compactly supported globally Korányi-Lipschitz function $u$ has finite
   horizontal-singular Gagliardo energy (`horizGagliardoEnergy_lt_top_of_lipschitzWith`) and
   belongs to $W^{s,p,\alpha}(\Omega)$ (`memHorizFracSobolev_of_lipschitzWith`) whenever
   $n \ge 1$, $p > 0$, $s > 0$, $0 \le \alpha < 2n$, and $s p + \alpha < p$.
2. Every nonempty open subset $\Omega \subseteq \mathbb{H}^n$ admits a smooth compactly
   supported function $f \in C_c^\infty(\Omega)$ achieving $f(\xi_0) = 1$ at a point
   $\xi_0 \in \Omega$ and belonging to $W_0^{s,p,\alpha}(\Omega)$
   (`exists_nonzero_memHorizFracSobolevZero`).
3. Extending by $W^{s,p,\alpha}(\Omega)$-norm density from $C_c^\infty(\Omega)$ via
   convergence in measure, Fatou's lemma, and the $L^p$ triangle inequality on the product
   kernel measure yields the $W_0^{s,p,\alpha}$ versions of the half-space fractional Hardy
   inequality (`fractional_hardy_halfSpaceX_sobolevZero`) and both the subcritical and
   supercritical whole-space fractional Hardy inequalities
   (`fractional_hardy_wholeSpace_subcritical_sobolevZero`,
   `fractional_hardy_wholeSpace_supercritical_sobolevZero`).

## Main declarations

- `Papers.arxiv_2412_07439.horizGagliardoEnergy_lt_top_of_lipschitzWith`
- `Papers.arxiv_2412_07439.memHorizFracSobolev_of_lipschitzWith`
- `Papers.arxiv_2412_07439.exists_nonzero_memHorizFracSobolevZero`
- `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_sobolevZero`
- `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_subcritical_sobolevZero`
- `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical_sobolevZero`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 1 (`\label{thm 1.1}`,
    lines 224–252):
    `Papers.arxiv_2412_07439.exists_nonzero_memHorizFracSobolevZero`,
    `Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX_sobolevZero`,
    `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_subcritical_sobolevZero`,
    `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical_sobolevZero`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Finite Horizontal-Singular Gagliardo Energy for Lipschitz Functions -/

section LipschitzEnergy
variable {n : ℕ}

private lemma lintegral_real_abs_rpow_closedBall_lt_top {S θ : ℝ} (hS : 0 < S) (hθ : θ < 1) :
    ∫⁻ τ in Metric.closedBall (0 : ℝ) S, ENNReal.ofReal (|τ| ^ (-θ)) < ⊤ := by
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (S ^ (-θ)))
      isClosed_closedBall.measurableSet fun τ hτ ↦ ?_).trans_lt ?_
    · have hle : |τ| ≤ S := by simpa [Metric.mem_closedBall] using hτ
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg τ) hle (neg_nonneg.mpr hθ0))
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  · obtain ⟨C, _, hC⟩ := MeasureTheory.lintegral_dist_rpow_closedBall_le
      isAhlforsRegularWith_one_volume_real.isUpperAhlforsRegularWith hθ0 hθ
    simpa only [dist_zero_left, Real.norm_eq_abs] using
      (hC 0 S hS).trans_lt ENNReal.ofReal_lt_top

private lemma lintegral_real_abs_rpow_compl_ball_lt_top {S θ : ℝ} (hS : 0 < S) (hθ : 1 < θ) :
    ∫⁻ τ in (Metric.ball (0 : ℝ) S)ᶜ, ENNReal.ofReal (|τ| ^ (-θ)) < ⊤ := by
  have hcongr : ∫⁻ τ in (Metric.ball (0 : ℝ) S)ᶜ, ENNReal.ofReal (|τ| ^ (-θ)) =
      ∫⁻ τ in (Metric.ball (0 : ℝ) S)ᶜ, ENNReal.ofReal (dist (0 : ℝ) τ) ^ (-θ) :=
    setLIntegral_congr_fun measurableSet_ball.compl fun τ hτ ↦ by
      have hge : S ≤ |τ| := by simpa [Metric.mem_ball, not_lt] using hτ
      rw [dist_zero_left, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (hS.trans_le hge)]
  rw [hcongr]
  exact (MeasureTheory.lintegral_compl_ball_dist_rpow_le
    isAhlforsRegularWith_one_volume_real.isUpperAhlforsRegularWith
    (zero_le_one.trans hθ.le) hθ hS 0).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hS).ne'
        ENNReal.ofReal_ne_top).lt_top

private lemma setLIntegral_sdiff_le_horizProd_mul
    {A N₀ : Set (HeisenbergGroupN n)} (hA : MeasurableSet A) (hN₀ : MeasurableSet N₀)
    {S₁ : Set (HorizSpace n)} {S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {g : HeisenbergGroupN n → ℝ≥0∞} {g₁ : HorizSpace n → ℝ≥0∞} {g₂ : ℝ → ℝ≥0∞}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hsub : A \ N₀ ⊆ {η | horizProj η ∈ S₁ ∧ η.τ ∈ S₂})
    (hpt : ∀ η ∈ A \ N₀, g η ≤ g₁ (horizProj η) * g₂ η.τ) :
    ∫⁻ η in A \ N₀, g η ≤ (∫⁻ z in S₁, g₁ z) * (∫⁻ τ in S₂, g₂ τ) := by
  let F : HorizSpace n × ℝ → ℝ≥0∞ := (S₁ ×ˢ S₂).indicator (fun q ↦ g₁ q.1 * g₂ q.2)
  have hpre : {η : HeisenbergGroupN n | horizProj η ∈ S₁ ∧ η.τ ∈ S₂} =
      measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂) := by ext η; simp
  have hind : (measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂)).indicator
      (fun η : HeisenbergGroupN n ↦ g₁ (horizProj η) * g₂ η.τ) =
      fun η ↦ F (measurableEquivHorizProd η) := by
    ext η; dsimp only [F]
    by_cases h : measurableEquivHorizProd η ∈ S₁ ×ˢ S₂
    · rw [Set.indicator_of_mem (show η ∈ measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂) from h),
        Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem (show η ∉ measurableEquivHorizProd ⁻¹' (S₁ ×ˢ S₂) from h),
        Set.indicator_of_notMem h]
  refine ((setLIntegral_mono' (hA.diff hN₀) hpt).trans (lintegral_mono_set hsub)).trans_eq ?_
  rw [hpre, ← lintegral_indicator (measurableEquivHorizProd.measurable (hS₁.prod hS₂)), hind,
    measurePreserving_measurableEquivHorizProd.lintegral_comp_emb
      measurableEquivHorizProd.measurableEmbedding,
    lintegral_indicator (hS₁.prod hS₂), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hg₁.aemeasurable hg₂.aemeasurable]

private lemma ofReal_koranyiNorm_mul_horizProj_le {η : HeisenbergGroupN n}
    (hnot : η ∉ ({ξ : HeisenbergGroupN n | horizProj ξ = 0} ∪ {ξ | ξ.τ = 0}))
    {β α γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hsum : γ₁ + γ₂ = β) :
    ENNReal.ofReal (koranyiNorm η ^ (-β) * ‖horizProj η‖ ^ (-α)) ≤
      ENNReal.ofReal (‖horizProj η‖ ^ (-(γ₁ + α))) * ENNReal.ofReal (|η.τ| ^ (-(γ₂ / 2))) := by
  have hz_pos : 0 < ‖horizProj η‖ := norm_pos_iff.mpr fun h ↦ hnot (Or.inl h)
  have hτ_pos : 0 < |η.τ| := abs_pos.mpr fun h ↦ hnot (Or.inr h)
  have hk_pos : 0 < koranyiNorm η := hz_pos.trans_le (norm_horizProj_le_koranyiNorm η)
  have hτ_le : |η.τ| ^ ((1 : ℝ) / 2) ≤ koranyiNorm η := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (abs_τ_le_koranyiNorm_sq η)).trans_eq
      (Real.sqrt_sq (koranyiNorm_nonneg η))
  have h1 : koranyiNorm η ^ (-γ₁) ≤ ‖horizProj η‖ ^ (-γ₁) :=
    Real.rpow_le_rpow_of_nonpos hz_pos (norm_horizProj_le_koranyiNorm η) (neg_nonpos.mpr hγ₁)
  have h2 : koranyiNorm η ^ (-γ₂) ≤ |η.τ| ^ (-(γ₂ / 2)) :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hτ_pos _) hτ_le
      (neg_nonpos.mpr hγ₂)).trans_eq <| by rw [← Real.rpow_mul hτ_pos.le]; congr 1; ring
  rw [← hsum, neg_add, Real.rpow_add hk_pos, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc koranyiNorm η ^ (-γ₁) * koranyiNorm η ^ (-γ₂) * ‖horizProj η‖ ^ (-α)
      ≤ ‖horizProj η‖ ^ (-γ₁) * |η.τ| ^ (-(γ₂ / 2)) * ‖horizProj η‖ ^ (-α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity)
    _ = ‖horizProj η‖ ^ (-(γ₁ + α)) * |η.τ| ^ (-(γ₂ / 2)) := by
        rw [mul_right_comm, ← Real.rpow_add hz_pos, neg_add]

private lemma lintegral_koranyiNorm_horizProj_ball_lt_top [NeZero n] {R p s α : ℝ}
    (hR : 0 < R) (hα₁ : α < 2 * (n : ℝ)) (hspα : s * p + α < p) :
    ∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R,
      ENNReal.ofReal (koranyiNorm η ^ (-((homDimNat n : ℝ) + s * p - p)) *
        ‖horizProj η‖ ^ (-α)) < ⊤ := by
  let β₁ : ℝ := (homDimNat n : ℝ) + s * p - p
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  let N₀ : Set (HeisenbergGroupN n) := {η | horizProj η = 0} ∪ {η | η.τ = 0}
  have hN₀ : volume N₀ = 0 := measure_union_null (volume_horizProj_eq_zero 0) (volume_τ_eq_zero 0)
  have hN₀_meas : MeasurableSet N₀ :=
    (measurable_horizProj (measurableSet_singleton 0)).union
      (continuous_τ.measurable (measurableSet_singleton 0))
  have hsub : Metric.ball (1 : HeisenbergGroupN n) R \ N₀ ⊆
      {η | horizProj η ∈ Metric.ball (0 : HorizSpace n) R ∧
        η.τ ∈ Metric.closedBall (0 : ℝ) (R ^ 2)} := fun η ⟨hη, _⟩ ↦ by
    have hk : koranyiNorm η < R := by simpa [Metric.mem_ball] using hη
    refine ⟨by simpa [Metric.mem_ball] using (norm_horizProj_le_koranyiNorm η).trans_lt hk, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (abs_τ_le_koranyiNorm_sq η).trans (pow_le_pow_left₀ (koranyiNorm_nonneg η) hk.le 2)
  rw [← setLIntegral_congr
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hN₀))]
  rcases le_or_gt β₁ 0 with hβ₁ | hβ₁
  · have h1 : ∫⁻ z in Metric.ball (0 : HorizSpace n) R,
        ENNReal.ofReal (R ^ (-β₁) * ‖z‖ ^ (-α)) < ⊤ := by
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le (-β₁))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_horizSpace_norm_rpow_ball_lt_top hR hα₁)
    have h2 : ∫⁻ _ in Metric.closedBall (0 : ℝ) (R ^ 2), (1 : ℝ≥0∞) < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ, one_mul]; exact measure_closedBall_lt_top
    refine (setLIntegral_sdiff_le_horizProd_mul measurableSet_ball hN₀_meas
      measurableSet_ball isClosed_closedBall.measurableSet
      (g₁ := fun z ↦ ENNReal.ofReal (R ^ (-β₁) * ‖z‖ ^ (-α))) (g₂ := fun _ ↦ 1)
      (by fun_prop) measurable_const hsub fun η ⟨hη, _⟩ ↦ ?_).trans_lt (ENNReal.mul_lt_top h1 h2)
    have hk : koranyiNorm η ≤ R := (by simpa [Metric.mem_ball] using hη : koranyiNorm η < R).le
    rw [mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (koranyiNorm_nonneg η) hk (neg_nonneg.mpr hβ₁)) (by positivity))
  · let L : ℝ := max 0 (β₁ - 2)
    let U : ℝ := min β₁ (2 * (n : ℝ) - α)
    have hLU : L < U := max_lt (lt_min hβ₁ (sub_pos.mpr hα₁))
      (lt_min (by linarith) (by dsimp only [β₁]; linarith))
    let γ₁ : ℝ := (L + U) / 2
    let γ₂ : ℝ := β₁ - γ₁
    have hL_lt : L < γ₁ := by dsimp only [γ₁]; linarith
    have hγ₁_lt : γ₁ < U := by dsimp only [γ₁]; linarith
    have hγ₁_nn : 0 ≤ γ₁ := (le_max_left 0 (β₁ - 2)).trans hL_lt.le
    have hγ₂_pos : 0 < γ₂ := sub_pos.mpr (hγ₁_lt.trans_le (min_le_left _ _))
    have hγ₂_lt : γ₂ / 2 < 1 := by
      have : β₁ - 2 < γ₁ := (le_max_right 0 (β₁ - 2)).trans_lt hL_lt
      dsimp only [γ₂]; linarith
    have hγ₁α_lt : γ₁ + α < 2 * (n : ℝ) := by
      have : γ₁ < 2 * (n : ℝ) - α := hγ₁_lt.trans_le (min_le_right _ _)
      linarith
    exact (setLIntegral_sdiff_le_horizProd_mul measurableSet_ball hN₀_meas
      measurableSet_ball isClosed_closedBall.measurableSet
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(γ₁ + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(γ₂ / 2))))
      (by fun_prop) (by fun_prop) hsub fun η ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot hγ₁_nn hγ₂_pos.le (by dsimp only [γ₂]; ring)
      ).trans_lt (ENNReal.mul_lt_top (lintegral_horizSpace_norm_rpow_ball_lt_top hR hγ₁α_lt)
        (lintegral_real_abs_rpow_closedBall_lt_top (sq_pos_of_pos hR) hγ₂_lt))

private lemma lintegral_koranyiNorm_horizProj_compl_ball_lt_top [NeZero n] {R p s α : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hs : 0 < s) (hα₀ : 0 ≤ α) (hα₁ : α < 2 * (n : ℝ)) :
    ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ,
      ENNReal.ofReal (koranyiNorm η ^ (-((homDimNat n : ℝ) + s * p)) *
        ‖horizProj η‖ ^ (-α)) < ⊤ := by
  let β₂ : ℝ := (homDimNat n : ℝ) + s * p
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  have hsp : 0 < s * p := mul_pos hs hp
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hβ₂_nn : 0 ≤ β₂ := by dsimp only [β₂]; linarith
  let r₀ : ℝ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  let N₀ : Set (HeisenbergGroupN n) := {η | horizProj η = 0} ∪ {η | η.τ = 0}
  have hN₀ : volume N₀ = 0 := measure_union_null (volume_horizProj_eq_zero 0) (volume_τ_eq_zero 0)
  have hN₀_meas : MeasurableSet N₀ :=
    (measurable_horizProj (measurableSet_singleton 0)).union
      (continuous_τ.measurable (measurableSet_singleton 0))
  let E₁a : Set (HeisenbergGroupN n) :=
    {η | horizProj η ∈ (Metric.ball (0 : HorizSpace n) r₀)ᶜ ∧
      η.τ ∈ Metric.closedBall (0 : ℝ) (r₀ ^ 2)}
  let E₁b : Set (HeisenbergGroupN n) :=
    {η | horizProj η ∈ (Metric.ball (0 : HorizSpace n) r₀)ᶜ ∧
      η.τ ∈ (Metric.ball (0 : ℝ) (r₀ ^ 2))ᶜ}
  let E₂ : Set (HeisenbergGroupN n) :=
    {η | horizProj η ∈ Metric.ball (0 : HorizSpace n) r₀ ∧
      η.τ ∈ (Metric.ball (0 : ℝ) (r₀ ^ 2))ᶜ}
  have hcov : (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ \ N₀ ⊆
      (E₁a \ N₀) ∪ (E₁b \ N₀) ∪ (E₂ \ N₀) := fun η ⟨hη, hnot⟩ ↦ by
    by_cases hz : horizProj η ∈ Metric.ball (0 : HorizSpace n) r₀
    · refine Or.inr ⟨⟨hz, fun hτ_mem ↦ ?_⟩, hnot⟩
      have hge : R ≤ koranyiNorm η := by simpa [Metric.mem_ball, not_lt] using hη
      have hz_lt : ‖horizProj η‖ ≤ r₀ :=
        (by simpa [Metric.mem_ball] using hz : ‖horizProj η‖ < r₀).le
      have hτ_lt : |η.τ| ≤ r₀ ^ 2 :=
        (by simpa [Metric.mem_ball, Real.dist_eq] using hτ_mem : |η.τ| < r₀ ^ 2).le
      have h4_ge : R ^ 4 ≤ koranyiNorm η ^ 4 := pow_le_pow_left₀ hR.le hge 4
      have hz4 : ‖horizProj η‖ ^ 4 ≤ r₀ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hz_lt 4
      have hτ2 : η.τ ^ 2 ≤ (r₀ ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ_lt 2
      rw [koranyiNorm_pow_four_eq_horizProj] at h4_ge
      have hR4 : 0 < R ^ 4 := pow_pos hR 4
      have hr04 : r₀ ^ 4 + (r₀ ^ 2) ^ 2 = R ^ 4 / 8 := by dsimp only [r₀]; ring
      linarith
    · by_cases hτ : η.τ ∈ Metric.closedBall (0 : ℝ) (r₀ ^ 2)
      · exact Or.inl (Or.inl ⟨⟨hz, hτ⟩, hnot⟩)
      · exact Or.inl (Or.inr ⟨⟨hz, fun hb ↦ hτ (Metric.ball_subset_closedBall hb)⟩, hnot⟩)
  let g : HeisenbergGroupN n → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal (koranyiNorm η ^ (-β₂) * ‖horizProj η‖ ^ (-α))
  rw [← setLIntegral_congr
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hN₀))]
  have hsplit : ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ \ N₀, g η ≤
      (∫⁻ η in E₁a \ N₀, g η) + (∫⁻ η in E₁b \ N₀, g η) + ∫⁻ η in E₂ \ N₀, g η :=
    (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
      (add_le_add_left (lintegral_union_le _ _ _) _))
  have h1a : ∫⁻ η in E₁a \ N₀, g η < ⊤ :=
    (setLIntegral_sdiff_le_horizProd_mul
      ((measurable_horizProj measurableSet_ball.compl).inter
        (continuous_τ.measurable isClosed_closedBall.measurableSet)) hN₀_meas
      measurableSet_ball.compl isClosed_closedBall.measurableSet
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(β₂ + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(0 / 2 : ℝ))))
      (by fun_prop) (by fun_prop) sdiff_subset fun _ ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot hβ₂_nn le_rfl (add_zero β₂)).trans_lt
      (ENNReal.mul_lt_top
        (lintegral_horizSpace_norm_rpow_compl_ball_lt_top hr₀ (by dsimp only [β₂]; linarith))
        (lintegral_real_abs_rpow_closedBall_lt_top (sq_pos_of_pos hr₀) (by norm_num)))
  let δ₁ : ℝ := 2 * (n : ℝ) + s * p / 2
  let δ₂ : ℝ := 2 + s * p / 2
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have h1b : ∫⁻ η in E₁b \ N₀, g η < ⊤ :=
    (setLIntegral_sdiff_le_horizProd_mul
      ((measurable_horizProj measurableSet_ball.compl).inter
        (continuous_τ.measurable measurableSet_ball.compl)) hN₀_meas
      measurableSet_ball.compl measurableSet_ball.compl
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(δ₁ + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(δ₂ / 2))))
      (by fun_prop) (by fun_prop) sdiff_subset fun _ ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot hδ₁_nn hδ₂_nn
          (by dsimp only [δ₁, δ₂, β₂]; linarith)).trans_lt
      (ENNReal.mul_lt_top
        (lintegral_horizSpace_norm_rpow_compl_ball_lt_top hr₀ (by dsimp only [δ₁]; linarith))
        (lintegral_real_abs_rpow_compl_ball_lt_top (sq_pos_of_pos hr₀)
          (by dsimp only [δ₂]; linarith)))
  have h2 : ∫⁻ η in E₂ \ N₀, g η < ⊤ :=
    (setLIntegral_sdiff_le_horizProd_mul
      ((measurable_horizProj measurableSet_ball).inter
        (continuous_τ.measurable measurableSet_ball.compl)) hN₀_meas
      measurableSet_ball measurableSet_ball.compl
      (g₁ := fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(0 + α))))
      (g₂ := fun τ ↦ ENNReal.ofReal (|τ| ^ (-(β₂ / 2))))
      (by fun_prop) (by fun_prop) sdiff_subset fun _ ⟨_, hnot⟩ ↦
        ofReal_koranyiNorm_mul_horizProj_le hnot le_rfl hβ₂_nn (zero_add β₂)).trans_lt
      (ENNReal.mul_lt_top
        (lintegral_horizSpace_norm_rpow_ball_lt_top hr₀ (by linarith))
        (lintegral_real_abs_rpow_compl_ball_lt_top (sq_pos_of_pos hr₀)
          (by dsimp only [β₂]; linarith)))
  exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1a, h1b⟩, h2⟩)

private lemma exists_sup_bound_of_tsupport_subset_closedBall
    {ξ₀ : HeisenbergGroupN n} {R : ℝ} {u : HeisenbergGroupN n → ℝ}
    (hR : 0 < R) (hcont : Continuous u) (hsupp : tsupport u ⊆ Metric.closedBall ξ₀ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : HeisenbergGroupN n, |u ξ| ≤ M := by
  let B₁ : Set (HeisenbergGroupN n) := Metric.closedBall ξ₀ R
  obtain ⟨ξmax, _, hmax⟩ := (isCompact_closedBall ξ₀ R).exists_isMaxOn
    ⟨ξ₀, Metric.mem_closedBall_self hR.le⟩ (continuous_abs.comp hcont).continuousOn
  refine ⟨|u ξmax|, abs_nonneg _, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ B₁
  · exact hmax hξ
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hsupp hm), abs_zero]
    exact abs_nonneg _

/-- **Finite horizontal-singular Gagliardo energy for compactly supported Lipschitz functions**:
for $n \ge 1$, $R > 0$, $p > 0$, $s > 0$, $0 \le \alpha < 2n$, and $s p + \alpha < p$, any globally
Korányi-Lipschitz function `u : HeisenbergGroupN n → ℝ` supported inside `Metric.closedBall ξ₀ R`
has finite horizontal-singular Gagliardo energy on every subset `Ω` of `HeisenbergGroupN n`. -/
theorem horizGagliardoEnergy_lt_top_of_lipschitzWith [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} {ξ₀ : HeisenbergGroupN n} {R p s α : ℝ} {K : ℝ≥0}
    {u : HeisenbergGroupN n → ℝ}
    (hR : 0 < R) (hp : 0 < p) (hs : 0 < s) (hα₀ : 0 ≤ α)
    (hα₁ : α < 2 * (n : ℝ)) (hspα : s * p + α < p)
    (hLip : LipschitzWith K u) (hsupp : tsupport u ⊆ Metric.closedBall ξ₀ R) :
    horizGagliardoEnergy Ω p s α u < ⊤ := by
  classical
  obtain ⟨M, _, hbound⟩ := exists_sup_bound_of_tsupport_subset_closedBall hR hLip.continuous hsupp
  let Clip : ℝ := max (K : ℝ) (2 * M / R)
  have hClip_nn : 0 ≤ Clip := (NNReal.coe_nonneg K).trans (le_max_left _ _)
  let B₁ := Metric.closedBall ξ₀ R
  let β₂ : ℝ := (homDimNat n : ℝ) + s * p
  let β₁ : ℝ := β₂ - p
  let E : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ := fun ξ ξ' ↦
    ENNReal.ofReal (|u ξ - u ξ'| ^ p / (dist ξ ξ' ^ β₂ * ‖horizProj ξ - horizProj ξ'‖ ^ α))
  let Φ₀ : HeisenbergGroupN n → ℝ≥0∞ := fun η ↦
    if koranyiNorm η < R then
      ENNReal.ofReal (koranyiNorm η ^ (-β₁) * ‖horizProj η‖ ^ (-α))
    else
      ENNReal.ofReal (R ^ p) * ENNReal.ofReal (koranyiNorm η ^ (-β₂) * ‖horizProj η‖ ^ (-α))
  let Φ : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ := fun ξ ξ' ↦ Φ₀ (ξ⁻¹ * ξ')
  let indB : HeisenbergGroupN n → ℝ≥0∞ := B₁.indicator 1
  have hkn_meas : Measurable (koranyiNorm (n := n)) := by
    rw [show (koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist 1 η by ext; simp]
    exact (continuous_const.dist continuous_id).measurable
  have hΦ₀_meas : Measurable Φ₀ :=
    Measurable.ite (measurableSet_lt hkn_meas measurable_const)
      (ENNReal.measurable_ofReal.comp
        ((hkn_meas.pow_const (-β₁)).mul ((measurable_norm.comp measurable_horizProj).pow_const _)))
      (measurable_const.mul (ENNReal.measurable_ofReal.comp
        ((hkn_meas.pow_const (-β₂)).mul ((measurable_norm.comp measurable_horizProj).pow_const _))))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    hΦ₀_meas.comp ((continuous_fst.inv.mul continuous_snd).measurable)
  have hindB_meas : Measurable indB :=
    measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hΦ_symm : ∀ ξ ξ', Φ ξ' ξ = Φ ξ ξ' := fun ξ ξ' ↦ by
    have hinv : ξ'⁻¹ * ξ = (ξ⁻¹ * ξ')⁻¹ := by group
    dsimp only [Φ, Φ₀]; rw [hinv, koranyiNorm_inv, horizProj_inv, norm_neg]
  have hpt : ∀ ξ ∈ Ω, ∀ᵐ ξ' ∂(volume.restrict Ω),
      E ξ ξ' ≤ ENNReal.ofReal (Clip ^ p) * (indB ξ * Φ ξ ξ' + indB ξ' * Φ ξ ξ') := fun ξ _ ↦
    (ae_horizProj_ne Ω ξ).mono fun ξ' hne ↦ by
      by_cases hor : ξ ∈ B₁ ∨ ξ' ∈ B₁
      · have hind_ge : 1 ≤ indB ξ + indB ξ' := by
          rcases hor with h1 | h2 <;> [exact le_trans (by simp [indB, h1]) le_self_add;
            exact le_trans (by simp [indB, h2]) le_add_self]
        suffices hE : E ξ ξ' ≤ ENNReal.ofReal (Clip ^ p) * Φ ξ ξ' by
          have hind_le : Φ ξ ξ' ≤ indB ξ * Φ ξ ξ' + indB ξ' * Φ ξ ξ' :=
            (by simpa only [one_mul] using mul_le_mul_left hind_ge (Φ ξ ξ') :
              Φ ξ ξ' ≤ (indB ξ + indB ξ') * Φ ξ ξ').trans_eq (add_mul _ _ _)
          exact hE.trans (mul_le_mul_right hind_le _)
        have hz_eq : ‖horizProj ξ - horizProj ξ'‖ = ‖horizProj (ξ⁻¹ * ξ')‖ := by
          rw [norm_sub_rev, show horizProj ξ' - horizProj ξ = horizProj (ξ⁻¹ * ξ') by
            simp [sub_eq_add_neg, add_comm]]
        have hd_eq : dist ξ ξ' = koranyiNorm (ξ⁻¹ * ξ') := by rw [dist_comm, dist_eq]
        have hz_pos : 0 < ‖horizProj (ξ⁻¹ * ξ')‖ :=
          hz_eq ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
        have hd_pos : 0 < koranyiNorm (ξ⁻¹ * ξ') :=
          hz_pos.trans_le (norm_horizProj_le_koranyiNorm _)
        by_cases hdR : koranyiNorm (ξ⁻¹ * ξ') < R
        · have hdiff_le : |u ξ - u ξ'| ≤ Clip * koranyiNorm (ξ⁻¹ * ξ') := by
            have h1 : |u ξ - u ξ'| ≤ (K : ℝ) * koranyiNorm (ξ⁻¹ * ξ') := by
              rw [← Real.dist_eq, ← hd_eq]; exact hLip.dist_le_mul ξ ξ'
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (koranyiNorm_nonneg _))
          have hfp : |u ξ - u ξ'| ^ p ≤ Clip ^ p * koranyiNorm (ξ⁻¹ * ξ') ^ p :=
            (Real.rpow_le_rpow (abs_nonneg _) hdiff_le hp.le).trans_eq
              (Real.mul_rpow hClip_nn (koranyiNorm_nonneg _))
          have hval : |u ξ - u ξ'| ^ p /
              (koranyiNorm (ξ⁻¹ * ξ') ^ β₂ * ‖horizProj (ξ⁻¹ * ξ')‖ ^ α) ≤
              Clip ^ p * (koranyiNorm (ξ⁻¹ * ξ') ^ (-β₁) * ‖horizProj (ξ⁻¹ * ξ')‖ ^ (-α)) :=
            (div_le_div_of_nonneg_right hfp (by positivity)).trans_eq <| by
              rw [mul_div_assoc, div_mul_eq_div_div, ← Real.rpow_sub hd_pos, div_eq_mul_inv,
                ← Real.rpow_neg hz_pos.le]
              congr 3; dsimp only [β₁]; ring
          simpa only [E, Φ, Φ₀, hd_eq, hz_eq, hdR, ↓reduceIte,
            ENNReal.ofReal_mul (Real.rpow_nonneg hClip_nn p)] using ENNReal.ofReal_le_ofReal hval
        · have hdiff_le : |u ξ - u ξ'| ≤ Clip * R := by
            have h1 : |u ξ - u ξ'| ≤ 2 * M := by
              rw [abs_sub_le_iff]
              exact ⟨by linarith [(abs_le.mp (hbound ξ)).2, (abs_le.mp (hbound ξ')).1],
                     by linarith [(abs_le.mp (hbound ξ')).2, (abs_le.mp (hbound ξ)).1]⟩
            calc |u ξ - u ξ'| ≤ 2 * M := h1
              _ = (2 * M / R) * R := (div_mul_cancel₀ (2 * M) hR.ne').symm
              _ ≤ Clip * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
          have hfp : |u ξ - u ξ'| ^ p ≤ Clip ^ p * R ^ p :=
            (Real.rpow_le_rpow (abs_nonneg _) hdiff_le hp.le).trans_eq
              (Real.mul_rpow hClip_nn hR.le)
          have hval : |u ξ - u ξ'| ^ p /
              (koranyiNorm (ξ⁻¹ * ξ') ^ β₂ * ‖horizProj (ξ⁻¹ * ξ')‖ ^ α) ≤
              Clip ^ p * (R ^ p *
                (koranyiNorm (ξ⁻¹ * ξ') ^ (-β₂) * ‖horizProj (ξ⁻¹ * ξ')‖ ^ (-α))) :=
            (div_le_div_of_nonneg_right hfp (by positivity)).trans_eq <| by
              rw [mul_div_assoc, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hd_pos.le,
                ← Real.rpow_neg hz_pos.le]
          simpa only [E, Φ, Φ₀, hd_eq, hz_eq, hdR, ↓reduceIte,
            ENNReal.ofReal_mul (Real.rpow_nonneg hClip_nn p),
            ENNReal.ofReal_mul (Real.rpow_nonneg hR.le p)] using ENNReal.ofReal_le_ofReal hval
      · push Not at hor
        have huξ : u ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hor.1 (hsupp hm)
        have huξ' : u ξ' = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hor.2 (hsupp hm)
        simp [E, huξ, huξ', Real.zero_rpow hp.ne']
  let H : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ :=
    fun ξ ξ' ↦ indB ξ * Φ ξ ξ' + indB ξ' * Φ ξ ξ'
  have hH_meas : Measurable (Function.uncurry H) :=
    ((hindB_meas.comp measurable_fst).mul hΦ_meas).add
      ((hindB_meas.comp measurable_snd).mul hΦ_meas)
  have hdom : horizGagliardoEnergy Ω p s α u ≤
      ENNReal.ofReal (Clip ^ p) * ∫⁻ ξ, ∫⁻ ξ', H ξ ξ' := by
    rw [horizGagliardoEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono (measurable_const.mul hH_meas.lintegral_prod_right')
      fun ξ hξ ↦ ?_).trans (setLIntegral_le_lintegral Ω _)
    dsimp only [Pi.mul_apply]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_mono_ae (hpt ξ hξ)).trans (setLIntegral_le_lintegral Ω _)
  let J : ℝ≥0∞ := ∫⁻ η : HeisenbergGroupN n, Φ₀ η
  have hJ_lt : J < ⊤ := by
    rw [show J = (∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R, Φ₀ η) +
        ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ, Φ₀ η from
        (lintegral_add_compl Φ₀ measurableSet_ball).symm,
      show (∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R, Φ₀ η) =
        ∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R,
          ENNReal.ofReal (koranyiNorm η ^ (-β₁) * ‖horizProj η‖ ^ (-α)) from
        setLIntegral_congr_fun measurableSet_ball fun η hη ↦ by
          have hd : koranyiNorm η < R := by simpa [Metric.mem_ball] using hη
          simp only [Φ₀, hd, ↓reduceIte],
      show (∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ, Φ₀ η) =
        ENNReal.ofReal (R ^ p) * ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ,
          ENNReal.ofReal (koranyiNorm η ^ (-β₂) * ‖horizProj η‖ ^ (-α)) by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_ball.compl fun η hη ↦ by
          have hd : ¬koranyiNorm η < R := by simpa [Metric.mem_ball] using hη
          simp only [Φ₀, hd, ↓reduceIte]]
    exact ENNReal.add_lt_top.mpr
      ⟨lintegral_koranyiNorm_horizProj_ball_lt_top hR hα₁ hspα,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
         (lintegral_koranyiNorm_horizProj_compl_ball_lt_top hR hp hs hα₀ hα₁)⟩
  have hinner_eq : ∀ ξ : HeisenbergGroupN n, ∫⁻ ξ', Φ ξ ξ' = J := fun ξ ↦ by
    rw [← lintegral_mul_left_eq_self (Φ ξ) ξ]
    exact lintegral_congr fun η ↦ by simp only [Φ, inv_mul_cancel_left]
  have hI₁ : (∫⁻ ξ, ∫⁻ ξ', indB ξ * Φ ξ ξ') = volume B₁ * J := by
    rw [lintegral_congr fun ξ ↦ by
      rw [lintegral_const_mul' (indB ξ) (Φ ξ) (by by_cases h : ξ ∈ B₁ <;> simp [indB, h]),
        hinner_eq], lintegral_mul_const _ hindB_meas,
      lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
  have hI₂ : (∫⁻ ξ, ∫⁻ ξ', indB ξ' * Φ ξ ξ') = volume B₁ * J := by
    rw [lintegral_lintegral_swap ((hindB_meas.comp measurable_snd).mul hΦ_meas).aemeasurable]
    simp_rw [hΦ_symm]
    exact hI₁
  have hsum : (∫⁻ ξ, ∫⁻ ξ', H ξ ξ') = volume B₁ * J + volume B₁ * J := by
    rw [lintegral_congr fun ξ ↦ lintegral_add_left' (f := fun ξ' ↦ indB ξ * Φ ξ ξ')
      (measurable_const.mul (hΦ_meas.comp (measurable_const.prodMk measurable_id))).aemeasurable _,
      lintegral_add_left' (f := fun ξ ↦ ∫⁻ ξ', indB ξ * Φ ξ ξ')
        (((hindB_meas.comp measurable_fst).mul hΦ_meas).lintegral_prod_right').aemeasurable,
      hI₁, hI₂]
  have hB₁_lt : volume B₁ < ⊤ := by
    dsimp only [B₁]; rw [volume_closedBall_eq ξ₀ hR.le]
    exact ENNReal.mul_lt_top (unitKoranyiBallVol_lt_top n) ENNReal.ofReal_lt_top
  exact hdom.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hsum ▸ ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hB₁_lt hJ_lt, ENNReal.mul_lt_top hB₁_lt hJ_lt⟩))

/-- Every compactly supported globally Korányi-Lipschitz function belongs to
`MemHorizFracSobolev Ω p s α` whenever $n \ge 1$, $p > 0$, $s > 0$, $0 \le \alpha < 2n$, and
$s p + \alpha < p$. -/
theorem memHorizFracSobolev_of_lipschitzWith [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} {ξ₀ : HeisenbergGroupN n} {R p s α : ℝ} {K : ℝ≥0}
    {u : HeisenbergGroupN n → ℝ}
    (hR : 0 < R) (hp : 0 < p) (hs : 0 < s) (hα₀ : 0 ≤ α)
    (hα₁ : α < 2 * (n : ℝ)) (hspα : s * p + α < p)
    (hLip : LipschitzWith K u) (hsupp : tsupport u ⊆ Metric.closedBall ξ₀ R) :
    MemHorizFracSobolev Ω p s α u :=
  (memHorizFracSobolev_iff_energy_lt_top hp).mpr
    ⟨(hLip.continuous.memLp_of_hasCompactSupport
        ((isCompact_closedBall ξ₀ R).of_isClosed_subset (isClosed_tsupport u) hsupp)).restrict Ω,
     horizGagliardoEnergy_lt_top_of_lipschitzWith hR hp hs hα₀ hα₁ hspα hLip hsupp⟩

end LipschitzEnergy

/-! ### 2. Smooth Compactly Supported Nonzero Witness in $W_0^{s,p,\alpha}(\Omega)$ -/

section SmoothWitness
variable {n : ℕ}

private lemma exists_lipschitzWith_of_contDiffBump
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ}
    (b : ContDiffBump p₀) :
    ∃ K : ℝ≥0, LipschitzWith K b := by
  have hb1 : ContDiff ℝ 1 b := b.contDiff
  have hfc : Continuous (fderiv ℝ b) := hb1.continuous_fderiv one_ne_zero
  have hK_cpt : IsCompact (tsupport b) := b.hasCompactSupport.isCompact
  have hK_ne : (tsupport b).Nonempty := ⟨p₀, subset_tsupport b
    (by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)])⟩
  obtain ⟨qmax, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne (continuous_norm.comp hfc).continuousOn
  let M : ℝ := ‖fderiv ℝ b qmax‖
  have hM : 0 ≤ M := norm_nonneg _
  refine ⟨⟨M, hM⟩, lipschitzWith_of_nnNorm_fderiv_le (hb1.differentiable one_ne_zero) fun q ↦ ?_⟩
  change ‖fderiv ℝ b q‖ ≤ M
  by_cases hq : q ∈ tsupport b
  · exact hmax hq
  · have hev : b =ᶠ[𝓝 q]
        (0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) → ℝ) :=
      Eventually.mono ((isClosed_tsupport b).isOpen_compl.mem_nhds hq)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
    exact hM

private lemma norm_homeomorphProd_sub_le_of_dist_lt_one {B : ℝ}
    {ξ ξ' : HeisenbergGroupN n} (hx : ‖ξ.x‖ ≤ B) (hy : ‖ξ.y‖ ≤ B) (hd : dist ξ ξ' < 1) :
    ‖homeomorphProd ξ - homeomorphProd ξ'‖ ≤ (3 + 4 * B) * dist ξ ξ' := by
  let η : HeisenbergGroupN n := ξ⁻¹ * ξ'
  have hdist_eq : dist ξ ξ' = koranyiNorm η := by rw [dist_comm, dist_eq]
  have hx_diff : ξ'.x - ξ.x = η.x := by
    simp only [η, mul_x, inv_x]; abel
  have hy_diff : ξ'.y - ξ.y = η.y := by
    simp only [η, mul_y, inv_y]; abel
  have hx_norm : ‖ξ.x - ξ'.x‖ ≤ dist ξ ξ' := by
    rw [norm_sub_rev, hx_diff, hdist_eq]; exact norm_x_le_koranyiNorm η
  have hy_norm : ‖ξ.y - ξ'.y‖ ≤ dist ξ ξ' := by
    rw [norm_sub_rev, hy_diff, hdist_eq]; exact norm_y_le_koranyiNorm η
  have hτ_id : ξ'.τ - ξ.τ = η.τ + 2 * inner ℝ ξ.x η.y - 2 * inner ℝ η.x ξ.y := by
    simp only [η, mul_x, mul_y, mul_τ, inv_x, inv_y, inv_τ,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right]
    ring
  have hητ_le : |η.τ| ≤ dist ξ ξ' := by
    have hk_lt : koranyiNorm η < 1 := hdist_eq ▸ hd
    calc |η.τ| ≤ koranyiNorm η ^ 2 := abs_τ_le_koranyiNorm_sq η
      _ ≤ koranyiNorm η := by nlinarith [koranyiNorm_nonneg η]
      _ = dist ξ ξ' := hdist_eq.symm
  have hτ_norm : |ξ.τ - ξ'.τ| ≤ (1 + 4 * B) * dist ξ ξ' := by
    rw [abs_sub_comm, hτ_id]
    have hcs1 : |inner ℝ ξ.x η.y| ≤ B * dist ξ ξ' :=
      (abs_real_inner_le_norm ξ.x η.y).trans
        (mul_le_mul hx (by rwa [← hy_diff, norm_sub_rev]) (norm_nonneg _)
          (hx.trans' (norm_nonneg _)))
    have hcs2 : |inner ℝ η.x ξ.y| ≤ B * dist ξ ξ' := by
      rw [mul_comm]
      exact (abs_real_inner_le_norm η.x ξ.y).trans
        (mul_le_mul (by rwa [← hx_diff, norm_sub_rev]) hy (norm_nonneg _) dist_nonneg)
    have htri : |η.τ + 2 * inner ℝ ξ.x η.y - 2 * inner ℝ η.x ξ.y| ≤
        |η.τ| + 2 * |inner ℝ ξ.x η.y| + 2 * |inner ℝ η.x ξ.y| := by
      calc |η.τ + 2 * inner ℝ ξ.x η.y - 2 * inner ℝ η.x ξ.y|
          ≤ |η.τ + 2 * inner ℝ ξ.x η.y| + |2 * inner ℝ η.x ξ.y| := abs_sub _ _
        _ ≤ |η.τ| + |2 * inner ℝ ξ.x η.y| + |2 * inner ℝ η.x ξ.y| :=
            add_le_add_left (abs_add_le _ _) _
        _ = |η.τ| + 2 * |inner ℝ ξ.x η.y| + 2 * |inner ℝ η.x ξ.y| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hprod : ‖homeomorphProd ξ - homeomorphProd ξ'‖ ≤
      ‖ξ.x - ξ'.x‖ + ‖ξ.y - ξ'.y‖ + |ξ.τ - ξ'.τ| := by
    change ‖(ξ.x - ξ'.x, ξ.y - ξ'.y, ξ.τ - ξ'.τ)‖ ≤ _
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
    have h1 := norm_nonneg (ξ.x - ξ'.x)
    have h2 := norm_nonneg (ξ.y - ξ'.y)
    have h3 := abs_nonneg (ξ.τ - ξ'.τ)
    simp only [max_le_iff]
    exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
  linarith

private lemma exists_lipschitzWith_comp_homeomorphProd
    {p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ}
    (b : ContDiffBump p₀) :
    ∃ K : ℝ≥0, LipschitzWith K (fun ξ : HeisenbergGroupN n ↦ b (homeomorphProd ξ)) := by
  obtain ⟨Mb, hbLip⟩ := exists_lipschitzWith_of_contDiffBump b
  let K₀ : Set (HeisenbergGroupN n) := homeomorphProd ⁻¹' Metric.closedBall p₀ b.rOut
  let B : ℝ := ‖p₀‖ + b.rOut
  have hB_coords : ∀ ξ ∈ K₀, ‖ξ.x‖ ≤ B ∧ ‖ξ.y‖ ≤ B := fun ξ hξ ↦ by
    have hp_le : ‖homeomorphProd ξ‖ ≤ B := by
      have hd : dist (homeomorphProd ξ) p₀ ≤ b.rOut := Metric.mem_closedBall.mp hξ
      rw [dist_eq_norm] at hd
      calc ‖homeomorphProd ξ‖ = ‖(homeomorphProd ξ - p₀) + p₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖homeomorphProd ξ - p₀‖ + ‖p₀‖ := norm_add_le _ _
        _ ≤ b.rOut + ‖p₀‖ := add_le_add_left hd _
        _ = B := add_comm _ _
    refine ⟨?_, ?_⟩
    · exact (norm_fst_le (homeomorphProd ξ)).trans hp_le
    · exact ((norm_fst_le (homeomorphProd ξ).2).trans (norm_snd_le (homeomorphProd ξ))).trans hp_le
  let L : ℝ := max 2 ((Mb : ℝ) * (3 + 4 * B))
  have hL : 0 ≤ L := le_trans (by norm_num) (le_max_left _ _)
  have hmem_bound : ∀ {ξ ξ' : HeisenbergGroupN n}, ξ ∈ K₀ →
      |b (homeomorphProd ξ) - b (homeomorphProd ξ')| ≤ L * dist ξ ξ' := by
    intro ξ ξ' hξ
    by_cases hd : dist ξ ξ' < 1
    · obtain ⟨hx, hy⟩ := hB_coords ξ hξ
      have h1 : |b (homeomorphProd ξ) - b (homeomorphProd ξ')| ≤
          (Mb : ℝ) * ‖homeomorphProd ξ - homeomorphProd ξ'‖ := by
        rw [← Real.dist_eq, ← dist_eq_norm]; exact hbLip.dist_le_mul _ _
      calc |b (homeomorphProd ξ) - b (homeomorphProd ξ')|
          ≤ (Mb : ℝ) * ((3 + 4 * B) * dist ξ ξ') :=
            h1.trans (mul_le_mul_of_nonneg_left
              (norm_homeomorphProd_sub_le_of_dist_lt_one hx hy hd) (NNReal.coe_nonneg Mb))
        _ = ((Mb : ℝ) * (3 + 4 * B)) * dist ξ ξ' := by ring
        _ ≤ L * dist ξ ξ' := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · push Not at hd
      have h2 : |b (homeomorphProd ξ) - b (homeomorphProd ξ')| ≤ 2 := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [b.nonneg (x := homeomorphProd ξ'), b.le_one (x := homeomorphProd ξ)],
               by linarith [b.nonneg (x := homeomorphProd ξ), b.le_one (x := homeomorphProd ξ')]⟩
      calc |b (homeomorphProd ξ) - b (homeomorphProd ξ')|
          ≤ 2 := h2
        _ ≤ L * 1 := by linarith [le_max_left (2 : ℝ) ((Mb : ℝ) * (3 + 4 * B))]
        _ ≤ L * dist ξ ξ' := mul_le_mul_of_nonneg_left hd hL
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun ξ ξ' ↦ ?_⟩
  change |b (homeomorphProd ξ) - b (homeomorphProd ξ')| ≤ L * dist ξ ξ'
  by_cases hξ : ξ ∈ K₀
  · exact hmem_bound hξ
  · by_cases hξ' : ξ' ∈ K₀
    · rw [abs_sub_comm, dist_comm]; exact hmem_bound hξ'
    · have hf1 : b (homeomorphProd ξ) = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])
      have hf2 : b (homeomorphProd ξ') = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])
      rw [hf1, hf2, sub_self, abs_zero]
      exact mul_nonneg hL dist_nonneg

/-- **Existence of a smooth compactly supported nonzero witness in $W_0^{s,p,\alpha}(\Omega)$**:
for $n \ge 1$, every nonempty open subset $\Omega \subseteq \mathbb{H}^n$, and parameters
$p > 0$, $s > 0$, $0 \le \alpha < 2n$ with $s p + \alpha < p$, there exists a smooth function
$f \in C_c^\infty(\Omega)$ taking the value $1$ at a point of $\Omega$ and belonging to
`MemHorizFracSobolevZero Ω p s α`. -/
theorem exists_nonzero_memHorizFracSobolevZero [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {p s α : ℝ} (hp : 0 < p) (hs : 0 < s) (hα₀ : 0 ≤ α)
    (hα₁ : α < 2 * (n : ℝ)) (hspα : s * p + α < p) :
    ∃ f : HeisenbergGroupN n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (f ∘ equivProd.symm) ∧
      HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      (∃ ξ₀ ∈ Ω, f ξ₀ = 1) ∧
      MemHorizFracSobolevZero Ω p s α f := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  let p₀ := homeomorphProd ξ₀
  have hopen_img : IsOpen (homeomorphProd '' Ω) := homeomorphProd.isOpenMap Ω hΩ
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp hopen_img p₀ ⟨ξ₀, hξ₀, rfl⟩
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let b : ContDiffBump p₀ :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  let f : HeisenbergGroupN n → ℝ := fun ξ ↦ b (homeomorphProd ξ)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (f ∘ equivProd.symm) := by
    have hcomp : f ∘ equivProd.symm = b := by ext q; rfl
    rw [hcomp]; exact b.contDiff
  let K₀ : Set (HeisenbergGroupN n) := homeomorphProd ⁻¹' Metric.closedBall p₀ r
  have hK₀_sub : K₀ ⊆ Ω := fun ξ hξ ↦ by
    have hmem : homeomorphProd ξ ∈ homeomorphProd '' Ω :=
      hball_sub (Metric.closedBall_subset_ball (half_lt_self hr₀) hξ)
    rcases hmem with ⟨η, hη, heq⟩
    exact homeomorphProd.injective heq ▸ hη
  have hK₀_cpt : IsCompact K₀ :=
    homeomorphProd.isCompact_preimage.mpr (isCompact_closedBall p₀ r)
  have htsupp_K₀ : tsupport f ⊆ K₀ :=
    closure_minimal (fun ξ hξ ↦ by
      have hm : homeomorphProd ξ ∈ Function.support b := hξ
      rw [b.support_eq] at hm
      exact Metric.ball_subset_closedBall hm)
      (Metric.isClosed_closedBall.preimage homeomorphProd.continuous)
  have hsupp : HasCompactSupport f :=
    hK₀_cpt.of_isClosed_subset (isClosed_tsupport f) htsupp_K₀
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall ξ₀).mp hK₀_cpt.isBounded
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsupp_ball : tsupport f ⊆ Metric.closedBall ξ₀ R :=
    htsupp_K₀.trans (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1)))
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_comp_homeomorphProd b
  have hf_sob : MemHorizFracSobolev Ω p s α f :=
    memHorizFracSobolev_of_lipschitzWith hR hp hs hα₀ hα₁ hspα hLip hsupp_ball
  refine ⟨f, hsmooth, hsupp, htsupp_K₀.trans hK₀_sub,
    ⟨ξ₀, hξ₀, b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)⟩,
    memHorizFracSobolevZero_of_contDiff_hasCompactSupport hp hf_sob hsmooth hsupp
      (htsupp_K₀.trans hK₀_sub)⟩

end SmoothWitness

/-! ### 3. $W_0^{s,p,\alpha}$ Closure Extensions of Theorems 1.1 and 1.2 -/

section SobolevZeroClosure
variable {n : ℕ}

private lemma eLpNorm_le_eHorizFracSobolevNorm {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    (hp : 0 < p) (g : HeisenbergGroupN n → ℝ) :
    MeasureTheory.eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ≤
      eHorizFracSobolevNorm Ω p s α g := by
  have h1 : MeasureTheory.eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ^ p ≤
      MeasureTheory.eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
        horizGagliardoEnergy Ω p s α g := le_self_add
  calc MeasureTheory.eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω)
      = (MeasureTheory.eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (MeasureTheory.eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
          horizGagliardoEnergy Ω p s α g) ^ (1 / p) :=
          ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp.le)
    _ = eHorizFracSobolevNorm Ω p s α g := (eHorizFracSobolevNorm_def Ω p s α g).symm

private lemma eLpNorm_prod_withDensity_eq_eHorizGagliardoSeminorm [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ} (hp : 0 < p)
    {h : HeisenbergGroupN n → ℝ} (hh : Measurable h) :
    let μΩ := volume.restrict Ω
    let ν := (μΩ.prod μΩ).withDensity fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦
      (ENNReal.ofReal (dist q.1 q.2 ^ ((homDimNat n : ℝ) + s * p) *
        ‖horizProj q.1 - horizProj q.2‖ ^ α))⁻¹
    MeasureTheory.eLpNorm (fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦ h q.1 - h q.2)
        (ENNReal.ofReal p) ν =
      eHorizGagliardoSeminorm Ω p s α h := by
  intro μΩ ν
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiff_meas : Measurable (fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦ h q.1 - h q.2) :=
    (hh.comp measurable_fst).sub (hh.comp measurable_snd)
  let w : HeisenbergGroupN n × HeisenbergGroupN n → ℝ≥0∞ := fun q ↦
    (ENNReal.ofReal (dist q.1 q.2 ^ ((homDimNat n : ℝ) + s * p) *
      ‖horizProj q.1 - horizProj q.2‖ ^ α))⁻¹
  have hw_meas : Measurable w := by
    have h1 : Measurable (fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦
        dist q.1 q.2 ^ ((homDimNat n : ℝ) + s * p)) :=
      (continuous_fst.dist continuous_snd).measurable.pow_const _
    have h2 : Measurable (fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦
        ‖horizProj q.1 - horizProj q.2‖ ^ α) :=
      ((continuous_horizProj.comp continuous_fst).sub
        (continuous_horizProj.comp continuous_snd)).norm.measurable.pow_const α
    exact (ENNReal.measurable_ofReal.comp (h1.mul h2)).inv
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hdiff_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, eHorizGagliardoSeminorm_def]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul (μΩ.prod μΩ) hw_meas
      (hdiff_meas.eNorm.pow_const p),
    lintegral_prod _ (hw_meas.mul (hdiff_meas.eNorm.pow_const p)).aemeasurable,
    horizGagliardoEnergy_eq_lintegral_ediv]
  refine lintegral_congr fun ξ ↦ lintegral_congr_ae <| (ae_horizProj_ne Ω ξ).mono fun ξ' hne ↦ ?_
  dsimp only [Pi.mul_apply, w]
  have hz : 0 < ‖horizProj ξ - horizProj ξ'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hd : 0 < dist ξ ξ' := hz.trans_le (norm_horizProj_sub_le_dist ξ ξ')
  have hB : 0 < dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) := Real.rpow_pos_of_pos hd _
  rw [← ofReal_norm, Real.norm_eq_abs,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
    ENNReal.ofReal_mul hB.le, mul_comm, ← div_eq_mul_inv]

private lemma horizGagliardoEnergy_congr_ae {Ω : Set (HeisenbergGroupN n)}
    (p s α : ℝ) {h₁ h₂ : HeisenbergGroupN n → ℝ} (hae : h₁ =ᵐ[volume.restrict Ω] h₂) :
    horizGagliardoEnergy Ω p s α h₁ = horizGagliardoEnergy Ω p s α h₂ := by
  rw [horizGagliardoEnergy_def, horizGagliardoEnergy_def]
  refine lintegral_congr_ae (hae.mono fun ξ hξ ↦ lintegral_congr_ae (hae.mono fun ξ' hξ' ↦ ?_))
  dsimp only
  rw [hξ, hξ']

private lemma eHorizGagliardoSeminorm_congr_ae {Ω : Set (HeisenbergGroupN n)}
    (p s α : ℝ) {h₁ h₂ : HeisenbergGroupN n → ℝ} (hae : h₁ =ᵐ[volume.restrict Ω] h₂) :
    eHorizGagliardoSeminorm Ω p s α h₁ = eHorizGagliardoSeminorm Ω p s α h₂ := by
  rw [eHorizGagliardoSeminorm_def, eHorizGagliardoSeminorm_def,
    horizGagliardoEnergy_congr_ae p s α hae]

private lemma limsup_horizGagliardoEnergy_le [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ} {f : HeisenbergGroupN n → ℝ}
    {u : ℕ → HeisenbergGroupN n → ℝ}
    (hp : 1 ≤ p) (hf_lp : MeasureTheory.MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hu_cont : ∀ k, Continuous (u k))
    (htend : Tendsto (fun k ↦ eHorizFracSobolevNorm Ω p s α (f - u k)) atTop (𝓝 0)) :
    limsup (fun k ↦ horizGagliardoEnergy Ω p s α (u k)) atTop ≤
      horizGagliardoEnergy Ω p s α f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  let f₀ : HeisenbergGroupN n → ℝ := hf_lp.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[volume.restrict Ω] f₀ := hf_lp.aestronglyMeasurable.ae_eq_mk
  let μΩ := volume.restrict Ω
  let ν := (μΩ.prod μΩ).withDensity fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦
    (ENNReal.ofReal (dist q.1 q.2 ^ ((homDimNat n : ℝ) + s * p) *
      ‖horizProj q.1 - horizProj q.2‖ ^ α))⁻¹
  have hsem_le : ∀ k, eHorizGagliardoSeminorm Ω p s α (u k) ≤
      eHorizGagliardoSeminorm Ω p s α f + eHorizFracSobolevNorm Ω p s α (f - u k) := fun k ↦ by
    have huk_meas : Measurable (u k) := (hu_cont k).measurable
    have hdiff_meas : Measurable (u k - f₀) := huk_meas.sub hf₀_meas
    have hsplit : (fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦ u k q.1 - u k q.2) =
        (fun q ↦ f₀ q.1 - f₀ q.2) + (fun q ↦ (u k - f₀) q.1 - (u k - f₀) q.2) := by
      ext q; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have htri := eLpNorm_add_le (μ := ν)
      (f := fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦ f₀ q.1 - f₀ q.2)
      (g := fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦ (u k - f₀) q.1 - (u k -
        f₀) q.2) hp_ge1
    rw [← hsplit, eLpNorm_prod_withDensity_eq_eHorizGagliardoSeminorm hp_pos huk_meas,
      eLpNorm_prod_withDensity_eq_eHorizGagliardoSeminorm hp_pos hf₀_meas,
      eLpNorm_prod_withDensity_eq_eHorizGagliardoSeminorm hp_pos hdiff_meas] at htri
    have heq_f : eHorizGagliardoSeminorm Ω p s α f₀ = eHorizGagliardoSeminorm Ω p s α f :=
      eHorizGagliardoSeminorm_congr_ae p s α hf₀_ae.symm
    have heq_diff : eHorizGagliardoSeminorm Ω p s α (u k - f₀) =
        eHorizGagliardoSeminorm Ω p s α (f - u k) := by
      refine (eHorizGagliardoSeminorm_congr_ae p s α
        (hf₀_ae.symm.mono fun ξ hξ ↦ show (u k - f₀) ξ = (u k - f) ξ by simp [hξ])).trans ?_
      rw [eHorizGagliardoSeminorm_def, eHorizGagliardoSeminorm_def,
        show u k - f = -(f - u k) by ext; simp, horizGagliardoEnergy_neg]
    have hsem_norm : eHorizGagliardoSeminorm Ω p s α (f - u k) ≤
        eHorizFracSobolevNorm Ω p s α (f - u k) := by
      rw [eHorizGagliardoSeminorm_def, eHorizFracSobolevNorm_def]
      exact ENNReal.rpow_le_rpow le_add_self (one_div_nonneg.mpr hp_pos.le)
    rw [heq_f, heq_diff] at htri
    exact htri.trans (add_le_add_right hsem_norm _)
  have hlimsup_sem : limsup (fun k ↦ eHorizGagliardoSeminorm Ω p s α (u k)) atTop ≤
      eHorizGagliardoSeminorm Ω p s α f := by
    have htend_rhs : Tendsto (fun k ↦ eHorizGagliardoSeminorm Ω p s α f +
        eHorizFracSobolevNorm Ω p s α (f - u k)) atTop
        (𝓝 (eHorizGagliardoSeminorm Ω p s α f)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add htend)
    exact (limsup_le_limsup (Eventually.of_forall hsem_le)).trans_eq htend_rhs.limsup_eq
  have hpow_eq : ∀ g : HeisenbergGroupN n → ℝ,
      eHorizGagliardoSeminorm Ω p s α g ^ p = horizGagliardoEnergy Ω p s α g := fun g ↦ by
    rw [eHorizGagliardoSeminorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one]
  rw [← hpow_eq f]
  by_cases hL : eHorizGagliardoSeminorm Ω p s α f = ⊤
  · rw [hL, ENNReal.top_rpow_of_pos hp_pos]; exact le_top
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    let L := eHorizGagliardoSeminorm Ω p s α f
    have hne_bot : NeBot (𝓝[>] L) :=
      nhdsGT_neBot_of_exists_gt ⟨⊤, lt_top_iff_ne_top.mpr hL⟩
    have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ x ^ p) L :=
      (ENNReal.continuous_rpow_const (y := p)).continuousAt
    obtain ⟨a, ha_lt, ha_gt⟩ :=
      (((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hy).and
        (self_mem_nhdsWithin (s := Set.Ioi L))).exists
    have hev : ∀ᶠ k in atTop, eHorizGagliardoSeminorm Ω p s α (u k) < a :=
      eventually_lt_of_limsup_lt (hlimsup_sem.trans_lt ha_gt)
    have hev_pow : ∀ᶠ k in atTop, horizGagliardoEnergy Ω p s α (u k) ≤ y :=
      hev.mono fun k hk ↦ by
        rw [← hpow_eq]; exact (ENNReal.rpow_le_rpow hk.le hp_pos.le).trans ha_lt.le
    exact limsup_le_of_le (by isBoundedDefault) hev_pow

private lemma lintegral_weighted_le_of_compactSupport_subset
    {Ω : Set (HeisenbergGroupN n)} (hΩ : IsOpen Ω)
    {W : HeisenbergGroupN n → ℝ} {p s α C : ℝ}
    (hCc : ∀ g : C_c(↥Ω, ℝ),
      ∫⁻ ξ in Ω, ENNReal.ofReal (|extendZero g ξ| ^ p / W ξ) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Ω p s α (extendZero g))
    {v : HeisenbergGroupN n → ℝ} (hv_cont : Continuous v)
    (hv_supp : HasCompactSupport v) (hv_tsupp : tsupport v ⊆ Ω) :
    ∫⁻ ξ in Ω, ENNReal.ofReal (|v ξ| ^ p / W ξ) ≤
      ENNReal.ofReal C * horizGagliardoEnergy Ω p s α v := by
  have hK_cpt : IsCompact (Subtype.val ⁻¹' tsupport v : Set ↥Ω) :=
    (hΩ.isOpenEmbedding_subtypeVal.toIsInducing.isCompact_preimage_iff
      (by rw [Subtype.range_coe_subtype]; exact hv_tsupp)).mpr hv_supp.isCompact
  let g : C_c(↥Ω, ℝ) :=
    ⟨⟨fun x ↦ v x.1, hv_cont.comp continuous_subtype_val⟩,
     HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx ↦ subset_tsupport v hx⟩
  have hext : extendZero g = v := by
    ext ξ; by_cases hξ : ξ ∈ Ω
    · exact extendZero_coe g ⟨ξ, hξ⟩
    · rw [extendZero_of_notMem g hξ]
      exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hv_tsupp hm)).symm
  simpa only [hext] using hCc g

private lemma lintegral_weighted_le_liminf_of_tendsto_ae
    {Ω : Set (HeisenbergGroupN n)} {W : HeisenbergGroupN n → ℝ} (hW : Measurable W)
    {p : ℝ} (hp : 0 < p) {f : HeisenbergGroupN n → ℝ} {v : ℕ → HeisenbergGroupN n → ℝ}
    (hv_cont : ∀ m, Continuous (v m))
    (hv_ae : ∀ᵐ ξ ∂(volume.restrict Ω), Tendsto (fun m ↦ v m ξ) atTop (𝓝 (f ξ))) :
    ∫⁻ ξ in Ω, ENNReal.ofReal (|f ξ| ^ p / W ξ) ≤
      liminf (fun m ↦ ∫⁻ ξ in Ω, ENNReal.ofReal (|v m ξ| ^ p / W ξ)) atTop := by
  let g : ℕ → HeisenbergGroupN n → ℝ≥0∞ :=
    fun m ξ ↦ ENNReal.ofReal (|v m ξ| ^ p / W ξ)
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦
    ENNReal.measurable_ofReal.comp
      (((continuous_abs.comp (hv_cont m)).measurable.pow_const p).div hW)
  have hae_lim : ∀ᵐ ξ ∂(volume.restrict Ω),
      liminf (fun m ↦ g m ξ) atTop = ENNReal.ofReal (|f ξ| ^ p / W ξ) :=
    hv_ae.mono fun ξ hξ ↦ by
      have hcont_x : Continuous (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p / W ξ)) :=
        ENNReal.continuous_ofReal.comp ((continuous_abs.rpow_const
          (fun _ ↦ Or.inr hp.le)).div_const (W ξ))
      exact (hcont_x.continuousAt.tendsto.comp hξ).liminf_eq
  rw [← lintegral_congr_ae hae_lim]
  exact lintegral_liminf_le hg_meas

private lemma liminf_subseq_mul_le_of_limsup_le {C : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {a u : ℕ → ℝ≥0∞} {E₀ : ℝ≥0∞}
    (ha : ∀ k, a k ≤ ENNReal.ofReal C * u k)
    (hlimsup : limsup u atTop ≤ E₀) :
    liminf (fun m ↦ a (φ m)) atTop ≤ ENNReal.ofReal C * E₀ := by
  by_cases hE : E₀ = ⊤
  · rw [hE]
    by_cases hC0 : ENNReal.ofReal C = 0
    · rw [hC0, zero_mul]
      exact Filter.liminf_le_of_frequently_le'
        (Eventually.of_forall fun m ↦ by simpa [hC0] using ha (φ m)).frequently
    · rw [ENNReal.mul_top hC0]; exact le_top
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    have hne_bot : NeBot (𝓝[>] E₀) :=
      nhdsGT_neBot_of_exists_gt ⟨⊤, lt_top_iff_ne_top.mpr hE⟩
    have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ ENNReal.ofReal C * x) E₀ :=
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt
    obtain ⟨b, hb_lt, hb_gt⟩ :=
      (((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hy).and
        (self_mem_nhdsWithin (s := Set.Ioi E₀))).exists
    have hev : ∀ᶠ k in atTop, u k < b :=
      eventually_lt_of_limsup_lt (hlimsup.trans_lt hb_gt)
    have hev_a : ∀ᶠ m in atTop, a (φ m) ≤ y :=
      (hφ.tendsto_atTop.eventually hev).mono fun m hm ↦
        (ha (φ m)).trans ((mul_le_mul_right hm.le _).trans hb_lt.le)
    exact Filter.liminf_le_of_frequently_le' hev_a.frequently

private lemma lintegral_weighted_le_of_sobolevZero [NeZero n]
    {Ω : Set (HeisenbergGroupN n)} (hΩ : IsOpen Ω)
    {W : HeisenbergGroupN n → ℝ} (hW : Measurable W)
    {p s α C : ℝ} (hp : 1 ≤ p)
    (hCc : ∀ g : C_c(↥Ω, ℝ),
      ∫⁻ ξ in Ω, ENNReal.ofReal (|extendZero g ξ| ^ p / W ξ) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Ω p s α (extendZero g))
    {f : HeisenbergGroupN n → ℝ} (hf : MemHorizFracSobolevZero Ω p s α f) :
    ∫⁻ ξ in Ω, ENNReal.ofReal (|f ξ| ^ p / W ξ) ≤
      ENNReal.ofReal C * horizGagliardoEnergy Ω p s α f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  obtain ⟨hf_sob, u, hu_prop, hu_tend⟩ := memHorizFracSobolevZero_iff.mp hf
  have hu_cont : ∀ k, Continuous (u k) := fun k ↦ by
    have h1 : Continuous (u k ∘ equivProd.symm) := (hu_prop k).2.1.continuous
    simpa [Function.comp_def] using h1.comp homeomorphProd.continuous
  have hu_lp_tend : Tendsto
      (fun k ↦ MeasureTheory.eLpNorm (u k - f) (ENNReal.ofReal p) (volume.restrict Ω))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_tend
      (fun _ ↦ zero_le) fun k ↦ ?_
    rw [show u k - f = -(f - u k) by ext; simp, MeasureTheory.eLpNorm_neg]
    exact eLpNorm_le_eHorizFracSobolevNorm hp_pos (f - u k)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp_ne0 hu_lp_tend).exists_seq_tendsto_ae
  have hfatou := lintegral_weighted_le_liminf_of_tendsto_ae hW hp_pos
    (fun m ↦ hu_cont (φ m)) hφ_ae
  have hstep : ∀ k, ∫⁻ ξ in Ω, ENNReal.ofReal (|u k ξ| ^ p / W ξ) ≤
      ENNReal.ofReal C * horizGagliardoEnergy Ω p s α (u k) := fun k ↦
    lintegral_weighted_le_of_compactSupport_subset hΩ hCc (hu_cont k)
      (hu_prop k).2.2.1 (hu_prop k).2.2.2
  exact hfatou.trans (liminf_subseq_mul_le_of_limsup_le hφ_mono hstep
    (limsup_horizGagliardoEnergy_le hp (memHorizFracSobolev_iff.mp hf_sob).1 hu_cont hu_tend))

/-- **Half-space fractional Hardy inequality on $W_0^{s,p,\alpha}(\mathbb{H}^n_+)$**
(Theorem 1.1 closure): for $n \ge 1$, $p \ge 1$, $s \in (0, 1)$, $s p > 1$, and
$\alpha \ge (Q - 2 + s p) / 2$, there exists $C > 0$ such that every
`f ∈ MemHorizFracSobolevZero (halfSpaceX n) p s α` satisfies
$\int_{\mathbb{H}^n_+} |f(\xi)|^p (x_1^{sp} \|z\|^\alpha)^{-1} \, d\xi \le
C \mathcal{E}_{\mathbb{H}^n_+}(f)$. -/
theorem fractional_hardy_halfSpaceX_sobolevZero [NeZero n] {p s α : ℝ} (hp : 1 ≤ p)
    (hs : s ∈ Set.Ioo 0 1) (hsp : 1 < s * p) (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α) :
    ∃ C > 0, ∀ f : HeisenbergGroupN n → ℝ, MemHorizFracSobolevZero (halfSpaceX n) p s α f →
      ∫⁻ ξ in halfSpaceX n,
          ENNReal.ofReal (|f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy (halfSpaceX n) p s α f := by
  obtain ⟨C, hC, hCc⟩ := fractional_hardy_halfSpaceX (n := n) hp hs hsp hα
  have hW : Measurable (fun ξ : HeisenbergGroupN n ↦ (ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_x).measurable.pow_const _).mul
      ((continuous_norm.comp continuous_horizProj).measurable.pow_const α)
  exact ⟨C, hC, fun f hf ↦ lintegral_weighted_le_of_sobolevZero isOpen_halfSpaceX hW hp hCc hf⟩

/-- **Subcritical whole-space fractional Hardy inequality on $W_0^{s,p,\alpha}(\mathbb{H}^n)$**
(Theorem 1.2(i) closure): for $n \ge 1$, $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with
$s p + \alpha < Q - 2$, there exists $C > 0$ such that every
`f ∈ MemHorizFracSobolevZero Set.univ p s α` satisfies
$\int_{\mathbb{H}^n} |f(\xi)|^p (d(\xi)^{sp} \|z\|^\alpha)^{-1} \, d\xi \le
C \mathcal{E}_{\mathbb{H}^n}(f)$. -/
theorem fractional_hardy_wholeSpace_subcritical_sobolevZero [NeZero n] {p s α : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα : 0 ≤ α)
    (hsub : s * p + α < (homDimNat n : ℝ) - 2) :
    ∃ C > 0, ∀ f : HeisenbergGroupN n → ℝ, MemHorizFracSobolevZero Set.univ p s α f →
      ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α f := by
  obtain ⟨C, hC, hCc⟩ := fractional_hardy_wholeSpace_subcritical (n := n) hp hs hα hsub
  have hkn_meas : Measurable (koranyiNorm (n := n)) := by
    rw [show (koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist 1 η by ext; simp]
    exact (continuous_const.dist continuous_id).measurable
  have hW : Measurable (fun ξ : HeisenbergGroupN n ↦
      koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α) :=
    (hkn_meas.pow_const (s * p)).mul
      ((continuous_norm.comp continuous_horizProj).measurable.pow_const α)
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hres := lintegral_weighted_le_of_sobolevZero isOpen_univ hW hp
    (fun g ↦ by
      have hcoe := coe_extendZeroCc isOpen_univ g
      rw [Measure.restrict_univ]
      simpa only [hcoe] using hCc (extendZeroCc isOpen_univ g)) hf
  rwa [Measure.restrict_univ] at hres

/-- **Supercritical whole-space fractional Hardy inequality on
$W_0^{s,p,\alpha}(\mathbb{H}^n \setminus \{z = 0\})$** (Theorem 1.2(ii) closure): for
$n \ge 1$, $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with $s p + \alpha > Q - 2$, there exists
$C > 0$ such that every `f ∈ MemHorizFracSobolevZero (horizAxisCompl n) p s α` satisfies
$\int_{\mathbb{H}^n} |f(\xi)|^p (d(\xi)^{sp} \|z\|^\alpha)^{-1} \, d\xi \le
C \mathcal{E}_{\mathbb{H}^n}(f)$. -/
theorem fractional_hardy_wholeSpace_supercritical_sobolevZero [NeZero n] {p s α : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα : 0 ≤ α)
    (hsup : (homDimNat n : ℝ) - 2 < s * p + α) :
    ∃ C > 0, ∀ f : HeisenbergGroupN n → ℝ, MemHorizFracSobolevZero (horizAxisCompl n) p s α f →
      ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α f := by
  obtain ⟨C, hC, hCc⟩ := fractional_hardy_wholeSpace_supercritical (n := n) hp hs hα hsup
  have hkn_meas : Measurable (koranyiNorm (n := n)) := by
    rw [show (koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist 1 η by ext; simp]
    exact (continuous_const.dist continuous_id).measurable
  have hW : Measurable (fun ξ : HeisenbergGroupN n ↦
      koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α) :=
    (hkn_meas.pow_const (s * p)).mul
      ((continuous_norm.comp continuous_horizProj).measurable.pow_const α)
  have hae_mem : ∀ᵐ ξ : HeisenbergGroupN n, ξ ∈ horizAxisCompl n := by
    rw [ae_iff, show {ξ : HeisenbergGroupN n | ¬ξ ∈ horizAxisCompl n} =
        {ξ | horizProj ξ = 0} by ext; simp [horizAxisCompl_def]]
    exact volume_horizProj_eq_zero 0
  have hres_eq : volume.restrict (horizAxisCompl n) = volume :=
    Measure.restrict_eq_self_of_ae_mem hae_mem
  have henergy_eq : ∀ h : HeisenbergGroupN n → ℝ,
      horizGagliardoEnergy (horizAxisCompl n) p s α h = horizGagliardoEnergy Set.univ p s α h :=
    fun h ↦ by simp only [horizGagliardoEnergy_def, hres_eq, Measure.restrict_univ]
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hres := lintegral_weighted_le_of_sobolevZero isOpen_horizAxisCompl hW hp
    (fun g ↦ by
      rw [hres_eq, henergy_eq]
      exact hCc g) hf
  rwa [hres_eq, henergy_eq] at hres

end SobolevZeroClosure

end Papers.arxiv_2412_07439
