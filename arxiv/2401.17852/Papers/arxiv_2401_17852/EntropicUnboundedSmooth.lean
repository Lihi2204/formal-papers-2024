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

public import Papers.arxiv_2401_17852.DanskinExtended
public import Papers.arxiv_2401_17852.EntropicCompactApprox

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2401_17852.QuadraticRegularizationBase

/-!
# Entropic Regularization Smoothing for Unbounded Lower-Level Constraint Sets

Section 4.2 definitions, continuous differentiability, smoothed
`ENNAMCQ`, integral lower bound, and smooth value-function approximation for entropic
regularization over closed unbounded lower-level constraint sets `Y` approximated by compact
exhaustions `{Y_μ : μ > 0}`:

1. **Unbounded entropic definitions and exhaustion hypotheses**:
   `entropicUnboundedValueFun`, `entropicUnboundedGibbs`, `IsCompactExhaustion`
   (including `isCompactExhaustion_inter_closedBall`), and `SatisfiesControlledVolume`
   (`\label{assume:controlledvolume}`, including `satisfiesControlledVolume_of_poly_bound`).
2. **Continuous differentiability**:
   `hasGradientAt_entropicUnboundedValueFun`, `gradient_entropicUnboundedValueFun`, and
   `contDiffOn_entropicUnboundedValueFun`.
3. **Smoothed `ENNAMCQ`**:
   `satisfiesSmoothedENNAMCQAt_entropicUnboundedValueFun`.
4. **Integral lower bound and smooth value
   approximation**:
   `integral_exp_neg_unbounded_lower_bound`, `isSmoothApproxFamilyOn_entropicUnboundedValueFun`,
   and `not_isSmoothApproxFamilyOn_entropicUnboundedValueFun_of_uncontrolledVolume` when
   `μ * log (vol Y_μ) ↛ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 1. Unbounded Entropic Definitions, Compact Exhaustions, and Controlled Volume -/

section EntropicUnboundedDefs

/-- Entropic regularization value function `v_μ^{ent}(x) = -μ * log (∫_{Y_μ} exp (-μ⁻¹ g_μ(x, y)))`
over a `μ`-indexed compact exhaustion `Yμ : ℝ → Set F`. -/
@[expose] def entropicUnboundedValueFun {E F : Type*} [MeasurableSpace F] (ν : Measure F)
    (Yμ : ℝ → Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) : ℝ :=
  entropicCompactValueFun ν (Yμ μ) gμ μ x

@[simp, grind =] theorem entropicUnboundedValueFun_apply {E F : Type*} [MeasurableSpace F]
    (ν : Measure F) (Yμ : ℝ → Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) :
    entropicUnboundedValueFun ν Yμ gμ μ x = entropicCompactValueFun ν (Yμ μ) gμ μ x := rfl

/-- Gibbs probability density `α_μ(x, y)` on `Y_μ`. -/
@[expose] def entropicUnboundedGibbs {E F : Type*} [MeasurableSpace F] (ν : Measure F)
    (Yμ : ℝ → Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) (y : F) : ℝ :=
  entropicCompactGibbs ν (Yμ μ) gμ μ x y

@[simp, grind =] theorem entropicUnboundedGibbs_apply {E F : Type*} [MeasurableSpace F]
    (ν : Measure F) (Yμ : ℝ → Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) (y : F) :
    entropicUnboundedGibbs ν Yμ gμ μ x y = entropicCompactGibbs ν (Yμ μ) gμ μ x y := rfl

/-- A `μ`-indexed family `{Y_μ : μ > 0}` is a compact exhaustion of `Y` (`Y_μ ↗ Y` as `μ ↘ 0`)
if every `Y_μ` (`μ > 0`) is a compact subset of `Y`, `Y_{μ₂} ⊆ Y_{μ₁}` whenever `0 < μ₁ ≤ μ₂`,
and every bounded subset `K ⊆ Y` is absorbed by `Y_{μ₀}` for some `μ₀ > 0`. -/
@[expose] def IsCompactExhaustion {F : Type*} [PseudoMetricSpace F] (Y : Set F)
    (Yμ : ℝ → Set F) : Prop :=
  (∀ μ > 0, IsCompact (Yμ μ)) ∧
  (∀ μ > 0, Yμ μ ⊆ Y) ∧
  (∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → μ₁ ≤ μ₂ → Yμ μ₂ ⊆ Yμ μ₁) ∧
  (∀ K : Set F, Bornology.IsBounded K → K ⊆ Y → ∃ μ₀ > 0, K ⊆ Yμ μ₀)

@[grind =] theorem isCompactExhaustion_iff {F : Type*} [PseudoMetricSpace F]
    {Y : Set F} {Yμ : ℝ → Set F} :
    IsCompactExhaustion Y Yμ ↔
      (∀ μ > 0, IsCompact (Yμ μ)) ∧
      (∀ μ > 0, Yμ μ ⊆ Y) ∧
      (∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → μ₁ ≤ μ₂ → Yμ μ₂ ⊆ Yμ μ₁) ∧
      (∀ K : Set F, Bornology.IsBounded K → K ⊆ Y → ∃ μ₀ > 0, K ⊆ Yμ μ₀) := Iff.rfl

/-- A compact exhaustion covers `Y`: `⋃ μ > 0, Yμ μ = Y`. -/
theorem IsCompactExhaustion.iUnion_eq {F : Type*} [PseudoMetricSpace F]
    {Y : Set F} {Yμ : ℝ → Set F} (hexh : IsCompactExhaustion Y Yμ) :
    (⋃ μ > 0, Yμ μ) = Y := by
  refine Subset.antisymm (iUnion₂_subset fun μ hμ ↦ hexh.2.1 μ hμ) fun y hy ↦ ?_
  obtain ⟨μ₀, hμ₀, hsub⟩ := hexh.2.2.2 {y} Bornology.isBounded_singleton (singleton_subset_iff.2 hy)
  exact mem_iUnion₂.2 ⟨μ₀, hμ₀, hsub (mem_singleton y)⟩

/-- Ball truncation `Y_μ = Y ∩ closedBall 0 (r μ)` for closed `Y` in a proper metric space and
radii `r μ → +∞` as `μ → 0⁺` (antitone on `Ioi 0`) forms a compact exhaustion of `Y`. -/
theorem isCompactExhaustion_inter_closedBall {F : Type*} [PseudoMetricSpace F] [ProperSpace F]
    [Zero F] {Y : Set F} (hY_closed : IsClosed Y) {r : ℝ → ℝ}
    (hr_anti : ∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → μ₁ ≤ μ₂ → r μ₂ ≤ r μ₁)
    (hr_lim : Tendsto r (𝓝[>] 0) atTop) :
    IsCompactExhaustion Y (fun μ ↦ Y ∩ Metric.closedBall (0 : F) (r μ)) := by
  refine ⟨fun μ _ ↦ (isCompact_closedBall (0 : F) (r μ)).inter_left hY_closed,
    fun _ _ ↦ inter_subset_left,
    fun hμ₁ hle ↦
      inter_subset_inter_right Y (Metric.closedBall_subset_closedBall (hr_anti hμ₁ hle)),
    fun K hK_bdd hKY ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : F)
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hr_lim (Ici_mem_atTop R))
  refine ⟨δ / 2, half_pos hδ_pos, fun y hyK ↦ ⟨hKY hyK, ?_⟩⟩
  have hR_le : R ≤ r (δ / 2) := hδ ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  exact Metric.closedBall_subset_closedBall hR_le (hR hyK)

/-- Controlled volume growth condition `μ * log (ν.real (Y_μ)) → 0` as `μ → 0⁺`. -/
@[expose] def SatisfiesControlledVolume {F : Type*} [MeasurableSpace F] (ν : Measure F)
    (Yμ : ℝ → Set F) : Prop :=
  Tendsto (fun μ : ℝ ↦ μ * Real.log (ν.real (Yμ μ))) (𝓝[>] 0) (𝓝 0)

@[simp, grind =] theorem satisfiesControlledVolume_iff {F : Type*} [MeasurableSpace F]
    {ν : Measure F} {Yμ : ℝ → Set F} :
    SatisfiesControlledVolume ν Yμ ↔
      Tendsto (fun μ : ℝ ↦ μ * Real.log (ν.real (Yμ μ))) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Polynomial volume growth `1 ≤ ν.real (Y_μ) ≤ C * μ ^ (-p)` (`C > 0`, `p > 0`) for small
`μ > 0` implies `SatisfiesControlledVolume ν Yμ` (`smoothing_bilevel.tex:1746`). -/
theorem satisfiesControlledVolume_of_poly_bound {F : Type*} [MeasurableSpace F] {ν : Measure F}
    {Yμ : ℝ → Set F} {C p δ : ℝ} (hC : 0 < C) (_hp : 0 < p) (hδ : 0 < δ)
    (hvol : ∀ μ ∈ Ioo 0 δ, 1 ≤ ν.real (Yμ μ) ∧ ν.real (Yμ μ) ≤ C * μ ^ (-p)) :
    SatisfiesControlledVolume ν Yμ := by
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hmlog : Tendsto (fun μ : ℝ ↦ μ * Real.log μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have hub : Tendsto (fun μ : ℝ ↦ μ * Real.log C - p * (μ * Real.log μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.mul_const (Real.log C)).sub (hmlog.const_mul p)
  refine squeeze_zero' ?_ ?_ hub
  · filter_upwards [Ioo_mem_nhdsGT hδ] with μ hμ
    exact mul_nonneg hμ.1.le (Real.log_nonneg (hvol μ hμ).1)
  · filter_upwards [Ioo_mem_nhdsGT hδ] with μ hμ
    have hpos : 0 < ν.real (Yμ μ) := lt_of_lt_of_le zero_lt_one (hvol μ hμ).1
    have hlog := Real.log_le_log hpos (hvol μ hμ).2
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hμ.1 _).ne', Real.log_rpow hμ.1] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hμ.1.le
    calc μ * Real.log (ν.real (Yμ μ))
        ≤ μ * (Real.log C + -p * Real.log μ) := hmul
      _ = μ * Real.log C - p * (μ * Real.log μ) := by ring

end EntropicUnboundedDefs

/-! ### 2. Continuous Differentiability and Smoothed `ENNAMCQ` -/

section EntropicUnboundedSmoothAndCQ

/-- Explicit Fréchet gradient formula for `entropicUnboundedValueFun`. -/
theorem hasGradientAt_entropicUnboundedValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y : Set F}
    {Yμ : ℝ → Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hO_X : IsOpen O_X)
    (hO_Y : IsOpen O_Y) (hYμ_comp : IsCompact (Yμ μ)) (hYμO : Yμ μ ⊆ O_Y)
    (hYμ_pos : 0 < ν (Yμ μ)) (hν : ν (Yμ μ) ≠ ⊤) (hμ : 0 < μ)
    (hgμ_cd : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y)) {x : E} (hx : x ∈ O_X) :
    HasGradientAt (entropicUnboundedValueFun ν Yμ gμ μ)
      (∫ y in Yμ μ, entropicUnboundedGibbs ν Yμ gμ μ x y •
        (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν) x :=
  hasGradientAt_entropicCompactValueFun hO_X hO_Y hYμ_comp hYμO hYμ_pos hν hμ hgμ_cd hx

/-- Formula for `gradient (entropicUnboundedValueFun ν Yμ gμ μ) x`. -/
theorem gradient_entropicUnboundedValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y : Set F}
    {Yμ : ℝ → Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hO_X : IsOpen O_X)
    (hO_Y : IsOpen O_Y) (hYμ_comp : IsCompact (Yμ μ)) (hYμO : Yμ μ ⊆ O_Y)
    (hYμ_pos : 0 < ν (Yμ μ)) (hν : ν (Yμ μ) ≠ ⊤) (hμ : 0 < μ)
    (hgμ_cd : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y)) {x : E} (hx : x ∈ O_X) :
    gradient (entropicUnboundedValueFun ν Yμ gμ μ) x =
      ∫ y in Yμ μ, entropicUnboundedGibbs ν Yμ gμ μ x y •
        (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν :=
  gradient_entropicCompactValueFun hO_X hO_Y hYμ_comp hYμO hYμ_pos hν hμ hgμ_cd hx

/-- `entropicUnboundedValueFun ν Yμ gμ μ` is continuously differentiable (`ContDiffOn ℝ 1`) on `O_X`
for every `μ > 0`. -/
theorem contDiffOn_entropicUnboundedValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E} {O_Y : Set F}
    {Yμ : ℝ → Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} (hO_X : IsOpen O_X)
    (hO_Y : IsOpen O_Y) (hYμ_comp : IsCompact (Yμ μ)) (hYμO : Yμ μ ⊆ O_Y)
    (hYμ_pos : 0 < ν (Yμ μ)) (hν : ν (Yμ μ) ≠ ⊤) (hμ : 0 < μ)
    (hgμ_cd : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y)) :
    ContDiffOn ℝ 1 (entropicUnboundedValueFun ν Yμ gμ μ) O_X :=
  contDiffOn_entropicCompactValueFun hO_X hO_Y hYμ_comp hYμO hYμ_pos hν hμ hgμ_cd

private lemma inner_le_sub_of_convexOn_hasGradientAt_unbounded {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Y : Set F} {φ : F → ℝ} {y₀ y η : F}
    (hconv : ConvexOn ℝ Y φ) (hy₀ : y₀ ∈ Y) (hy : y ∈ Y) (hgrad : HasGradientAt φ η y₀) :
    ⟪η, y - y₀⟫_ℝ ≤ φ y - φ y₀ := by
  have hdir : VariationalAnalysis.HasRightDirDerivAt φ y₀ (y - y₀) ⟪η, y - y₀⟫_ℝ := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      hasRightDirDerivAt_of_hasFDerivAt hgrad.hasFDerivAt (y - y₀)
  refine le_of_tendsto (VariationalAnalysis.hasRightDirDerivAt_iff.1 hdir) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hcomb : (1 - t) • y₀ + t • y = y₀ + t • (y - y₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcvx := hconv.2 hy₀ hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx; rw [div_le_iff₀ ht0]; linarith

/-- Under `g_μ(x, ·)` convex on `Y` with compact `Y_μ ⊆ Y` (`0 < ν (Y_μ) < ⊤`), if
`μ * log (ν.real (Y_μ)) < ε`, then `SatisfiesSmoothedENNAMCQAt` holds at every
`z₀ ∈ prodLpSet X Y` with `v_μ = entropicUnboundedValueFun ν Yμ gμ`. -/
theorem satisfiesSmoothedENNAMCQAt_entropicUnboundedValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {ν : Measure F} {X O_X : Set E}
    {Y O_Y : Set F} {Yμ : ℝ → Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {ε μ : ℝ}
    (hYμ_comp : IsCompact (Yμ μ)) (hYμY : Yμ μ ⊆ Y) (hYμ_pos : 0 < ν (Yμ μ))
    (hν : ν (Yμ μ) ≠ ⊤) (hXO : X ⊆ O_X) (hYO : Y ⊆ O_Y) (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hgμ : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    (hconv : ∀ x ∈ O_X, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y))))
    (hμ : 0 < μ) (hvol : μ * Real.log (ν.real (Yμ μ)) < ε)
    {z₀ : WithLp 2 (E × F)} (hz₀ : z₀ ∈ prodLpSet X Y) :
    SatisfiesSmoothedENNAMCQAt X Y gμ (entropicUnboundedValueFun ν Yμ gμ) ε μ z₀ := by
  rw [satisfiesSmoothedENNAMCQAt_iff]
  refine ⟨hz₀, ?_⟩
  rcases lt_or_ge (gμ μ z₀ - entropicUnboundedValueFun ν Yμ gμ μ z₀.fst) ε with hlt | hge
  · exact Or.inl hlt
  · refine Or.inr ⟨hge, fun hmem ↦ ?_⟩
    obtain ⟨hxX, hyY⟩ := mem_prodLpSet_iff.1 hz₀
    have hxO : z₀.fst ∈ O_X := hXO hxX
    have hg_slice : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (z₀.fst, y))) (Yμ μ) :=
      hgμ.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO (hYμY hy)⟩
    have hgrad_y : HasGradientAt (fun y' ↦ gμ μ (WithLp.toLp 2 (z₀.fst, y')))
        (gradient (gμ μ) z₀).snd z₀.snd := by
      simpa only [toLp_fst_snd] using
        hasGradientAt_slice_snd_of_contDiffOn hO_X hO_Y hgμ hxO (hYO hyY)
    have hsnd_nc := (mem_convexNormalCone_prodLpSet_iff.1 hmem).2
    have hsnd_eq : (-(gradient (gμ μ) z₀ -
        WithLp.toLp 2 (gradient (entropicUnboundedValueFun ν Yμ gμ μ) z₀.fst, 0))).snd =
        -(gradient (gμ μ) z₀).snd := by simp
    rw [hsnd_eq] at hsnd_nc
    have hy_min : ∀ y ∈ Y, gμ μ z₀ ≤ gμ μ (WithLp.toLp 2 (z₀.fst, y)) := fun y hy ↦ by
      have hnc := (VariationalAnalysis.mem_convexNormalCone_iff.1 hsnd_nc).2 y hy
      rw [inner_neg_left] at hnc
      have hsub := inner_le_sub_of_convexOn_hasGradientAt_unbounded
        (hconv z₀.fst hxO) hyY hy hgrad_y
      rw [toLp_fst_snd] at hsub
      linarith
    have hYμ_meas : MeasurableSet (Yμ μ) := hYμ_comp.isClosed.measurableSet
    have hexp_le : ∀ y ∈ Yμ μ,
        Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (z₀.fst, y))) ≤ Real.exp (-μ⁻¹ * gμ μ z₀) :=
      fun y hy ↦ Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left (hy_min y (hYμY hy)) (neg_nonpos.2 (inv_nonneg.2 hμ.le)))
    have hint_le : entropicPartitionIntegral ν (Yμ μ) gμ μ z₀.fst ≤
        ν.real (Yμ μ) * Real.exp (-μ⁻¹ * gμ μ z₀) := by
      have hint := setIntegral_mono_on
        (integrableOn_exp_slice hYμ_comp hYμ_meas hν (-μ⁻¹) hg_slice)
        (integrableOn_const hν) hYμ_meas hexp_le
      simpa [entropicPartitionIntegral_apply, setIntegral_const, smul_eq_mul] using hint
    have hZ_pos := entropicPartitionIntegral_pos hYμ_comp hYμ_pos hν hμ hg_slice
    have hν_real_pos : 0 < ν.real (Yμ μ) := ENNReal.toReal_pos hYμ_pos.ne' hν
    have hlog_le : Real.log (entropicPartitionIntegral ν (Yμ μ) gμ μ z₀.fst) ≤
        Real.log (ν.real (Yμ μ)) + (-μ⁻¹ * gμ μ z₀) := by
      calc Real.log (entropicPartitionIntegral ν (Yμ μ) gμ μ z₀.fst)
          ≤ Real.log (ν.real (Yμ μ) * Real.exp (-μ⁻¹ * gμ μ z₀)) :=
            Real.log_le_log hZ_pos hint_le
        _ = Real.log (ν.real (Yμ μ)) + Real.log (Real.exp (-μ⁻¹ * gμ μ z₀)) :=
            Real.log_mul hν_real_pos.ne' (Real.exp_pos _).ne'
        _ = Real.log (ν.real (Yμ μ)) + (-μ⁻¹ * gμ μ z₀) := by rw [Real.log_exp]
    have hv_ge : gμ μ z₀ - μ * Real.log (ν.real (Yμ μ)) ≤
        entropicUnboundedValueFun ν Yμ gμ μ z₀.fst := by
      have hmul := mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.2 hμ.le)
      have heq : -μ * (Real.log (ν.real (Yμ μ)) + -μ⁻¹ * gμ μ z₀) =
          gμ μ z₀ - μ * Real.log (ν.real (Yμ μ)) := by
        field_simp [hμ.ne']; ring
      rw [entropicUnboundedValueFun_apply, entropicCompactValueFun_apply, heq.symm]
      exact hmul
    linarith

end EntropicUnboundedSmoothAndCQ

/-! ### 3. Integral Lower Bound and
Smooth Value Approximation -/

section EntropicUnboundedApproximation

/-- **Integral lower bound for unbounded `Y`**:
under uniform level-boundedness `IsLevelBoundedOn Y g`, a compact exhaustion `IsCompactExhaustion Y
Yμ` with `HasFullMeasureSupport ν (Yμ μ)` and `ν (Yμ μ) ≠ ⊤`, for every `x₀ ∈ O_X` there exist
`r > 0` (`closedBall x₀ r ⊆ O_X`) and `μ₀ > 0` such that
`bilevelValueFun (Yμ μ₀) g x = bilevelValueFun Y g x` for all `x ∈ closedBall x₀ r`, and
for every `τ ∈ (0, 1)` there exists `δ ∈ (0, μ₀)` such that
`τ * (μ * ν.real (Yμ μ₀)) ^ μ * exp (-v(x)) ≤ (∫_{Y_μ} exp (-μ⁻¹ g(x, y)) ∂ν)^μ`
for all `x ∈ closedBall x₀ r` and `μ ∈ (0, δ)`. -/
theorem integral_exp_neg_unbounded_lower_bound {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {ν : Measure F} {O_X : Set E}
    {Y : Set F} {Yμ : ℝ → Set F} (hO_X : IsOpen O_X) (hY_ne : Y.Nonempty)
    (hY_closed : IsClosed Y) (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (prodLpSet O_X Y))
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X) :
    ∃ r > 0, ∃ μ₀ > 0, Metric.closedBall x₀ r ⊆ O_X ∧
      (∀ x ∈ Metric.closedBall x₀ r,
        bilevelValueFun (Yμ μ₀) g x = bilevelValueFun Y g x) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo 0 μ₀,
        ∀ x ∈ Metric.closedBall x₀ r, ∀ μ ∈ Ioo 0 δ,
          τ * (μ * ν.real (Yμ μ₀)) ^ μ * Real.exp (-bilevelValueFun Y g x) ≤
            (∫ y in Yμ μ, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν) ^ μ := by
  obtain ⟨r, hr_pos, hr_sub, _hYhat_ne, hYhat_sub, hYhat_comp, _hloc⟩ :=
    exists_closedBall_isCompact_biUnion_bilevelArgminSet hY_ne hY_closed hO_X hx₀ hg_cont hlb
  obtain ⟨μ₀, hμ₀_pos, hYhat_mem⟩ := hexh.2.2.2 _ hYhat_comp.isBounded hYhat_sub
  have hYμ₀_comp : IsCompact (Yμ μ₀) := hexh.1 μ₀ hμ₀_pos
  have hYμ₀_sub : Yμ μ₀ ⊆ Y := hexh.2.1 μ₀ hμ₀_pos
  have hg_K : ContinuousOn g (prodLpSet (Metric.closedBall x₀ r) (Yμ μ₀)) :=
    hg_cont.mono fun _ hz ↦ mem_prodLpSet_iff.2
      ⟨hr_sub (mem_prodLpSet_iff.1 hz).1, hYμ₀_sub (mem_prodLpSet_iff.1 hz).2⟩
  have hv_eq : ∀ x ∈ Metric.closedBall x₀ r, bilevelValueFun (Yμ μ₀) g x = bilevelValueFun Y g x :=
    fun x hx ↦ by
      obtain ⟨⟨y_opt, hy_opt⟩, _⟩ :=
        nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb
          (hr_sub hx)
      have hbdd_Y := bddBelow_image_of_nonempty_bilevelArgminSet ⟨y_opt, hy_opt⟩
      have hy_opt_μ₀ : y_opt ∈ Yμ μ₀ := hYhat_mem (mem_iUnion₂.2 ⟨x, hx, hy_opt⟩)
      refine le_antisymm ?_ ?_
      · rw [bilevelValueFun_eq_of_mem_bilevelArgminSet hy_opt]
        exact bilevelValueFun_le_of_mem (hbdd_Y.mono (image_mono hYμ₀_sub)) hy_opt_μ₀
      · exact le_bilevelValueFun_of_forall ⟨y_opt, hy_opt_μ₀⟩ fun y hy ↦
          bilevelValueFun_le_of_mem hbdd_Y (hYμ₀_sub hy)
  refine ⟨r, hr_pos, μ₀, hμ₀_pos, hr_sub, hv_eq, fun τ hτ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁_pos, hlb₀⟩ := integral_exp_neg_lower_bound_of_isCompact
    (isCompact_closedBall x₀ r) hYμ₀_comp (hYμ_supp μ₀ hμ₀_pos) (hν μ₀ hμ₀_pos)
    hg_K hτ.1 hτ.2
  let δ : ℝ := min δ₁ (μ₀ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hμ₀_pos)
  refine ⟨δ, ⟨hδ_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hμ₀_pos)⟩,
    fun x hx μ hμ ↦ ?_⟩
  have hμ_δ₁ : μ ∈ Ioo 0 δ₁ := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  have hμ_lt_μ₀ : μ < μ₀ :=
    lt_of_lt_of_le hμ.2 (le_trans (min_le_right _ _) (half_lt_self hμ₀_pos).le)
  have hsub_μ : Yμ μ₀ ⊆ Yμ μ := hexh.2.2.1 hμ.1 hμ_lt_μ₀.le
  have hYμ_comp : IsCompact (Yμ μ) := hexh.1 μ hμ.1
  have hYμ_meas : MeasurableSet (Yμ μ) := hYμ_comp.isClosed.measurableSet
  have hg_slice_μ : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x, y))) (Yμ μ) :=
    hg_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hr_sub hx, hexh.2.1 μ hμ.1 hy⟩
  have hint_mono :
      ∫ y in Yμ μ₀, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν ≤
        ∫ y in Yμ μ, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν :=
    setIntegral_mono_set
      (integrableOn_exp_slice hYμ_comp hYμ_meas (hν μ hμ.1) (-μ⁻¹) hg_slice_μ)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hsub_μ.eventuallySubset
  have hpow_mono :
      (∫ y in Yμ μ₀, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν) ^ μ ≤
        (∫ y in Yμ μ, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ∂ν) ^ μ :=
    Real.rpow_le_rpow
      (setIntegral_nonneg hYμ₀_comp.isClosed.measurableSet fun _ _ ↦ (Real.exp_pos _).le)
      hint_mono hμ.1.le
  rw [← hv_eq x hx]
  exact (hlb₀ μ hμ_δ₁ x hx).trans hpow_mono

/-- **Unbounded entropic value-function smoothing**:
under uniform level-boundedness `IsLevelBoundedOn Y g`, uniform smooth approximation `g_μ → g`
on `O_X ×ˢ Y`, a compact exhaustion `IsCompactExhaustion Y Yμ` with `HasFullMeasureSupport ν (Yμ μ)`
and `ν (Yμ μ) ≠ ⊤`, and `SatisfiesControlledVolume ν Yμ`, `entropicUnboundedValueFun ν Yμ gμ` is
a smooth approximation family of `bilevelValueFun Y g` on `O_X`. -/
theorem isSmoothApproxFamilyOn_entropicUnboundedValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) :
    IsSmoothApproxFamilyOn O_X (bilevelValueFun Y g) (entropicUnboundedValueFun ν Yμ gμ) := by
  refine ⟨fun μ hμ ↦ contDiffOn_entropicUnboundedValueFun hO_X hO_Y (hexh.1 μ hμ)
    ((hexh.2.1 μ hμ).trans hYO) (hYμ_supp μ hμ).measure_pos (hν μ hμ) hμ
    (hsm.contDiffOn hμ), fun x₀ hx₀ ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε5 hε5
  set ε : ℝ := ε5 / 6
  have hε : 0 < ε := by positivity
  let τ : ℝ := (Real.exp (-ε) + 1) / 2
  have hτ_gt : Real.exp (-ε) < τ := by
    dsimp only [τ]; linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)]
  have hτ_lt : τ < 1 := by
    dsimp only [τ]; linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)]
  have hτ_pos : 0 < τ := lt_trans (Real.exp_pos _) hτ_gt
  obtain ⟨r, hr_pos, μ₀, hμ₀_pos, hr_sub, _, hlb_all⟩ :=
    integral_exp_neg_unbounded_lower_bound hO_X hY_ne hY_closed hexh hYμ_supp hν hg_cont hlb hx₀
  obtain ⟨δ₁, ⟨hδ₁_pos, _⟩, hlb_int⟩ := hlb_all τ ⟨hτ_pos, hτ_lt⟩
  let K : Set E := Metric.closedBall x₀ r
  have hK_comp : IsCompact K := isCompact_closedBall x₀ r
  have hν₀_pos : 0 < ν.real (Yμ μ₀) := (hYμ_supp μ₀ hμ₀_pos).measureReal_pos (hν μ₀ hμ₀_pos)
  have hid : Tendsto (fun μ : ℝ ↦ μ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hmlog₀ : Tendsto (fun μ : ℝ ↦ μ * Real.log (μ * ν.real (Yμ μ₀))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun μ : ℝ ↦ μ * ν.real (Yμ μ₀)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hid.mul_const (ν.real (Yμ μ₀)),
        eventually_nhdsWithin_of_forall fun μ hμ ↦ mul_pos hμ hν₀_pos⟩
    have hcomp : Tendsto (fun μ : ℝ ↦
        (μ * ν.real (Yμ μ₀)) * Real.log (μ * ν.real (Yμ μ₀)) / ν.real (Yμ μ₀))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (h1.comp hmul).div_const (ν.real (Yμ μ₀))
    exact hcomp.congr fun μ ↦ by field_simp [hν₀_pos.ne']
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 <|
    (hmlog₀.eventually (Metric.ball_mem_nhds 0 hε)).and
      (hvol.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 2 * ε)))
  obtain ⟨δ₃, hδ₃_pos, hunif_err⟩ := hunif K hK_comp hr_sub ε hε
  have hv_cont : ContinuousOn (bilevelValueFun Y g) O_X :=
    (continuousOn_bilevelValueFun_and_clusterPt_mem_of_isLevelBoundedOn hY_ne hY_closed hO_X
      hg_cont hlb).1
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.1
    ((hv_cont x₀ hx₀).continuousAt (hO_X.mem_nhds hx₀)) ε hε
  refine Filter.mem_prod_iff.2 ⟨Metric.ball x₀ (min r r₁),
    Metric.ball_mem_nhds x₀ (lt_min hr_pos hr₁_pos),
    Ioo 0 (min δ₁ (min δ₂ δ₃)),
    Ioo_mem_nhdsGT (lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)), ?_⟩
  rintro ⟨x, μ⟩ ⟨hx, hμ⟩
  dsimp only
  have hxK : x ∈ K := Metric.mem_closedBall.2 (hx.trans_le (min_le_left _ _)).le
  have hx_r₁ : dist x x₀ < r₁ := hx.trans_le (min_le_right _ _)
  have hμ1 : μ ∈ Ioo 0 δ₁ := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  have hμ2 : μ ∈ Ioo 0 δ₂ := ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hμ3 : μ ∈ Ioo 0 δ₃ := ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hYμ_comp : IsCompact (Yμ μ) := hexh.1 μ hμ.1
  have hYμ_sub : Yμ μ ⊆ Y := hexh.2.1 μ hμ.1
  have hYμ_meas : MeasurableSet (Yμ μ) := hYμ_comp.isClosed.measurableSet
  have hν_μ_pos : 0 < ν (Yμ μ) := (hYμ_supp μ hμ.1).measure_pos
  have hν_μ_real : 0 < ν.real (Yμ μ) := (hYμ_supp μ hμ.1).measureReal_pos (hν μ hμ.1)
  have hg_slice : ContinuousOn (fun y : F ↦ g (WithLp.toLp 2 (x, y))) (Yμ μ) :=
    hg_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hr_sub hxK, hYμ_sub hy⟩
  have hgμ_slice : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) (Yμ μ) :=
    (hsm.contDiffOn hμ.1).continuousOn.comp
      (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hr_sub hxK, hYO (hYμ_sub hy)⟩
  set Zg : ℝ := entropicPartitionIntegral ν (Yμ μ) (fun _ z ↦ g z) μ x
  set Zμ : ℝ := entropicPartitionIntegral ν (Yμ μ) gμ μ x
  have hZg_pos : 0 < Zg :=
    entropicPartitionIntegral_pos hYμ_comp hν_μ_pos (hν μ hμ.1) hμ.1 hg_slice
  have hZμ_pos : 0 < Zμ :=
    entropicPartitionIntegral_pos hYμ_comp hν_μ_pos (hν μ hμ.1) hμ.1 hgμ_slice
  have hZg_int : IntegrableOn (fun y : F ↦ Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y)))) (Yμ μ) ν :=
    integrableOn_exp_slice hYμ_comp hYμ_meas (hν μ hμ.1) (-μ⁻¹) hg_slice
  have hZμ_int : IntegrableOn (fun y : F ↦ Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))))
      (Yμ μ) ν :=
    integrableOn_exp_slice hYμ_comp hYμ_meas (hν μ hμ.1) (-μ⁻¹) hgμ_slice
  have hZg_le : Zg ≤ ν.real (Yμ μ) * Real.exp (-μ⁻¹ * bilevelValueFun Y g x) := by
    obtain ⟨⟨y_opt, hy_opt⟩, _⟩ :=
      nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb
        (hr_sub hxK)
    have hbdd := bddBelow_image_of_nonempty_bilevelArgminSet ⟨y_opt, hy_opt⟩
    have hpt : ∀ y ∈ Yμ μ, Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ≤
        Real.exp (-μ⁻¹ * bilevelValueFun Y g x) := fun y hy ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left (bilevelValueFun_le_of_mem hbdd (hYμ_sub hy))
        (neg_nonpos.2 (inv_nonneg.2 hμ.1.le)))
    simpa [Zg, entropicPartitionIntegral_apply, setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on hZg_int (integrableOn_const (hν μ hμ.1)) hYμ_meas hpt
  have hv_Zg_lb : bilevelValueFun Y g x - 2 * ε < -μ * Real.log Zg := by
    have hlog := Real.log_le_log hZg_pos hZg_le
    rw [Real.log_mul hν_μ_real.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hμ.1.le)
    have heq : -μ * (Real.log (ν.real (Yμ μ)) + -μ⁻¹ * bilevelValueFun Y g x) =
        bilevelValueFun Y g x - μ * Real.log (ν.real (Yμ μ)) := by
      field_simp [hμ.1.ne']; ring
    have hlogY : |μ * Real.log (ν.real (Yμ μ))| < 2 * ε := by
      simpa [Real.dist_0_eq_abs] using (hδ₂ hμ2).2
    linarith [(abs_lt.1 hlogY).2]
  have hv_Zg_ub : -μ * Real.log Zg < bilevelValueFun Y g x + 2 * ε := by
    have hpow := hlb_int x hxK μ hμ1
    change τ * (μ * ν.real (Yμ μ₀)) ^ μ * Real.exp (-bilevelValueFun Y g x) ≤ Zg ^ μ at hpow
    have hpos_lhs : 0 < τ * (μ * ν.real (Yμ μ₀)) ^ μ * Real.exp (-bilevelValueFun Y g x) :=
      mul_pos (mul_pos hτ_pos (Real.rpow_pos_of_pos (mul_pos hμ.1 hν₀_pos) _)) (Real.exp_pos _)
    have hlog := Real.log_le_log hpos_lhs hpow
    rw [Real.log_mul (mul_pos hτ_pos (Real.rpow_pos_of_pos (mul_pos hμ.1 hν₀_pos) _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul hτ_pos.ne' (Real.rpow_pos_of_pos (mul_pos hμ.1 hν₀_pos) _).ne',
      Real.log_rpow (mul_pos hμ.1 hν₀_pos), Real.log_rpow hZg_pos, Real.log_exp] at hlog
    have hτ_log : -ε < Real.log τ := by
      have := Real.log_lt_log (Real.exp_pos _) hτ_gt; rwa [Real.log_exp] at this
    have hmlog_bd : |μ * Real.log (μ * ν.real (Yμ μ₀))| < ε := by
      simpa [Real.dist_0_eq_abs] using (hδ₂ hμ2).1
    linarith [(abs_lt.1 hmlog_bd).1]
  have hpert : |(-μ * Real.log Zμ) - (-μ * Real.log Zg)| ≤ ε := by
    have hlo_pt : ∀ y ∈ Yμ μ,
        Real.exp (-μ⁻¹ * ε) * Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) ≤
          Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) := fun y hy ↦ by
      rw [← Real.exp_add, Real.exp_le_exp]
      have herr := (abs_lt.1 (hunif_err μ hμ3 x hxK y (hYμ_sub hy))).2
      have hmul := mul_le_mul_of_nonpos_left (by linarith : gμ μ (WithLp.toLp 2 (x, y)) ≤
        g (WithLp.toLp 2 (x, y)) + ε) (neg_nonpos.2 (inv_nonneg.2 hμ.1.le))
      linarith
    have hhi_pt : ∀ y ∈ Yμ μ,
        Real.exp (-μ⁻¹ * gμ μ (WithLp.toLp 2 (x, y))) ≤
          Real.exp (μ⁻¹ * ε) * Real.exp (-μ⁻¹ * g (WithLp.toLp 2 (x, y))) := fun y hy ↦ by
      rw [← Real.exp_add, Real.exp_le_exp]
      have herr := (abs_lt.1 (hunif_err μ hμ3 x hxK y (hYμ_sub hy))).1
      have hmul := mul_le_mul_of_nonpos_left (by linarith : g (WithLp.toLp 2 (x, y)) - ε ≤
        gμ μ (WithLp.toLp 2 (x, y))) (neg_nonpos.2 (inv_nonneg.2 hμ.1.le))
      linarith
    have hlo_int : Real.exp (-μ⁻¹ * ε) * Zg ≤ Zμ := by
      have hint := setIntegral_mono_on (hZg_int.const_mul _) hZμ_int hYμ_meas hlo_pt
      simpa [Zg, Zμ, entropicPartitionIntegral_apply, integral_const_mul] using hint
    have hhi_int : Zμ ≤ Real.exp (μ⁻¹ * ε) * Zg := by
      have hint := setIntegral_mono_on hZμ_int (hZg_int.const_mul _) hYμ_meas hhi_pt
      simpa [Zg, Zμ, entropicPartitionIntegral_apply, integral_const_mul] using hint
    have hlog_lo := Real.log_le_log (mul_pos (Real.exp_pos _) hZg_pos) hlo_int
    have hlog_hi := Real.log_le_log hZμ_pos hhi_int
    rw [Real.log_mul (Real.exp_pos _).ne' hZg_pos.ne', Real.log_exp] at hlog_lo hlog_hi
    have hmul_lo := mul_le_mul_of_nonpos_left hlog_lo (neg_nonpos.2 hμ.1.le)
    have hmul_hi := mul_le_mul_of_nonpos_left hlog_hi (neg_nonpos.2 hμ.1.le)
    have h1 : -μ * (-μ⁻¹ * ε + Real.log Zg) = -μ * Real.log Zg + ε := by
      field_simp [hμ.1.ne']; ring
    have h2 : -μ * (μ⁻¹ * ε + Real.log Zg) = -μ * Real.log Zg - ε := by
      field_simp [hμ.1.ne']; ring
    rw [h1] at hmul_lo; rw [h2] at hmul_hi
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hv_cont_err : |bilevelValueFun Y g x - bilevelValueFun Y g x₀| < ε := by
    simpa [Real.dist_eq] using hr₁ hx_r₁
  change |entropicUnboundedValueFun ν Yμ gμ μ x - bilevelValueFun Y g x₀| < ε5
  rw [entropicUnboundedValueFun_apply, entropicCompactValueFun_apply]
  change |-μ * Real.log Zμ - bilevelValueFun Y g x₀| < ε5
  have h1 := (abs_le.1 hpert).1; have h2 := (abs_le.1 hpert).2
  have h3 := (abs_lt.1 hv_cont_err).1; have h4 := (abs_lt.1 hv_cont_err).2
  rw [abs_lt]; dsimp only [ε] at *; constructor <;> linarith

/-- **Necessity of controlled volume (`\label{assume:controlledvolume}`, confirming
`smoothing_bilevel.tex:1698`)**: when `Y = [0, ∞)` and `Y_μ = [0, exp (μ⁻¹)]`,
`IsCompactExhaustion Y Yμ` and `HasFullMeasureSupport` hold, yet `μ * log (vol Y_μ) = 1 ↛ 0` and
`entropicUnboundedValueFun` fails to approximate `bilevelValueFun` for `g = 0`. -/
theorem not_isSmoothApproxFamilyOn_entropicUnboundedValueFun_of_uncontrolledVolume :
    let Y : Set ℝ := Ici 0
    let Yμ : ℝ → Set ℝ := fun μ ↦ Icc 0 (Real.exp (μ⁻¹))
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ 0
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ _ ↦ 0
    IsCompactExhaustion Y Yμ ∧
      (∀ μ > 0, HasFullMeasureSupport volume (Yμ μ) ∧ volume (Yμ μ) ≠ ⊤) ∧
      ¬ SatisfiesControlledVolume volume Yμ ∧
      ¬ IsSmoothApproxFamilyOn Set.univ (bilevelValueFun Y g)
        (entropicUnboundedValueFun volume Yμ gμ) := by
  dsimp only
  let Y : Set ℝ := Ici (0 : ℝ)
  let Yμ : ℝ → Set ℝ := fun μ ↦ Icc (0 : ℝ) (Real.exp (μ⁻¹))
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ 0
  let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ _ ↦ 0
  have hexh : IsCompactExhaustion Y Yμ := by
    refine ⟨fun _ _ ↦ isCompact_Icc, fun _ _ ↦ Icc_subset_Ici_self, ?_, ?_⟩
    · intro μ₁ μ₂ hμ₁ hle
      exact Icc_subset_Icc_right (Real.exp_le_exp.2 (inv_anti₀ hμ₁ hle))
    · intro K hK_bdd hKY
      obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : ℝ)
      let M : ℝ := max R 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      let μ₀ : ℝ := (Real.log M + 1)⁻¹
      have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (le_max_right R 1)
      have hμ₀_pos : 0 < μ₀ := inv_pos.2 (by linarith)
      refine ⟨μ₀, hμ₀_pos, fun y hyK ↦ ⟨hKY hyK, ?_⟩⟩
      have hy_abs : |y| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_0_eq_abs] using hR hyK
      have h1 : y ≤ M := (le_abs_self y).trans (hy_abs.trans (le_max_left R 1))
      have h2 : M ≤ Real.exp (μ₀⁻¹) := by
        rw [show μ₀⁻¹ = Real.log M + 1 from inv_inv _]
        calc M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
          _ ≤ Real.exp (Real.log M + 1) := Real.exp_le_exp.2 (by linarith)
      exact h1.trans h2
  have hvol_eq : ∀ μ > 0, (volume : Measure ℝ).real (Yμ μ) = Real.exp (μ⁻¹) := fun μ _ ↦ by
    simp [Yμ, Real.volume_real_Icc, (Real.exp_pos _).le]
  have hmlog_eq : ∀ μ > 0, μ * Real.log ((volume : Measure ℝ).real (Yμ μ)) = 1 := fun μ hμ ↦ by
    rw [hvol_eq μ hμ, Real.log_exp, mul_inv_cancel₀ hμ.ne']
  refine ⟨hexh, fun μ _ ↦ ⟨hasFullMeasureSupport_Icc (Real.exp_pos _), by simp⟩,
    fun hvol ↦ ?_, fun hsm ↦ ?_⟩
  · have h1 : Tendsto (fun μ : ℝ ↦ μ * Real.log ((volume : Measure ℝ).real (Yμ μ)))
        (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ ↦ (hmlog_eq μ hμ).symm)
    exact zero_ne_one (tendsto_nhds_unique hvol h1)
  · have hv0 : bilevelValueFun Y g 0 = 0 := by
      have hmin : (0 : ℝ) ∈ bilevelArgminSet Y g 0 :=
        mem_bilevelArgminSet_iff.2 ⟨le_rfl, fun _ _ ↦ le_rfl⟩
      exact bilevelValueFun_eq_of_mem_bilevelArgminSet hmin
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ entropicUnboundedValueFun volume Yμ gμ p.2 p.1)
        (𝓝 (0 : ℝ) ×ˢ 𝓝[>] 0) (𝓝 (-1)) := by
      have hconst : Tendsto (fun _ : ℝ × ℝ ↦ (-1 : ℝ)) (𝓝 (0 : ℝ) ×ˢ 𝓝[>] 0) (𝓝 (-1)) :=
        tendsto_const_nhds
      refine hconst.congr' (Filter.mem_prod_iff.2 ⟨univ, univ_mem, Ioi 0, self_mem_nhdsWithin, ?_⟩)
      rintro ⟨x, μ⟩ ⟨_, hμ : 0 < μ⟩
      have hvμx : entropicUnboundedValueFun volume Yμ gμ μ x = -1 := by
        simp only [entropicUnboundedValueFun_apply, entropicCompactValueFun_apply,
          entropicPartitionIntegral_apply, gμ, mul_zero, Real.exp_zero, setIntegral_const,
          smul_eq_mul, mul_one]
        rw [hvol_eq μ hμ, Real.log_exp]
        field_simp [hμ.ne']
      exact hvμx.symm
    have heq := tendsto_nhds_unique (hsm.tendsto_prod (mem_univ (0 : ℝ))) hlim
    linarith

/-- **Formalization note counterexample for `\label{lemma:integral_lower_bound_noncompact}`
without bounded-set absorption (`IsCompactExhaustion`)**: for `Y = [-1, ∞)` (closed, nonempty,
convex), `Y_μ = if μ < 1 then [-1, 0] ∪ [μ, μ⁻¹ + 1] else [-1, 0]`, and `g(x, y) = (x - y)^2`
(`C¹`, globally convex, `IsLevelBoundedOn Y g`), each `Y_μ` is compact of finite measure with
`HasFullMeasureSupport volume (Y_μ)`, `SatisfiesControlledVolume volume Y_μ` holds, and `Y_μ`
increases monotonically to `Y` setwise (`(⋃ μ > 0, Y_μ) = Y`), yet eq.
`\label{eq:max_are_equal_noncompact}` fails on every neighborhood of `0`. -/
theorem not_bilevelValueFun_eq_of_pointwise_union :
    let Y : Set ℝ := Ici (-1)
    let Yμ : ℝ → Set ℝ := fun μ ↦ if μ < 1 then Icc (-1) 0 ∪ Icc μ (μ⁻¹ + 1) else Icc (-1) 0
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
    IsClosed Y ∧ Y.Nonempty ∧ Convex ℝ Y ∧
      (∀ μ > 0, IsCompact (Yμ μ) ∧ Yμ μ ⊆ Y ∧
        HasFullMeasureSupport volume (Yμ μ) ∧ volume (Yμ μ) ≠ ⊤) ∧
      (∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → μ₁ ≤ μ₂ → Yμ μ₂ ⊆ Yμ μ₁) ∧
      (⋃ (μ : ℝ) (_ : 0 < μ), Yμ μ) = Y ∧
      SatisfiesControlledVolume volume Yμ ∧
      IsLevelBoundedOn Y g ∧
      ContDiff ℝ 1 g ∧ ConvexOn ℝ Set.univ g ∧
      ¬ ∃ r > 0, ∃ μ₀ > 0, ∀ x ∈ Metric.ball (0 : ℝ) r,
        bilevelValueFun (Yμ μ₀) g x = bilevelValueFun Y g x := by
  dsimp only
  let Y : Set ℝ := Ici (-1 : ℝ)
  let Yμ : ℝ → Set ℝ := fun μ ↦
    if μ < 1 then Icc (-1 : ℝ) 0 ∪ Icc μ (μ⁻¹ + 1) else Icc (-1 : ℝ) 0
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (z.fst - z.snd) ^ 2
  have hsupp_union : ∀ {A B : Set ℝ}, HasFullMeasureSupport volume A →
      HasFullMeasureSupport volume B → HasFullMeasureSupport volume (A ∪ B) :=
    fun {A B} hA hB ↦ ⟨hA.1.mono subset_union_left, fun y hyAB r hr ↦ by
      rcases hyAB with hyA | hyB
      · exact (hA.2 y hyA r hr).trans_le (measure_mono (inter_subset_inter_left _
          subset_union_left))
      · exact (hB.2 y hyB r hr).trans_le (measure_mono (inter_subset_inter_left _
          subset_union_right))⟩
  have hvol : SatisfiesControlledVolume volume Yμ := by
    refine satisfiesControlledVolume_of_poly_bound (C := 3) (p := 1) (δ := 1)
      (by norm_num) zero_lt_one zero_lt_one fun μ hμ ↦ ?_
    have hμ_pos : 0 < μ := hμ.1
    have hYμ_eq : Yμ μ = Icc (-1 : ℝ) 0 ∪ Icc μ (μ⁻¹ + 1) := by simp [Yμ, hμ.2]
    have hsub1 : Icc (-1 : ℝ) 0 ⊆ Yμ μ := fun y hy ↦ hYμ_eq ▸ Or.inl hy
    have hsub2 : Yμ μ ⊆ Icc (-1 : ℝ) (μ⁻¹ + 1) := fun y hy ↦ by
      rw [hYμ_eq] at hy
      rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact ⟨hy1, hy2.trans (by positivity)⟩
      · exact ⟨by linarith, hy2⟩
    have hvol_top : (volume : Measure ℝ) (Yμ μ) ≠ ⊤ := by
      rw [hYμ_eq]; exact ((measure_union_le _ _).trans_lt (by simp)).ne
    have hlo : (1 : ℝ) ≤ (volume : Measure ℝ).real (Yμ μ) := by
      have h1 : (volume : Measure ℝ).real (Icc (-1 : ℝ) 0) = 1 := by
        simp [Real.volume_real_Icc]
      exact h1 ▸ measureReal_mono hsub1 hvol_top
    have hhi : (volume : Measure ℝ).real (Yμ μ) ≤ 3 * μ ^ (-1 : ℝ) := by
      have h1 : (volume : Measure ℝ).real (Icc (-1 : ℝ) (μ⁻¹ + 1)) = μ⁻¹ + 2 := by
        simp only [Real.volume_real_Icc, sub_neg_eq_add]
        rw [max_eq_left (by positivity : 0 ≤ μ⁻¹ + 1 + 1)]
        ring
      have h2 := (measureReal_mono hsub2 (by simp)).trans_eq h1
      have hinv_gt : (1 : ℝ) < μ⁻¹ := (one_lt_inv₀ hμ_pos).2 hμ.2
      rw [Real.rpow_neg_one]
      linarith
    exact ⟨hlo, hhi⟩
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_fst.sub contDiff_snd).pow 2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hfst : (a • z₁ + b • z₂).fst = a * z₁.fst + b * z₂.fst := rfl
    have hsnd : (a • z₁ + b • z₂).snd = a * z₁.snd + b * z₂.snd := rfl
    simp only [smul_eq_mul, g, hfst, hsnd]
    set d₁ : ℝ := z₁.fst - z₁.snd
    set d₂ : ℝ := z₂.fst - z₂.snd
    have hlin : a * z₁.fst + b * z₂.fst - (a * z₁.snd + b * z₂.snd) = a * d₁ + b * d₂ := by
      dsimp [d₁, d₂]; ring
    rw [hlin]
    have hdiff : a * d₁ ^ 2 + b * d₂ ^ 2 - (a * d₁ + b * d₂) ^ 2 = a * b * (d₁ - d₂) ^ 2 := by
      calc a * d₁ ^ 2 + b * d₂ ^ 2 - (a * d₁ + b * d₂) ^ 2
          = a * (a + b) * d₁ ^ 2 + b * (a + b) * d₂ ^ 2 - (a * d₁ + b * d₂) ^ 2 := by
            rw [hab]; ring
        _ = a * b * (d₁ - d₂) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (d₁ - d₂) ^ 2 := by positivity
    linarith
  refine ⟨isClosed_Ici, ⟨0, by norm_num⟩, convex_Ici (-1), fun μ hμ ↦ ?_,
    fun {μ₁ μ₂} hμ₁ hle ↦ ?_, ?_, hvol, ?_, hg_cd, hg_conv, ?_⟩
  · split_ifs with hlt
    · have hlen : μ < μ⁻¹ + 1 := hlt.trans_le (by linarith [inv_pos.2 hμ])
      refine ⟨isCompact_Icc.union isCompact_Icc,
        union_subset (fun y hy ↦ hy.1) (fun y hy ↦ show (-1 : ℝ) ≤ y by linarith [hy.1]),
        hsupp_union (hasFullMeasureSupport_Icc (by norm_num)) (hasFullMeasureSupport_Icc hlen),
        ((measure_union_le _ _).trans_lt (by simp)).ne⟩
    · exact ⟨isCompact_Icc, fun y hy ↦ hy.1, hasFullMeasureSupport_Icc (by norm_num), by simp⟩
  · split_ifs with h2 h1
    · exact union_subset_union_right _ (Icc_subset_Icc hle (by linarith [inv_anti₀ hμ₁ hle]))
    · exfalso; linarith
    · exact subset_union_left
    · exact Subset.rfl
  · refine Subset.antisymm (iUnion₂_subset fun μ hμ ↦ ?_) fun y hy ↦ ?_
    · split_ifs
      · exact union_subset (fun z hz ↦ hz.1) (fun z hz ↦ show (-1 : ℝ) ≤ z by linarith [hz.1])
      · exact fun z hz ↦ hz.1
    · rcases le_or_gt y 0 with hy0 | hy0
      · exact mem_iUnion₂.2 ⟨1, zero_lt_one, by simp [show (-1 : ℝ) ≤ y from hy, hy0]⟩
      · let μ : ℝ := min (1 / 2) (min y y⁻¹)
        have hμ_pos : 0 < μ := lt_min (by norm_num) (lt_min hy0 (inv_pos.2 hy0))
        have hμ_lt1 : μ < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hμ_le_y : μ ≤ y := (min_le_right _ _).trans (min_le_left _ _)
        have hy_le_inv : y ≤ μ⁻¹ + 1 := by
          have h1 : μ ≤ y⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
          have h2 : y ≤ μ⁻¹ := by simpa using inv_anti₀ hμ_pos h1
          linarith
        exact mem_iUnion₂.2 ⟨μ, hμ_pos, by simp [hμ_lt1, hμ_le_y, hy_le_inv]⟩
  · rw [isLevelBoundedOn_iff]
    intro x₀ c
    refine ⟨1, zero_lt_one, ?_⟩
    refine ((isCompact_Icc (a := -1) (b := |x₀| + 1 + Real.sqrt (max c 0))).prod
      (isCompact_closedBall x₀ 1)).isBounded.subset fun p ⟨hy0, hball, hle⟩ ↦ ?_
    refine ⟨⟨hy0, ?_⟩, Metric.ball_subset_closedBall hball⟩
    have habs : |p.2 - p.1| ≤ Real.sqrt (max c 0) :=
      Real.le_sqrt_of_sq_le (x := |p.2 - p.1|) (by rw [sq_abs]; exact hle.trans (le_max_left c 0))
    have hx1 : |p.2| ≤ |x₀| + 1 := by
      have hd : |p.2 - x₀| ≤ 1 := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using Metric.ball_subset_closedBall hball
      have htri := abs_add_le (p.2 - x₀) x₀
      rw [sub_add_cancel] at htri
      linarith
    have hp1 : p.1 - p.2 ≤ |p.2 - p.1| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith [le_abs_self p.2]
  · rintro ⟨r, hr_pos, μ₀, hμ₀_pos, heq⟩
    let x : ℝ := min (r / 2) (min (μ₀ / 2) (1 / 2))
    have hx_pos : 0 < x := lt_min (half_pos hr_pos) (lt_min (half_pos hμ₀_pos) (by norm_num))
    have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hvY : bilevelValueFun Y g x = 0 := by
      have hxY : x ∈ bilevelArgminSet Y g x :=
        mem_bilevelArgminSet_iff.2
          ⟨by change (-1 : ℝ) ≤ x; linarith, fun y _ ↦ by simpa [g] using sq_nonneg (x - y)⟩
      simpa [g] using bilevelValueFun_eq_of_mem_bilevelArgminSet hxY
    have hYμ₀_ne : (Yμ μ₀).Nonempty := ⟨0, by dsimp only [Yμ]; split_ifs <;> simp⟩
    have hvμ₀_ge : x ^ 2 ≤ bilevelValueFun (Yμ μ₀) g x := by
      refine le_bilevelValueFun_of_forall hYμ₀_ne fun y hy ↦ ?_
      change x ^ 2 ≤ (x - y) ^ 2
      have hx_mu : 2 * x ≤ μ₀ := by
        have h : x ≤ μ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      dsimp only [Yμ] at hy; split_ifs at hy with hlt
      · rcases hy with ⟨_, hy0⟩ | ⟨hymu, _⟩ <;> nlinarith
      · nlinarith [hy.2]
    have hspec := heq x hx_ball
    nlinarith [sq_pos_of_pos hx_pos]

end EntropicUnboundedApproximation

end Papers.arxiv_2401_17852
