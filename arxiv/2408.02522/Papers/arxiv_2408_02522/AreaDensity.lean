module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Deterding, "Approximate Taylor
   theorem for analytic Lipschitz functions", arXiv:2408.02522,
   https://arxiv.org/abs/2408.02522, DOI: https://doi.org/10.1007/s00365-026-09752-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Covering.EssentialBoundary
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Full Area Density and Exceptional Sets for Analytic Lipschitz Kernels

Formalization of Sections 1 and 3 of Stephen Deterding,
*An Approximate Taylor Theorem for Analytic Lipschitz Functions* (`arXiv:2408.02522`).

## Main declarations

* `HasFullAreaDensityAt`, `HasApproxDerivAt`: full two-dimensional Lebesgue area density and
  approximate complex differentiability at `x : ℂ`.
* `hasFullAreaDensityAt_iff_hasDensityAt`, `hasFullAreaDensityAt_iff_real`: characterizations via
  `TauCeti.HasDensityAt` and real-valued measure ratios.
* `ennAreaAvgKernel`, `areaAvgKernel`, `ennAreaAvgKernelOne`: ball-averaged singular kernels.
* `ennAreaAvgKernel_le`, `areaAvgKernel_le`, `tendsto_areaAvgKernel_of_ne`,
  `tendsto_areaAvgKernel_ae`: uniform bounds and convergence for the averaged kernels.
* `tendsto_double_lintegral_areaAvgKernel`, `tendsto_double_lintegral_areaAvgKernelOne`: vanishing
  of averaged double integrals against finite measures on `ℂ × ℂ`.
* `hasFullAreaDensityAt_sublevel_lintegral`, `hasFullAreaDensityAt_sublevel_lintegral_one`: full
  area density of sublevel sets.
* `exceptionalSublevel₁`–`exceptionalSublevel₆`, `exceptionalSetUnion`, `exceptionalSetInter`,
  `exceptionalSetUnion_hasFullAreaDensityAt`, `exceptionalSetInter_hasFullAreaDensityAt`: the six
  sublevel sets and full area density of their union and intersection.

## Source correspondence

* Section 1: `HasFullAreaDensityAt`, `HasApproxDerivAt`.
* Lemma 3: `ennAreaAvgKernel_le`, `areaAvgKernel_le`,
  `tendsto_areaAvgKernel_of_ne`, `tendsto_areaAvgKernel_ae`.
* Lemma 4: `tendsto_double_lintegral_areaAvgKernel`,
  `tendsto_double_lintegral_areaAvgKernelOne`.
* Lemma 2: `hasFullAreaDensityAt_sublevel_lintegral`,
  `hasFullAreaDensityAt_sublevel_lintegral_one`.
* Theorem 5: `exceptionalSetUnion_hasFullAreaDensityAt`,
  `exceptionalSetInter_hasFullAreaDensityAt`.

## Formalization notes

* Statement discrepancies in `arXiv:2408.02522`:
  - The statements of Lemma 4, Lemma 2, and Theorem 5
    omit finiteness of `μ` (`[IsFiniteMeasure μ]`) and null-mass conditions at `x`
    (`μ {(x, x)} = 0` when `b + c = a`, and `μ ({x} ×ˢ Set.univ) = 0` when `b = 0`).
    For `μ = volume` on `ℂ × ℂ`, every integral is `⊤`; for `μ = Measure.dirac (x, x)` with
    `b + c = a` (or `Measure.dirac (x, w)` with `b = 0`), the sublevel set `< 1/2` is `{x}`,
    which has area density `0`.
  - When `b + c < a` strictly (Sets 5 and 6 for `t ≥ 1`), the uniform bound decays as
    `n ^ (b + c - a) → 0`, so `exceptionalSetUnion_hasFullAreaDensityAt` holds for every finite
    measure without `μ {(x, x)} = 0`.
  - `HasFullAreaDensityAt.inter` and `HasFullAreaDensityAt.compl_ratio_tendsto_zero` require
    null-measurability of at least one set for additivity of Lebesgue outer measure.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_02522

noncomputable section

/-! ### Full area density and approximate differentiability -/

/-- A set `E ⊆ ℂ` has **full area density** at `x` if the proportion
`volume (ball x r ∩ E) / volume (ball x r)` tends to `1` as `r → 0⁺`. -/
def HasFullAreaDensityAt (E : Set ℂ) (x : ℂ) : Prop :=
  Tendsto (fun r : ℝ ↦ volume (ball x r ∩ E) / volume (ball x r)) (𝓝[>] 0) (𝓝 1)

theorem hasFullAreaDensityAt_iff {E : Set ℂ} {x : ℂ} :
    HasFullAreaDensityAt E x ↔
      Tendsto (fun r : ℝ ↦ volume (ball x r ∩ E) / volume (ball x r)) (𝓝[>] 0) (𝓝 1) :=
  Iff.rfl

/-- Full area density at `x` agrees with `TauCeti.HasDensityAt volume E x 1`. -/
theorem hasFullAreaDensityAt_iff_hasDensityAt {E : Set ℂ} {x : ℂ} :
    HasFullAreaDensityAt E x ↔ TauCeti.HasDensityAt volume E x 1 := by
  have hcongr (r : ℝ) :
      volume (ball x r ∩ E) / volume (ball x r) =
        volume (E ∩ closedBall x r) / volume (closedBall x r) := by
    have hball : closedBall x r =ᵐ[volume] ball x r := volume.addHaar_closedBall_ae_eq_ball x r
    rw [measure_congr hball, inter_comm, measure_congr (EventuallyEqSet.inter (by rfl) hball)]
  simp only [HasFullAreaDensityAt, TauCeti.hasDensityAt_iff, hcongr]

/-- Full area density at `x` expressed in terms of real-valued Lebesgue measure ratios. -/
theorem hasFullAreaDensityAt_iff_real {E : Set ℂ} {x : ℂ} :
    HasFullAreaDensityAt E x ↔
      Tendsto (fun r : ℝ ↦ volume.real (ball x r ∩ E) / volume.real (ball x r))
        (𝓝[>] 0) (𝓝 1) := by
  constructor
  · intro h
    simpa [Function.comp_def, measureReal_def, ENNReal.toReal_div] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  · intro h
    have hof := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_one] at hof
    refine hof.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    have hle : volume (ball x r ∩ E) / volume (ball x r) ≤ 1 := by
      rw [inter_comm]
      exact MeasureTheory.measure_inter_div_le_one E (ball x r)
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_div,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)]

/-- `Set.univ` has full area density at every point. -/
theorem hasFullAreaDensityAt_univ (x : ℂ) : HasFullAreaDensityAt univ x := by
  rw [hasFullAreaDensityAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
  rw [inter_univ, ENNReal.div_self (measure_ball_pos volume x hr0).ne' measure_ball_lt_top.ne]

/-- Monotonicity of full area density under set inclusion. -/
theorem HasFullAreaDensityAt.mono {E F : Set ℂ} {x : ℂ} (hEF : E ⊆ F)
    (hE : HasFullAreaDensityAt E x) : HasFullAreaDensityAt F x := by
  rw [hasFullAreaDensityAt_iff_hasDensityAt, ← TauCeti.mem_essentialInterior] at hE ⊢
  exact TauCeti.essentialInterior_mono hEF hE

/-- The union with any set preserves full area density on the left. -/
theorem HasFullAreaDensityAt.union_left {E F : Set ℂ} {x : ℂ}
    (hE : HasFullAreaDensityAt E x) : HasFullAreaDensityAt (E ∪ F) x :=
  hE.mono subset_union_left

/-- The union with any set preserves full area density on the right. -/
theorem HasFullAreaDensityAt.union_right {E F : Set ℂ} {x : ℂ}
    (hF : HasFullAreaDensityAt F x) : HasFullAreaDensityAt (E ∪ F) x :=
  hF.mono subset_union_right

/-- Full area density is preserved under intersection when the left set is null-measurable. -/
theorem HasFullAreaDensityAt.inter {E F : Set ℂ} {x : ℂ}
    (hEm : NullMeasurableSet E volume)
    (hE : HasFullAreaDensityAt E x) (hF : HasFullAreaDensityAt F x) :
    HasFullAreaDensityAt (E ∩ F) x := by
  rw [hasFullAreaDensityAt_iff_hasDensityAt, ← TauCeti.mem_essentialInterior] at hE hF ⊢
  rw [TauCeti.essentialInterior_inter hEm]
  exact ⟨hE, hF⟩

/-- Full area density is preserved under intersection when the right set is null-measurable. -/
theorem HasFullAreaDensityAt.inter_right {E F : Set ℂ} {x : ℂ}
    (hFm : NullMeasurableSet F volume)
    (hE : HasFullAreaDensityAt E x) (hF : HasFullAreaDensityAt F x) :
    HasFullAreaDensityAt (E ∩ F) x := by
  rw [inter_comm]
  exact hF.inter hFm hE

/-- For a null-measurable set with full area density at `x`, the relative measure of the
complement in `ball x r` tends to `0` as `r → 0⁺`. -/
theorem HasFullAreaDensityAt.compl_ratio_tendsto_zero {E : Set ℂ} {x : ℂ}
    (hEm : NullMeasurableSet E volume) (hE : HasFullAreaDensityAt E x) :
    Tendsto (fun r : ℝ ↦ volume (ball x r \ E) / volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  rw [hasFullAreaDensityAt_iff_hasDensityAt] at hE
  have hc := hE.compl hEm (hE.eventually_measure_closedBall_ne_zero_ne_top one_ne_zero)
  rw [tsub_self, TauCeti.hasDensityAt_iff] at hc
  refine hc.congr fun r ↦ ?_
  have hball : closedBall x r =ᵐ[volume] ball x r := volume.addHaar_closedBall_ae_eq_ball x r
  rw [measure_congr hball, sdiff_eq, inter_comm,
    measure_congr (EventuallyEqSet.inter hball (by rfl))]

/-- If the relative measure of `ball x r \ E` tends to `0` as `r → 0⁺`, then `E` has full area
density at `x`. -/
theorem hasFullAreaDensityAt_of_compl_ratio_tendsto_zero {E : Set ℂ} {x : ℂ}
    (h : Tendsto (fun r : ℝ ↦ volume (ball x r \ E) / volume (ball x r)) (𝓝[>] 0) (𝓝 0)) :
    HasFullAreaDensityAt E x := by
  have hlow := ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun r ↦ by
      rw [inter_comm]; exact MeasureTheory.measure_inter_div_le_one E (ball x r))
  filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
  have hpos : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr0).ne'
  rw [tsub_le_iff_right, ← ENNReal.add_div, ← ENNReal.div_self hpos measure_ball_lt_top.ne]
  refine ENNReal.div_le_div_right ?_ _
  have hsub : ball x r ⊆ ball x r ∩ E ∪ ball x r \ E :=
    fun y hy ↦ (em (y ∈ E)).imp (fun hEy ↦ ⟨hy, hEy⟩) (fun hEy ↦ ⟨hy, hEy⟩)
  exact (measure_mono hsub).trans (measure_union_le _ _)

@[simp]
theorem hasFullAreaDensityAt_diff_singleton {E : Set ℂ} {x y : ℂ} :
    HasFullAreaDensityAt (E \ {y}) x ↔ HasFullAreaDensityAt E x := by
  rw [hasFullAreaDensityAt_iff_hasDensityAt, hasFullAreaDensityAt_iff_hasDensityAt]
  refine TauCeti.hasDensityAt_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton y)] with z hz
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_compl_singleton_iff.1 hz⟩⟩

/-- A function `f : ℂ → ℂ` is **approximately differentiable** at `x` with approximate derivative
`L` if there is a set `E` with full area density at `x` such that `(f y - f x) / (y - x) → L`
as `y → x` within `E \ {x}`. -/
def HasApproxDerivAt (f : ℂ → ℂ) (x L : ℂ) : Prop :=
  ∃ E : Set ℂ, HasFullAreaDensityAt E x ∧
    Tendsto (fun y : ℂ ↦ (f y - f x) / (y - x)) (𝓝[E \ {x}] x) (𝓝 L)

/-- Every complex-differentiable function is approximately differentiable with the same
derivative. -/
theorem hasApproxDerivAt_of_hasDerivAt {f : ℂ → ℂ} {x L : ℂ} (hf : HasDerivAt f L x) :
    HasApproxDerivAt f x L := by
  refine ⟨univ, hasFullAreaDensityAt_univ x, ?_⟩
  have hlim : Tendsto (fun y : ℂ ↦ (y - x)⁻¹ • (f y - f x)) (𝓝[≠] x) (𝓝 L) :=
    hasDerivAt_iff_tendsto_slope.1 hf
  rw [compl_eq_univ_sdiff] at hlim
  exact hlim.congr fun y ↦ by rw [smul_eq_mul, inv_mul_eq_div]

/-! ### Ball-averaged kernels (Lemma 3) -/

/-- Extended-nonnegative-valued averaged kernel
`(volume (ball x n⁻¹))⁻¹ * ∫⁻ y in ball x n⁻¹, ‖y - x‖ₑ ^ a / (‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c)`.
Using `ℝ≥0∞` avoids real-division totalization at `y = w` or `y = z`. -/
def ennAreaAvgKernel (a b c : ℝ) (x : ℂ) (n : ℕ) (z w : ℂ) : ℝ≥0∞ :=
  (volume (ball x (n⁻¹ : ℝ)))⁻¹ *
    ∫⁻ y in ball x (n⁻¹ : ℝ), ‖y - x‖ₑ ^ a / (‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c)

/-- Real-valued averaged kernel, defined as `(ennAreaAvgKernel a b c x n z w).toReal`. -/
def areaAvgKernel (a b c : ℝ) (x : ℂ) (n : ℕ) (z w : ℂ) : ℝ :=
  (ennAreaAvgKernel a b c x n z w).toReal

/-- Extended-nonnegative-valued averaged kernel for the `b = 0, a = 1, c = 1` case. -/
def ennAreaAvgKernelOne (x : ℂ) (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  (volume (ball x (n⁻¹ : ℝ)))⁻¹ * ∫⁻ y in ball x (n⁻¹ : ℝ), ‖y - x‖ₑ / ‖z - y‖ₑ

@[simp]
theorem ennAreaAvgKernel_one_zero_one (x : ℂ) (n : ℕ) (z w : ℂ) :
    ennAreaAvgKernel 1 0 1 x n z w = ennAreaAvgKernelOne x n z := by
  simp [ennAreaAvgKernel, ennAreaAvgKernelOne]

private lemma enorm_le_ofReal {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) : ‖z‖ₑ ≤ ENNReal.ofReal r := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h

private lemma ofReal_le_eNorm {z : ℂ} {r : ℝ} (h : r ≤ ‖z‖) : ENNReal.ofReal r ≤ ‖z‖ₑ := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h

private lemma lintegral_enorm_sub_rpow_ball_le {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2)
    {r : ℝ} (hr : 0 ≤ r) (x p : ℂ) :
    ∫⁻ y in ball x r, ‖p - y‖ₑ ^ (-s) ≤
      ENNReal.ofReal (2 * volume.real (ball (0 : ℂ) 1) * (r ^ (2 - s) / (2 - s))) := by
  let B₁ : Set ℂ := ball x r
  let B₂ : Set ℂ := ball p r
  let f : ℂ → ℝ≥0∞ := fun y ↦ ‖p - y‖ₑ ^ (-s)
  have hvol_eq : volume B₁ = volume B₂ := by simp [B₁, B₂, Complex.volume_ball]
  have hinter_lt : volume (B₁ ∩ B₂) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have hvol_diff : volume (B₁ \ B₂) = volume (B₂ \ B₁) := by
    have hm : NullMeasurableSet (B₁ ∩ B₂) volume :=
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet
    rw [show B₁ \ B₂ = B₁ \ (B₁ ∩ B₂) by ext y; simp,
      show B₂ \ B₁ = B₂ \ (B₁ ∩ B₂) by ext y; simp,
      measure_sdiff inter_subset_left hm hinter_lt,
      measure_sdiff inter_subset_right hm hinter_lt, hvol_eq]
  have hsplit₁ : ∫⁻ y in B₁, f y = (∫⁻ y in B₁ ∩ B₂, f y) + ∫⁻ y in B₁ \ B₂, f y :=
    (lintegral_inter_add_sdiff f B₁ measurableSet_ball).symm
  have hsplit₂ : ∫⁻ y in B₂, f y = (∫⁻ y in B₁ ∩ B₂, f y) + ∫⁻ y in B₂ \ B₁, f y := by
    rw [inter_comm]; exact (lintegral_inter_add_sdiff f B₂ measurableSet_ball).symm
  have hdiff₁ : ∫⁻ y in B₁ \ B₂, f y ≤ (ENNReal.ofReal r) ^ (-s) * volume (B₁ \ B₂) := by
    rw [← setLIntegral_const (B₁ \ B₂) ((ENNReal.ofReal r) ^ (-s))]
    refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
    have hy2 : y ∉ B₂ := hy.2
    rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hy2
    exact ENNReal.rpow_le_rpow_of_nonpos (ofReal_le_eNorm hy2) (neg_nonpos.2 hs0)
  have hdiff₂ : (ENNReal.ofReal r) ^ (-s) * volume (B₂ \ B₁) ≤ ∫⁻ y in B₂ \ B₁, f y := by
    rw [← setLIntegral_const (B₂ \ B₁) ((ENNReal.ofReal r) ^ (-s))]
    refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
    have hy2 : y ∈ B₂ := hy.1
    rw [mem_ball, dist_comm, dist_eq_norm] at hy2
    exact ENNReal.rpow_le_rpow_of_nonpos (enorm_le_ofReal hy2.le) (neg_nonpos.2 hs0)
  have hrearr : ∫⁻ y in B₁, f y ≤ ∫⁻ y in B₂, f y := by
    rw [hsplit₁, hsplit₂]
    exact add_le_add le_rfl (hdiff₁.trans (by rw [hvol_diff]; exact hdiff₂))
  refine hrearr.trans_eq ?_
  rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball p r).symm]
  have hsdim : -(Module.finrank ℝ ℂ : ℝ) < -s := by
    rw [Complex.finrank_real_complex]; norm_num; linarith
  rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow hsdim hr p, Complex.finrank_real_complex]
  norm_num; rw [← sub_eq_add_neg]

/-- Uniform upper bound for `ennAreaAvgKernel` when `0 ≤ b`, `0 < c`, `b + c ≤ a`, `b + c < 2`,
and `1 ≤ n`. -/
theorem ennAreaAvgKernel_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ a)
    (hbc2 : b + c < 2) (x : ℂ) {n : ℕ} (hn : 1 ≤ n) (z w : ℂ) :
    ennAreaAvgKernel a b c x n z w ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ (b + c - a) / (2 - b - c)) := by
  let s := b + c
  have hs0 : 0 < s := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le hs0 hbc
  have hr : 0 < (n : ℝ)⁻¹ := by positivity
  let w₁ : ℝ≥0 := ⟨b / s, by positivity⟩
  let w₂ : ℝ≥0 := ⟨c / s, by positivity⟩
  have hw : w₁ + w₂ = 1 := by
    ext; change b / (b + c) + c / (b + c) = 1; field_simp [hs0.ne']
  have hpt : ∀ y ∈ ball x (n⁻¹ : ℝ),
      ‖y - x‖ₑ ^ a / (‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c) ≤
        ENNReal.ofReal (n⁻¹ : ℝ) ^ a *
          ((w₁ : ℝ≥0∞) * ‖w - y‖ₑ ^ (-s) + (w₂ : ℝ≥0∞) * ‖z - y‖ₑ ^ (-s)) := by
    intro y hy
    have hnum : ‖y - x‖ₑ ^ a ≤ ENNReal.ofReal (n⁻¹ : ℝ) ^ a :=
      ENNReal.rpow_le_rpow (enorm_le_ofReal (mem_ball_iff_norm.1 hy).le) ha0.le
    have hden_inv : (‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c)⁻¹ = ‖w - y‖ₑ ^ (-b) * ‖z - y‖ₑ ^ (-c) := by
      rw [ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hc.le eNorm_ne_top))
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hb eNorm_ne_top)),
        ENNReal.rpow_neg, ENNReal.rpow_neg]
    have hb_eq : -s * (w₁ : ℝ) = -b := by change -(b + c) * (b / (b + c)) = -b; field_simp [hs0.ne']
    have hc_eq : -s * (w₂ : ℝ) = -c := by change -(b + c) * (c / (b + c)) = -c; field_simp [hs0.ne']
    have ham : ‖w - y‖ₑ ^ (-b) * ‖z - y‖ₑ ^ (-c) ≤
        (w₁ : ℝ≥0∞) * ‖w - y‖ₑ ^ (-s) + (w₂ : ℝ≥0∞) * ‖z - y‖ₑ ^ (-s) := by
      calc ‖w - y‖ₑ ^ (-b) * ‖z - y‖ₑ ^ (-c)
          = (‖w - y‖ₑ ^ (-s)) ^ (w₁ : ℝ) * (‖z - y‖ₑ ^ (-s)) ^ (w₂ : ℝ) := by
              rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hb_eq, hc_eq]
        _ ≤ _ := ENNReal.geom_mean_le_arith_mean2_weighted w₁ w₂ _ _ hw
    rw [div_eq_mul_inv, hden_inv]
    exact mul_le_mul' hnum ham
  have hint :
      ∫⁻ y in ball x (n⁻¹ : ℝ), ‖y - x‖ₑ ^ a / (‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c) ≤
        ENNReal.ofReal (n⁻¹ : ℝ) ^ a *
          ENNReal.ofReal (2 * volume.real (ball (0 : ℂ) 1) * ((n⁻¹ : ℝ) ^ (2 - s) / (2 - s))) := by
    refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    gcongr
    let C := ENNReal.ofReal (2 * volume.real (ball (0 : ℂ) 1) * ((n⁻¹ : ℝ) ^ (2 - s) / (2 - s)))
    have hCw := lintegral_enorm_sub_rpow_ball_le hs0.le hbc2 hr.le x w
    have hCz := lintegral_enorm_sub_rpow_ball_le hs0.le hbc2 hr.le x z
    calc ((w₁ : ℝ≥0∞) * ∫⁻ y in ball x (n⁻¹ : ℝ), ‖w - y‖ₑ ^ (-s)) +
          (w₂ : ℝ≥0∞) * ∫⁻ y in ball x (n⁻¹ : ℝ), ‖z - y‖ₑ ^ (-s)
        ≤ (w₁ : ℝ≥0∞) * C + (w₂ : ℝ≥0∞) * C :=
            add_le_add (mul_le_mul' le_rfl hCw) (mul_le_mul' le_rfl hCz)
      _ = ((w₁ : ℝ≥0∞) + (w₂ : ℝ≥0∞)) * C := by ring
      _ = C := by rw [← ENNReal.coe_add, hw, ENNReal.coe_one, one_mul]
  have hωpos : 0 < volume.real (ball (0 : ℂ) 1) := Metric.measureReal_ball_pos volume 0 one_pos
  have hvol_inv : (volume (ball x (n⁻¹ : ℝ)))⁻¹ =
      ENNReal.ofReal (((n⁻¹ : ℝ) ^ 2 * volume.real (ball (0 : ℂ) 1))⁻¹) := by
    have hball := volume.addHaar_real_ball_of_pos x hr
    rw [Complex.finrank_real_complex] at hball
    rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := x) (r := (n⁻¹ : ℝ))).ne,
      ← measureReal_def, hball, ENNReal.ofReal_inv_of_pos (by positivity)]
  calc ennAreaAvgKernel a b c x n z w
      ≤ (volume (ball x (n⁻¹ : ℝ)))⁻¹ * (ENNReal.ofReal (n⁻¹ : ℝ) ^ a *
          ENNReal.ofReal (2 * volume.real (ball (0 : ℂ) 1) *
            ((n⁻¹ : ℝ) ^ (2 - s) / (2 - s)))) := by unfold ennAreaAvgKernel; gcongr
    _ = ENNReal.ofReal (2 * (n : ℝ) ^ (b + c - a) / (2 - b - c)) := by
        rw [hvol_inv, ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hn_pos : (0 : ℝ) < n := by positivity
        have hsq : ((n⁻¹ : ℝ) ^ 2)⁻¹ = (n⁻¹ : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le]; norm_num
        have hpow_comb : (n⁻¹ : ℝ) ^ (-2 : ℝ) * ((n⁻¹ : ℝ) ^ a * (n⁻¹ : ℝ) ^ (2 - s)) =
            (n : ℝ) ^ (b + c - a) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr, Real.inv_rpow hn_pos.le,
            ← Real.rpow_neg hn_pos.le]
          congr 1; simp only [s]; ring
        rw [mul_inv, hsq]
        calc ((n⁻¹ : ℝ) ^ (-2 : ℝ) * (volume.real (ball (0 : ℂ) 1))⁻¹) *
              ((n⁻¹ : ℝ) ^ a * (2 * volume.real (ball (0 : ℂ) 1) *
                ((n⁻¹ : ℝ) ^ (2 - s) / (2 - s))))
            = (volume.real (ball (0 : ℂ) 1) * (volume.real (ball (0 : ℂ) 1))⁻¹) *
                (2 * ((n⁻¹ : ℝ) ^ (-2 : ℝ) * ((n⁻¹ : ℝ) ^ a * (n⁻¹ : ℝ) ^ (2 - s))) /
                  (2 - s)) := by ring
          _ = 2 * (n : ℝ) ^ (b + c - a) / (2 - b - c) := by
                rw [mul_inv_cancel₀ hωpos.ne', one_mul, hpow_comb]; simp only [s]; ring_nf

/-- Uniform constant upper bound for `ennAreaAvgKernel` valid for all `n : ℕ`. -/
theorem ennAreaAvgKernel_le_const {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ a)
    (hbc2 : b + c < 2) (x : ℂ) (n : ℕ) (z w : ℂ) :
    ennAreaAvgKernel a b c x n z w ≤ ENNReal.ofReal (2 / (2 - b - c)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ennAreaAvgKernel]
  refine (ennAreaAvgKernel_le hb hc hbc hbc2 x hn z w).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2bc : 0 < 2 - b - c := by linarith
  have hpow : (n : ℝ) ^ (b + c - a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  calc 2 * (n : ℝ) ^ (b + c - a) / (2 - b - c)
      ≤ 2 * 1 / (2 - b - c) := by gcongr
    _ = 2 / (2 - b - c) := by ring

/-- Upper bound for `areaAvgKernel` when `1 ≤ n`. -/
theorem areaAvgKernel_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ a)
    (hbc2 : b + c < 2) (x : ℂ) {n : ℕ} (hn : 1 ≤ n) (z w : ℂ) :
    areaAvgKernel a b c x n z w ≤ 2 * (n : ℝ) ^ (b + c - a) / (2 - b - c) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ennAreaAvgKernel_le hb hc hbc hbc2 x hn z w)
  have h2bc : 0 < 2 - b - c := by linarith
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Uniform constant upper bound for `areaAvgKernel` valid for all `n : ℕ`. -/
theorem areaAvgKernel_le_const {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ a)
    (hbc2 : b + c < 2) (x : ℂ) (n : ℕ) (z w : ℂ) :
    areaAvgKernel a b c x n z w ≤ 2 / (2 - b - c) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ennAreaAvgKernel_le_const hb hc hbc hbc2 x n z w)
  have h2bc : 0 < 2 - b - c := by linarith
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Uniform constant bound `≤ 2` for `ennAreaAvgKernelOne`. -/
theorem ennAreaAvgKernelOne_le (x : ℂ) (n : ℕ) (z : ℂ) :
    ennAreaAvgKernelOne x n z ≤ 2 := by
  have h := ennAreaAvgKernel_le_const (a := 1) (b := 0) (c := 1) le_rfl one_pos (by norm_num)
    (by norm_num) x n z 0
  rw [show (2 : ℝ) / (2 - 0 - 1) = 2 by norm_num, ENNReal.ofReal_ofNat] at h
  simpa using h

/-- Uniform constant bound `≤ 2` for `areaAvgKernel 1 0 1`. -/
theorem areaAvgKernel_one_zero_one_le (x : ℂ) (n : ℕ) (z w : ℂ) :
    areaAvgKernel 1 0 1 x n z w ≤ 2 := by
  have h := areaAvgKernel_le_const (a := 1) (b := 0) (c := 1) le_rfl one_pos (by norm_num)
    (by norm_num) x n z w
  norm_num at h
  exact h

private lemma norm_sub_ge_half_of_mem_ball {x p y : ℂ} {r : ℝ} (hr : r ≤ ‖p - x‖ / 2)
    (hy : y ∈ ball x r) : ‖p - x‖ / 2 ≤ ‖p - y‖ := by
  have hyx : ‖y - x‖ < r := mem_ball_iff_norm.1 hy
  have htri : ‖p - x‖ ≤ ‖p - y‖ + ‖y - x‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (p - y) (y - x)
  linarith

private lemma tendsto_ofReal_inv_nat_rpow_zero {C e : ℝ} (he : 0 < e) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * (n : ℝ)⁻¹ ^ e)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ e) atTop (𝓝 ((0 : ℝ) ^ e)) :=
    (Real.continuous_rpow_const he.le).tendsto 0 |>.comp hinv
  rw [Real.zero_rpow he.ne'] at hrpow
  have hmul : Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹ ^ e) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hrpow
  simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hmul

private lemma ball_avg_le_of_forall_mem {x : ℂ} {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℝ≥0∞}
    {C : ℝ≥0∞} (hf : ∀ y ∈ ball x (n⁻¹ : ℝ), f y ≤ C) :
    (volume (ball x (n⁻¹ : ℝ)))⁻¹ * ∫⁻ y in ball x (n⁻¹ : ℝ), f y ≤ C := by
  have hr : 0 < (n : ℝ)⁻¹ := by positivity
  calc (volume (ball x (n⁻¹ : ℝ)))⁻¹ * ∫⁻ y in ball x (n⁻¹ : ℝ), f y
      ≤ (volume (ball x (n⁻¹ : ℝ)))⁻¹ * (C * volume (ball x (n⁻¹ : ℝ))) :=
          mul_le_mul' le_rfl
            ((setLIntegral_mono' measurableSet_ball hf).trans_eq (setLIntegral_const _ _))
    _ = C := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel (measure_ball_pos volume x hr).ne'
            measure_ball_lt_top.ne, mul_one]

private lemma ofReal_rpow_le_enorm_rpow {z : ℂ} {D d : ℝ} (hD : 0 < D) (hd : 0 ≤ d)
    (hz : D ≤ ‖z‖) : ENNReal.ofReal (D ^ d) ≤ ‖z‖ₑ ^ d := by
  rw [← ENNReal.ofReal_rpow_of_pos hD]; exact ENNReal.rpow_le_rpow (ofReal_le_eNorm hz) hd

private lemma enorm_rpow_div_enorm_rpow_le {x y p : ℂ} {r e d D : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (hr : 0 < r) (hD : 0 < D) (hy : ‖y - x‖ < r) (hp : D ≤ ‖p - y‖) :
    ‖y - x‖ₑ ^ e / ‖p - y‖ₑ ^ d ≤ ENNReal.ofReal ((D ^ d)⁻¹ * r ^ e) := by
  have hnum : ‖y - x‖ₑ ^ e ≤ ENNReal.ofReal (r ^ e) := by
    rw [← ENNReal.ofReal_rpow_of_pos hr]; exact ENNReal.rpow_le_rpow (enorm_le_ofReal hy.le) he
  have hden := ofReal_rpow_le_enorm_rpow hD hd hp
  rw [div_eq_mul_inv]
  refine (mul_le_mul' hnum (ENNReal.inv_le_inv.2 hden)).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma tendsto_ennAreaAvgKernel_onePole {e d : ℝ} (he : 0 < e) (hd : 0 ≤ d)
    {x p : ℂ} (hp : p ≠ x) :
    Tendsto (fun n : ℕ ↦ (volume (ball x (n⁻¹ : ℝ)))⁻¹ *
      ∫⁻ y in ball x (n⁻¹ : ℝ), ‖y - x‖ₑ ^ e / ‖p - y‖ₑ ^ d) atTop (𝓝 0) := by
  have hp_pos : 0 < ‖p - x‖ := norm_sub_pos_iff.2 hp
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ‖p - x‖ / 2)
  rw [one_div] at hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ofReal_inv_nat_rpow_zero he (C := ((‖p - x‖ / 2) ^ d)⁻¹))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 N).trans hn
  have hr_le : (n : ℝ)⁻¹ ≤ ‖p - x‖ / 2 :=
    (inv_anti₀ (by positivity) (by exact_mod_cast hn)).trans hN.le
  refine ball_avg_le_of_forall_mem hn1 fun y hy ↦ enorm_rpow_div_enorm_rpow_le he.le hd
    (by positivity) (by positivity) (mem_ball_iff_norm.1 hy)
    (norm_sub_ge_half_of_mem_ball hr_le hy)

/-- For `(z, w) ≠ (x, x)`, `ennAreaAvgKernel a b c x n z w → 0` as `n → ∞`. -/
theorem tendsto_ennAreaAvgKernel_of_ne {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b + c ≤ a)
    {x z w : ℂ} (hzw : (z, w) ≠ (x, x)) :
    Tendsto (fun n : ℕ ↦ ennAreaAvgKernel a b c x n z w) atTop (𝓝 0) := by
  have ha0 : 0 < a := by linarith
  have hmul_inv (u v : ℂ) : (‖u‖ₑ ^ b * ‖v‖ₑ ^ c)⁻¹ = ‖u‖ₑ ^ (-b) * ‖v‖ₑ ^ (-c) := by
    rw [ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hc.le eNorm_ne_top))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hb.le eNorm_ne_top)),
      ENNReal.rpow_neg, ENNReal.rpow_neg]
  by_cases hz : z = x
  · subst z
    refine (tendsto_ennAreaAvgKernel_onePole (by linarith : 0 < a - c) hb.le
      (fun (h : w = x) ↦ hzw (by simp [h]))).congr fun n ↦ ?_
    unfold ennAreaAvgKernel; congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton x))] with y hy
    have hy0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_ne_zero.2 hy]
    symm
    rw [eNorm_sub_rev x y, div_eq_mul_inv, hmul_inv, mul_left_comm,
      ← ENNReal.rpow_add _ _ hy0 eNorm_ne_top, ← sub_eq_add_neg, div_eq_mul_inv,
      ← ENNReal.rpow_neg, mul_comm]
  by_cases hw : w = x
  · subst w
    refine (tendsto_ennAreaAvgKernel_onePole (by linarith : 0 < a - b) hc.le hz).congr
      fun n ↦ ?_
    unfold ennAreaAvgKernel; congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton x))] with y hy
    have hy0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_ne_zero.2 hy]
    symm
    rw [eNorm_sub_rev x y, div_eq_mul_inv, hmul_inv, ← mul_assoc,
      ← ENNReal.rpow_add _ _ hy0 eNorm_ne_top, ← sub_eq_add_neg, div_eq_mul_inv,
      ← ENNReal.rpow_neg]
  have hz_pos : 0 < ‖z - x‖ := norm_sub_pos_iff.2 hz
  have hw_pos : 0 < ‖w - x‖ := norm_sub_pos_iff.2 hw
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (by positivity) (by positivity) :
    0 < min (‖z - x‖ / 2) (‖w - x‖ / 2))
  rw [one_div] at hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ofReal_inv_nat_rpow_zero ha0 (C := ((‖w - x‖ / 2) ^ b * (‖z - x‖ / 2) ^ c)⁻¹))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 N).trans hn
  have hr_pos : 0 < (n : ℝ)⁻¹ := by positivity
  have hr_le : (n : ℝ)⁻¹ ≤ min (‖z - x‖ / 2) (‖w - x‖ / 2) :=
    (inv_anti₀ (by positivity) (by exact_mod_cast hn)).trans hN.le
  refine ball_avg_le_of_forall_mem hn1 fun y hy ↦ ?_
  have hnum : ‖y - x‖ₑ ^ a ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ a) := by
    rw [← ENNReal.ofReal_rpow_of_pos hr_pos]
    exact ENNReal.rpow_le_rpow (enorm_le_ofReal (mem_ball_iff_norm.1 hy).le) ha0.le
  have hden : ENNReal.ofReal ((‖w - x‖ / 2) ^ b * (‖z - x‖ / 2) ^ c) ≤
      ‖w - y‖ₑ ^ b * ‖z - y‖ₑ ^ c := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul'
      (ofReal_rpow_le_enorm_rpow (by positivity) hb.le
        (norm_sub_ge_half_of_mem_ball (hr_le.trans (min_le_right _ _)) hy))
      (ofReal_rpow_le_enorm_rpow (by positivity) hc.le
        (norm_sub_ge_half_of_mem_ball (hr_le.trans (min_le_left _ _)) hy))
  rw [div_eq_mul_inv]
  refine (mul_le_mul' hnum (ENNReal.inv_le_inv.2 hden)).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- For `(z, w) ≠ (x, x)`, `areaAvgKernel a b c x n z w → 0` as `n → ∞`. -/
theorem tendsto_areaAvgKernel_of_ne {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b + c ≤ a)
    {x z w : ℂ} (hzw : (z, w) ≠ (x, x)) :
    Tendsto (fun n : ℕ ↦ areaAvgKernel a b c x n z w) atTop (𝓝 0) := by
  simpa [areaAvgKernel, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_ennAreaAvgKernel_of_ne hb hc hbc hzw)

/-- When `b + c < a` strictly, `ennAreaAvgKernel a b c x n z w → 0` for all `z, w : ℂ`. -/
theorem tendsto_ennAreaAvgKernel_of_lt {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c < a)
    (hbc2 : b + c < 2) (x z w : ℂ) :
    Tendsto (fun n : ℕ ↦ ennAreaAvgKernel a b c x n z w) atTop (𝓝 0) := by
  have he : 0 < a - (b + c) := by linarith
  have h2bc : 0 < 2 - b - c := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 / (2 - b - c)) * (n : ℝ)⁻¹ ^ (a - (b + c))))
      atTop (𝓝 0) := tendsto_ofReal_inv_nat_rpow_zero he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (ennAreaAvgKernel_le hb hc hbc.le hbc2 x hn z w).trans_eq ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  congr 1
  rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, neg_sub]
  ring_nf

/-- For `z ≠ x`, `ennAreaAvgKernelOne x n z → 0` as `n → ∞`. -/
theorem tendsto_ennAreaAvgKernelOne_of_ne {x z : ℂ} (hz : z ≠ x) :
    Tendsto (fun n : ℕ ↦ ennAreaAvgKernelOne x n z) atTop (𝓝 0) := by
  simpa [ennAreaAvgKernelOne] using tendsto_ennAreaAvgKernel_onePole one_pos zero_le_one hz

/-- For `z ≠ x`, `areaAvgKernel 1 0 1 x n z w → 0` as `n → ∞`. -/
theorem tendsto_areaAvgKernel_one_zero_one_of_ne {x z : ℂ} (w : ℂ) (hz : z ≠ x) :
    Tendsto (fun n : ℕ ↦ areaAvgKernel 1 0 1 x n z w) atTop (𝓝 0) := by
  simpa [areaAvgKernel, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_ennAreaAvgKernelOne_of_ne hz)

/-- Almost everywhere on `ℂ × ℂ`, `areaAvgKernel a b c x n p.1 p.2 → 0` as `n → ∞`. -/
theorem tendsto_areaAvgKernel_ae {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b + c ≤ a)
    (x : ℂ) :
    ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume),
      Tendsto (fun n : ℕ ↦ areaAvgKernel a b c x n p.1 p.2) atTop (𝓝 0) := by
  filter_upwards [compl_mem_ae_iff.2 (by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, measure_singleton, zero_mul] :
      (volume.prod volume) ({(x, x)} : Set (ℂ × ℂ)) = 0)] with p hp
  exact tendsto_areaAvgKernel_of_ne hb hc hbc hp

/-- Almost everywhere on `ℂ × ℂ`, `areaAvgKernel 1 0 1 x n p.1 p.2 → 0` as `n → ∞`. -/
theorem tendsto_areaAvgKernel_one_zero_one_ae (x : ℂ) :
    ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume),
      Tendsto (fun n : ℕ ↦ areaAvgKernel 1 0 1 x n p.1 p.2) atTop (𝓝 0) := by
  filter_upwards [compl_mem_ae_iff.2 (by
    rw [Measure.prod_prod, measure_singleton, zero_mul] :
      (volume.prod volume) ({x} ×ˢ univ : Set (ℂ × ℂ)) = 0)] with p hp
  exact tendsto_areaAvgKernel_one_zero_one_of_ne p.2 fun h ↦ hp ⟨h, trivial⟩

/-! ### Double integral vanishing (Lemma 4) -/

private lemma measurable_areaKernel (a b c : ℝ) (x : ℂ) :
    Measurable fun q : ℂ × (ℂ × ℂ) ↦
      ‖q.1 - x‖ₑ ^ a / (‖q.2.2 - q.1‖ₑ ^ b * ‖q.2.1 - q.1‖ₑ ^ c) :=
  ((Continuous.eNorm (by fun_prop)).measurable.pow_const a).mul
    (((Continuous.eNorm (by fun_prop)).measurable.pow_const b).mul
      ((Continuous.eNorm (by fun_prop)).measurable.pow_const c)).inv

private lemma tendsto_double_lintegral_of_ae (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c ≤ a) (hbc2 : b + c < 2) (x : ℂ)
    (hae : ∀ᵐ p : ℂ × ℂ ∂μ,
      Tendsto (fun n : ℕ ↦ ennAreaAvgKernel a b c x n p.1 p.2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (volume (ball x (n⁻¹ : ℝ)))⁻¹ *
      ∫⁻ y in ball x (n⁻¹ : ℝ),
        ∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ) atTop (𝓝 0) := by
  have hmeas_q := measurable_areaKernel a b c x
  have heq (n : ℕ) :
      (volume (ball x (n⁻¹ : ℝ)))⁻¹ *
          ∫⁻ y in ball x (n⁻¹ : ℝ),
            ∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ =
        ∫⁻ p : ℂ × ℂ, ennAreaAvgKernel a b c x n p.1 p.2 ∂μ := by
    rw [lintegral_lintegral_swap hmeas_q.aemeasurable,
      ← lintegral_const_mul _ (hmeas_q.lintegral_prod_left')]
    rfl
  simp_rw [heq]
  refine (tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal (2 / (2 - b - c)))
    (fun n ↦ (hmeas_q.lintegral_prod_left').const_mul _)
    (fun n ↦ ae_of_all _ fun p ↦ ennAreaAvgKernel_le_const hb hc hbc hbc2 x n p.1 p.2)
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))
    hae).trans_eq (by simp)

/-- For any finite measure `μ` on `ℂ × ℂ` with `μ {(x, x)} = 0`, and `0 < b`, `0 < c`,
`b + c ≤ a`, `b + c < 2`, the averaged double integral of the kernel converges to `0`. -/
theorem tendsto_double_lintegral_areaAvgKernel (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b + c ≤ a) (hbc2 : b + c < 2)
    {x : ℂ} (hμ : μ {(x, x)} = 0) :
    Tendsto (fun n : ℕ ↦ (volume (ball x (n⁻¹ : ℝ)))⁻¹ *
      ∫⁻ y in ball x (n⁻¹ : ℝ),
        ∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ) atTop (𝓝 0) :=
  tendsto_double_lintegral_of_ae μ hb.le hc hbc hbc2 x
    (Eventually.mono (compl_mem_ae_iff.2 hμ) fun _ hp ↦ tendsto_ennAreaAvgKernel_of_ne hb hc hbc hp)

/-- When `b + c < a` strictly, the averaged double integral converges to `0` for every finite
measure `μ` on `ℂ × ℂ` without any null-mass hypothesis at `(x, x)`. -/
theorem tendsto_double_lintegral_areaAvgKernel_of_lt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c < a) (hbc2 : b + c < 2) (x : ℂ) :
    Tendsto (fun n : ℕ ↦ (volume (ball x (n⁻¹ : ℝ)))⁻¹ *
      ∫⁻ y in ball x (n⁻¹ : ℝ),
        ∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ) atTop (𝓝 0) :=
  tendsto_double_lintegral_of_ae μ hb hc hbc.le hbc2 x
    (ae_of_all _ fun p ↦ tendsto_ennAreaAvgKernel_of_lt hb hc hbc hbc2 x p.1 p.2)

/-- Companion to `tendsto_double_lintegral_areaAvgKernel` for `b = 0, a = 1, c = 1`,
assuming `μ ({x} ×ˢ Set.univ) = 0`. -/
theorem tendsto_double_lintegral_areaAvgKernelOne (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {x : ℂ} (hμ : μ ({x} ×ˢ univ) = 0) :
    Tendsto (fun n : ℕ ↦ (volume (ball x (n⁻¹ : ℝ)))⁻¹ *
      ∫⁻ y in ball x (n⁻¹ : ℝ), ∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_double_lintegral_of_ae μ (a := 1) (b := 0) (c := 1) le_rfl one_pos
    (by norm_num) (by norm_num) x
    (Eventually.mono (compl_mem_ae_iff.2 hμ) fun p hp ↦ by
      simpa using tendsto_ennAreaAvgKernelOne_of_ne fun h ↦ hp ⟨h, trivial⟩)

/-! ### Full area density of sublevel sets (Lemma 2) -/

/-- Measurability of the sublevel set `{y : ℂ | ∫⁻ p, ‖y - x‖ₑ ^ a / ... ∂μ < ENNReal.ofReal δ}`. -/
theorem measurableSet_sublevel_lintegral (μ : Measure (ℂ × ℂ)) [SFinite μ]
    (a b c : ℝ) (x : ℂ) (δ : ℝ) :
    MeasurableSet {y : ℂ |
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ) <
        ENNReal.ofReal δ} :=
  measurableSet_lt ((measurable_areaKernel a b c x).lintegral_prod_right') measurable_const

private lemma hasFullAreaDensityAt_sublevel_of_tendsto (F : ℂ → ℝ≥0∞) (x : ℂ)
    {δ : ℝ} (hδ : 0 < δ)
    (hEm : MeasurableSet {y : ℂ | F y < ENNReal.ofReal δ})
    (hlim : Tendsto (fun n : ℕ ↦ (volume (ball x (n⁻¹ : ℝ)))⁻¹ * ∫⁻ y in ball x (n⁻¹ : ℝ), F y)
      atTop (𝓝 0)) :
    HasFullAreaDensityAt {y : ℂ | F y < ENNReal.ofReal δ} x := by
  let E : Set ℂ := {y : ℂ | F y < ENNReal.ofReal δ}
  refine hasFullAreaDensityAt_of_compl_ratio_tendsto_zero ?_
  have hcomp : Tendsto (fun r : ℝ ↦ (4 * (ENNReal.ofReal δ)⁻¹) *
      ((volume (ball x ((Nat.floor r⁻¹ : ℕ)⁻¹ : ℝ)))⁻¹ *
        ∫⁻ y in ball x ((Nat.floor r⁻¹ : ℕ)⁻¹ : ℝ), F y)) (𝓝[>] 0) (𝓝 0) := by
    have hinv_top : (ENNReal.ofReal δ)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne'
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul
      (hlim.comp (tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero))
      (Or.inr (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top : (4 : ℝ≥0∞) ≠ ⊤) hinv_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  let n : ℕ := Nat.floor r⁻¹
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff r⁻¹).2 ((one_le_inv₀ hr0).2 hr1)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_le_inv : r ≤ (n : ℝ)⁻¹ := (le_inv_comm₀ hr0 hn_pos).2 (Nat.floor_le (by positivity))
  have hinv_le_two_r : (n : ℝ)⁻¹ ≤ 2 * r := by
    have hlt := Nat.lt_floor_add_one r⁻¹
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hinv := inv_anti₀ (by positivity) (by linarith : r⁻¹ ≤ 2 * (n : ℝ))
    rw [inv_inv] at hinv
    calc (n : ℝ)⁻¹ = 2 * (2 * (n : ℝ))⁻¹ := by field_simp
      _ ≤ 2 * r := by gcongr
  have hvol_le : volume (ball x (n⁻¹ : ℝ)) ≤ 4 * volume (ball x r) := by
    refine (measure_mono (ball_subset_ball hinv_le_two_r)).trans_eq ?_
    rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]; ring
  have hinv_le : (volume (ball x r))⁻¹ ≤ 4 * (volume (ball x (n⁻¹ : ℝ)))⁻¹ := by
    have h4 : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    rw [show (volume (ball x r))⁻¹ = 4 * (4 * volume (ball x r))⁻¹ by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl h4), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) h4, one_mul]]
    gcongr
  have hmarkov : ENNReal.ofReal δ * volume (ball x r \ E) ≤ ∫⁻ y in ball x (n⁻¹ : ℝ), F y :=
    (setLIntegral_const _ _).symm.trans_le
      ((setLIntegral_mono' (measurableSet_ball.diff hEm) fun y hy ↦ not_lt.1 hy.2).trans
        (lintegral_mono_set (sdiff_subset.trans (ball_subset_ball hr_le_inv))))
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  calc volume (ball x r \ E) / volume (ball x r)
      = (volume (ball x r))⁻¹ *
          ((ENNReal.ofReal δ)⁻¹ * (ENNReal.ofReal δ * volume (ball x r \ E))) := by
          rw [div_eq_mul_inv, mul_comm _ (volume (ball x r))⁻¹]
          congr 1; rw [← mul_assoc, ENNReal.inv_mul_cancel hδ0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (4 * (volume (ball x (n⁻¹ : ℝ)))⁻¹) *
          ((ENNReal.ofReal δ)⁻¹ * ∫⁻ y in ball x (n⁻¹ : ℝ), F y) := by gcongr
    _ = (4 * (ENNReal.ofReal δ)⁻¹) *
          ((volume (ball x (n⁻¹ : ℝ)))⁻¹ * ∫⁻ y in ball x (n⁻¹ : ℝ), F y) := by ring

/-- Sublevel sets of the singular-kernel integral against a finite measure `μ` with `μ {(x, x)} = 0`
have full area density at `x`. -/
theorem hasFullAreaDensityAt_sublevel_lintegral (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b + c ≤ a) (hbc2 : b + c < 2)
    {x : ℂ} (hμ : μ {(x, x)} = 0) {δ : ℝ} (hδ : 0 < δ) :
    HasFullAreaDensityAt {y : ℂ |
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ) <
        ENNReal.ofReal δ} x :=
  hasFullAreaDensityAt_sublevel_of_tendsto _ x hδ (measurableSet_sublevel_lintegral μ a b c x δ)
    (tendsto_double_lintegral_areaAvgKernel μ hb hc hbc hbc2 hμ)

/-- When `b + c < a` strictly, sublevel sets have full area density at `x` for every finite
measure `μ` without requiring `μ {(x, x)} = 0`. -/
theorem hasFullAreaDensityAt_sublevel_lintegral_of_lt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b + c < a) (hbc2 : b + c < 2)
    (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasFullAreaDensityAt {y : ℂ |
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂μ) <
        ENNReal.ofReal δ} x :=
  hasFullAreaDensityAt_sublevel_of_tendsto _ x hδ (measurableSet_sublevel_lintegral μ a b c x δ)
    (tendsto_double_lintegral_areaAvgKernel_of_lt μ hb hc hbc hbc2 x)

/-- Companion to `hasFullAreaDensityAt_sublevel_lintegral` for `b = 0, a = 1, c = 1`,
assuming `μ ({x} ×ˢ Set.univ) = 0`. -/
theorem hasFullAreaDensityAt_sublevel_lintegral_one (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {x : ℂ} (hμ : μ ({x} ×ˢ univ) = 0) {δ : ℝ} (hδ : 0 < δ) :
    HasFullAreaDensityAt {y : ℂ |
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ) < ENNReal.ofReal δ} x := by
  have hm : MeasurableSet
      {y : ℂ | (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ) < ENNReal.ofReal δ} := by
    simpa using measurableSet_sublevel_lintegral μ 1 0 1 x δ
  exact hasFullAreaDensityAt_sublevel_of_tendsto _ x hδ hm
    (tendsto_double_lintegral_areaAvgKernelOne μ hμ)

/-! ### The six exceptional sublevel sets (Theorem 5) -/

/-- First sublevel set `{y : ℂ | ∫⁻ (z, w), |y - x| / |z - y| dμ < δ}`. -/
def exceptionalSublevel₁ (μ : Measure (ℂ × ℂ)) (x : ℂ) (δ : ℝ) : Set ℂ :=
  {y : ℂ | (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ) < ENNReal.ofReal δ}

/-- Second sublevel set `{y : ℂ | ∫⁻ (z, w), |y - x|^(1+α) / (|w - y|^α |z - y|) dμ < δ}`. -/
def exceptionalSublevel₂ (μ : Measure (ℂ × ℂ)) (x : ℂ) (α δ : ℝ) : Set ℂ :=
  {y : ℂ | (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ (1 + α) / (‖p.2 - y‖ₑ ^ α * ‖p.1 - y‖ₑ) ∂μ) <
    ENNReal.ofReal δ}

/-- Third sublevel set `{y : ℂ | ∫⁻ (z, w), |y - x| / (|w - y|^(1-α) |z - y|^α) dμ < δ}`. -/
def exceptionalSublevel₃ (μ : Measure (ℂ × ℂ)) (x : ℂ) (α δ : ℝ) : Set ℂ :=
  {y : ℂ | (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - α) * ‖p.1 - y‖ₑ ^ α) ∂μ) <
    ENNReal.ofReal δ}

/-- Fourth sublevel set `{y : ℂ | ∫⁻ (z, w), |y - x|^(1+α) / (|w - y| |z - y|^α) dμ < δ}`. -/
def exceptionalSublevel₄ (μ : Measure (ℂ × ℂ)) (x : ℂ) (α δ : ℝ) : Set ℂ :=
  {y : ℂ | (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ (1 + α) / (‖p.2 - y‖ₑ * ‖p.1 - y‖ₑ ^ α) ∂μ) <
    ENNReal.ofReal δ}

/-- Fifth sublevel set `{y : ℂ | ∫⁻ (z, w), |y - x|^(t+1) / (|w - y|^α |z - y|) dμ < δ}`. -/
def exceptionalSublevel₅ (μ : Measure (ℂ × ℂ)) (x : ℂ) (t : ℕ) (α δ : ℝ) : Set ℂ :=
  {y : ℂ | (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ₑ ^ α * ‖p.1 - y‖ₑ) ∂μ) <
    ENNReal.ofReal δ}

/-- Sixth sublevel set `{y : ℂ | ∫⁻ (z, w), |y - x|^(t+1) / (|w - y| |z - y|^α) dμ < δ}`. -/
def exceptionalSublevel₆ (μ : Measure (ℂ × ℂ)) (x : ℂ) (t : ℕ) (α δ : ℝ) : Set ℂ :=
  {y : ℂ | (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ₑ * ‖p.1 - y‖ₑ ^ α) ∂μ) <
    ENNReal.ofReal δ}

@[simp] theorem mem_exceptionalSublevel₁ {μ : Measure (ℂ × ℂ)} {x y : ℂ} {δ : ℝ} :
    y ∈ exceptionalSublevel₁ μ x δ ↔
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ) < ENNReal.ofReal δ := Iff.rfl

@[simp] theorem mem_exceptionalSublevel₂ {μ : Measure (ℂ × ℂ)} {x y : ℂ} {α δ : ℝ} :
    y ∈ exceptionalSublevel₂ μ x α δ ↔
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ (1 + α) / (‖p.2 - y‖ₑ ^ α * ‖p.1 - y‖ₑ) ∂μ) <
        ENNReal.ofReal δ := Iff.rfl

@[simp] theorem mem_exceptionalSublevel₃ {μ : Measure (ℂ × ℂ)} {x y : ℂ} {α δ : ℝ} :
    y ∈ exceptionalSublevel₃ μ x α δ ↔
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - α) * ‖p.1 - y‖ₑ ^ α) ∂μ) <
        ENNReal.ofReal δ := Iff.rfl

@[simp] theorem mem_exceptionalSublevel₄ {μ : Measure (ℂ × ℂ)} {x y : ℂ} {α δ : ℝ} :
    y ∈ exceptionalSublevel₄ μ x α δ ↔
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ (1 + α) / (‖p.2 - y‖ₑ * ‖p.1 - y‖ₑ ^ α) ∂μ) <
        ENNReal.ofReal δ := Iff.rfl

@[simp] theorem mem_exceptionalSublevel₅ {μ : Measure (ℂ × ℂ)} {x y : ℂ} {t : ℕ} {α δ : ℝ} :
    y ∈ exceptionalSublevel₅ μ x t α δ ↔
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ₑ ^ α * ‖p.1 - y‖ₑ) ∂μ) <
        ENNReal.ofReal δ := Iff.rfl

@[simp] theorem mem_exceptionalSublevel₆ {μ : Measure (ℂ × ℂ)} {x y : ℂ} {t : ℕ} {α δ : ℝ} :
    y ∈ exceptionalSublevel₆ μ x t α δ ↔
      (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ₑ * ‖p.1 - y‖ₑ ^ α) ∂μ) <
        ENNReal.ofReal δ := Iff.rfl

@[measurability] theorem measurableSet_exceptionalSublevel₁ (μ : Measure (ℂ × ℂ)) [SFinite μ]
    (x : ℂ) (δ : ℝ) : MeasurableSet (exceptionalSublevel₁ μ x δ) := by
  simpa [exceptionalSublevel₁] using measurableSet_sublevel_lintegral μ 1 0 1 x δ

@[measurability] theorem measurableSet_exceptionalSublevel₂ (μ : Measure (ℂ × ℂ)) [SFinite μ]
    (x : ℂ) (α δ : ℝ) : MeasurableSet (exceptionalSublevel₂ μ x α δ) := by
  simpa [exceptionalSublevel₂] using measurableSet_sublevel_lintegral μ (1 + α) α 1 x δ

@[measurability] theorem measurableSet_exceptionalSublevel₃ (μ : Measure (ℂ × ℂ)) [SFinite μ]
    (x : ℂ) (α δ : ℝ) : MeasurableSet (exceptionalSublevel₃ μ x α δ) := by
  simpa [exceptionalSublevel₃] using measurableSet_sublevel_lintegral μ 1 (1 - α) α x δ

@[measurability] theorem measurableSet_exceptionalSublevel₄ (μ : Measure (ℂ × ℂ)) [SFinite μ]
    (x : ℂ) (α δ : ℝ) : MeasurableSet (exceptionalSublevel₄ μ x α δ) := by
  simpa [exceptionalSublevel₄] using measurableSet_sublevel_lintegral μ (1 + α) 1 α x δ

@[measurability] theorem measurableSet_exceptionalSublevel₅ (μ : Measure (ℂ × ℂ)) [SFinite μ]
    (x : ℂ) (t : ℕ) (α δ : ℝ) : MeasurableSet (exceptionalSublevel₅ μ x t α δ) := by
  simpa [exceptionalSublevel₅] using measurableSet_sublevel_lintegral μ ((t : ℝ) + 1) α 1 x δ

@[measurability] theorem measurableSet_exceptionalSublevel₆ (μ : Measure (ℂ × ℂ)) [SFinite μ]
    (x : ℂ) (t : ℕ) (α δ : ℝ) : MeasurableSet (exceptionalSublevel₆ μ x t α δ) := by
  simpa [exceptionalSublevel₆] using measurableSet_sublevel_lintegral μ ((t : ℝ) + 1) 1 α x δ

/-- Full area density of `exceptionalSublevel₁` under `μ ({x} ×ˢ Set.univ) = 0`. -/
theorem exceptionalSublevel₁_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {x : ℂ} (hμ : μ ({x} ×ˢ univ) = 0) {δ : ℝ} (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSublevel₁ μ x δ) x :=
  hasFullAreaDensityAt_sublevel_lintegral_one μ hμ hδ

/-- Full area density of `exceptionalSublevel₂` under `μ {(x, x)} = 0` and `0 < α < 1`. -/
theorem exceptionalSublevel₂_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {x : ℂ} (hμ : μ {(x, x)} = 0) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSublevel₂ μ x α δ) x := by
  simpa [exceptionalSublevel₂] using hasFullAreaDensityAt_sublevel_lintegral μ (a := 1 + α)
    (b := α) (c := 1) hα0 one_pos (by linarith) (by linarith) hμ hδ

/-- Full area density of `exceptionalSublevel₃` under `μ {(x, x)} = 0` and `0 < α < 1`. -/
theorem exceptionalSublevel₃_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {x : ℂ} (hμ : μ {(x, x)} = 0) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSublevel₃ μ x α δ) x := by
  simpa [exceptionalSublevel₃] using hasFullAreaDensityAt_sublevel_lintegral μ (a := 1)
    (b := 1 - α) (c := α) (sub_pos.2 hα1) hα0 (by linarith) (by linarith) hμ hδ

/-- Full area density of `exceptionalSublevel₄` under `μ {(x, x)} = 0` and `0 < α < 1`. -/
theorem exceptionalSublevel₄_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {x : ℂ} (hμ : μ {(x, x)} = 0) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSublevel₄ μ x α δ) x := by
  simpa [exceptionalSublevel₄] using hasFullAreaDensityAt_sublevel_lintegral μ (a := 1 + α)
    (b := 1) (c := α) one_pos hα0 (by linarith) (by linarith) hμ hδ

/-- Full area density of `exceptionalSublevel₅` for `1 ≤ t`, `0 < α < 1`, and `0 < δ`. -/
theorem exceptionalSublevel₅_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    (x : ℂ) {t : ℕ} (ht : 1 ≤ t) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSublevel₅ μ x t α δ) x := by
  simpa [exceptionalSublevel₅] using hasFullAreaDensityAt_sublevel_lintegral_of_lt μ
    (a := (t : ℝ) + 1) (b := α) (c := 1) hα0.le one_pos
    (by linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]) (by linarith) x hδ

/-- Full area density of `exceptionalSublevel₆` for `1 ≤ t`, `0 < α < 1`, and `0 < δ`. -/
theorem exceptionalSublevel₆_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    (x : ℂ) {t : ℕ} (ht : 1 ≤ t) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSublevel₆ μ x t α δ) x := by
  simpa [exceptionalSublevel₆] using hasFullAreaDensityAt_sublevel_lintegral_of_lt μ
    (a := (t : ℝ) + 1) (b := 1) (c := α) zero_le_one hα0
    (by linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]) (by linarith) x hδ

/-- The union of the six exceptional sublevel sets. -/
def exceptionalSetUnion (μ : Measure (ℂ × ℂ)) (x : ℂ) (t : ℕ) (α δ : ℝ) : Set ℂ :=
  exceptionalSublevel₁ μ x δ ∪ exceptionalSublevel₂ μ x α δ ∪
    exceptionalSublevel₃ μ x α δ ∪ exceptionalSublevel₄ μ x α δ ∪
    exceptionalSublevel₅ μ x t α δ ∪ exceptionalSublevel₆ μ x t α δ

/-- The intersection of the six exceptional sublevel sets. -/
def exceptionalSetInter (μ : Measure (ℂ × ℂ)) (x : ℂ) (t : ℕ) (α δ : ℝ) : Set ℂ :=
  exceptionalSublevel₁ μ x δ ∩ exceptionalSublevel₂ μ x α δ ∩
    exceptionalSublevel₃ μ x α δ ∩ exceptionalSublevel₄ μ x α δ ∩
    exceptionalSublevel₅ μ x t α δ ∩ exceptionalSublevel₆ μ x t α δ

@[simp] theorem mem_exceptionalSetUnion {μ : Measure (ℂ × ℂ)} {x y : ℂ} {t : ℕ} {α δ : ℝ} :
    y ∈ exceptionalSetUnion μ x t α δ ↔
      y ∈ exceptionalSublevel₁ μ x δ ∨ y ∈ exceptionalSublevel₂ μ x α δ ∨
        y ∈ exceptionalSublevel₃ μ x α δ ∨ y ∈ exceptionalSublevel₄ μ x α δ ∨
        y ∈ exceptionalSublevel₅ μ x t α δ ∨ y ∈ exceptionalSublevel₆ μ x t α δ := by
  simp [exceptionalSetUnion, or_assoc]

@[simp] theorem mem_exceptionalSetInter {μ : Measure (ℂ × ℂ)} {x y : ℂ} {t : ℕ} {α δ : ℝ} :
    y ∈ exceptionalSetInter μ x t α δ ↔
      y ∈ exceptionalSublevel₁ μ x δ ∧ y ∈ exceptionalSublevel₂ μ x α δ ∧
        y ∈ exceptionalSublevel₃ μ x α δ ∧ y ∈ exceptionalSublevel₄ μ x α δ ∧
        y ∈ exceptionalSublevel₅ μ x t α δ ∧ y ∈ exceptionalSublevel₆ μ x t α δ := by
  simp [exceptionalSetInter, and_assoc]

/-- The union of the six exceptional sublevel sets has full area density at `x` for every
finite measure `μ` on `ℂ × ℂ`, `1 ≤ t`, `0 < α < 1`, and `0 < δ`. -/
theorem exceptionalSetUnion_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    (x : ℂ) {t : ℕ} (ht : 1 ≤ t) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSetUnion μ x t α δ) x :=
  (exceptionalSublevel₅_hasFullAreaDensityAt μ x ht hα0 hα1 hδ).mono
    (fun _ hy ↦ mem_exceptionalSetUnion.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy))))))

/-- The intersection of the six exceptional sublevel sets has full area density at `x` for any
finite measure `μ` on `ℂ × ℂ` satisfying `μ ({x} ×ˢ Set.univ) = 0`, `1 ≤ t`, `0 < α < 1`, and
`0 < δ`. -/
theorem exceptionalSetInter_hasFullAreaDensityAt (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {x : ℂ} (hμ : μ ({x} ×ˢ univ) = 0) {t : ℕ} (ht : 1 ≤ t) {α δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    HasFullAreaDensityAt (exceptionalSetInter μ x t α δ) x := by
  have hxx : μ {(x, x)} = 0 := measure_mono_null (singleton_subset_iff.2 (by simp)) hμ
  have hm₁ := (measurableSet_exceptionalSublevel₁ μ x δ).nullMeasurableSet (μ := volume)
  have hm₂ := (measurableSet_exceptionalSublevel₂ μ x α δ).nullMeasurableSet (μ := volume)
  have hm₃ := (measurableSet_exceptionalSublevel₃ μ x α δ).nullMeasurableSet (μ := volume)
  have hm₄ := (measurableSet_exceptionalSublevel₄ μ x α δ).nullMeasurableSet (μ := volume)
  have hm₅ := (measurableSet_exceptionalSublevel₅ μ x t α δ).nullMeasurableSet (μ := volume)
  exact ((((((exceptionalSublevel₁_hasFullAreaDensityAt μ hμ hδ).inter hm₁
    (exceptionalSublevel₂_hasFullAreaDensityAt μ hxx hα0 hα1 hδ)).inter (hm₁.inter hm₂)
    (exceptionalSublevel₃_hasFullAreaDensityAt μ hxx hα0 hα1 hδ)).inter
    ((hm₁.inter hm₂).inter hm₃) (exceptionalSublevel₄_hasFullAreaDensityAt μ hxx hα0 hα1 hδ)).inter
    (((hm₁.inter hm₂).inter hm₃).inter hm₄)
    (exceptionalSublevel₅_hasFullAreaDensityAt μ x ht hα0 hα1 hδ)).inter
    ((((hm₁.inter hm₂).inter hm₃).inter hm₄).inter hm₅)
    (exceptionalSublevel₆_hasFullAreaDensityAt μ x ht hα0 hα1 hδ))

end

end Papers.arxiv_2408_02522
