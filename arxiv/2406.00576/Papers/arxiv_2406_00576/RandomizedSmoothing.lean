module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Kerger, Marco Molinaro, Hongyi
   Jiang, Amitabh Basu, "A Universal Transfer Theorem for Convex Optimization Algorithms Using
   Inexact First-order Oracles", arXiv:2406.00576, https://arxiv.org/abs/2406.00576v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import Papers.arxiv_2406_00576.Defs

import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Randomized Ball Smoothing of Almost-Smooth Convex Functions (`arXiv:2406.00576v1`)

Localized randomized ball smoothing theory for convex functions uniformly close to an `α`-smooth
function, developed for Phillip Kerger, Marco Molinaro, Hongyi Jiang, and Amitabh Basu,
*A Universal Transfer Theorem for Convex Optimization Algorithms Using Inexact First-order Oracles*
(`arXiv:2406.00576v1`), formalized under standard Lean axioms.

## Main declarations

- **Local agreement and Lipschitz convex extension of ball smoothing**:
  `ballSmoothedFun_eq_of_eqOn_closedBall`, `ballSmoothedFun_eventuallyEq_of_eqOn_closedBall`,
  `differentiableAt_ballSmoothedFun_iff_of_eqOn_closedBall`,
  `fderiv_ballSmoothedFun_eq_of_eqOn_closedBall`,
  `gradient_ballSmoothedFun_eq_of_eqOn_closedBall`,
  `isMLipschitzOn_closedBall_of_convexOn_abs_le`,
  `exists_isMLipschitz_convexOn_extension_closedBall`,
  `exists_lipschitz_convex_extension_of_approx_continuousOn`.
- **Subgradient and smoothed-gradient closeness to `∇f`**: `lemma_gradFG_subgrad_general`,
  `lemma_gradFG_hilbertSubdiff_general`, `lemma_gradFG_subgrad`, `lemma_gradFG_hilbertSubdiff`,
  `lemma_gradFG_smoothed_general`, `lemma_gradFG_smoothed`.
- **Maximal coupling and total-variation overlap of shifted Euclidean balls**:
  `lemma_totalVarBall`, `exists_coupling_uniformBallMeasure`.
- **Improved smoothness and uniform approximation of ball smoothing**:
  `lemma_smoothing_general`, `lemma_smoothing_onBall`, `lemma_smoothing`.

## Source correspondence

Read against `arXiv:2406.00576v1`:
- `main.tex` & `smooth_ext_app.tex`:
  - `\label{lemma:gradFG}`: `lemma_gradFG_subgrad`, `lemma_gradFG_hilbertSubdiff`,
    `lemma_gradFG_smoothed`, `lemma_gradFG_subgrad_general`, `lemma_gradFG_smoothed_general`.
  - `\label{lemma:totalVarBall}`: `lemma_totalVarBall`, `exists_coupling_uniformBallMeasure`.
  - `\label{lemma:smoothing}`: `lemma_smoothing`, `lemma_smoothing_onBall`,
    `lemma_smoothing_general`.
  - Ball-local invariance of `(F_t)_r` and `∇(F_t)_r` used in `\label{lemma:smoothFt}`:
    `ballSmoothedFun_eq_of_eqOn_closedBall`, `gradient_ballSmoothedFun_eq_of_eqOn_closedBall`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2406_00576

local notation "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. Local Agreement, Local Lipschitzness, and Convex Extension for Ball Smoothing -/

section LocalAgreementAndExtension

/-- If `h₁` and `h₂` agree on `closedBall x r` (`0 ≤ r`), then their radius-`r` ball smoothings
agree at `x`. -/
theorem ballSmoothedFun_eq_of_eqOn_closedBall {d : ℕ} {h₁ h₂ : Euc d → ℝ} {x : Euc d} {r : ℝ}
    (hr : 0 ≤ r) (hagree : ∀ z ∈ Metric.closedBall x r, h₁ z = h₂ z) :
    NonsmoothOptimization.ballSmoothedFun r h₁ x =
      NonsmoothOptimization.ballSmoothedFun r h₂ x := by
  rw [NonsmoothOptimization.ballSmoothedFun_def, NonsmoothOptimization.ballSmoothedFun_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : Euc d) 1] with u hu
  refine hagree (x + r • u) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  exact (mul_le_mul_of_nonneg_left hu1 hr).trans_eq (mul_one r)

/-- If `h₁` and `h₂` agree on `closedBall x R₀` with `0 ≤ r < R₀`, then their radius-`r` ball
smoothings agree in a neighborhood of `x`. -/
theorem ballSmoothedFun_eventuallyEq_of_eqOn_closedBall {d : ℕ} {h₁ h₂ : Euc d → ℝ}
    {x : Euc d} {r R₀ : ℝ} (hr : 0 ≤ r) (hrR : r < R₀)
    (hagree : ∀ z ∈ Metric.closedBall x R₀, h₁ z = h₂ z) :
    NonsmoothOptimization.ballSmoothedFun r h₁ =ᶠ[𝓝 x]
      NonsmoothOptimization.ballSmoothedFun r h₂ := by
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hrR)] with z hz
  refine ballSmoothedFun_eq_of_eqOn_closedBall hr fun w hw ↦ hagree w ?_
  rw [Metric.mem_closedBall] at hw ⊢
  rw [Metric.mem_ball] at hz
  linarith [dist_triangle w z x]

/-- Differentiability at `x` of `ballSmoothedFun r h` depends only on the values of `h` on any
strictly larger closed ball `closedBall x R₀` (`0 ≤ r < R₀`). -/
theorem differentiableAt_ballSmoothedFun_iff_of_eqOn_closedBall {d : ℕ} {h₁ h₂ : Euc d → ℝ}
    {x : Euc d} {r R₀ : ℝ} (hr : 0 ≤ r) (hrR : r < R₀)
    (hagree : ∀ z ∈ Metric.closedBall x R₀, h₁ z = h₂ z) :
    DifferentiableAt ℝ (NonsmoothOptimization.ballSmoothedFun r h₁) x ↔
      DifferentiableAt ℝ (NonsmoothOptimization.ballSmoothedFun r h₂) x :=
  (ballSmoothedFun_eventuallyEq_of_eqOn_closedBall hr hrR hagree).differentiableAt_iff

/-- The Fréchet derivative at `x` of `ballSmoothedFun r h` depends only on the values of `h` on
any strictly larger closed ball `closedBall x R₀` (`0 ≤ r < R₀`). -/
theorem fderiv_ballSmoothedFun_eq_of_eqOn_closedBall {d : ℕ} {h₁ h₂ : Euc d → ℝ}
    {x : Euc d} {r R₀ : ℝ} (hr : 0 ≤ r) (hrR : r < R₀)
    (hagree : ∀ z ∈ Metric.closedBall x R₀, h₁ z = h₂ z) :
    fderiv ℝ (NonsmoothOptimization.ballSmoothedFun r h₁) x =
      fderiv ℝ (NonsmoothOptimization.ballSmoothedFun r h₂) x :=
  (ballSmoothedFun_eventuallyEq_of_eqOn_closedBall hr hrR hagree).fderiv_eq

/-- The gradient at `x` of `ballSmoothedFun r h` depends only on the values of `h` on any strictly
larger closed ball `closedBall x R₀` (`0 ≤ r < R₀`). -/
theorem gradient_ballSmoothedFun_eq_of_eqOn_closedBall {d : ℕ} {h₁ h₂ : Euc d → ℝ}
    {x : Euc d} {r R₀ : ℝ} (hr : 0 ≤ r) (hrR : r < R₀)
    (hagree : ∀ z ∈ Metric.closedBall x R₀, h₁ z = h₂ z) :
    gradient (NonsmoothOptimization.ballSmoothedFun r h₁) x =
      gradient (NonsmoothOptimization.ballSmoothedFun r h₂) x := by
  change (InnerProductSpace.toDual ℝ (Euc d)).symm _ = (InnerProductSpace.toDual ℝ (Euc d)).symm _
  rw [fderiv_ballSmoothedFun_eq_of_eqOn_closedBall hr hrR hagree]

private lemma sub_le_of_convexOn_abs_le {d : ℕ} {h : Euc d → ℝ} {R_mid R_outer B : ℝ}
    (hR : R_mid < R_outer) (hconv : ConvexOn ℝ (Metric.closedBall 0 R_outer) h)
    (hbdd : ∀ z ∈ Metric.closedBall 0 R_outer, |h z| ≤ B)
    {x y : Euc d} (hx : x ∈ Metric.closedBall 0 R_mid) (hy : y ∈ Metric.closedBall 0 R_mid)
    (hB : 0 ≤ B) :
    h y - h x ≤ (2 * B / (R_outer - R_mid)) * ‖y - x‖ := by
  set δ : ℝ := R_outer - R_mid
  have hδ : 0 < δ := sub_pos.mpr hR
  rcases eq_or_ne y x with rfl | hne
  · simp
  set s : ℝ := ‖y - x‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let w : Euc d := y + (δ / s) • (y - x)
  have hw : w ∈ Metric.closedBall (0 : Euc d) R_outer := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
    calc ‖y + (δ / s) • (y - x)‖
        ≤ ‖y‖ + ‖(δ / s) • (y - x)‖ := norm_add_le _ _
      _ = ‖y‖ + δ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hs.le), div_mul_cancel₀ δ hs.ne']
      _ ≤ R_mid + (R_outer - R_mid) := by linarith
      _ = R_outer := by ring
  have hx_outer : x ∈ Metric.closedBall (0 : Euc d) R_outer :=
    Metric.closedBall_subset_closedBall hR.le hx
  set a : ℝ := δ / (s + δ)
  set b : ℝ := s / (s + δ)
  have ha : 0 ≤ a := div_nonneg hδ.le (by positivity)
  have hb : 0 ≤ b := div_nonneg hs.le (by positivity)
  have hab : a + b = 1 := by
    dsimp only [a, b]; rw [← add_div, add_comm δ s, div_self (by positivity)]
  have hcomb : a • x + b • w = y := by
    have hmul : b * (δ / s) = a := by
      dsimp only [a, b]; field_simp [hs.ne', (show s + δ ≠ 0 by positivity)]
    calc a • x + b • (y + (δ / s) • (y - x))
        = a • x + b • y + (b * (δ / s)) • (y - x) := by rw [smul_add, smul_smul, add_assoc]
      _ = a • x + b • y + a • (y - x) := by rw [hmul]
      _ = (a + b) • y := by module
      _ = y := by rw [hab, one_smul]
  have hc := hconv.2 hx_outer hw ha hb hab
  rw [hcomb] at hc
  simp only [smul_eq_mul] at hc
  have h1 : h y - h x ≤ b * (h w - h x) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq] at hc; linarith
  have hwx : h w - h x ≤ 2 * B := by
    linarith [(abs_le.mp (hbdd w hw)).2, (abs_le.mp (hbdd x hx_outer)).1]
  have hb_le : b ≤ s / δ := by
    dsimp only [b]
    exact div_le_div_of_nonneg_left hs.le hδ (by linarith)
  calc h y - h x ≤ b * (h w - h x) := h1
    _ ≤ b * (2 * B) := mul_le_mul_of_nonneg_left hwx hb
    _ ≤ (s / δ) * (2 * B) := mul_le_mul_of_nonneg_right hb_le (by positivity)
    _ = (2 * B / δ) * s := by ring

/-- Any function `h` convex and bounded in absolute value by `B` on `closedBall 0 R_outer` is
`(2 * B / (R_outer - R_mid))`-Lipschitz on every strictly smaller concentric closed ball
`closedBall 0 R_mid` (`0 ≤ R_mid < R_outer`). -/
theorem isMLipschitzOn_closedBall_of_convexOn_abs_le {d : ℕ} {h : Euc d → ℝ}
    {R_mid R_outer B : ℝ} (hR_mid : 0 ≤ R_mid) (hR : R_mid < R_outer)
    (hconv : ConvexOn ℝ (Metric.closedBall 0 R_outer) h)
    (hbdd : ∀ z ∈ Metric.closedBall 0 R_outer, |h z| ≤ B) :
    IsMLipschitzOn (Metric.closedBall 0 R_mid) (2 * B / (R_outer - R_mid)) h := by
  have h0_mem : (0 : Euc d) ∈ Metric.closedBall 0 R_outer :=
    Metric.mem_closedBall_self (hR_mid.trans hR.le)
  have hB : 0 ≤ B := (abs_nonneg (h 0)).trans (hbdd 0 h0_mem)
  intro x hx y hy
  rw [abs_le]
  refine ⟨?_, sub_le_of_convexOn_abs_le hR hconv hbdd hy hx hB⟩
  have hxy := sub_le_of_convexOn_abs_le hR hconv hbdd hx hy hB
  rw [norm_sub_rev] at hxy
  linarith

/-- Infimal-convolution McShane-type extension: any convex `L`-Lipschitz function on
`closedBall 0 R_mid` (`0 ≤ R_mid`, `0 ≤ L`) extends to a globally convex, globally `L`-Lipschitz
function on `EuclideanSpace ℝ (Fin d)` agreeing with `h` on `closedBall 0 R_mid`. -/
theorem exists_isMLipschitz_convexOn_extension_closedBall {d : ℕ} {h : Euc d → ℝ}
    {R_mid L : ℝ} (hR_mid : 0 ≤ R_mid) (hL : 0 ≤ L)
    (hconv : ConvexOn ℝ (Metric.closedBall 0 R_mid) h)
    (hlip : IsMLipschitzOn (Metric.closedBall 0 R_mid) L h) :
    ∃ hExt : Euc d → ℝ, ConvexOn ℝ Set.univ hExt ∧ IsMLipschitz L hExt ∧
      ∀ z ∈ Metric.closedBall 0 R_mid, hExt z = h z := by
  set K : Set (Euc d) := Metric.closedBall 0 R_mid
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR_mid⟩
  have hK_comp : IsCompact K := isCompact_closedBall 0 R_mid
  have h_lipOn : LipschitzOnWith (Real.toNNReal L) h K := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
    exact hlip x hx y hy
  have h_contOn : ContinuousOn h K := h_lipOn.continuousOn
  let φ : Euc d → Euc d → ℝ := fun y z ↦ h z + L * ‖y - z‖
  let hExt : Euc d → ℝ := fun y ↦ sInf (φ y '' K)
  have hφ_cont (y : Euc d) : ContinuousOn (φ y) K :=
    h_contOn.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id).norm)
  have hatt (y : Euc d) : ∃ z₀ ∈ K, IsMinOn (φ y) K z₀ ∧ hExt y = φ y z₀ := by
    obtain ⟨z₀, hz₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne (hφ_cont y)
    exact ⟨z₀, hz₀, hmin, optVal_eq_of_isMinOn hz₀ hmin⟩
  have hle_apply (y : Euc d) {z : Euc d} (hz : z ∈ K) : hExt y ≤ φ y z := by
    obtain ⟨_, _, hmin, heq⟩ := hatt y
    exact heq ▸ hmin hz
  refine ⟨hExt, ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩, fun y₁ y₂ ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [smul_eq_mul]
    obtain ⟨z₁, hz₁, -, heq₁⟩ := hatt y₁
    obtain ⟨z₂, hz₂, -, heq₂⟩ := hatt y₂
    have hz : a • z₁ + b • z₂ ∈ K := (convex_closedBall 0 R_mid) hz₁ hz₂ ha hb hab
    have hhz : h (a • z₁ + b • z₂) ≤ a * h z₁ + b * h z₂ := by
      simpa only [smul_eq_mul] using hconv.2 hz₁ hz₂ ha hb hab
    have hnorm : ‖(a • y₁ + b • y₂) - (a • z₁ + b • z₂)‖ ≤ a * ‖y₁ - z₁‖ + b * ‖y₂ - z₂‖ := by
      rw [show (a • y₁ + b • y₂) - (a • z₁ + b • z₂) = a • (y₁ - z₁) + b • (y₂ - z₂) by module]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    calc hExt (a • y₁ + b • y₂)
        ≤ φ (a • y₁ + b • y₂) (a • z₁ + b • z₂) := hle_apply _ hz
      _ = h (a • z₁ + b • z₂) + L * ‖(a • y₁ + b • y₂) - (a • z₁ + b • z₂)‖ := rfl
      _ ≤ (a * h z₁ + b * h z₂) + L * (a * ‖y₁ - z₁‖ + b * ‖y₂ - z₂‖) :=
          add_le_add hhz (mul_le_mul_of_nonneg_left hnorm hL)
      _ = a * φ y₁ z₁ + b * φ y₂ z₂ := by ring
      _ = a * hExt y₁ + b * hExt y₂ := by rw [← heq₁, ← heq₂]
  · rw [abs_le]
    constructor
    · obtain ⟨z₁, hz₁, -, heq₁⟩ := hatt y₁
      have htri : ‖y₂ - z₁‖ ≤ ‖y₁ - z₁‖ + ‖y₁ - y₂‖ := by
        simpa only [sub_add_sub_cancel', norm_sub_rev y₂ y₁] using norm_add_le (y₁ - z₁) (y₂ - y₁)
      have h2 := hle_apply y₂ hz₁
      dsimp only [φ] at heq₁ h2
      linarith [mul_le_mul_of_nonneg_left htri hL]
    · obtain ⟨z₂, hz₂, -, heq₂⟩ := hatt y₂
      have htri : ‖y₁ - z₂‖ ≤ ‖y₁ - y₂‖ + ‖y₂ - z₂‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y₁ - y₂) (y₂ - z₂)
      have h1 := hle_apply y₁ hz₂
      dsimp only [φ] at heq₂ h1
      linarith [mul_le_mul_of_nonneg_left htri hL]
  · obtain ⟨z₀, hz₀, -, heq⟩ := hatt y
    apply le_antisymm
    · simpa [φ] using hle_apply y hy
    · rw [heq]; dsimp only [φ]
      linarith [(abs_le.mp (hlip y hy z₀ hz₀)).2]

/-- Any function `h` convex on `closedBall 0 R_outer` and uniformly `ε`-close on
`closedBall 0 R_outer` to a continuous function `f` is Lipschitz on `closedBall 0 R_mid`
(`0 ≤ R_mid < R_outer`) and agrees on `closedBall 0 R_mid` with a globally Lipschitz convex
function `hExt`. -/
theorem exists_lipschitz_convex_extension_of_approx_continuousOn {d : ℕ} {h f : Euc d → ℝ}
    {R_mid R_outer ε : ℝ} (hR_mid : 0 ≤ R_mid) (hR : R_mid < R_outer)
    (hconv : ConvexOn ℝ (Metric.closedBall 0 R_outer) h)
    (hf_cont : ContinuousOn f (Metric.closedBall 0 R_outer))
    (hclose : ∀ z ∈ Metric.closedBall 0 R_outer, |h z - f z| ≤ ε) :
    ∃ (L : ℝ) (hExt : Euc d → ℝ), 0 ≤ L ∧ IsMLipschitzOn (Metric.closedBall 0 R_mid) L h ∧
      ConvexOn ℝ Set.univ hExt ∧ IsMLipschitz L hExt ∧
      ∀ z ∈ Metric.closedBall 0 R_mid, hExt z = h z := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Euc d) R_outer).exists_bound_of_continuousOn hf_cont
  set B : ℝ := max (C + |ε|) 0
  have hbdd : ∀ z ∈ Metric.closedBall (0 : Euc d) R_outer, |h z| ≤ B := fun z hz ↦ by
    have hf_le : |f z| ≤ C := by simpa [Real.norm_eq_abs] using hC z hz
    have hdiff : |h z - f z| ≤ |ε| := (hclose z hz).trans (le_abs_self ε)
    have htri : |h z| ≤ |f z| + |h z - f z| := by
      simpa only [add_sub_cancel] using abs_add_le (f z) (h z - f z)
    exact (htri.trans (add_le_add hf_le hdiff)).trans (le_max_left _ 0)
  set L : ℝ := 2 * B / (R_outer - R_mid)
  have hL : 0 ≤ L := div_nonneg (mul_nonneg zero_le_two (le_max_right _ 0)) (sub_pos.mpr hR).le
  have hlipOn : IsMLipschitzOn (Metric.closedBall 0 R_mid) L h :=
    isMLipschitzOn_closedBall_of_convexOn_abs_le hR_mid hR hconv hbdd
  have hconv_mid : ConvexOn ℝ (Metric.closedBall 0 R_mid) h :=
    hconv.subset (Metric.closedBall_subset_closedBall hR.le) (convex_closedBall 0 R_mid)
  obtain ⟨hExt, hExt_conv, hExt_lip, hExt_eq⟩ :=
    exists_isMLipschitz_convexOn_extension_closedBall hR_mid hL hconv_mid hlipOn
  exact ⟨L, hExt, hL, hlipOn, hExt_conv, hExt_lip, hExt_eq⟩

private lemma gradient_mem_subdiffOn {d : ℕ} {s : Set (Euc d)} {u : Euc d → ℝ} {x : Euc d}
    (hu : ConvexOn ℝ s u) (hx : x ∈ s) (hd : DifferentiableAt ℝ u x) :
    gradient u x ∈ Optimization.subdiffOn s u x := by
  rw [Optimization.mem_subdiffOn_iff hx]
  intro y hy
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hderiv : HasDerivAt (fun t : ℝ ↦ u (x + t • (y - x))) ⟪gradient u x, y - x⟫_ℝ 0 := by
    have hf : HasFDerivAt u (InnerProductSpace.toDual ℝ (Euc d) (gradient u x))
        (x + (0 : ℝ) • (y - x)) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (u (x + t • (y - x)) - u x)) (𝓝[>] 0)
      (𝓝 ⟪gradient u x, y - x⟫_ℝ) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (u (x + t • (y - x)) - u x) ≤ u y - u x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hu.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hc
    simp only [smul_eq_mul] at hc
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  linarith [le_of_tendsto htend hle]

private lemma measurable_gradient_euc {d : ℕ} (g : Euc d → ℝ) :
    Measurable (gradient g) := by
  borelize (Euc d →L[ℝ] ℝ)
  let Φ : (Euc d →L[ℝ] ℝ) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toLinearIsometry.toContinuousLinearMap
  change Measurable (fun z ↦ Φ (fderiv ℝ g z))
  exact Φ.continuous.measurable.comp (measurable_fderiv ℝ g)

private lemma norm_gradient_le_of_lipschitzWith {d : ℕ} {g : Euc d → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (z : Euc d) :
    ‖gradient g z‖ ≤ (K : ℝ) := by
  change ‖(InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ g z)‖ ≤ (K : ℝ)
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hg

private lemma integrable_gradient_uniformBallMeasure {d : ℕ} {g : Euc d → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x : Euc d) (r : ℝ) :
    Integrable (gradient g) (uniformBallMeasure x r) :=
  Integrable.of_bound (measurable_gradient_euc g).aestronglyMeasurable (K : ℝ)
    (Eventually.of_forall (norm_gradient_le_of_lipschitzWith hg))

private lemma gradient_ballSmoothedFun_eq_integral_uniformBallMeasure {d : ℕ} {g : Euc d → ℝ}
    {K : ℝ≥0} (hg : LipschitzWith K g) {r : ℝ} (hr : 0 < r) (x : Euc d) :
    gradient (NonsmoothOptimization.ballSmoothedFun r g) x =
      ∫ z, gradient g z ∂uniformBallMeasure x r := by
  borelize (Euc d →L[ℝ] ℝ)
  let Φ : (Euc d →L[ℝ] ℝ) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toLinearIsometry.toContinuousLinearMap
  have hveq : NonsmoothOptimization.ballSmoothedFun r g =
      NonsmoothOptimization.vecBallSmooth r g :=
    funext fun z ↦ (NonsmoothOptimization.vecBallSmooth_eq_ballSmoothedFun r g z).symm
  have hfderiv := NonsmoothOptimization.fderiv_vecBallSmooth_eq_integral_fderiv hg hr x
  have hint := NonsmoothOptimization.integrable_fderiv_comp_ball_shift hg r x
  have h1 : gradient (NonsmoothOptimization.ballSmoothedFun r g) x =
      ∫ u, gradient g (x + r • u) ∂uniformBallMeasure (0 : Euc d) 1 := by
    rw [hveq]
    change Φ (fderiv ℝ (NonsmoothOptimization.vecBallSmooth r g) x) =
      ∫ u, Φ (fderiv ℝ g (x + r • u)) ∂uniformBallMeasure (0 : Euc d) 1
    rw [hfderiv]
    exact (Φ.integral_comp_comm hint).symm
  have hmeas_shift : Measurable (fun u : Euc d ↦ x + r • u) := by fun_prop
  have hmap_eq := uniformBallMeasure_eq_map_unitBall x hr.le
  have hint_grad := integrable_gradient_uniformBallMeasure hg x r
  rw [h1]
  symm
  rw [hmap_eq]
  exact integral_map hmeas_shift.aemeasurable (hmap_eq ▸ hint_grad.aestronglyMeasurable)

end LocalAgreementAndExtension

/-! ### 2. Subgradient and Smoothed-Gradient Closeness (`lemma:gradFG`) -/

section GradFG

/-- Parameterized subgradient-to-gradient closeness: if `f` is `α`-smooth on `closedBall 0 R_out`
(`0 < α`), `|h z - f z| ≤ ε` on `closedBall 0 R_out` (`0 ≤ ε`), and `R_in < R_out` with
`R_in + 2 * √(ε / α) ≤ R_out`, then at every `x ∈ closedBall 0 R_in` every subgradient
`g ∈ subdiffOn (closedBall 0 R_out) h x` satisfies `‖g - gradient f x‖ ≤ 2 * √(α * ε)`. -/
theorem lemma_gradFG_subgrad_general {d : ℕ} {h f : Euc d → ℝ} {R_in R_out α ε : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hR_lt : R_in < R_out)
    (hR_out : R_in + 2 * Real.sqrt (ε / α) ≤ R_out)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 R_out) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 R_out, |h z - f z| ≤ ε)
    {x g : Euc d} (hx : x ∈ Metric.closedBall 0 R_in)
    (hg : g ∈ Optimization.subdiffOn (Metric.closedBall 0 R_out) h x) :
    ‖g - gradient f x‖ ≤ 2 * Real.sqrt (α * ε) := by
  have hx_out : x ∈ Metric.closedBall (0 : Euc d) R_out :=
    Metric.closedBall_subset_closedBall hR_lt.le hx
  rcases eq_or_ne g (gradient f x) with rfl | hne
  · rw [sub_self, norm_zero]; positivity
  set Δ : Euc d := g - gradient f x
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rcases hε.eq_or_lt with rfl | hε_pos
  · exfalso
    have hhf : ∀ z ∈ Metric.closedBall (0 : Euc d) R_out, h z = f z := fun z hz ↦ by
      linarith [abs_nonneg (h z - f z), (abs_le.mp (hclose z hz)).1, (abs_le.mp (hclose z hz)).2]
    have hnhds : Metric.closedBall (0 : Euc d) R_out ∈ 𝓝 x := by
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x (sub_pos.mpr hR_lt)) fun z hz ↦ ?_
      rw [Metric.mem_closedBall] at hx ⊢
      rw [Metric.mem_ball] at hz
      linarith [dist_triangle z x 0]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add x
    have hf_deriv : HasDerivAt (fun t : ℝ ↦ f (x + t • Δ)) ⟪gradient f x, Δ⟫_ℝ 0 := by
      have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ (Euc d) (gradient f x))
          (x + (0 : ℝ) • Δ) := by
        simpa using hasGradientAt_iff_hasFDerivAt.mp (hf_smooth.1 x hx_out).hasGradientAt
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • Δ) - f x)) (𝓝[>] 0)
        (𝓝 ⟪gradient f x, Δ⟫_ℝ) := by
      simpa [slope_def_field, div_eq_inv_mul] using hf_deriv.tendsto_slope_zero_right
    have hmem_t : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • Δ ∈ Metric.closedBall (0 : Euc d) R_out := by
      have hc : Continuous (fun t : ℝ ↦ x + t • Δ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (hc.tendsto' 0 x (by simp)).eventually hnhds |>.filter_mono nhdsWithin_le_nhds
    have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪g, Δ⟫_ℝ ≤ t⁻¹ * (f (x + t • Δ) - f x) := by
      filter_upwards [self_mem_nhdsWithin, hmem_t] with t (ht : 0 < t) hzt
      have hsub := (Optimization.mem_subdiffOn_iff hx_out).mp hg (x + t • Δ) hzt
      rw [hhf x hx_out, hhf (x + t • Δ) hzt, add_sub_cancel_left, real_inner_smul_right] at hsub
      exact (le_inv_mul_iff₀ ht).mpr (by linarith)
    have hle : ⟪g, Δ⟫_ℝ ≤ ⟪gradient f x, Δ⟫_ℝ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend hlow
    have hsq : ‖Δ‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, show Δ = g - gradient f x from rfl, inner_sub_left]
      linarith
    nlinarith [sq_pos_of_pos hΔ_pos]
  · set step : ℝ := 2 * Real.sqrt (ε / α)
    have hstep_pos : 0 < step := mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos hε_pos hα))
    let u : Euc d := ‖Δ‖⁻¹ • Δ
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔ_pos.le), inv_mul_cancel₀ hΔ_pos.ne']
    let y : Euc d := x + step • u
    have hy_sub : y - x = step • u := add_sub_cancel_left x _
    have hy_norm : ‖y - x‖ = step := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg hstep_pos.le, hu_norm, mul_one]
    have hy_mem : y ∈ Metric.closedBall (0 : Euc d) R_out := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      calc ‖x + step • u‖ ≤ ‖x‖ + ‖step • u‖ := norm_add_le _ _
        _ = ‖x‖ + step := by
            rw [norm_smul, Real.norm_of_nonneg hstep_pos.le, hu_norm, mul_one]
        _ ≤ R_in + 2 * Real.sqrt (ε / α) := by linarith
        _ ≤ R_out := hR_out
    have hf_ub := apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn (convex_closedBall 0 R_out)
      hf_smooth hx_out hy_mem
    have hh_sub := (Optimization.mem_subdiffOn_iff hx_out).mp hg y hy_mem
    have hclose_x := (abs_le.mp (hclose x hx_out)).1
    have hclose_y := (abs_le.mp (hclose y hy_mem)).2
    have hinner : ⟪Δ, y - x⟫_ℝ = step * ‖Δ‖ := by
      rw [hy_sub]; dsimp only [u]
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hΔ_pos.ne']
    have hquad : (α / 2) * ‖y - x‖ ^ 2 = 2 * ε := by
      rw [hy_norm]; dsimp only [step]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hε_pos.le hα.le)]
      field_simp [hα.ne']
    have hineq : step * ‖Δ‖ ≤ 4 * ε := by
      have h1 : ⟪Δ, y - x⟫_ℝ = ⟪g, y - x⟫_ℝ - ⟪gradient f x, y - x⟫_ℝ := inner_sub_left _ _ _
      linarith
    have hprod : step * (2 * Real.sqrt (α * ε)) = 4 * ε := by
      dsimp only [step]
      calc 2 * Real.sqrt (ε / α) * (2 * Real.sqrt (α * ε))
          = 4 * (Real.sqrt (ε / α) * Real.sqrt (α * ε)) := by ring
        _ = 4 * Real.sqrt ((ε / α) * (α * ε)) := by
            rw [← Real.sqrt_mul (div_nonneg hε_pos.le hα.le)]
        _ = 4 * Real.sqrt (ε ^ 2) := by
            congr 2; field_simp [hα.ne']
        _ = 4 * ε := by rw [Real.sqrt_sq hε_pos.le]
    exact le_of_mul_le_mul_left (hineq.trans_eq hprod.symm) hstep_pos

/-- Parameterized global-subgradient closeness: under the hypotheses of
`lemma_gradFG_subgrad_general`, every `g ∈ hilbertSubdiff h x` satisfies
`‖g - gradient f x‖ ≤ 2 * √(α * ε)`. -/
theorem lemma_gradFG_hilbertSubdiff_general {d : ℕ} {h f : Euc d → ℝ} {R_in R_out α ε : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hR_lt : R_in < R_out)
    (hR_out : R_in + 2 * Real.sqrt (ε / α) ≤ R_out)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 R_out) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 R_out, |h z - f z| ≤ ε)
    {x g : Euc d} (hx : x ∈ Metric.closedBall 0 R_in)
    (hg : g ∈ Optimization.hilbertSubdiff h x) :
    ‖g - gradient f x‖ ≤ 2 * Real.sqrt (α * ε) :=
  lemma_gradFG_subgrad_general hα hε hR_lt hR_out hf_smooth hclose hx
    (Optimization.hilbertSubdiff_subset_subdiffOn
      (Metric.closedBall_subset_closedBall hR_lt.le hx) hg)

private lemma two_mul_add_two_sqrt_div_le_four_mul {R α ε : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hεR : ε ≤ α * R ^ 2) :
    2 * R + 2 * Real.sqrt (ε / α) ≤ 4 * R := by
  have hdiv : ε / α ≤ R ^ 2 := (div_le_iff₀ hα).mpr (by linarith)
  have hsqrt : Real.sqrt (ε / α) ≤ R :=
    (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hR.le)
  linarith

/-- Subgradient closeness on `closedBall 0 (2 * R)` when `f` is `α`-smooth and `|h - f| ≤ ε` on
`closedBall 0 (4 * R)` with `0 ≤ ε ≤ α * R ^ 2`: every constrained subgradient
`g ∈ subdiffOn (closedBall 0 (4 * R)) h x` satisfies `‖g - gradient f x‖ ≤ 2 * √(α * ε)`. -/
theorem lemma_gradFG_subgrad {d : ℕ} {h f : Euc d → ℝ} {R α ε : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hε : 0 ≤ ε) (hεR : ε ≤ α * R ^ 2)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 (4 * R)) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 (4 * R), |h z - f z| ≤ ε)
    {x g : Euc d} (hx : x ∈ Metric.closedBall 0 (2 * R))
    (hg : g ∈ Optimization.subdiffOn (Metric.closedBall 0 (4 * R)) h x) :
    ‖g - gradient f x‖ ≤ 2 * Real.sqrt (α * ε) :=
  lemma_gradFG_subgrad_general hα hε (by linarith)
    (two_mul_add_two_sqrt_div_le_four_mul hR hα hεR) hf_smooth hclose hx hg

/-- Global Hilbert-subgradient closeness on `closedBall 0 (2 * R)` when `f` is `α`-smooth on
`closedBall 0 (4 * R)` and `|h - f| ≤ ε` on `closedBall 0 (4 * R)` (`0 ≤ ε ≤ α * R ^ 2`). -/
theorem lemma_gradFG_hilbertSubdiff {d : ℕ} {h f : Euc d → ℝ} {R α ε : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hε : 0 ≤ ε) (hεR : ε ≤ α * R ^ 2)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 (4 * R)) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 (4 * R), |h z - f z| ≤ ε)
    {x g : Euc d} (hx : x ∈ Metric.closedBall 0 (2 * R))
    (hg : g ∈ Optimization.hilbertSubdiff h x) :
    ‖g - gradient f x‖ ≤ 2 * Real.sqrt (α * ε) :=
  lemma_gradFG_hilbertSubdiff_general hα hε (by linarith)
    (two_mul_add_two_sqrt_div_le_four_mul hR hα hεR) hf_smooth hclose hx hg

private lemma continuousOn_of_isAlphaSmoothOn {d : ℕ} {s : Set (Euc d)} {α : ℝ} {f : Euc d → ℝ}
    (hf : IsAlphaSmoothOn s α f) : ContinuousOn f s :=
  fun x hx ↦ (hf.1 x hx).continuousAt.continuousWithinAt

private lemma ae_gradient_ext_sub_gradient_le {d : ℕ} {h hExt f : Euc d → ℝ}
    {R_grad R_mid R_outer α ε : ℝ} {K : ℝ≥0}
    (hα : 0 < α) (hε : 0 ≤ ε) (hR_grad_mid : R_grad < R_mid) (hR_mid_out : R_mid < R_outer)
    (hR_out : R_grad + 2 * Real.sqrt (ε / α) ≤ R_outer)
    (hh_conv : ConvexOn ℝ (Metric.closedBall 0 R_outer) h)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 R_outer) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 R_outer, |h z - f z| ≤ ε)
    (hExt_lip : LipschitzWith K hExt)
    (hExt_eq : ∀ z ∈ Metric.closedBall 0 R_mid, hExt z = h z)
    {x : Euc d} {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.ball x r ⊆ Metric.closedBall 0 R_grad) :
    ∀ᵐ z ∂uniformBallMeasure x r,
      z ∈ Metric.ball x r ∧ z ∈ Metric.closedBall 0 R_grad ∧
        ‖gradient hExt z - gradient f z‖ ≤ 2 * Real.sqrt (α * ε) := by
  have hae_diff : ∀ᵐ z ∂uniformBallMeasure x r, DifferentiableAt ℝ hExt z :=
    uniformBallMeasure_absolutelyContinuous hr.ne' hExt_lip.ae_differentiableAt
  filter_upwards [ae_mem_ball_uniformBallMeasure hr, hae_diff] with z hz_ball hz_diff
  have hz_grad : z ∈ Metric.closedBall (0 : Euc d) R_grad := hball_sub hz_ball
  refine ⟨hz_ball, hz_grad, ?_⟩
  have hz_open_mid : z ∈ Metric.ball (0 : Euc d) R_mid := by
    rw [Metric.mem_closedBall] at hz_grad
    exact Metric.mem_ball.mpr (hz_grad.trans_lt hR_grad_mid)
  have hev : hExt =ᶠ[𝓝 z] h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_open_mid] with w hw
    exact hExt_eq w (Metric.ball_subset_closedBall hw)
  have hh_diff : DifferentiableAt ℝ h z := hev.differentiableAt_iff.mp hz_diff
  have hgrad_eq : gradient hExt z = gradient h z := by
    change (InnerProductSpace.toDual ℝ (Euc d)).symm _ =
      (InnerProductSpace.toDual ℝ (Euc d)).symm _
    rw [hev.fderiv_eq]
  have hz_out : z ∈ Metric.closedBall (0 : Euc d) R_outer :=
    Metric.closedBall_subset_closedBall (hR_grad_mid.trans hR_mid_out).le hz_grad
  have hg_sub : gradient h z ∈ Optimization.subdiffOn (Metric.closedBall 0 R_outer) h z :=
    gradient_mem_subdiffOn hh_conv hz_out hh_diff
  rw [hgrad_eq]
  exact lemma_gradFG_subgrad_general hα hε (hR_grad_mid.trans hR_mid_out) hR_out hf_smooth hclose
    hz_grad hg_sub

/-- Parameterized smoothed-gradient closeness: if `h` is convex on `closedBall 0 R_outer`, `f` is
`α`-smooth on `closedBall 0 R_outer` (`0 < α`), `|h - f| ≤ ε` on `closedBall 0 R_outer`
(`0 ≤ ε`), `0 ≤ R_target`, `0 < r`, `R_target + r ≤ R_grad`, `R_grad < R_outer`, and
`R_grad + 2 * √(ε / α) ≤ R_outer`, then at every `x ∈ closedBall 0 R_target`,
`ballSmoothedFun r h` is differentiable at `x` and
`‖gradient (ballSmoothedFun r h) x - gradient f x‖ ≤ 2 * √(α * ε) + α * r`. -/
theorem lemma_gradFG_smoothed_general {d : ℕ} {h f : Euc d → ℝ}
    {R_target R_grad R_outer α ε r : ℝ}
    (hR_target : 0 ≤ R_target) (hα : 0 < α) (hε : 0 ≤ ε) (hr : 0 < r)
    (hr_grad : R_target + r ≤ R_grad) (hR_lt : R_grad < R_outer)
    (hR_out : R_grad + 2 * Real.sqrt (ε / α) ≤ R_outer)
    (hh_conv : ConvexOn ℝ (Metric.closedBall 0 R_outer) h)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 R_outer) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 R_outer, |h z - f z| ≤ ε)
    {x : Euc d} (hx : x ∈ Metric.closedBall 0 R_target) :
    DifferentiableAt ℝ (NonsmoothOptimization.ballSmoothedFun r h) x ∧
      ‖gradient (NonsmoothOptimization.ballSmoothedFun r h) x - gradient f x‖ ≤
        2 * Real.sqrt (α * ε) + α * r := by
  set R_mid : ℝ := (R_grad + R_outer) / 2
  have hR_grad_mid : R_grad < R_mid := by dsimp [R_mid]; linarith
  have hR_mid_out : R_mid < R_outer := by dsimp [R_mid]; linarith
  have hR_mid_nonneg : 0 ≤ R_mid := by linarith
  obtain ⟨L, hExt, hL, -, -, hExt_lipM, hExt_eq⟩ :=
    exists_lipschitz_convex_extension_of_approx_continuousOn hR_mid_nonneg hR_mid_out hh_conv
      (continuousOn_of_isAlphaSmoothOn hf_smooth) hclose
  have hExt_lip : LipschitzWith (Real.toNNReal L) hExt :=
    (isMLipschitz_iff_lipschitzWith hL).mp hExt_lipM
  have hr_lt_rad : r < R_mid - R_target := by linarith
  have hagree_x : ∀ z ∈ Metric.closedBall x (R_mid - R_target), h z = hExt z := fun z hz ↦ by
    refine (hExt_eq z ?_).symm
    rw [Metric.mem_closedBall] at hx hz ⊢
    linarith [dist_triangle z x 0]
  have hdiff_ext : DifferentiableAt ℝ (NonsmoothOptimization.ballSmoothedFun r hExt) x :=
    NonsmoothOptimization.differentiable_ballSmoothedFun_of_continuous hExt_lip.continuous hr x
  have hdiff_h : DifferentiableAt ℝ (NonsmoothOptimization.ballSmoothedFun r h) x :=
    (differentiableAt_ballSmoothedFun_iff_of_eqOn_closedBall hr.le hr_lt_rad hagree_x).mpr
      hdiff_ext
  refine ⟨hdiff_h, ?_⟩
  rw [gradient_ballSmoothedFun_eq_of_eqOn_closedBall hr.le hr_lt_rad hagree_x,
    gradient_ballSmoothedFun_eq_integral_uniformBallMeasure hExt_lip hr x]
  have := isProbabilityMeasure_uniformBallMeasure (c := x) hr.le
  rw [show gradient f x = ∫ _ : Euc d, gradient f x ∂uniformBallMeasure x r by simp,
    ← integral_sub (integrable_gradient_uniformBallMeasure hExt_lip x r) (integrable_const _)]
  have hball_sub : Metric.ball x r ⊆ Metric.closedBall 0 R_grad := fun z hz ↦ by
    rw [Metric.mem_ball] at hz
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle z x 0]
  have hx_out : x ∈ Metric.closedBall (0 : Euc d) R_outer :=
    Metric.closedBall_subset_closedBall (by linarith) hx
  refine (norm_integral_le_of_norm_le
    (integrable_const (2 * Real.sqrt (α * ε) + α * r)) ?_).trans_eq (by simp)
  filter_upwards [ae_gradient_ext_sub_gradient_le hα hε hR_grad_mid hR_mid_out hR_out hh_conv
    hf_smooth hclose hExt_lip hExt_eq hr hball_sub] with z ⟨hz_ball, hz_grad, hsub_le⟩
  have hz_out : z ∈ Metric.closedBall (0 : Euc d) R_outer :=
    Metric.closedBall_subset_closedBall (by linarith) hz_grad
  have hzx : ‖z - x‖ ≤ r := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball.le
  have hf_lip : ‖gradient f z - gradient f x‖ ≤ α * r :=
    (hf_smooth.2 z hz_out x hx_out).trans (mul_le_mul_of_nonneg_left hzx hα.le)
  calc ‖gradient hExt z - gradient f x‖
      = ‖(gradient hExt z - gradient f z) + (gradient f z - gradient f x)‖ := by congr 1; abel
    _ ≤ ‖gradient hExt z - gradient f z‖ + ‖gradient f z - gradient f x‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt (α * ε) + α * r := add_le_add hsub_le hf_lip

/-- Smoothed-gradient closeness on `closedBall 0 R`: if `h` is convex on `closedBall 0 (4 * R)`,
`f` is `α`-smooth on `closedBall 0 (4 * R)`, `|h - f| ≤ ε` on `closedBall 0 (4 * R)` with
`0 ≤ ε ≤ α * R ^ 2`, and `0 < r ≤ R`, then `ballSmoothedFun r h` is differentiable at every
`x ∈ closedBall 0 R` and `‖gradient (ballSmoothedFun r h) x - gradient f x‖ ≤ 2 * √(α * ε) + α * r`.
-/
theorem lemma_gradFG_smoothed {d : ℕ} {h f : Euc d → ℝ} {R α ε r : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hε : 0 ≤ ε) (hεR : ε ≤ α * R ^ 2)
    (hr : 0 < r) (hrR : r ≤ R)
    (hh_conv : ConvexOn ℝ (Metric.closedBall 0 (4 * R)) h)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 (4 * R)) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 (4 * R), |h z - f z| ≤ ε)
    {x : Euc d} (hx : x ∈ Metric.closedBall 0 R) :
    DifferentiableAt ℝ (NonsmoothOptimization.ballSmoothedFun r h) x ∧
      ‖gradient (NonsmoothOptimization.ballSmoothedFun r h) x - gradient f x‖ ≤
        2 * Real.sqrt (α * ε) + α * r :=
  lemma_gradFG_smoothed_general hR.le hα hε hr (by linarith) (by linarith)
    (two_mul_add_two_sqrt_div_le_four_mul hR hα hεR) hh_conv hf_smooth hclose hx

end GradFG

/-! ### 3. Ball Overlap and Maximal Coupling Disagreement Bound (`lemma:totalVarBall`) -/

section TotalVarBall

private lemma slice_ball_center {d : ℕ} {e : Euc d} (he : ‖e‖ = 1) (c t : ℝ) :
    {w : (ℝ ∙ e)ᗮ | (w : Euc d) + t • e ∈ Metric.ball (c • e) 1} =
      Metric.ball (0 : (ℝ ∙ e)ᗮ) (Real.sqrt (1 - (t - c) ^ 2)) := by
  ext w
  simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, sub_zero]
  rw [show (w : Euc d) + t • e - c • e = (w : Euc d) + (t - c) • e by rw [sub_smul]; abel]
  have hnorm_sq : ‖(w : Euc d) + (t - c) • e‖ ^ 2 = ‖w‖ ^ 2 + (t - c) ^ 2 := by
    simpa only [Submodule.norm_coe] using TauCeti.norm_add_smul_sq e he w (t - c)
  have lhs_iff : ‖(w : Euc d) + (t - c) • e‖ < 1 ↔ ‖w‖ ^ 2 < 1 - (t - c) ^ 2 := by
    have h1 : ‖(w : Euc d) + (t - c) • e‖ < 1 ↔ ‖(w : Euc d) + (t - c) • e‖ ^ 2 < 1 := by
      refine ⟨fun h ↦ by nlinarith [norm_nonneg ((w : Euc d) + (t - c) • e)], fun h ↦ ?_⟩
      nlinarith [norm_nonneg ((w : Euc d) + (t - c) • e)]
    rw [h1, hnorm_sq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [lhs_iff]
  rcases le_or_gt (1 - (t - c) ^ 2) 0 with hle | hgt
  · rw [Real.sqrt_eq_zero_of_nonpos hle]
    exact ⟨fun h ↦ by nlinarith [sq_nonneg ‖w‖], fun h ↦ by linarith [norm_nonneg w]⟩
  · exact ⟨fun h ↦ (Real.lt_sqrt (norm_nonneg w)).mpr h,
      fun h ↦ (Real.lt_sqrt (norm_nonneg w)).mp h⟩

private lemma volume_ball_orthogonal_scale {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {s : ℝ} (hs : 0 < s) :
    volume (Metric.ball (0 : W) s) =
      ENNReal.ofReal (s ^ finrank ℝ W) * volume (Metric.ball (0 : W) 1) := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · have hsub1 : Metric.ball (0 : W) s = Set.univ := by
      ext x; simp [Subsingleton.elim x 0, hs]
    have hsub2 : Metric.ball (0 : W) 1 = Set.univ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [finrank_zero_of_subsingleton, pow_zero, ENNReal.ofReal_one, one_mul, hsub1, hsub2]
  · exact Measure.addHaar_ball volume (0 : W) hs.le

private lemma lintegral_even_eq_two_mul_Ioi {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ t, f (-t) = f t) :
    ∫⁻ t : ℝ, f t = 2 * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hadd :=
    lintegral_add_compl (μ := (volume : Measure ℝ)) (s := Iic (0 : ℝ)) f measurableSet_Iic
  rw [← hadd, compl_Iic]
  have hneg : ∫⁻ t in Iic (0 : ℝ), f t = ∫⁻ t in Ioi (0 : ℝ), f t := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic, ← lintegral_indicator measurableSet_Iio,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
        (hf.indicator measurableSet_Iio),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    · have hnt : -t ∈ Iio (0 : ℝ) := mem_Iio.mpr (neg_lt_zero.mpr ht)
      simp [ht, hnt, heven t]
    · have hnt : -t ∉ Iio (0 : ℝ) := by simp [mem_Iio, ht]
      simp [ht, hnt]
  rw [hneg, two_mul]

private lemma lintegral_reflect_split {f : ℝ → ℝ≥0∞} (hf : Measurable f) (δ : ℝ) :
    (∫⁻ t : ℝ, if t ≤ δ / 2 then f (δ - t) else f t) =
      2 * ∫⁻ t in Ioi (δ / 2), f t := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ if t ≤ δ / 2 then f (δ - t) else f t
  have hg : Measurable g :=
    Measurable.piecewise measurableSet_Iic (hf.comp (measurable_const.sub measurable_id)) hf
  change ∫⁻ t : ℝ, g t = 2 * ∫⁻ t in Ioi (δ / 2), f t
  have hadd :=
    lintegral_add_compl (μ := (volume : Measure ℝ)) (s := Iic (δ / 2)) g measurableSet_Iic
  rw [← hadd, compl_Iic]
  have hright : ∫⁻ t in Ioi (δ / 2), g t = ∫⁻ t in Ioi (δ / 2), f t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hnot : ¬ t ≤ δ / 2 := not_le.mpr (mem_Ioi.mp ht)
    simp [g, hnot]
  have hleft : ∫⁻ t in Iic (δ / 2), g t = ∫⁻ t in Ioi (δ / 2), f t := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ δ - t) volume volume := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        (measurePreserving_add_left (volume : Measure ℝ) δ).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic, ← lintegral_indicator measurableSet_Iio,
      ← hmp.lintegral_comp (hg.indicator measurableSet_Iio),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : δ / 2 < t
    · have h1 : δ - t ∈ Iio (δ / 2) := mem_Iio.mpr (by linarith)
      have h2 : δ - t ≤ δ / 2 := h1.le
      simp [mem_Ioi.mpr ht, h1, g, h2]
    · have h1 : δ - t ∉ Iio (δ / 2) := fun h ↦ ht (by linarith [mem_Iio.mp h])
      simp [mem_Ioi, ht, h1]
  rw [hleft, hright, two_mul]

private lemma volume_ball_diff_unit_le {d : ℕ} (hd : 1 ≤ d) {e : Euc d} (he : ‖e‖ = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (δ • e) 1) /
        volume (Metric.ball (0 : Euc d) 1) ≤
      ENNReal.ofReal (δ * Real.sqrt d) := by
  let W := (ℝ ∙ e)ᗮ
  have hfinW : finrank ℝ W = d - 1 := by
    have hsum := (ℝ ∙ e).finrank_add_finrank_orthogonal
    have he_ne : e ≠ 0 := fun h0 ↦ by simp [h0] at he
    rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at hsum
    change 1 + finrank ℝ W = d at hsum
    omega
  set ω : ℝ≥0∞ := volume (Metric.ball (0 : W) 1)
  have hω_pos : 0 < ω := measure_ball_pos volume (0 : W) one_pos
  have hω_top : ω ≠ ∞ := measure_ball_lt_top.ne
  let f : ℝ → ℝ≥0∞ := fun t ↦ volume (Metric.ball (0 : W) (Real.sqrt (1 - t ^ 2)))
  have hf_slice : f = fun t ↦ volume {w : W | (w : Euc d) + t • e ∈ Metric.ball (0 : Euc d) 1} := by
    funext t
    simpa [f, zero_smul, sub_zero] using (congrArg volume (slice_ball_center he 0 t)).symm
  have hf_meas : Measurable f := by
    rw [hf_slice]
    exact TauCeti.measurable_volume_hyperplaneSection e he measurableSet_ball
  have hf_even : ∀ t, f (-t) = f t := fun t ↦ by dsimp [f]; rw [neg_sq]
  have hvol_unit : volume (Metric.ball (0 : Euc d) 1) = 2 * ∫⁻ t in Ioi (0 : ℝ), f t := by
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he
      measurableSet_ball.nullMeasurableSet, ← hf_slice]
    exact lintegral_even_eq_two_mul_Ioi hf_meas hf_even
  have hvol_inter : volume (Metric.ball (0 : Euc d) 1 ∩ Metric.ball (δ • e) 1) =
      2 * ∫⁻ t in Ioi (δ / 2), f t := by
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]
    have hsec (t : ℝ) :
        volume {w : (ℝ ∙ e)ᗮ |
            (w : Euc d) + t • e ∈ Metric.ball (0 : Euc d) 1 ∩ Metric.ball (δ • e) 1} =
          if t ≤ δ / 2 then f (δ - t) else f t := by
      have hset : {w : (ℝ ∙ e)ᗮ | (w : Euc d) + t • e ∈
            Metric.ball (0 : Euc d) 1 ∩ Metric.ball (δ • e) 1} =
          Metric.ball (0 : W) (Real.sqrt (1 - t ^ 2)) ∩
            Metric.ball (0 : W) (Real.sqrt (1 - (t - δ) ^ 2)) := by
        ext w
        have h0 := Set.ext_iff.mp (slice_ball_center he 0 t) w
        have hδ := Set.ext_iff.mp (slice_ball_center he δ t) w
        simpa [zero_smul, sub_zero] using and_congr h0 hδ
      rw [hset]
      split_ifs with hle
      · have hsq : t ^ 2 ≤ (t - δ) ^ 2 := by nlinarith
        have hrad : Real.sqrt (1 - (t - δ) ^ 2) ≤ Real.sqrt (1 - t ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        rw [inter_eq_right.mpr (Metric.ball_subset_ball hrad)]
        dsimp [f]; rw [show (t - δ) ^ 2 = (δ - t) ^ 2 by ring]
      · have hsq : (t - δ) ^ 2 ≤ t ^ 2 := by nlinarith
        have hrad : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - (t - δ) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        rw [inter_eq_left.mpr (Metric.ball_subset_ball hrad)]
    exact (lintegral_congr hsec).trans (lintegral_reflect_split hf_meas δ)
  have hsplit_Ioi : ∫⁻ t in Ioi (0 : ℝ), f t =
      (∫⁻ t in Ioo 0 (δ / 2), f t) + ∫⁻ t in Ioi (δ / 2), f t := by
    rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ δ / 2),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hvol_diff : volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (δ • e) 1) =
      2 * ∫⁻ t in Ioo 0 (δ / 2), f t := by
    have hadd1 : volume (Metric.ball (0 : Euc d) 1 ∩ Metric.ball (δ • e) 1) +
        volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (δ • e) 1) =
        volume (Metric.ball (0 : Euc d) 1) :=
      measure_inter_add_sdiff (Metric.ball (0 : Euc d) 1) measurableSet_ball
    have hadd2 : volume (Metric.ball (0 : Euc d) 1 ∩ Metric.ball (δ • e) 1) +
        2 * ∫⁻ t in Ioo 0 (δ / 2), f t = volume (Metric.ball (0 : Euc d) 1) := by
      rw [hvol_unit, hsplit_Ioi, mul_add, hvol_inter, add_comm]
    have hfin : volume (Metric.ball (0 : Euc d) 1 ∩ Metric.ball (δ • e) 1) ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact (ENNReal.add_right_inj hfin).mp (hadd1.trans hadd2.symm)
  have hnum_le : volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (δ • e) 1) ≤
      ENNReal.ofReal δ * ω := by
    rw [hvol_diff]
    have hmono : ∫⁻ t in Ioo 0 (δ / 2), f t ≤ ∫⁻ _ in Ioo (0 : ℝ) (δ / 2), ω := by
      refine setLIntegral_mono measurable_const fun t ht ↦ ?_
      have hrad : Real.sqrt (1 - t ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [ht.1, ht.2]
      exact measure_mono (Metric.ball_subset_ball hrad)
    calc 2 * ∫⁻ t in Ioo 0 (δ / 2), f t
        ≤ 2 * ∫⁻ _ in Ioo (0 : ℝ) (δ / 2), ω := by gcongr
      _ = 2 * (ω * ENNReal.ofReal (δ / 2)) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ = (2 * ENNReal.ofReal (δ / 2)) * ω := by ac_rfl
      _ = ENNReal.ofReal δ * ω := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
          congr 2; ring
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_d_ge_one : 1 ≤ Real.sqrt d := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt h1
  have hden_ge : ENNReal.ofReal (1 / Real.sqrt d) * ω ≤ volume (Metric.ball (0 : Euc d) 1) := by
    rw [hvol_unit]
    have hsub : Ioo (0 : ℝ) (1 / Real.sqrt d) ⊆ Ioi 0 := fun t ht ↦ ht.1
    have hpt : ∀ t ∈ Ioo (0 : ℝ) (1 / Real.sqrt d), ENNReal.ofReal (1 / 2) * ω ≤ f t := by
      intro t ht
      have ht_lt1 : t < 1 := ht.2.trans_le (div_le_one_of_le₀ hsqrt_d_ge_one (by positivity))
      have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt1]
      have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1mt2_pos
      have hsqrt_le1 : Real.sqrt (1 - t ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [ht.1]
      dsimp only [f]
      rw [volume_ball_orthogonal_scale hsqrt_pos, hfinW]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
      set k : ℕ := d / 2
      have hpow_mono : Real.sqrt (1 - t ^ 2) ^ (2 * k) ≤ Real.sqrt (1 - t ^ 2) ^ (d - 1) :=
        pow_le_pow_of_le_one hsqrt_pos.le hsqrt_le1 (by omega)
      have hsq_pow : Real.sqrt (1 - t ^ 2) ^ (2 * k) = (1 - t ^ 2) ^ k := by
        rw [pow_mul, Real.sq_sqrt h1mt2_pos.le]
      have hbern : 1 - (k : ℝ) * t ^ 2 ≤ (1 - t ^ 2) ^ k := by
        have hb := one_add_mul_le_pow (a := -(t ^ 2)) (by nlinarith [ht.1, ht_lt1]) k
        simpa [sub_eq_add_neg] using hb
      have hk_le : (k : ℝ) ≤ (d : ℝ) / 2 := by
        have h2k : (2 * k : ℕ) ≤ d := Nat.mul_div_le d 2
        have h2kR : (2 : ℝ) * k ≤ d := by exact_mod_cast h2k
        linarith
      have ht2_le : t ^ 2 ≤ 1 / (d : ℝ) := by
        have hsq : t ^ 2 ≤ (1 / Real.sqrt d) ^ 2 :=
          pow_le_pow_left₀ ht.1.le ht.2.le 2
        rwa [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at hsq
      have hhalf : (1 : ℝ) / 2 ≤ 1 - (k : ℝ) * t ^ 2 := by
        have hmul1 : (k : ℝ) * t ^ 2 ≤ ((d : ℝ) / 2) * (1 / (d : ℝ)) :=
          mul_le_mul hk_le ht2_le (sq_nonneg t) (by positivity)
        have hsimp : ((d : ℝ) / 2) * (1 / (d : ℝ)) = 1 / 2 := by field_simp [hd_pos.ne']
        linarith
      exact (hhalf.trans hbern).trans (hsq_pow ▸ hpow_mono)
    calc ENNReal.ofReal (1 / Real.sqrt d) * ω
        = 2 * ((ENNReal.ofReal (1 / 2) * ω) * ENNReal.ofReal (1 / Real.sqrt d)) := by
          rw [show (2 : ℝ≥0∞) * ((ENNReal.ofReal (1 / 2) * ω) *
              ENNReal.ofReal (1 / Real.sqrt d)) =
            (2 * ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / Real.sqrt d)) * ω by ac_rfl,
            ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
            show (2 : ℝ) * (1 / 2) = 1 by ring, ENNReal.ofReal_one, one_mul]
      _ = 2 * ∫⁻ _ in Ioo (0 : ℝ) (1 / Real.sqrt d), ENNReal.ofReal (1 / 2) * ω := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ ≤ 2 * ∫⁻ t in Ioo (0 : ℝ) (1 / Real.sqrt d), f t :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono hf_meas hpt) bot_le
      _ ≤ 2 * ∫⁻ t in Ioi (0 : ℝ), f t :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) bot_le
  calc volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (δ • e) 1) /
        volume (Metric.ball (0 : Euc d) 1)
      ≤ (ENNReal.ofReal δ * ω) / (ENNReal.ofReal (1 / Real.sqrt d) * ω) :=
        ENNReal.div_le_div hnum_le hden_ge
    _ = ENNReal.ofReal δ / ENNReal.ofReal (1 / Real.sqrt d) :=
        ENNReal.mul_div_mul_right _ _ hω_pos.ne' hω_top
    _ = ENNReal.ofReal (δ / (1 / Real.sqrt d)) :=
        (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _ = ENNReal.ofReal (δ * Real.sqrt d) := by rw [one_div, div_inv_eq_mul]

private lemma uniformBallMeasure_compl_ball_le {d : ℕ} (hd : 1 ≤ d) (x y : Euc d) {r : ℝ}
    (hr : 0 < r) :
    uniformBallMeasure x r (Metric.ball y r)ᶜ ≤
      ENNReal.ofReal (‖x - y‖ * Real.sqrt d / r) := by
  rcases eq_or_ne x y with rfl | hne
  · rw [uniformBallMeasure_apply hr.ne', Set.inter_compl_self, measure_empty, ENNReal.zero_div]
    exact bot_le
  rcases le_or_gt r ‖x - y‖ with hfar | hnear
  · have := isProbabilityMeasure_uniformBallMeasure (c := x) hr.le
    have hsqrt1 : 1 ≤ Real.sqrt d := by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      simpa using Real.sqrt_le_sqrt h1
    have hge1 : 1 ≤ ‖x - y‖ * Real.sqrt d / r := by
      rw [le_div_iff₀ hr]
      calc 1 * r = r * 1 := by ring
        _ ≤ ‖x - y‖ * Real.sqrt d := mul_le_mul hfar hsqrt1 zero_le_one (norm_nonneg _)
    exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr hge1)
  · set δ : ℝ := ‖y - x‖ / r
    have hnorm_symm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hδ0 : 0 < δ := div_pos (hnorm_symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hr
    have hδ1 : δ < 1 := (div_lt_one hr).mpr (hnorm_symm ▸ hnear)
    have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    let e : Euc d := ‖y - x‖⁻¹ • (y - x)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyx_pos.le), inv_mul_cancel₀ hyx_pos.ne']
    have hpre : (fun u : Euc d ↦ x + r • u) ⁻¹' (Metric.ball y r)ᶜ = (Metric.ball (δ • e) 1)ᶜ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
      have hvec : x + r • u - y = r • (u - δ • e) := by
        have hye : y - x = (r * δ) • e := by
          dsimp only [δ, e]
          rw [smul_smul, show r * (‖y - x‖ / r) * ‖y - x‖⁻¹ = 1 by
            field_simp [hr.ne', hyx_pos.ne'], one_smul]
        calc x + r • u - y = r • u - (y - x) := by abel
          _ = r • u - (r * δ) • e := by rw [hye]
          _ = r • (u - δ • e) := by rw [smul_sub, mul_smul]
      rw [hvec, norm_smul, Real.norm_of_nonneg hr.le]
      exact ⟨fun h ↦ le_of_mul_le_mul_left (by simpa using h) hr,
        fun h ↦ by simpa using mul_le_mul_of_nonneg_left h hr.le⟩
    have hmeas_shift : Measurable (fun u : Euc d ↦ x + r • u) := by fun_prop
    rw [uniformBallMeasure_eq_map_unitBall x hr.le,
      Measure.map_apply hmeas_shift measurableSet_ball.compl,
      hpre, uniformBallMeasure_apply one_ne_zero, ← Set.sdiff_eq,
      show ‖x - y‖ * Real.sqrt d / r = δ * Real.sqrt d by
        dsimp only [δ]; rw [hnorm_symm]; ring]
    exact volume_ball_diff_unit_le hd he hδ0 hδ1

/-- **Maximal coupling of uniform ball laws (`lemma:totalVarBall`)**. For `1 ≤ d`,
`x, y : EuclideanSpace ℝ (Fin d)`, and `0 < r`, Dobrushin's coupling
`π = dobrushinCoupling (uniformBallMeasure x r) (uniformBallMeasure y r)` is a probability maximal
coupling with marginals `uniformBallMeasure x r` and `uniformBallMeasure y r` satisfying
`π {p | p.1 ≠ p.2} ≤ ENNReal.ofReal (‖x - y‖ * √d / r)` and
`(π {p | p.1 ≠ p.2}).toReal ≤ ‖x - y‖ * √d / r`. -/
theorem lemma_totalVarBall {d : ℕ} (hd : 1 ≤ d) (x y : Euc d) {r : ℝ} (hr : 0 < r) :
    let μx := uniformBallMeasure x r
    let μy := uniformBallMeasure y r
    let π := ProbabilityTheory.dobrushinCoupling μx μy
    IsProbabilityMeasure π ∧
      ProbabilityTheory.IsMaximalCoupling π μx μy ∧
      π.map Prod.fst = μx ∧
      π.map Prod.snd = μy ∧
      π {p | p.1 ≠ p.2} ≤ ENNReal.ofReal (‖x - y‖ * Real.sqrt d / r) ∧
      (π {p | p.1 ≠ p.2}).toReal ≤ ‖x - y‖ * Real.sqrt d / r := by
  intro μx μy π
  have hprob_x : IsProbabilityMeasure μx := isProbabilityMeasure_uniformBallMeasure hr.le
  have hprob_y : IsProbabilityMeasure μy := isProbabilityMeasure_uniformBallMeasure hr.le
  have hprob_π : IsProbabilityMeasure π := inferInstance
  have hmass : μx Set.univ = μy Set.univ := by simp
  have hmax : ProbabilityTheory.IsMaximalCoupling π μx μy :=
    ProbabilityTheory.isMaximalCoupling_dobrushinCoupling hmass
  have hfst : π.map Prod.fst = μx := hmax.isCoupling.measurePreserving_fst.map_eq
  have hsnd : π.map Prod.snd = μy := hmax.isCoupling.measurePreserving_snd.map_eq
  have hcompl_eq : {p : Euc d × Euc d | p.1 ≠ p.2} = (Set.diagonal (Euc d))ᶜ := by
    ext ⟨a, b⟩; simp
  have hevent (A : Set (Euc d)) (_ : MeasurableSet A) :
      μx A ≤ μy A + μx (Metric.ball y r)ᶜ := by
    dsimp only [μx, μy]
    rw [uniformBallMeasure_apply hr.ne' A, uniformBallMeasure_apply hr.ne' A,
      uniformBallMeasure_apply hr.ne' (Metric.ball y r)ᶜ]
    have hvol_eq : volume (Metric.ball y r) = volume (Metric.ball x r) := by
      rw [Measure.addHaar_ball_center volume y, Measure.addHaar_ball_center volume x]
    rw [hvol_eq, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    calc volume (Metric.ball x r ∩ A)
        ≤ volume ((Metric.ball y r ∩ A) ∪ (Metric.ball x r ∩ (Metric.ball y r)ᶜ)) := by
          refine measure_mono fun z hz ↦ ?_
          by_cases hzy : z ∈ Metric.ball y r
          · exact Or.inl ⟨hzy, hz.2⟩
          · exact Or.inr ⟨hz.1, hzy⟩
      _ ≤ volume (Metric.ball y r ∩ A) + volume (Metric.ball x r ∩ (Metric.ball y r)ᶜ) :=
          measure_union_le _ _
  have hetv : etvDist μx μy ≤ 2 * μx (Metric.ball y r)ᶜ :=
    (MeasureTheory.etvDist_le_two_mul_iff hmass).mpr hevent
  have hπ_le_cap : π {p | p.1 ≠ p.2} ≤ μx (Metric.ball y r)ᶜ := by
    rw [hcompl_eq, ← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
      ProbabilityTheory.two_mul_dobrushinCoupling_compl_diagonal hmass]
    exact hetv
  have hπ_enn : π {p | p.1 ≠ p.2} ≤ ENNReal.ofReal (‖x - y‖ * Real.sqrt d / r) :=
    hπ_le_cap.trans (uniformBallMeasure_compl_ball_le hd x y hr)
  have hπ_real : (π {p | p.1 ≠ p.2}).toReal ≤ ‖x - y‖ * Real.sqrt d / r := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hπ_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  exact ⟨hprob_π, hmax, hfst, hsnd, hπ_enn, hπ_real⟩

/-- Existential coupling formulation of `lemma_totalVarBall`: for `1 ≤ d` and `0 < r`, there exists
a probability measure `π` on `ℝ^d × ℝ^d` coupling `uniformBallMeasure x r` and
`uniformBallMeasure y r` with disagreement probability at most `‖x - y‖ * √d / r`. -/
theorem exists_coupling_uniformBallMeasure {d : ℕ} (hd : 1 ≤ d) (x y : Euc d) {r : ℝ}
    (hr : 0 < r) :
    ∃ π : Measure (Euc d × Euc d),
      IsProbabilityMeasure π ∧
      π.map Prod.fst = uniformBallMeasure x r ∧
      π.map Prod.snd = uniformBallMeasure y r ∧
      (π {p | p.1 ≠ p.2}).toReal ≤ ‖x - y‖ * Real.sqrt d / r := by
  obtain ⟨hprob, -, hfst, hsnd, -, hreal⟩ := lemma_totalVarBall hd x y hr
  exact ⟨_, hprob, hfst, hsnd, hreal⟩

end TotalVarBall

/-! ### 4. Randomized Smoothing of Almost-Smooth Convex Functions (`lemma:smoothing`) -/

section SmoothingAlmostSmooth

private lemma integrable_unitBall_shift_of_continuous {d : ℕ} {g : Euc d → ℝ}
    (hg : Continuous g) (x : Euc d) (r : ℝ) :
    Integrable (fun u : Euc d ↦ g (x + r • u)) (uniformBallMeasure (0 : Euc d) 1) := by
  have hc : Continuous (fun u : Euc d ↦ g (x + r • u)) :=
    hg.comp (by fun_prop : Continuous fun u : Euc d ↦ x + r • u)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Euc d) 1).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C <| by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : Euc d) 1] with u hu
    exact hC u hu

/-- Parameterized randomized smoothing guarantee (`lemma:smoothing` on arbitrary concentric radii):
if `h` and `f` are convex on `closedBall 0 R_outer`, `f` is `α`-smooth on `closedBall 0 R_outer`
(`0 < α`), `|h - f| ≤ ε` on `closedBall 0 R_outer` (`0 ≤ ε`), and `0 ≤ R_target`, `0 < r`,
`R_target + r ≤ R_grad`, `R_grad < R_outer`, `R_grad + 2 * √(ε / α) ≤ R_outer`, then on
`closedBall 0 R_target`:
1. `ballSmoothedFun r h` is `(4 * √(α * ε * d) / r + 3 * α * √d)`-smooth;
2. `f x - ε ≤ ballSmoothedFun r h x` for every `x ∈ closedBall 0 R_target`;
3. `|ballSmoothedFun r h x - f x| ≤ ε + α * r ^ 2 / 2` for every `x ∈ closedBall 0 R_target`. -/
theorem lemma_smoothing_general {d : ℕ} {h f : Euc d → ℝ}
    {R_target R_grad R_outer α ε r : ℝ}
    (hR_target : 0 ≤ R_target) (hα : 0 < α) (hε : 0 ≤ ε) (hr : 0 < r)
    (hr_grad : R_target + r ≤ R_grad) (hR_lt : R_grad < R_outer)
    (hR_out : R_grad + 2 * Real.sqrt (ε / α) ≤ R_outer)
    (hh_conv : ConvexOn ℝ (Metric.closedBall 0 R_outer) h)
    (hf_conv : ConvexOn ℝ (Metric.closedBall 0 R_outer) f)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 R_outer) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 R_outer, |h z - f z| ≤ ε) :
    IsAlphaSmoothOn (Metric.closedBall 0 R_target)
        (4 * Real.sqrt (α * ε * d) / r + 3 * α * Real.sqrt d)
        (NonsmoothOptimization.ballSmoothedFun r h) ∧
      (∀ x ∈ Metric.closedBall 0 R_target,
        f x - ε ≤ NonsmoothOptimization.ballSmoothedFun r h x) ∧
      (∀ x ∈ Metric.closedBall 0 R_target,
        |NonsmoothOptimization.ballSmoothedFun r h x - f x| ≤ ε + α * r ^ 2 / 2) := by
  set R_mid : ℝ := (R_grad + R_outer) / 2
  have hR_grad_mid : R_grad < R_mid := by dsimp [R_mid]; linarith
  have hR_mid_out : R_mid < R_outer := by dsimp [R_mid]; linarith
  have hR_mid_nonneg : 0 ≤ R_mid := by linarith
  obtain ⟨L, hExt, hL, -, -, hExt_lipM, hExt_eq⟩ :=
    exists_lipschitz_convex_extension_of_approx_continuousOn hR_mid_nonneg hR_mid_out hh_conv
      (continuousOn_of_isAlphaSmoothOn hf_smooth) hclose
  have hExt_lip : LipschitzWith (Real.toNNReal L) hExt :=
    (isMLipschitz_iff_lipschitzWith hL).mp hExt_lipM
  have hr_lt_rad : r < R_mid - R_target := by linarith
  have hagree_on_target : ∀ x ∈ Metric.closedBall (0 : Euc d) R_target,
      (NonsmoothOptimization.ballSmoothedFun r h x =
          NonsmoothOptimization.ballSmoothedFun r hExt x) ∧
        (gradient (NonsmoothOptimization.ballSmoothedFun r h) x =
          gradient (NonsmoothOptimization.ballSmoothedFun r hExt) x) ∧
        DifferentiableAt ℝ (NonsmoothOptimization.ballSmoothedFun r h) x := by
    intro x hx
    have hag : ∀ z ∈ Metric.closedBall x (R_mid - R_target), h z = hExt z := fun z hz ↦ by
      refine (hExt_eq z ?_).symm
      rw [Metric.mem_closedBall] at hx hz ⊢
      linarith [dist_triangle z x 0]
    exact ⟨ballSmoothedFun_eq_of_eqOn_closedBall hr.le
        (fun z hz ↦ hag z (Metric.closedBall_subset_closedBall hr_lt_rad.le hz)),
      gradient_ballSmoothedFun_eq_of_eqOn_closedBall hr.le hr_lt_rad hag,
      (differentiableAt_ballSmoothedFun_iff_of_eqOn_closedBall hr.le hr_lt_rad hag).mpr
        (NonsmoothOptimization.differentiable_ballSmoothedFun_of_continuous
          hExt_lip.continuous hr x)⟩
  set α' : ℝ := 4 * Real.sqrt (α * ε * d) / r + 3 * α * Real.sqrt d
  have hα'_nonneg : 0 ≤ α' := by dsimp [α']; positivity
  have hnear : ∀ x ∈ Metric.closedBall (0 : Euc d) R_target,
      ∀ y ∈ Metric.closedBall (0 : Euc d) R_target, ‖x - y‖ ≤ r →
        ‖gradient (NonsmoothOptimization.ballSmoothedFun r h) x -
          gradient (NonsmoothOptimization.ballSmoothedFun r h) y‖ ≤ α' * ‖x - y‖ := by
    intro x hx y hy hxy
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have : Subsingleton (Euc 0) := inferInstance
      let hs := NonsmoothOptimization.ballSmoothedFun r h
      change ‖gradient hs x - gradient hs y‖ ≤ α' * ‖x - y‖
      rw [Subsingleton.elim (gradient hs x) (gradient hs y), sub_self, norm_zero]
      positivity
    have hd1 : 1 ≤ d := hd_pos
    rw [(hagree_on_target x hx).2.1, (hagree_on_target y hy).2.1,
      gradient_ballSmoothedFun_eq_integral_uniformBallMeasure hExt_lip hr x,
      gradient_ballSmoothedFun_eq_integral_uniformBallMeasure hExt_lip hr y]
    set μx := uniformBallMeasure x r
    set μy := uniformBallMeasure y r
    set π := ProbabilityTheory.dobrushinCoupling μx μy
    obtain ⟨hprob_π, hmax, -, -, -, hπ_real⟩ := lemma_totalVarBall hd1 x y hr
    have hπ := hmax.isCoupling
    have hint_x := integrable_gradient_uniformBallMeasure hExt_lip x r
    have hint_y := integrable_gradient_uniformBallMeasure hExt_lip y r
    rw [← hπ.integral_comp_fst hint_x.aestronglyMeasurable,
      ← hπ.integral_comp_snd hint_y.aestronglyMeasurable,
      ← integral_sub (hπ.integrable_comp_fst hint_x) (hπ.integrable_comp_snd hint_y)]
    have hball_x : Metric.ball x r ⊆ Metric.closedBall 0 R_grad := fun z hz ↦ by
      rw [Metric.mem_ball] at hz; rw [Metric.mem_closedBall] at hx ⊢
      linarith [dist_triangle z x 0]
    have hball_y : Metric.ball y r ⊆ Metric.closedBall 0 R_grad := fun z hz ↦ by
      rw [Metric.mem_ball] at hz; rw [Metric.mem_closedBall] at hy ⊢
      linarith [dist_triangle z y 0]
    have hae_x := hπ.measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_gradient_ext_sub_gradient_le hα hε hR_grad_mid hR_mid_out hR_out hh_conv hf_smooth
        hclose hExt_lip hExt_eq hr hball_x)
    have hae_y := hπ.measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_gradient_ext_sub_gradient_le hα hε hR_grad_mid hR_mid_out hR_out hh_conv hf_smooth
        hclose hExt_lip hExt_eq hr hball_y)
    set Mgrad : ℝ := 4 * Real.sqrt (α * ε) + 3 * α * r
    have hMgrad_nonneg : 0 ≤ Mgrad := by dsimp [Mgrad]; positivity
    let neSet : Set (Euc d × Euc d) := {p | p.1 ≠ p.2}
    have hne_meas : MeasurableSet neSet :=
      (show neSet = (Set.diagonal (Euc d))ᶜ by ext ⟨a, b⟩; simp [neSet]) ▸
        measurableSet_diagonal.compl
    have hind_int : Integrable (neSet.indicator fun _ ↦ Mgrad) π :=
      (integrable_const Mgrad).indicator hne_meas
    have hdom : ∀ᵐ p ∂π,
        ‖gradient hExt p.1 - gradient hExt p.2‖ ≤ neSet.indicator (fun _ ↦ Mgrad) p := by
      filter_upwards [hae_x, hae_y] with p ⟨hp1_ball, hp1_grad, hp1_sub⟩
          ⟨hp2_ball, hp2_grad, hp2_sub⟩
      by_cases hneq : p.1 = p.2
      · have hnot : p ∉ neSet := by simp [neSet, hneq]
        simp [hneq, hnot]
      · have hmem_ne : p ∈ neSet := hneq
        rw [Set.indicator_of_mem hmem_ne]
        have hp1_out : p.1 ∈ Metric.closedBall (0 : Euc d) R_outer :=
          Metric.closedBall_subset_closedBall (by linarith) hp1_grad
        have hp2_out : p.2 ∈ Metric.closedBall (0 : Euc d) R_outer :=
          Metric.closedBall_subset_closedBall (by linarith) hp2_grad
        have hdist12 : ‖p.1 - p.2‖ ≤ 3 * r := by
          have d1 : ‖p.1 - x‖ ≤ r := by
            simpa [dist_eq_norm] using (Metric.mem_ball.mp hp1_ball).le
          have d2 : ‖y - p.2‖ ≤ r := by
            simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_ball.mp hp2_ball).le
          calc ‖p.1 - p.2‖ = ‖(p.1 - x) + (x - y) + (y - p.2)‖ := by congr 1; abel
            _ ≤ ‖(p.1 - x) + (x - y)‖ + ‖y - p.2‖ := norm_add_le _ _
            _ ≤ ‖p.1 - x‖ + ‖x - y‖ + ‖y - p.2‖ := add_le_add (norm_add_le _ _) le_rfl
            _ ≤ r + r + r := by linarith
            _ = 3 * r := by ring
        have hf12 : ‖gradient f p.1 - gradient f p.2‖ ≤ 3 * α * r :=
          (hf_smooth.2 p.1 hp1_out p.2 hp2_out).trans
            ((mul_le_mul_of_nonneg_left hdist12 hα.le).trans_eq (by ring))
        have hp2_sub' : ‖gradient f p.2 - gradient hExt p.2‖ ≤ 2 * Real.sqrt (α * ε) := by
          rwa [norm_sub_rev]
        calc ‖gradient hExt p.1 - gradient hExt p.2‖
            = ‖(gradient hExt p.1 - gradient f p.1) + (gradient f p.1 - gradient f p.2) +
                (gradient f p.2 - gradient hExt p.2)‖ := by congr 1; abel
          _ ≤ ‖(gradient hExt p.1 - gradient f p.1) + (gradient f p.1 - gradient f p.2)‖ +
              ‖gradient f p.2 - gradient hExt p.2‖ := norm_add_le _ _
          _ ≤ ‖gradient hExt p.1 - gradient f p.1‖ + ‖gradient f p.1 - gradient f p.2‖ +
              ‖gradient f p.2 - gradient hExt p.2‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ 2 * Real.sqrt (α * ε) + 3 * α * r + 2 * Real.sqrt (α * ε) :=
              add_le_add (add_le_add hp1_sub hf12) hp2_sub'
          _ = Mgrad := by dsimp [Mgrad]; ring
    have hint_le : ‖∫ p, (gradient hExt p.1 - gradient hExt p.2) ∂π‖ ≤
        Mgrad * (π neSet).toReal := by
      refine (norm_integral_le_of_norm_le hind_int hdom).trans_eq ?_
      rw [integral_indicator_const _ hne_meas, measureReal_def, smul_eq_mul, mul_comm]
    have hsqrt_prod : Real.sqrt (α * ε) * Real.sqrt d = Real.sqrt (α * ε * d) :=
      (Real.sqrt_mul (by positivity) d).symm
    calc ‖∫ p, (gradient hExt p.1 - gradient hExt p.2) ∂π‖
        ≤ Mgrad * (π neSet).toReal := hint_le
      _ ≤ Mgrad * (‖x - y‖ * Real.sqrt d / r) :=
          mul_le_mul_of_nonneg_left hπ_real hMgrad_nonneg
      _ = (4 * (Real.sqrt (α * ε) * Real.sqrt d) / r + 3 * α * Real.sqrt d) * ‖x - y‖ := by
          dsimp [Mgrad]; field_simp [hr.ne']
      _ = α' * ‖x - y‖ := by dsimp [α']; rw [hsqrt_prod]
  have hsmooth_target : IsAlphaSmoothOn (Metric.closedBall 0 R_target) α'
      (NonsmoothOptimization.ballSmoothedFun r h) := by
    refine ⟨fun x hx ↦ (hagree_on_target x hx).2.2, ?_⟩
    have hlip_grad : LipschitzOnWith (Real.toNNReal α')
        (gradient (NonsmoothOptimization.ballSmoothedFun r h))
        (Metric.closedBall 0 R_target) := by
      refine (convex_closedBall (0 : Euc d) R_target).lipschitzOnWith_of_locally_dist_le
        fun x hx ↦ ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), self_mem_nhdsWithin]
        with y hy_ball hy_mem
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal α' hα'_nonneg]
      exact hnear y hy_mem x hx
        (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy_ball).le)
    intro x hx y hy
    have hd := hlip_grad.dist_le_mul x hx y hy
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal α' hα'_nonneg] at hd
  have hval_bounds : ∀ x ∈ Metric.closedBall (0 : Euc d) R_target,
      f x - ε ≤ NonsmoothOptimization.ballSmoothedFun r h x ∧
        NonsmoothOptimization.ballSmoothedFun r h x ≤ f x + ε + α * r ^ 2 / 2 := by
    intro x hx
    rw [(hagree_on_target x hx).1]
    have hx_out : x ∈ Metric.closedBall (0 : Euc d) R_outer :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    have hint_ext : Integrable (fun u : Euc d ↦ hExt (x + r • u))
        (uniformBallMeasure (0 : Euc d) 1) :=
      integrable_unitBall_shift_of_continuous hExt_lip.continuous x r
    let gLow : Euc d → ℝ := fun z ↦ ⟪gradient f x, z⟫_ℝ + (f x - ε - ⟪gradient f x, x⟫_ℝ)
    let gHigh : Euc d → ℝ :=
      fun z ↦ ⟪gradient f x, z⟫_ℝ + (f x + ε + α * r ^ 2 / 2 - ⟪gradient f x, x⟫_ℝ)
    have hlow_int : Integrable (fun u : Euc d ↦ gLow (x + r • u))
        (uniformBallMeasure (0 : Euc d) 1) :=
      integrable_unitBall_shift_of_continuous
        ((continuous_const.inner continuous_id').add continuous_const) x r
    have hhigh_int : Integrable (fun u : Euc d ↦ gHigh (x + r • u))
        (uniformBallMeasure (0 : Euc d) 1) :=
      integrable_unitBall_shift_of_continuous
        ((continuous_const.inner continuous_id').add continuous_const) x r
    have hae_bounds : ∀ᵐ u ∂uniformBallMeasure (0 : Euc d) 1,
        gLow (x + r • u) ≤ hExt (x + r • u) ∧ hExt (x + r • u) ≤ gHigh (x + r • u) := by
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : Euc d) 1] with u hu
      have hu1 : ‖u‖ ≤ 1 := by simpa using hu
      have hru : ‖r • u‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left hu1 hr.le).trans_eq (mul_one r)
      have hz_mid : x + r • u ∈ Metric.closedBall (0 : Euc d) R_mid := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        calc ‖x + r • u‖ ≤ ‖x‖ + ‖r • u‖ := norm_add_le _ _
          _ ≤ R_target + r := add_le_add hx hru
          _ ≤ R_mid := by linarith
      have hz_out : x + r • u ∈ Metric.closedBall (0 : Euc d) R_outer :=
        Metric.closedBall_subset_closedBall hR_mid_out.le hz_mid
      rw [hExt_eq _ hz_mid]
      have hcl := abs_le.mp (hclose (x + r • u) hz_out)
      have hconv_lb := (Optimization.mem_subdiffOn_iff hx_out).mp
        (gradient_mem_subdiffOn hf_conv hx_out (hf_smooth.1 x hx_out)) (x + r • u) hz_out
      have hsmooth_ub := apply_le_add_inner_add_half_sq_of_isAlphaSmoothOn
        (convex_closedBall 0 R_outer) hf_smooth hx_out hz_out
      rw [add_sub_cancel_left] at hconv_lb hsmooth_ub
      have hsq_le : ‖r • u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (r • u)]
      have hquad_le : (α / 2) * ‖r • u‖ ^ 2 ≤ α * r ^ 2 / 2 := by
        nlinarith [hα.le]
      dsimp only [gLow, gHigh]
      rw [inner_add_right]
      exact ⟨by linarith, by linarith⟩
    have hlow_eq : NonsmoothOptimization.ballSmoothedFun r gLow x = f x - ε := by
      have h := NonsmoothOptimization.ballSmoothedFun_affine r (gradient f x)
        (f x - ε - ⟪gradient f x, x⟫_ℝ) x
      simpa [gLow] using h
    have hhigh_eq : NonsmoothOptimization.ballSmoothedFun r gHigh x = f x + ε + α * r ^ 2 / 2 := by
      have h := NonsmoothOptimization.ballSmoothedFun_affine r (gradient f x)
        (f x + ε + α * r ^ 2 / 2 - ⟪gradient f x, x⟫_ℝ) x
      simpa [gHigh] using h
    refine ⟨?_, ?_⟩
    · rw [← hlow_eq, NonsmoothOptimization.ballSmoothedFun_def,
        NonsmoothOptimization.ballSmoothedFun_def]
      exact integral_mono_ae hlow_int hint_ext (hae_bounds.mono fun _ hu ↦ hu.1)
    · rw [← hhigh_eq, NonsmoothOptimization.ballSmoothedFun_def,
        NonsmoothOptimization.ballSmoothedFun_def]
      exact integral_mono_ae hint_ext hhigh_int (hae_bounds.mono fun _ hu ↦ hu.2)
  refine ⟨hsmooth_target, fun x hx ↦ (hval_bounds x hx).1, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hval_bounds x hx
  have hqr_nonneg : 0 ≤ α * r ^ 2 / 2 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Ball-domain randomized smoothing lemma (`lemma:smoothing` on `closedBall 0 (4 * R)`): if `h`
and `f` are convex on `closedBall 0 (4 * R)`, `f` is `α`-smooth on `closedBall 0 (4 * R)` (`0 < α`),
`|h - f| ≤ ε` on `closedBall 0 (4 * R)` with `0 ≤ ε ≤ α * R ^ 2` (`0 < R`), and `0 < r ≤ R`, then
on `closedBall 0 R`, `ballSmoothedFun r h` is `(4 * √(α * ε * d) / r + 3 * α * √d)`-smooth and
satisfies `f x - ε ≤ ballSmoothedFun r h x` and `|ballSmoothedFun r h x - f x| ≤ ε + α * r ^ 2 / 2`.
-/
theorem lemma_smoothing_onBall {d : ℕ} {h f : Euc d → ℝ} {R α ε r : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hε : 0 ≤ ε) (hεR : ε ≤ α * R ^ 2)
    (hr : 0 < r) (hrR : r ≤ R)
    (hh_conv : ConvexOn ℝ (Metric.closedBall 0 (4 * R)) h)
    (hf_conv : ConvexOn ℝ (Metric.closedBall 0 (4 * R)) f)
    (hf_smooth : IsAlphaSmoothOn (Metric.closedBall 0 (4 * R)) α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 (4 * R), |h z - f z| ≤ ε) :
    IsAlphaSmoothOn (Metric.closedBall 0 R)
        (4 * Real.sqrt (α * ε * d) / r + 3 * α * Real.sqrt d)
        (NonsmoothOptimization.ballSmoothedFun r h) ∧
      (∀ x ∈ Metric.closedBall 0 R, f x - ε ≤ NonsmoothOptimization.ballSmoothedFun r h x) ∧
      (∀ x ∈ Metric.closedBall 0 R,
        |NonsmoothOptimization.ballSmoothedFun r h x - f x| ≤ ε + α * r ^ 2 / 2) :=
  lemma_smoothing_general hR.le hα hε hr (by linarith) (by linarith)
    (two_mul_add_two_sqrt_div_le_four_mul hR hα hεR) hh_conv hf_conv hf_smooth hclose

/-- Randomized smoothing lemma (`lemma:smoothing`) for globally `α`-smooth convex `f` and
ball-convex `h` on `closedBall 0 (4 * R)` within `ε ≤ α * R ^ 2`: for `0 < r ≤ R`, on
`closedBall 0 R`, `ballSmoothedFun r h` is `(4 * √(α * ε * d) / r + 3 * α * √d)`-smooth and
satisfies `f x - ε ≤ ballSmoothedFun r h x` and `|ballSmoothedFun r h x - f x| ≤ ε + α * r ^ 2 / 2`.
-/
theorem lemma_smoothing {d : ℕ} {h f : Euc d → ℝ} {R α ε r : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hε : 0 ≤ ε) (hεR : ε ≤ α * R ^ 2)
    (hr : 0 < r) (hrR : r ≤ R)
    (hh_conv : ConvexOn ℝ (Metric.closedBall 0 (4 * R)) h)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : IsAlphaSmooth α f)
    (hclose : ∀ z ∈ Metric.closedBall 0 (4 * R), |h z - f z| ≤ ε) :
    IsAlphaSmoothOn (Metric.closedBall 0 R)
        (4 * Real.sqrt (α * ε * d) / r + 3 * α * Real.sqrt d)
        (NonsmoothOptimization.ballSmoothedFun r h) ∧
      (∀ x ∈ Metric.closedBall 0 R, f x - ε ≤ NonsmoothOptimization.ballSmoothedFun r h x) ∧
      (∀ x ∈ Metric.closedBall 0 R,
        |NonsmoothOptimization.ballSmoothedFun r h x - f x| ≤ ε + α * r ^ 2 / 2) :=
  lemma_smoothing_onBall hR hα hε hεR hr hrR hh_conv
    (hf_conv.subset (subset_univ _) (convex_closedBall 0 (4 * R)))
    (hf_smooth.isAlphaSmoothOn (Metric.closedBall 0 (4 * R))) hclose

end SmoothingAlmostSmooth

end Papers.arxiv_2406_00576
