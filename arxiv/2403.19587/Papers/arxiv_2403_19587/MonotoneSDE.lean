module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.EulerPerturbation
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.Gronwall

/-!
# Additive-Noise SDEs with Locally Lipschitz Monotone and Dissipative Drift

Pathwise strong well-posedness, exponential contraction, uniqueness, and non-explosive `L²`
moment estimates under standard Lean axioms for additive-noise stochastic differential equations
`dX_t = φ₁(X_t) dt + B dW_t` on `EuclideanSpace ℝ (Fin D)` with locally Lipschitz and
dissipative or strongly anti-monotone drift `φ₁`.

1. **Radial ball projection and monotonicity-preserving truncation (`ballProj`,
   `monotoneTruncDrift`)**: proves `1`-Lipschitzness of `ballProj z₀ R` on real inner-product
   spaces and shows `monotoneTruncDrift φ₁ z₀ R α` preserves both global Lipschitzness (from local
   Lipschitzness on `closedBall z₀ R`) and dissipativity / centered strong monotonicity.
2. **Global strong solutions (`SolvesAdditiveSDE`), contraction, and uniqueness**: defines
   continuous-path solutions on `[0, ∞)` with compatibility bridges to `IsAdditiveNoiseProcess`
   and `pathwiseFlow`, proving pathwise exponential contraction
   `‖X₁ t ω - X₂ t ω‖ ≤ exp (-α * t) * ‖ξ₁ ω - ξ₂ ω‖` and pathwise uniqueness under local
   Lipschitzness.
3. **Discrete Euler `L²` analysis, Kolmogorov maximal inequality, and global existence**: combines
   independent Brownian increments with initial data, proves the discrete Kolmogorov maximal
   inequality and `R`-uniform Euler exit-probability bounds, passes to the continuous flow via
   `EulerPerturbation` and dyadic density, and upgrades the truncated `L²` estimates to
   `SolvesAdditiveSDE` via Fatou's lemma.

## Main declarations

* `Papers.arxiv_2403_19587.ballProj`,
  `Papers.arxiv_2403_19587.monotoneTruncDrift`.
* `Papers.arxiv_2403_19587.SolvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.norm_sub_le_exp_of_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.integral_norm_sub_sq_le_exp_of_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.ae_eq_of_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.solvesAdditiveSDE_pathwiseFlow`.
* `Papers.arxiv_2403_19587.exists_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.exists_solvesAdditiveSDE_of_monotone`,
  `Papers.arxiv_2403_19587.memLp_two_of_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.integral_norm_sub_sq_le_of_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.integral_norm_sq_le_of_solvesAdditiveSDE`.

## Source correspondence

* `tIPLA_arxiv.tex` (`arXiv:2403.19587`):
  * Section 3.2 (line 241): existence and uniqueness of strong solutions for locally Lipschitz
    dissipative additive-noise SDEs.
  * Appendix A (`Lemma 1`, lines 862–886; `\label{Proof3}`, lines 1120–1158):
    uniform `L²` moment bounds and exponential contraction.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

/-! ### Part 1: Radial ball projection and monotonicity-preserving truncation -/

section RadialTruncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection onto the closed ball `closedBall z₀ R` in a real inner-product space
(`ballProj z₀ R z = z` when `‖z - z₀‖ ≤ R`, and `z₀ + (R / ‖z - z₀‖) • (z - z₀)` otherwise). -/
def ballProj (z₀ : E) (R : ℝ) (z : E) : E :=
  if ‖z - z₀‖ ≤ R then z else z₀ + (R / ‖z - z₀‖) • (z - z₀)

/-- Definitional formula for `ballProj`. -/
theorem ballProj_def (z₀ : E) (R : ℝ) (z : E) :
    ballProj z₀ R z = if ‖z - z₀‖ ≤ R then z else z₀ + (R / ‖z - z₀‖) • (z - z₀) := rfl

/-- On `closedBall z₀ R`, `ballProj z₀ R` is the identity map. -/
@[simp, grind =]
theorem ballProj_eq_of_mem {z₀ z : E} {R : ℝ} (hz : z ∈ closedBall z₀ R) :
    ballProj z₀ R z = z := by
  rw [mem_closedBall_iff_norm] at hz
  rw [ballProj_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

/-- At the center `z₀`, `ballProj z₀ R z₀ = z₀` whenever `0 ≤ R`. -/
@[grind =]
theorem ballProj_self (z₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ballProj z₀ R z₀ = z₀ :=
  ballProj_eq_of_mem (by simpa [mem_closedBall_iff_norm] using hR)

/-- When `0 ≤ R`, `ballProj z₀ R z` always lies in `closedBall z₀ R`. -/
theorem norm_sub_ballProj_le (z₀ : E) {R : ℝ} (hR : 0 ≤ R) (z : E) :
    ‖ballProj z₀ R z - z₀‖ ≤ R := by
  rw [ballProj_def]; split_ifs with hz
  · exact hz
  · have hpos : 0 < ‖z - z₀‖ := lt_of_le_of_lt hR (lt_of_not_ge hz)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le),
      div_mul_cancel₀ _ hpos.ne']

/-- Variational inequality characterizing `ballProj z₀ R` on a real inner-product space
(`0 ≤ R`). -/
theorem inner_sub_ballProj_le_zero (z₀ : E) {R : ℝ} (hR : 0 ≤ R) (u v : E) :
    ⟪u - ballProj z₀ R u, ballProj z₀ R v - ballProj z₀ R u⟫_ℝ ≤ 0 := by
  by_cases hu : ‖u - z₀‖ ≤ R
  · simp [ballProj_eq_of_mem (mem_closedBall_iff_norm.mpr hu)]
  · have hupos : 0 < ‖u - z₀‖ := lt_of_le_of_lt hR (lt_of_not_ge hu)
    have hpu : ballProj z₀ R u = z₀ + (R / ‖u - z₀‖) • (u - z₀) := by
      rw [ballProj_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    have hsplit : u - ballProj z₀ R u = (1 - R / ‖u - z₀‖) • (u - z₀) := by
      rw [hpu, sub_smul, one_smul]; abel
    have hvsplit : ballProj z₀ R v - ballProj z₀ R u =
        (ballProj z₀ R v - z₀) - (R / ‖u - z₀‖) • (u - z₀) := by rw [hpu]; abel
    rw [hsplit, hvsplit, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcs : ⟪u - z₀, ballProj z₀ R v - z₀⟫_ℝ ≤ ‖u - z₀‖ * R :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_sub_ballProj_le z₀ hR v) (norm_nonneg _))
    have hmul : (R / ‖u - z₀‖) * ‖u - z₀‖ ^ 2 = ‖u - z₀‖ * R := by field_simp [hupos.ne']
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((div_le_one hupos).mpr (le_of_not_ge hu))) (by linarith)

/-- Nonexpansiveness (`1`-Lipschitz property) of `ballProj z₀ R` for `0 ≤ R`. -/
theorem norm_ballProj_sub_le (z₀ : E) {R : ℝ} (hR : 0 ≤ R) (u v : E) :
    ‖ballProj z₀ R u - ballProj z₀ R v‖ ≤ ‖u - v‖ := by
  have h1 := inner_sub_ballProj_le_zero z₀ hR u v
  have h2 := inner_sub_ballProj_le_zero z₀ hR v u
  have h1' : 0 ≤ ⟪u - ballProj z₀ R u, ballProj z₀ R u - ballProj z₀ R v⟫_ℝ := by
    rw [← neg_sub (ballProj z₀ R v), inner_neg_right]; linarith
  have hid : u - v = (u - ballProj z₀ R u) - (v - ballProj z₀ R v) +
      (ballProj z₀ R u - ballProj z₀ R v) := by abel
  have hle : ‖ballProj z₀ R u - ballProj z₀ R v‖ ^ 2 ≤
      ‖u - v‖ * ‖ballProj z₀ R u - ballProj z₀ R v‖ := by
    calc ‖ballProj z₀ R u - ballProj z₀ R v‖ ^ 2
        ≤ ⟪u - v, ballProj z₀ R u - ballProj z₀ R v⟫_ℝ := by
          rw [hid, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]; linarith
      _ ≤ ‖u - v‖ * ‖ballProj z₀ R u - ballProj z₀ R v‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (ballProj z₀ R u - ballProj z₀ R v)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hle) hpos

/-- `ballProj z₀ R` is `1`-Lipschitz whenever `0 ≤ R`. -/
theorem lipschitzWith_ballProj (z₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (ballProj z₀ R) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm] using norm_ballProj_sub_le z₀ hR u v

/-- Residual nonexpansiveness: `‖(u - ballProj z₀ R u) - (v - ballProj z₀ R v)‖ ≤ ‖u - v‖`
for `0 ≤ R`. -/
theorem norm_sub_ballProj_sub_le (z₀ : E) {R : ℝ} (hR : 0 ≤ R) (u v : E) :
    ‖(u - ballProj z₀ R u) - (v - ballProj z₀ R v)‖ ≤ ‖u - v‖ := by
  have h1 := inner_sub_ballProj_le_zero z₀ hR u v
  have h2 := inner_sub_ballProj_le_zero z₀ hR v u
  have h1' : 0 ≤ ⟪u - ballProj z₀ R u, ballProj z₀ R u - ballProj z₀ R v⟫_ℝ := by
    rw [← neg_sub (ballProj z₀ R v), inner_neg_right]; linarith
  have hnonneg : 0 ≤ ⟪(u - ballProj z₀ R u) - (v - ballProj z₀ R v),
      ballProj z₀ R u - ballProj z₀ R v⟫_ℝ := by rw [inner_sub_left]; linarith
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdecomp : u - v = ((u - ballProj z₀ R u) - (v - ballProj z₀ R v)) +
      (ballProj z₀ R u - ballProj z₀ R v) := by abel
  rw [hdecomp, norm_add_sq_real]; nlinarith [sq_nonneg ‖ballProj z₀ R u - ballProj z₀ R v‖]

/-- Monotonicity- and dissipativity-preserving radial drift truncation around `z₀`:
`φ₁ (ballProj z₀ R z) - α • (z - ballProj z₀ R z)`. -/
def monotoneTruncDrift (φ₁ : E → E) (z₀ : E) (R α : ℝ) (z : E) : E :=
  φ₁ (ballProj z₀ R z) - α • (z - ballProj z₀ R z)

/-- Definitional formula for `monotoneTruncDrift`. -/
theorem monotoneTruncDrift_def (φ₁ : E → E) (z₀ : E) (R α : ℝ) (z : E) :
    monotoneTruncDrift φ₁ z₀ R α z = φ₁ (ballProj z₀ R z) - α • (z - ballProj z₀ R z) := rfl

/-- Inside `closedBall z₀ R`, `monotoneTruncDrift φ₁ z₀ R α` agrees identically with `φ₁`. -/
@[simp, grind =]
theorem monotoneTruncDrift_eq_of_mem (φ₁ : E → E) {z₀ z : E} {R : ℝ} (α : ℝ)
    (hz : z ∈ closedBall z₀ R) : monotoneTruncDrift φ₁ z₀ R α z = φ₁ z := by
  simp [monotoneTruncDrift_def, hz]

/-- At the center `z₀`, `monotoneTruncDrift φ₁ z₀ R α z₀ = φ₁ z₀` whenever `0 ≤ R`. -/
@[grind =]
theorem monotoneTruncDrift_self (φ₁ : E → E) (z₀ : E) {R : ℝ} (hR : 0 ≤ R) (α : ℝ) :
    monotoneTruncDrift φ₁ z₀ R α z₀ = φ₁ z₀ := by simp [hR]

/-- If `φ₁` is `L_R`-Lipschitz on `closedBall z₀ R` (`0 ≤ R`, `0 ≤ α`), then
`monotoneTruncDrift φ₁ z₀ R α` is globally `(L_R + α)`-Lipschitz. -/
theorem lipschitzWith_monotoneTruncDrift {φ₁ : E → E} {z₀ : E} {R α : ℝ} {L_R : ℝ≥0}
    (hR : 0 ≤ R) (hα : 0 ≤ α) (hφ₁ : LipschitzOnWith L_R φ₁ (closedBall z₀ R)) :
    LipschitzWith (L_R + Real.toNNReal α) (monotoneTruncDrift φ₁ z₀ R α) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_; rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖φ₁ (ballProj z₀ R u) - φ₁ (ballProj z₀ R v)‖ ≤ L_R * ‖u - v‖ := by
    have hd := hφ₁.dist_le_mul _ (mem_closedBall_iff_norm.mpr (norm_sub_ballProj_le z₀ hR u))
      _ (mem_closedBall_iff_norm.mpr (norm_sub_ballProj_le z₀ hR v))
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (norm_ballProj_sub_le z₀ hR u v) L_R.coe_nonneg)
  have h2 : ‖α • (u - ballProj z₀ R u) - α • (v - ballProj z₀ R v)‖ ≤ α * ‖u - v‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (norm_sub_ballProj_sub_le z₀ hR u v) hα
  rw [show monotoneTruncDrift φ₁ z₀ R α u - monotoneTruncDrift φ₁ z₀ R α v =
    (φ₁ (ballProj z₀ R u) - φ₁ (ballProj z₀ R v)) -
      (α • (u - ballProj z₀ R u) - α • (v - ballProj z₀ R v)) by
    simp [monotoneTruncDrift_def]; abel]
  refine (norm_sub_le _ _).trans ?_
  push_cast; rw [Real.coe_toNNReal α hα, add_mul]; exact add_le_add h1 h2

/-- Locally Lipschitz functions in proper spaces are Lipschitz on every closed ball, yielding
global Lipschitzness of `monotoneTruncDrift φ₁ z₀ R α`. -/
theorem exists_lipschitzWith_monotoneTruncDrift [ProperSpace E] {φ₁ : E → E}
    (hφ₁ : LocallyLipschitz φ₁) (z₀ : E) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) :
    ∃ K : ℝ≥0, LipschitzWith K (monotoneTruncDrift φ₁ z₀ R α) := by
  obtain ⟨L_R, hL⟩ := hφ₁.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall z₀ R)
  exact ⟨L_R + Real.toNNReal α, lipschitzWith_monotoneTruncDrift hR hα hL⟩

private lemma ballProj_outside_eq {z₀ z : E} {R : ℝ} (hz : ¬ ‖z - z₀‖ ≤ R) :
    ballProj z₀ R z - z₀ = (R / ‖z - z₀‖) • (z - z₀) ∧
      z - ballProj z₀ R z = (1 - R / ‖z - z₀‖) • (z - z₀) := by
  have hbp : ballProj z₀ R z = z₀ + (R / ‖z - z₀‖) • (z - z₀) := by
    rw [ballProj_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
  refine ⟨by rw [hbp, add_sub_cancel_left], ?_⟩; rw [hbp, sub_smul, one_smul]; abel

/-- Centered strong monotonicity preservation for `monotoneTruncDrift`: if
`⟪φ₁ u - φ₁ z₀, u - z₀⟫_ℝ ≤ -α * ‖u - z₀‖ ^ 2` on `closedBall z₀ R` (`0 ≤ R`), then
the same inequality holds globally for `monotoneTruncDrift φ₁ z₀ R α`. -/
theorem dissipative_monotoneTruncDrift_centered {φ₁ : E → E} {z₀ : E} {R : ℝ} (α : ℝ)
    (hR : 0 ≤ R)
    (hmono : ∀ u ∈ closedBall z₀ R, ⟪φ₁ u - φ₁ z₀, u - z₀⟫_ℝ ≤ -α * ‖u - z₀‖ ^ 2) (z : E) :
    ⟪monotoneTruncDrift φ₁ z₀ R α z - φ₁ z₀, z - z₀⟫_ℝ ≤ -α * ‖z - z₀‖ ^ 2 := by
  by_cases hz : ‖z - z₀‖ ≤ R
  · rw [monotoneTruncDrift_eq_of_mem φ₁ α (mem_closedBall_iff_norm.mpr hz)]
    exact hmono z (mem_closedBall_iff_norm.mpr hz)
  · have hr_pos : 0 < ‖z - z₀‖ := lt_of_le_of_lt hR (lt_of_not_ge hz)
    obtain ⟨hbp1, hbp2⟩ := ballProj_outside_eq hz
    rw [show monotoneTruncDrift φ₁ z₀ R α z - φ₁ z₀ =
        (φ₁ (ballProj z₀ R z) - φ₁ z₀) - α • (z - ballProj z₀ R z) by
        simp [monotoneTruncDrift_def]; abel,
      inner_sub_left, real_inner_smul_left, hbp2, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · have hbpz : ballProj z₀ 0 z = z₀ := by rw [← sub_eq_zero, hbp1, zero_div, zero_smul]
      rw [hbpz, sub_self, inner_zero_left, zero_div, sub_zero, zero_sub]; nlinarith
    · set s : ℝ := R / ‖z - z₀‖
      have hs_pos : 0 < s := div_pos hR_pos hr_pos
      have hm_ball := hmono _ (mem_closedBall_iff_norm.mpr (norm_sub_ballProj_le z₀ hR z))
      rw [hbp1, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow] at hm_ball
      have hm1 : ⟪φ₁ (ballProj z₀ R z) - φ₁ z₀, z - z₀⟫_ℝ ≤ -α * s * ‖z - z₀‖ ^ 2 :=
        le_of_mul_le_mul_left (by linarith) hs_pos
      nlinarith

/-- One-point monotonicity implies `b`-dissipativity with `b = ‖φ₁ z₀‖ ^ 2 / (2 * α)`. -/
theorem dissipative_of_monotone {φ₁ : E → E} {z₀ : E} {α : ℝ} (hα : 0 < α)
    (hmono : ∀ u, ⟪φ₁ u - φ₁ z₀, u - z₀⟫_ℝ ≤ -α * ‖u - z₀‖ ^ 2) (u : E) :
    ⟪φ₁ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + ‖φ₁ z₀‖ ^ 2 / (2 * α) := by
  have hm := hmono u; rw [inner_sub_left] at hm
  have hsq : 0 ≤ (α / 2) * (‖u - z₀‖ - ‖φ₁ z₀‖ / α) ^ 2 := by positivity
  rw [show (α / 2) * (‖u - z₀‖ - ‖φ₁ z₀‖ / α) ^ 2 =
      (α / 2) * ‖u - z₀‖ ^ 2 - ‖φ₁ z₀‖ * ‖u - z₀‖ + ‖φ₁ z₀‖ ^ 2 / (2 * α) by
    field_simp [hα.ne']; ring] at hsq
  linarith [real_inner_le_norm (φ₁ z₀) (u - z₀)]

/-- General `b`-dissipativity preservation for `monotoneTruncDrift` whenever `0 < R`, `0 ≤ α`,
and `b ≤ (α / 2) * R ^ 2`. -/
theorem dissipative_monotoneTruncDrift {φ₁ : E → E} {z₀ : E} {R α b : ℝ}
    (hR : 0 < R) (hα : 0 ≤ α) (hbR : b ≤ (α / 2) * R ^ 2)
    (hdissip : ∀ u ∈ closedBall z₀ R, ⟪φ₁ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b) (z : E) :
    ⟪monotoneTruncDrift φ₁ z₀ R α z, z - z₀⟫_ℝ ≤ -(α / 2) * ‖z - z₀‖ ^ 2 + b := by
  by_cases hz : ‖z - z₀‖ ≤ R
  · rw [monotoneTruncDrift_eq_of_mem φ₁ α (mem_closedBall_iff_norm.mpr hz)]
    exact hdissip z (mem_closedBall_iff_norm.mpr hz)
  · have hr_gt : R < ‖z - z₀‖ := lt_of_not_ge hz
    have hr_pos : 0 < ‖z - z₀‖ := hR.trans hr_gt
    obtain ⟨hbp1, hbp2⟩ := ballProj_outside_eq hz
    set r : ℝ := ‖z - z₀‖; set s : ℝ := R / r
    have hs_pos : 0 < s := div_pos hR hr_pos
    have hball := hdissip _ (mem_closedBall_iff_norm.mpr (norm_sub_ballProj_le z₀ hR.le z))
    rw [hbp1, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow] at hball
    have hinner1 : ⟪φ₁ (ballProj z₀ R z), z - z₀⟫_ℝ ≤ -(α / 2) * s * r ^ 2 + b / s :=
      le_of_mul_le_mul_left (by have := mul_div_cancel₀ b hs_pos.ne'; linarith) hs_pos
    have h2 : b ≤ α / 2 * r * R := hbR.trans <| by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_gt.le (by positivity)) hR.le
    have hpos_div : 0 ≤ (r - R) * (α / 2 * r * R - b) / R :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hr_gt.le) (sub_nonneg.mpr h2)) hR.le
    have hid : (-(α / 2) * r ^ 2 + b) -
        ((-(α / 2) * s * r ^ 2 + b / s) - α * (1 - s) * r ^ 2) =
        (r - R) * (α / 2 * r * R - b) / R := by
      dsimp only [s]; field_simp [hr_pos.ne', hR.ne']; ring
    rw [monotoneTruncDrift_def, inner_sub_left, real_inner_smul_left, hbp2, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith

end RadialTruncation

/-! ### Part 2: Global strong solutions, contraction, and pathwise uniqueness -/

section SolutionsAndUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] {D M : ℕ}

/-- A stochastic process `X : ℝ → Ω → EuclideanSpace ℝ (Fin D)` is a global strong solution on
`[0, ∞)` of the additive-noise SDE `dX_t = φ₁(X_t) dt + B dW_t` with initial state `ξ` under `P`
if every `X t` is measurable and `P`-almost every path `t ↦ X t ω` is continuous on `[0, ∞)` and
satisfies `X t ω = ξ ω + (∫ s in 0..t, φ₁ (X s ω)) + Matrix.toEuclideanLin B (W t ω)` for all
`t ≥ 0`. -/
def SolvesAdditiveSDE (ξ : Ω → EuclideanSpace ℝ (Fin D))
    (φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (B : Matrix (Fin D) (Fin M) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin M)) (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin D)) : Prop :=
  (∀ t, Measurable (X t)) ∧
    (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Ici 0) ∧
      ∀ t ≥ 0, X t ω = ξ ω + (∫ s in (0 : ℝ)..t, φ₁ (X s ω)) + Matrix.toEuclideanLin B (W t ω))

/-- Definitional formula for `SolvesAdditiveSDE`. -/
theorem solvesAdditiveSDE_def (ξ : Ω → EuclideanSpace ℝ (Fin D))
    (φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (B : Matrix (Fin D) (Fin M) ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin M))
    (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin D)) :
    SolvesAdditiveSDE ξ φ₁ B W P X =
      ((∀ t, Measurable (X t)) ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Ici 0) ∧
          ∀ t ≥ 0, X t ω =
            ξ ω + (∫ s in (0 : ℝ)..t, φ₁ (X s ω)) + Matrix.toEuclideanLin B (W t ω))) := rfl

/-- Characterization equivalence for `SolvesAdditiveSDE`. -/
@[simp, grind =]
theorem solvesAdditiveSDE_iff {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {B : Matrix (Fin D) (Fin M) ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)} :
    SolvesAdditiveSDE ξ φ₁ B W P X ↔
      (∀ t, Measurable (X t)) ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Ici 0) ∧
          ∀ t ≥ 0, X t ω =
            ξ ω + (∫ s in (0 : ℝ)..t, φ₁ (X s ω)) + Matrix.toEuclideanLin B (W t ω)) := Iff.rfl

/-- Every time evaluation `X t` of a `SolvesAdditiveSDE` solution is measurable. -/
theorem SolvesAdditiveSDE.measurable_eval {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {B : Matrix (Fin D) (Fin M) ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX : SolvesAdditiveSDE ξ φ₁ B W P X) (t : ℝ) : Measurable (X t) := hX.1 t

/-- Initial condition `X 0 ω = ξ ω` for `P`-a.e. `ω` when `W 0 ω = 0` almost surely. -/
theorem SolvesAdditiveSDE.apply_zero_ae {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {B : Matrix (Fin D) (Fin M) ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX : SolvesAdditiveSDE ξ φ₁ B W P X) (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0) :
    ∀ᵐ ω ∂P, X 0 ω = ξ ω := by
  filter_upwards [hX.2, hW0] with ω hω h0; simpa [h0] using hω.2 0 le_rfl

/-- Compatibility bridge from `IsAdditiveNoiseProcess` on every `[0, T]` (`T ≥ 0`) to
`SolvesAdditiveSDE`. -/
theorem SolvesAdditiveSDE.of_forall_isAdditiveNoiseProcess
    {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {B : Matrix (Fin D) (Fin M) ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX_meas : ∀ t, Measurable (X t))
    (hproc : ∀ T : ℝ, 0 ≤ T → IsAdditiveNoiseProcess T ξ φ₁ id B W X) :
    SolvesAdditiveSDE ξ φ₁ B W P X := by
  refine ⟨hX_meas, .of_forall fun ω ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ (hproc t ht).eq_add_integral
      ⟨ht, le_rfl⟩ ω⟩⟩
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
  exact ((hproc (t + 1) (by linarith [show (0 : ℝ) ≤ t from ht])).continuousOn_path ω t
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Compatibility bridge from `SolvesAdditiveSDE` to pathwise `SolvesAdditiveIntegralEqOn` on
every `[0, T]`. -/
theorem SolvesAdditiveSDE.ae_solvesAdditiveIntegralEqOn
    {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {B : Matrix (Fin D) (Fin M) ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX : SolvesAdditiveSDE ξ φ₁ B W P X) (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ T : ℝ,
      SolvesAdditiveIntegralEqOn T φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s ω)) (ξ ω)
        (fun t ↦ X t ω) := by
  filter_upwards [hX.2, hW0] with ω ⟨hcont, heq⟩ h0 T
  refine solvesAdditiveIntegralEqOn_iff.mpr ⟨hcont.mono fun _ ht ↦ ht.1, fun t ht ↦ ?_⟩
  simpa [h0] using heq t ht.1

/-- Positive non-vacuity witness: for zero drift, `ξ + B W` solves `SolvesAdditiveSDE`. -/
theorem solvesAdditiveSDE_zero_drift {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    (hξ : Measurable ξ) (B : Matrix (Fin D) (Fin M) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} {P : Measure Ω} (hW : IsStandardBrownianVec W P) :
    SolvesAdditiveSDE ξ 0 B W P (fun t ω ↦ ξ ω + Matrix.toEuclideanLin B (W t ω)) :=
  ⟨fun t ↦ hξ.add ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
    (hW.measurable_eval t)), .of_forall fun ω ↦ ⟨continuousOn_const.add
    (((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
      (hW.continuous_path ω)).continuousOn), fun t _ ↦ by simp⟩⟩

/-- Negative non-vacuity witness (`D ≥ 1`): the constant process `1` fails `SolvesAdditiveSDE`
with `ξ = 0`. -/
theorem exists_not_solvesAdditiveSDE (hD : 0 < D) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin D)),
      (∀ t, Measurable (X t)) ∧
      ¬ SolvesAdditiveSDE 0 0 (0 : Matrix (Fin D) (Fin M) ℝ) (fun _ _ ↦ 0) P X := by
  refine ⟨ℝ, inferInstance, Measure.dirac 0, inferInstance,
    fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1, fun _ ↦ measurable_const, fun h ↦ ?_⟩
  obtain ⟨ω, hω⟩ := (h.apply_zero_ae (.of_forall fun _ ↦ rfl)).exists
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v ⟨0, hD⟩) hω; norm_num at h0

/-- **Pathwise exponential contraction** for two `SolvesAdditiveSDE` solutions sharing `(φ₁, B, W)`
with continuous `α`-strongly anti-monotone drift `φ₁`:
`‖X₁ t ω - X₂ t ω‖ ≤ exp (-α * t) * ‖ξ₁ ω - ξ₂ ω‖` for `P`-a.e. `ω` and all `t ≥ 0`. -/
theorem norm_sub_le_exp_of_solvesAdditiveSDE {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {α : ℝ}
    (hφ₁_cont : Continuous φ₁)
    (hφ₁_mono : ∀ u v, ⟪φ₁ u - φ₁ v, u - v⟫_ℝ ≤ -α * ‖u - v‖ ^ 2)
    {B : Matrix (Fin D) (Fin M) ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {P : Measure Ω} {X₁ X₂ : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX₁ : SolvesAdditiveSDE ξ₁ φ₁ B W P X₁) (hX₂ : SolvesAdditiveSDE ξ₂ φ₁ B W P X₂) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, ‖X₁ t ω - X₂ t ω‖ ≤ Real.exp (-α * t) * ‖ξ₁ ω - ξ₂ ω‖ := by
  filter_upwards [hX₁.2, hX₂.2] with ω ⟨hc₁, heq₁⟩ ⟨hc₂, heq₂⟩
  let h : ℝ → EuclideanSpace ℝ (Fin D) :=
    fun s ↦ φ₁ (X₁ (max s 0) ω) - φ₁ (X₂ (max s 0) ω)
  have hh_cont : Continuous h :=
    (hφ₁_cont.comp (hc₁.comp_continuous (continuous_id.max continuous_const) fun s ↦
      le_max_right s 0)).sub
      (hφ₁_cont.comp (hc₂.comp_continuous (continuous_id.max continuous_const) fun s ↦
        le_max_right s 0))
  let g : ℝ → EuclideanSpace ℝ (Fin D) := fun t ↦ (ξ₁ ω - ξ₂ ω) + ∫ s in (0 : ℝ)..t, h s
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (h t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 t)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hh_cont.continuousAt).const_add
        (ξ₁ ω - ξ₂ ω)
  have hg_eq : ∀ t ≥ 0, g t = X₁ t ω - X₂ t ω := fun t ht ↦ by
    have hcongr : ∫ s in (0 : ℝ)..t, h s = ∫ s in (0 : ℝ)..t, (φ₁ (X₁ s ω) - φ₁ (X₂ s ω)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; simp [h, max_eq_left hs.1]
    have hi₁ : IntervalIntegrable (fun s ↦ φ₁ (X₁ s ω)) volume 0 t :=
      (hφ₁_cont.comp_continuousOn
        (hc₁.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
    have hi₂ : IntervalIntegrable (fun s ↦ φ₁ (X₂ s ω)) volume 0 t :=
      (hφ₁_cont.comp_continuousOn
        (hc₂.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
    dsimp only [g]; rw [heq₁ t ht, heq₂ t ht, hcongr, intervalIntegral.integral_sub hi₁ hi₂]; abel
  have hsq_le : ∀ t ∈ Ici (0 : ℝ), 2 * ⟪g t, h t⟫_ℝ ≤ -(2 * α) * ‖g t‖ ^ 2 := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht; rw [hg_eq t ht0]; simp only [h, max_eq_left ht0]
    rw [real_inner_comm]; linarith [hφ₁_mono (X₁ t ω) (X₂ t ω)]
  intro t ht
  have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
    (fun t _ ↦ (hg_deriv t).norm_sq) hsq_le ht
  rw [sub_zero, hg_eq t ht] at hgron
  simp only [g, intervalIntegral.integral_same, add_zero] at hgron
  have heq0 : (‖ξ₁ ω - ξ₂ ω‖ ^ 2) * Real.exp (-(2 * α * t)) =
      (Real.exp (-α * t) * ‖ξ₁ ω - ξ₂ ω‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa [heq0] using hgron)

/-- **`L²` exponential contraction** for two `SolvesAdditiveSDE` solutions sharing `(φ₁, B, W)`:
`∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂P ≤ exp (-2 * α * t) * ∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P`. -/
theorem integral_norm_sub_sq_le_exp_of_solvesAdditiveSDE
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {α : ℝ}
    (hφ₁_cont : Continuous φ₁)
    (hφ₁_mono : ∀ u v, ⟪φ₁ u - φ₁ v, u - v⟫_ℝ ≤ -α * ‖u - v‖ ^ 2)
    {B : Matrix (Fin D) (Fin M) ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {P : Measure Ω} {X₁ X₂ : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hX₁ : SolvesAdditiveSDE ξ₁ φ₁ B W P X₁) (hX₂ : SolvesAdditiveSDE ξ₂ φ₁ B W P X₂)
    (hξ : MemLp (fun ω ↦ ξ₁ ω - ξ₂ ω) 2 P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂P ≤
      Real.exp (-2 * α * t) * ∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P := by
  have hint_rhs : Integrable (fun ω ↦ Real.exp (-2 * α * t) * ‖ξ₁ ω - ξ₂ ω‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm hξ.aestronglyMeasurable).mp hξ).const_mul _
  have hae : ∀ᵐ ω ∂P, ‖X₁ t ω - X₂ t ω‖ ^ 2 ≤
      Real.exp (-2 * α * t) * ‖ξ₁ ω - ξ₂ ω‖ ^ 2 := by
    filter_upwards [norm_sub_le_exp_of_solvesAdditiveSDE hφ₁_cont hφ₁_mono hX₁ hX₂] with ω hω
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 2
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    rwa [show ((2 : ℕ) : ℝ) * (-α * t) = -2 * α * t by push_cast; ring] at h1
  have hint_lhs : Integrable (fun ω ↦ ‖X₁ t ω - X₂ t ω‖ ^ 2) P :=
    hint_rhs.mono'
      ((((hX₁.measurable_eval t).sub (hX₂.measurable_eval t)).norm).pow_const
        2).aestronglyMeasurable
      (hae.mono fun ω hω ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω)
  exact (integral_mono_ae hint_lhs hint_rhs hae).trans_eq (integral_const_mul _ _)

/-- **Pathwise uniqueness** of `SolvesAdditiveSDE` under locally Lipschitz drift `φ₁`:
if `ξ₁ =ᵐ[P] ξ₂`, then `∀ᵐ ω ∂P, ∀ t ≥ 0, X₁ t ω = X₂ t ω`. -/
theorem ae_eq_of_solvesAdditiveSDE {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hφ₁ : LocallyLipschitz φ₁) {B : Matrix (Fin D) (Fin M) ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} {P : Measure Ω}
    {X₁ X₂ : ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    (hξ : ξ₁ =ᵐ[P] ξ₂)
    (hX₁ : SolvesAdditiveSDE ξ₁ φ₁ B W P X₁) (hX₂ : SolvesAdditiveSDE ξ₂ φ₁ B W P X₂) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, X₁ t ω = X₂ t ω := by
  filter_upwards [hξ, hX₁.2, hX₂.2] with ω hξω ⟨hc₁, heq₁⟩ ⟨hc₂, heq₂⟩ t ht
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc₁.mono Icc_subset_Ici_self : ContinuousOn (fun s ↦ X₁ s ω) (Icc 0 t))
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc₂.mono Icc_subset_Ici_self : ContinuousOn (fun s ↦ X₂ s ω) (Icc 0 t))
  obtain ⟨L_R, hL_R⟩ := hφ₁.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) (max (max R₁ R₂) 0))
  have hcont_diff : ContinuousOn (fun s ↦ ‖X₁ s ω - X₂ s ω‖) (Icc 0 t) :=
    ((hc₁.sub hc₂).mono Icc_subset_Ici_self).norm
  have hgron : ∀ u ∈ Icc 0 t, ‖X₁ u ω - X₂ u ω‖ ≤
      0 + (L_R : ℝ) * ∫ s in (0 : ℝ)..u, ‖X₁ s ω - X₂ s ω‖ := fun u hu ↦ by
    have hi₁ : IntervalIntegrable (fun s ↦ φ₁ (X₁ s ω)) volume 0 u :=
      (hφ₁.continuous.comp_continuousOn
        (hc₁.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hu.1
    have hi₂ : IntervalIntegrable (fun s ↦ φ₁ (X₂ s ω)) volume 0 u :=
      (hφ₁.continuous.comp_continuousOn
        (hc₂.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hu.1
    have hin : IntervalIntegrable (fun s ↦ (L_R : ℝ) * ‖X₁ s ω - X₂ s ω‖) volume 0 u :=
      ((hcont_diff.mono (Icc_subset_Icc_right hu.2)).const_mul _).intervalIntegrable_of_Icc hu.1
    rw [show X₁ u ω - X₂ u ω = ∫ s in (0 : ℝ)..u, (φ₁ (X₁ s ω) - φ₁ (X₂ s ω)) by
        rw [heq₁ u hu.1, heq₂ u hu.1, hξω, intervalIntegral.integral_sub hi₁ hi₂]; abel,
      zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hu.1 (.of_forall fun s hs ↦ ?_) hin
    have hsT : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.trans hu.2⟩
    simpa [dist_eq_norm] using hL_R.dist_le_mul (X₁ s ω)
      (mem_closedBall_zero_iff.mpr ((hR₁ s hsT).trans ((le_max_left _ _).trans (le_max_left _ _))))
      (X₂ s ω)
      (mem_closedBall_zero_iff.mpr ((hR₂ s hsT).trans ((le_max_right _ _).trans (le_max_left _ _))))
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hcont_diff L_R.coe_nonneg hgron t
    ⟨ht, le_rfl⟩
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-! ### Pathwise flow measurability and globally Lipschitz `SolvesAdditiveSDE` bridge -/

private lemma measurable_eulerGridState_rand {h : ℝ} {φ₁ : EuclideanSpace ℝ (Fin D) →
    EuclideanSpace ℝ (Fin D)} (hφ₁ : Measurable φ₁) (B : Matrix (Fin D) (Fin M) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} (hW_meas : ∀ t, Measurable (W t))
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : Measurable ξ) (k : ℕ) :
    Measurable (fun ω ↦ eulerGridState h φ₁ B (fun s ↦ W s ω) (ξ ω) k) := by
  induction k with
  | zero => simpa only [eulerGridState_zero] using hξ
  | succ k ih =>
    simp only [eulerGridState_succ]
    exact (ih.add ((hφ₁.comp ih).const_smul h)).add
      ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
        ((hW_meas (((k : ℝ) + 1) * h)).sub (hW_meas ((k : ℝ) * h))))

private lemma measurable_uncurry_eulerProcess_rand {h : ℝ} {φ₁ : EuclideanSpace ℝ (Fin D) →
    EuclideanSpace ℝ (Fin D)} (hφ₁ : Measurable φ₁) (B : Matrix (Fin D) (Fin M) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_meas : ∀ t, Measurable (W t))
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : Measurable ξ) :
    Measurable (Function.uncurry fun t ω ↦ eulerProcess h φ₁ B W (ξ ω) t ω) := by
  have hW_unc : Measurable (Function.uncurry W) :=
    measurable_uncurry_of_continuous_of_measurable hW_cont hW_meas
  have h_grid_prod :
      Measurable (fun p : ℕ × Ω ↦ eulerGridState h φ₁ B (fun s ↦ W s p.2) (ξ p.2) p.1) :=
    measurable_from_prod_countable_right fun k ↦
      measurable_eulerGridState_rand hφ₁ B hW_meas hξ k
  have h_grid := h_grid_prod.comp (((measurable_fst.div_const h).nat_floor).prodMk measurable_snd)
  have h_χ : Measurable (fun p : ℝ × Ω ↦ eulerGridFloor h p.1) :=
    (measurable_eulerGridFloor h).comp measurable_fst
  have hfun : (Function.uncurry fun t ω ↦ eulerProcess h φ₁ B W (ξ ω) t ω) = fun p : ℝ × Ω ↦
      eulerGridState h φ₁ B (fun s ↦ W s p.2) (ξ p.2) ⌊p.1 / h⌋₊ +
        (p.1 - eulerGridFloor h p.1) •
          φ₁ (eulerGridState h φ₁ B (fun s ↦ W s p.2) (ξ p.2) ⌊p.1 / h⌋₊) +
        Matrix.toEuclideanLin B (W p.1 p.2 - W (eulerGridFloor h p.1) p.2) := by
    ext ⟨t, ω⟩ i; simp [eulerProcess_apply, eulerProcessPath_def]
  rw [hfun]
  exact (h_grid.add ((measurable_fst.sub h_χ).smul (hφ₁.comp h_grid))).add
    ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      (hW_unc.sub (hW_unc.comp (h_χ.prodMk measurable_snd))))

private def linHat (h : ℝ) (k : ℕ) (s : ℝ) : ℝ := max 0 (1 - |s / h - k|)

private def linInterpPath (n : ℕ) (t : ℝ)
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin D)) (s : ℝ) : EuclideanSpace ℝ (Fin D) :=
  ∑ k : Fin (n + 2), linHat (t / ((n : ℝ) + 1)) k.1 s • v k

private lemma linHat_nonneg_le_one (h : ℝ) (k : ℕ) (s : ℝ) :
    0 ≤ linHat h k s ∧ linHat h k s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (abs_nonneg _))⟩

private lemma linInterpPath_continuous (n : ℕ) (t : ℝ)
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin D)) : Continuous (linInterpPath n t v) := by
  unfold linInterpPath linHat; fun_prop

private lemma linInterpPath_zero (n : ℕ) {t : ℝ} (ht : 0 < t)
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin D)) : linInterpPath n t v 0 = v 0 := by
  have hh : 0 < t / ((n : ℝ) + 1) := by positivity
  simp only [linInterpPath, linHat, zero_div, zero_sub, abs_neg]
  rw [Finset.sum_eq_single (0 : Fin (n + 2))]
  · simp
  · intro k _ hk0
    have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
    rw [abs_of_nonneg (by positivity), max_eq_left (by linarith), zero_smul]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma linHat_sum_eq_one {n : ℕ} {h : ℝ} (hh : 0 < h) {s : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ ((n : ℝ) + 1) * h) : ∑ k : Fin (n + 2), linHat h k.1 s = 1 := by
  set u : ℝ := s / h
  have hu0 : 0 ≤ u := div_nonneg hs0 hh.le
  have hu_le : u ≤ (n : ℝ) + 1 := (div_le_iff₀ hh).mpr hst
  rcases eq_or_lt_of_le hu_le with hu_eq | hu_lt
  · rw [Finset.sum_eq_single (Fin.last (n + 1))]
    · simp [linHat, ← show u = s / h from rfl, hu_eq]
    · intro k _ hkl
      have hkn : (k.1 : ℝ) ≤ n := by
        exact_mod_cast Nat.lt_succ_iff.mp (lt_of_le_of_ne (Fin.is_le k) (Fin.val_ne_of_ne hkl))
      simp only [linHat, ← show u = s / h from rfl, hu_eq]
      exact max_eq_left (by rw [abs_of_nonneg (by linarith)]; linarith)
    · intro hl; exact absurd (Finset.mem_univ _) hl
  · set m : ℕ := ⌊u⌋₊
    have hm_lt : m < n + 1 := (Nat.floor_lt hu0).mpr (by exact_mod_cast hu_lt)
    have hmu : (m : ℝ) ≤ u := Nat.floor_le hu0
    have hum : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    let k₀ : Fin (n + 2) := ⟨m, by omega⟩
    let k₁ : Fin (n + 2) := ⟨m + 1, by omega⟩
    have hk01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
    have hzero : ∀ k : Fin (n + 2), k ≠ k₀ → k ≠ k₁ → linHat h k.1 s = 0 := fun k h0 h1 ↦ by
      have hk_ne₀ : k.1 ≠ m := fun h ↦ h0 (Fin.ext h)
      have hk_ne₁ : k.1 ≠ m + 1 := fun h ↦ h1 (Fin.ext h)
      simp only [linHat]; change max 0 (1 - |u - k.1|) = 0; refine max_eq_left ?_
      rcases Nat.lt_or_gt_of_ne hk_ne₀ with hlt | hgt
      · have hle : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hge : (m : ℝ) + 2 ≤ k.1 := by exact_mod_cast Nat.lt_of_le_of_ne hgt hk_ne₁.symm
        rw [abs_of_nonpos (by linarith)]; linarith
    have hsum : ∑ k : Fin (n + 2), linHat h k.1 s = linHat h k₀.1 s + linHat h k₁.1 s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k₁⟩),
        Finset.sum_eq_zero fun k hk ↦ ?_, add_zero]
      have h1 := Finset.mem_erase.mp hk
      exact hzero k (Finset.mem_erase.mp h1.2).1 h1.1
    rw [hsum]
    have hA : linHat h k₀.1 s = 1 - (u - m) := by
      simp only [linHat, k₀]; change max 0 (1 - |u - m|) = 1 - (u - m)
      rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
    have hB : linHat h k₁.1 s = u - m := by
      simp only [linHat, k₁]; change max 0 (1 - |u - (m + 1 : ℕ)|) = u - m
      push_cast; rw [abs_of_nonpos (by linarith)]
      exact (max_eq_right (by linarith)).trans (by ring)
    rw [hA, hB]; ring

private lemma pathwiseFlow_neg_eq {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁) {w : ℝ → EuclideanSpace ℝ (Fin D)} (hw : Continuous w)
    (x : EuclideanSpace ℝ (Fin D)) {t : ℝ} (ht : t ≤ 0) :
    pathwiseFlow φ₁ w x t = pathwiseFlow (fun y ↦ -φ₁ y) (fun s ↦ w (-s)) x (-t) := by
  let w_neg : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦ w (-s)
  have hw_neg : Continuous w_neg := hw.comp continuous_neg
  have hsol : SolvesAdditiveIntegralEqOn (-t) (fun y ↦ -φ₁ y) w_neg x
      (fun s ↦ pathwiseFlow φ₁ w x (-s)) := by
    refine solvesAdditiveIntegralEqOn_iff.mpr
      ⟨((continuous_pathwiseFlow φ₁ hw x).comp continuous_neg).continuousOn, fun s _ ↦ ?_⟩
    rw [pathwiseFlow_eq_integral hφ₁ hw x (-s)]
    have hcomp := intervalIntegral.integral_comp_neg (fun r ↦ φ₁ (pathwiseFlow φ₁ w x r))
      (a := 0) (b := s)
    simp only [neg_zero] at hcomp
    rw [intervalIntegral.integral_symm (-s) 0, ← hcomp, intervalIntegral.integral_neg]
    simp [w_neg]
  simpa only [neg_neg, Pi.neg_def] using
    eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ₁.neg hw_neg hsol ⟨by linarith, le_rfl⟩

private lemma continuous_pathwiseFlow_linInterpPath
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun p : EuclideanSpace ℝ (Fin D) × (Fin (n + 2) → EuclideanSpace ℝ (Fin D)) ↦
      pathwiseFlow ψ (linInterpPath n s p.2) p.1 s) := by
  rw [Metric.continuous_iff]; intro ⟨x₁, v₁⟩ ε hε
  let C : ℝ := (1 + 2 * ((n : ℝ) + 2)) * Real.exp ((K' : ℝ) * s) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun ⟨x₂, v₂⟩ hp ↦ ?_⟩
  have hlin_sub : ∀ r, ‖linInterpPath n s v₁ r - linInterpPath n s v₂ r‖ ≤
      ((n : ℝ) + 2) * dist v₁ v₂ := fun r ↦ by
    rw [show linInterpPath n s v₁ r - linInterpPath n s v₂ r =
        ∑ k : Fin (n + 2), linHat (s / ((n : ℝ) + 1)) k.1 r • (v₁ k - v₂ k) by
      simp [linInterpPath, Finset.sum_sub_distrib, smul_sub]]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin (n + 2), ‖linHat (s / ((n : ℝ) + 1)) k.1 r • (v₁ k - v₂ k)‖
        ≤ ∑ _k : Fin (n + 2), dist v₁ v₂ := Finset.sum_le_sum fun k _ ↦ by
          have hb := linHat_nonneg_le_one (s / ((n : ℝ) + 1)) k.1 r
          rw [norm_smul, Real.norm_of_nonneg hb.1, ← dist_eq_norm]
          exact (mul_le_mul hb.2 (dist_le_pi_dist v₁ v₂ k) dist_nonneg zero_le_one).trans_eq
            (one_mul _)
      _ = ((n : ℝ) + 2) * dist v₁ v₂ := by simp
  have hw_sub : ∀ r ∈ Icc 0 s,
      ‖(linInterpPath n s v₁ r - linInterpPath n s v₁ 0) -
        (linInterpPath n s v₂ r - linInterpPath n s v₂ 0)‖ ≤
        2 * ((n : ℝ) + 2) * dist v₁ v₂ := fun r _ ↦ by
    rw [show (linInterpPath n s v₁ r - linInterpPath n s v₁ 0) -
        (linInterpPath n s v₂ r - linInterpPath n s v₂ 0) =
        (linInterpPath n s v₁ r - linInterpPath n s v₂ r) -
          (linInterpPath n s v₁ 0 - linInterpPath n s v₂ 0) by abel]
    linarith [norm_sub_le (linInterpPath n s v₁ r - linInterpPath n s v₂ r)
      (linInterpPath n s v₁ 0 - linInterpPath n s v₂ 0), hlin_sub r, hlin_sub 0]
  have hfl := norm_pathwiseFlow_sub_le (T := s) le_rfl hψ hψ (fun _ ↦ by simp)
    (linInterpPath_continuous n s v₁) (linInterpPath_continuous n s v₂)
    hw_sub x₁ x₂ ⟨hs, le_rfl⟩
  rw [Prod.dist_eq] at hp
  have hlt1 : dist x₁ x₂ < ε / C := by rw [dist_comm]; exact (le_max_left _ _).trans_lt hp
  have hlt2 : dist v₁ v₂ < ε / C := by rw [dist_comm]; exact (le_max_right _ _).trans_lt hp
  have hmul : 2 * ((n : ℝ) + 2) * dist v₁ v₂ ≤ 2 * ((n : ℝ) + 2) * (ε / C) :=
    mul_le_mul_of_nonneg_left hlt2.le (by positivity)
  have hsum_lt : ‖x₁ - x₂‖ + 2 * ((n : ℝ) + 2) * dist v₁ v₂ <
      (1 + 2 * ((n : ℝ) + 2)) * (ε / C) := by
    rw [← dist_eq_norm]; linarith
  calc dist (pathwiseFlow ψ (linInterpPath n s v₂) x₂ s)
          (pathwiseFlow ψ (linInterpPath n s v₁) x₁ s)
      = ‖pathwiseFlow ψ (linInterpPath n s v₁) x₁ s -
          pathwiseFlow ψ (linInterpPath n s v₂) x₂ s‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ (‖x₁ - x₂‖ + 2 * ((n : ℝ) + 2) * dist v₁ v₂) * Real.exp ((K' : ℝ) * s) := by
        simpa using hfl
    _ < (1 + 2 * ((n : ℝ) + 2)) * (ε / C) * Real.exp ((K' : ℝ) * s) :=
        mul_lt_mul_of_pos_right hsum_lt (Real.exp_pos _)
    _ ≤ ε := by
        rw [show (1 + 2 * ((n : ℝ) + 2)) * (ε / C) * Real.exp ((K' : ℝ) * s) =
            ε * (((1 + 2 * ((n : ℝ) + 2)) * Real.exp ((K' : ℝ) * s)) / C) by ring]
        exact mul_le_of_le_one_right hε.le ((div_le_one hC).mpr (by dsimp [C]; linarith))

private lemma measurable_comp_continuous_prod_pi {E : Type*}
    [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {F : E × (Fin m → E) → E} (hF : Continuous F)
    {g : Ω → E} (hg : Measurable g) {u : Fin m → Ω → E} (hu : ∀ k, Measurable (u k)) :
    Measurable (fun ω ↦ F (g ω, fun k ↦ u k ω)) :=
  hF.measurable.comp (hg.prodMk (measurable_pi_iff.mpr hu))

private lemma measurable_linInterpFlow_comp
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) (B : Matrix (Fin D) (Fin M) ℝ)
    {V : ℝ → Ω → EuclideanSpace ℝ (Fin M)} (hV_meas : ∀ t, Measurable (V t))
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : Measurable ξ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ pathwiseFlow ψ (linInterpPath n s fun k : Fin (n + 2) ↦
      Matrix.toEuclideanLin B (V (k.1 * (s / ((n : ℝ) + 1))) ω)) (ξ ω) s) :=
  let hB_meas : Measurable (Matrix.toEuclideanLin B) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable
  measurable_comp_continuous_prod_pi
    (F := fun p : EuclideanSpace ℝ (Fin D) × (Fin (n + 2) → EuclideanSpace ℝ (Fin D)) ↦
      pathwiseFlow ψ (linInterpPath n s p.2) p.1 s)
    (continuous_pathwiseFlow_linInterpPath hψ n hs) hξ
    (fun k ↦ hB_meas.comp (hV_meas (k.1 * (s / ((n : ℝ) + 1)))))

private lemma measurable_pathwiseFlow_brownian_pos
    {ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K' : ℝ≥0}
    (hψ : LipschitzWith K' ψ) (B : Matrix (Fin D) (Fin M) ℝ)
    {V : ℝ → Ω → EuclideanSpace ℝ (Fin M)} (hV0 : ∀ ω, V 0 ω = 0)
    (hV_cont : ∀ ω, Continuous (fun t ↦ V t ω)) (hV_meas : ∀ t, Measurable (V t))
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : Measurable ξ) {s : ℝ} (hs : 0 < s) :
    Measurable (fun ω ↦
      pathwiseFlow ψ (fun r ↦ Matrix.toEuclideanLin B (V r ω)) (ξ ω) s) := by
  let bV : Ω → ℝ → EuclideanSpace ℝ (Fin D) := fun ω r ↦ Matrix.toEuclideanLin B (V r ω)
  have hbV0 : ∀ ω, bV ω 0 = 0 := fun ω ↦ by simp [bV, hV0 ω]
  have hbV_cont : ∀ ω, Continuous (bV ω) := fun ω ↦
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hV_cont ω)
  let Φ : ℕ → Ω → EuclideanSpace ℝ (Fin D) := fun n ω ↦
    pathwiseFlow ψ (linInterpPath n s fun k ↦ bV ω (k.1 * (s / ((n : ℝ) + 1)))) (ξ ω) s
  have hΦ_meas : ∀ n : ℕ, Measurable (Φ n) := fun n ↦
    measurable_linInterpFlow_comp hψ B hV_meas hξ n hs.le
  refine measurable_of_tendsto_metrizable hΦ_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rw [Metric.tendsto_atTop]; intro ε hε
  let C_s : ℝ := Real.exp ((K' : ℝ) * s) + 1
  obtain ⟨δ, hδ, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := s)).uniformContinuousOn_of_continuous (hbV_cont ω).continuousOn)
    (ε / C_s) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / s by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  set h : ℝ := s / ((n : ℝ) + 1)
  have hh : 0 < h := by positivity
  have hsh : ((n : ℝ) + 1) * h = s := mul_div_cancel₀ s (by positivity)
  have hhδ : h < δ := by
    have h1 : 1 / ((n : ℝ) + 1) < δ / s :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
    simpa [h, div_eq_mul_inv, mul_comm] using (lt_div_iff₀ hs).mp h1
  have hw_bd : ∀ r ∈ Icc 0 s,
      ‖(linInterpPath n s (fun k ↦ bV ω (k.1 * h)) r -
          linInterpPath n s (fun k ↦ bV ω (k.1 * h)) 0) -
        (bV ω r - bV ω 0)‖ ≤ ε / C_s := fun r hr ↦ by
    rw [linInterpPath_zero n hs]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, hbV0 ω, sub_zero]
    have hsum_eq : linInterpPath n s (fun k ↦ bV ω (k.1 * h)) r - bV ω r =
        ∑ k : Fin (n + 2), linHat h k.1 r • (bV ω (k.1 * h) - bV ω r) := by
      simp only [linInterpPath, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [linHat_sum_eq_one hh hr.1 (hr.2.trans_eq hsh.symm), one_smul]
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin (n + 2), ‖linHat h k.1 r • (bV ω (k.1 * h) - bV ω r)‖
        ≤ ∑ k : Fin (n + 2), linHat h k.1 r * (ε / C_s) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hnn := (linHat_nonneg_le_one h k.1 r).1
          rw [norm_smul, Real.norm_of_nonneg hnn]
          by_cases hz : linHat h k.1 r = 0
          · simp [hz]
          · have hlt_one : |r / h - k.1| < 1 := by
              have hpos : 0 < linHat h k.1 r := lt_of_le_of_ne hnn (Ne.symm hz)
              dsimp only [linHat] at hpos
              linarith [(lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)]
            have hr_dist : dist ((k.1 : ℝ) * h) r < δ := by
              rw [Real.dist_eq, abs_sub_comm]
              calc |r - k.1 * h| = |h * (r / h - k.1)| := by congr 1; field_simp [hh.ne']
                _ = h * |r / h - k.1| := by rw [abs_mul, abs_of_pos hh]
                _ < h * 1 := mul_lt_mul_of_pos_left hlt_one hh
                _ < δ := by simpa using hhδ
            have hk_mem : (k.1 : ℝ) * h ∈ Icc 0 s := ⟨by positivity, by
              calc (k.1 : ℝ) * h ≤ ((n : ℝ) + 1) * h :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp k.2) hh.le
                _ = s := hsh⟩
            exact mul_le_mul_of_nonneg_left
              (by simpa [dist_eq_norm] using (hδ_u _ hk_mem _ hr hr_dist).le) hnn
      _ = ε / C_s := by
          rw [← Finset.sum_mul, linHat_sum_eq_one hh hr.1 (hr.2.trans_eq hsh.symm), one_mul]
  have hfl := norm_pathwiseFlow_sub_le (T := s) le_rfl hψ hψ (fun _ ↦ by simp)
    (linInterpPath_continuous n s _) (hbV_cont ω) hw_bd (ξ ω) (ξ ω) ⟨hs.le, le_rfl⟩
  rw [dist_eq_norm]
  refine hfl.trans_lt ?_
  simp only [sub_self, norm_zero, zero_mul, add_zero, zero_add]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [Real.exp_pos ((K' : ℝ) * s)]

private lemma measurable_pathwiseFlow_brownian
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin D) (Fin M) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (hW_meas : ∀ t, Measurable (W t))
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : Measurable ξ) (t : ℝ) :
    Measurable (fun ω ↦
      pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s ω)) (ξ ω) t) := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · exact measurable_pathwiseFlow_brownian_pos hφ₁ B hW0 hW_cont hW_meas hξ ht
  · simpa only [pathwiseFlow_zero] using hξ
  · rw [show (fun ω ↦ pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s ω)) (ξ ω) t) =
        fun ω ↦ pathwiseFlow (fun y ↦ -φ₁ y)
          (fun s ↦ Matrix.toEuclideanLin B (W (-s) ω)) (ξ ω) (-t) from funext fun ω ↦
        pathwiseFlow_neg_eq hφ₁
          ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW_cont ω)) (ξ ω) ht.le]
    exact measurable_pathwiseFlow_brownian_pos hφ₁.neg B (fun ω ↦ by simpa using hW0 ω)
      (fun ω ↦ (hW_cont ω).comp continuous_neg) (fun s ↦ hW_meas (-s)) hξ (neg_pos.mpr ht)

/-- For globally Lipschitz drift `φ₁`, the pathwise flow `pathwiseFlow φ₁ (B W) (ξ ω) t`
defines a global strong solution (`SolvesAdditiveSDE`). -/
theorem solvesAdditiveSDE_pathwiseFlow {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : Measurable ξ)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin D) (Fin M) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} {P : Measure Ω} (hW : IsStandardBrownianVec W P) :
    SolvesAdditiveSDE ξ φ₁ B W P
      (fun t ω ↦ pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s ω)) (ξ ω) t) := by
  refine ⟨fun t ↦ measurable_pathwiseFlow_brownian hφ₁ B hW.init_zero hW.continuous_path
    hW.measurable_eval hξ t, .of_forall fun ω ↦ ⟨?_, fun t _ ↦ ?_⟩⟩
  · have hbw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s ω)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
    exact (continuous_pathwiseFlow φ₁ hbw (ξ ω)).continuousOn
  · have hbw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s ω)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
    dsimp only; rw [pathwiseFlow_eq_integral hφ₁ hbw (ξ ω) t]; simp [hW.init_zero ω]

end SolutionsAndUniqueness

/-! ### Part 3: Increment independence and discrete Kolmogorov maximal inequality -/

section IncrementMartingale

variable {Ω : Type*} [MeasurableSpace Ω] {D M : ℕ}

/-- Uniform-grid increments `W (((j : ℝ) + 1) * h) - W ((j : ℝ) * h)` of a standard
`M`-dimensional Brownian motion are mutually independent (`0 ≤ h`). -/
theorem iIndepFun_increments_of_isStandardBrownianVec
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    iIndepFun (fun (j : Fin N) ω ↦ W (((j : ℝ) + 1) * h) ω - W ((j : ℝ) * h) ω) P := by
  classical
  let Δ : Fin N → Ω → EuclideanSpace ℝ (Fin M) :=
    fun j ω ↦ W (((j : ℝ) + 1) * h) ω - W ((j : ℝ) * h) ω
  let τ : Fin (N + 1) → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * h, mul_nonneg (Nat.cast_nonneg k) hh⟩
  have hτ : Monotone τ := fun a b hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hh
  have h_coord_incr : ∀ i : Fin M, iIndepFun (fun (j : Fin N) ω ↦ Δ j ω i) P := fun i ↦ by
    have heq : (fun (j : Fin N) ω ↦ Δ j ω i) =
        fun j ω ↦ W (τ j.succ) ω i - W (τ j.castSucc) ω i :=
      funext fun j ↦ funext fun ω ↦ by simp [Δ, τ]; rfl
    rw [heq]
    exact (hW.coord_preBrownian i).hasIndepIncrements N τ hτ
  have h_cross : iIndepFun (fun (i : Fin M) ω (j : Fin N) ↦ Δ j ω i) P := by
    have heq : (fun (i : Fin M) ω (j : Fin N) ↦ Δ j ω i) =
        fun i ω (j : Fin N) ↦ W (τ j.succ) ω i - W (τ j.castSucc) ω i :=
      funext fun i ↦ funext fun ω ↦ funext fun j ↦ by simp [Δ, τ]; rfl
    rw [heq]
    exact hW.coord_indep.comp
      (fun (_ : Fin M) (g : ℝ≥0 → ℝ) (j : Fin N) ↦ g (τ j.succ) - g (τ j.castSucc))
      (fun _ ↦ measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
  let f : Fin N → Ω → (Fin M → ℝ) := fun j ω i ↦ Δ j ω i
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_pi_iff.mpr fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i).measurable.comp
      ((hW.measurable_eval (((j : ℝ) + 1) * h)).sub (hW.measurable_eval ((j : ℝ) * h)))
  let C_box : Set (Set (Fin M → ℝ)) :=
    Set.pi univ '' Set.pi univ fun _ : Fin M ↦ {s : Set ℝ | MeasurableSet s}
  let piSets : Fin N → Set (Set Ω) := fun j ↦ (f j ⁻¹' ·) '' C_box
  have h_ind_f : iIndepFun f P := by
    refine iIndepSets.iIndep (m := fun j ↦ MeasurableSpace.pi.comap (f j))
      (fun j ↦ (hf_meas j).comap_le) piSets (fun j ↦ isPiSystem_pi.comap (f j))
      (fun j ↦ by rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]) ?_
    rw [iIndepSets_iff]; intro S A hA
    have hrep : ∀ j : Fin N, ∃ t : Fin M → Set ℝ,
        (∀ i, MeasurableSet (t i)) ∧ (j ∈ S → f j ⁻¹' (Set.pi univ t) = A j) := fun j ↦ by
      by_cases hj : j ∈ S
      · obtain ⟨_, ⟨t, ht, rfl⟩, hpre⟩ := hA j hj
        exact ⟨t, fun i ↦ ht i (mem_univ i), fun _ ↦ hpre⟩
      · exact ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, fun h ↦ absurd h hj⟩
    choose t ht_meas ht_eq using hrep
    let X : Fin M → Ω → (Fin N → ℝ) := fun i ω j ↦ Δ j ω i
    have h_inter_eq : (⋂ j ∈ S, A j) =
        ⋂ i ∈ (Finset.univ : Finset (Fin M)),
          X i ⁻¹' (Set.pi (S : Set (Fin N)) fun j ↦ t j i) := by
      ext ω; simp only [mem_iInter, mem_preimage, Set.mem_pi, Finset.mem_univ, forall_true_left]
      exact ⟨fun hω i j hj ↦ ((ht_eq j hj).symm ▸ hω j hj) i (mem_univ i),
        fun hω j hj ↦ (ht_eq j hj) ▸ fun i _ ↦ hω i j hj⟩
    rw [h_inter_eq, h_cross.measure_inter_preimage_eq_mul Finset.univ
      (fun i _ ↦ MeasurableSet.pi S.countable_toSet fun j _ ↦ ht_meas j i)]
    have h_inner : ∀ i : Fin M, P (X i ⁻¹' (Set.pi (S : Set (Fin N)) fun j ↦ t j i)) =
        ∏ j ∈ S, P ((fun ω ↦ Δ j ω i) ⁻¹' t j i) := fun i ↦ by
      rw [show X i ⁻¹' (Set.pi (S : Set (Fin N)) fun j ↦ t j i) =
          ⋂ j ∈ S, (fun ω ↦ Δ j ω i) ⁻¹' t j i by ext ω; simp [X]]
      exact (h_coord_incr i).measure_inter_preimage_eq_mul S fun j _ ↦ ht_meas j i
    rw [Finset.prod_congr rfl fun i _ ↦ h_inner i, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_eq : A j = ⋂ i ∈ (Finset.univ : Finset (Fin M)),
        X i ⁻¹' (Function.eval j ⁻¹' t j i) := by
      rw [← ht_eq j hj]; ext ω; simp [f, X]
    exact (hj_eq ▸ h_cross.measure_inter_preimage_eq_mul Finset.univ
      (fun i _ ↦ (measurable_pi_apply j) (ht_meas j i))).symm
  exact h_ind_f.comp (fun _ ↦ WithLp.toLp 2) fun _ ↦ (PiLp.continuous_toLp 2 _).measurable

/-- Joint independence of initial data `ξ` (independent of the Brownian path `W`) together with
all uniform-grid increments `W (((j : ℝ) + 1) * h) - W ((j : ℝ) * h)` (`0 ≤ h`). -/
theorem iIndepFun_init_increments {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)} {P : Measure Ω} (hW : IsStandardBrownianVec W P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    iIndepFun (fun (i : Fin (N + 1)) ω ↦
      @Fin.cases N (fun _ ↦ EuclideanSpace ℝ (Fin D) ⊕ EuclideanSpace ℝ (Fin M))
        (Sum.inl (ξ ω))
        (fun j ↦ Sum.inr (W (((j : ℝ) + 1) * h) ω - W ((j : ℝ) * h) ω)) i) P := by
  classical
  let Δ : Fin N → Ω → EuclideanSpace ℝ (Fin M) :=
    fun j ω ↦ W (((j : ℝ) + 1) * h) ω - W ((j : ℝ) * h) ω
  let F : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin D) ⊕ EuclideanSpace ℝ (Fin M) :=
    fun i ω ↦ @Fin.cases N (fun _ ↦ EuclideanSpace ℝ (Fin D) ⊕ EuclideanSpace ℝ (Fin M))
      (Sum.inl (ξ ω)) (fun j ↦ Sum.inr (Δ j ω)) i
  have hΔ := iIndepFun_increments_of_isStandardBrownianVec hW hh N
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  have hFj : ∀ j : Fin N, P (Δ j ⁻¹' (Sum.inr ⁻¹' sets j.succ)) = P (F j.succ ⁻¹' sets j.succ) :=
    fun j ↦ congrArg P (by ext ω; simp [F, Δ])
  by_cases h0 : (0 : Fin (N + 1)) ∈ S
  · let S' : Finset (Fin N) :=
      (S.erase 0).preimage Fin.succ (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    let B : Set (ℝ → EuclideanSpace ℝ (Fin M)) :=
      ⋂ j ∈ S', (fun w : ℝ → EuclideanSpace ℝ (Fin M) ↦
        w (((j : ℝ) + 1) * h) - w ((j : ℝ) * h)) ⁻¹' (Sum.inr ⁻¹' sets j.succ)
    have hB_meas : MeasurableSet B := MeasurableSet.biInter S'.countable_toSet fun j hj ↦
      ((measurable_pi_apply (((j : ℝ) + 1) * h)).sub (measurable_pi_apply ((j : ℝ) * h)))
        (measurable_inr (hsets j.succ (Finset.mem_erase.mp (Finset.mem_preimage.mp hj)).2))
    have h_inter : (⋂ i ∈ S, F i ⁻¹' sets i) =
        (ξ ⁻¹' (Sum.inl ⁻¹' sets 0)) ∩ ((fun ω (t : ℝ) ↦ W t ω) ⁻¹' B) := by
      ext ω; simp only [mem_inter_iff, mem_iInter, mem_preimage, B]
      refine ⟨fun hω ↦ ⟨by simpa [F] using hω 0 h0, fun j hj ↦ by
        simpa [F, Δ] using hω j.succ (Finset.mem_erase.mp (Finset.mem_preimage.mp hj)).2⟩,
        fun ⟨hω0, hωB⟩ i hi ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa [F] using hω0
      · simpa [F, Δ] using hωB j (Finset.mem_preimage.mpr
          (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hi⟩))
    have hW_pre : (fun ω (t : ℝ) ↦ W t ω) ⁻¹' B = ⋂ j ∈ S', Δ j ⁻¹' (Sum.inr ⁻¹' sets j.succ) := by
      ext ω; simp [B, Δ]
    have hF0 : P (F 0 ⁻¹' sets 0) = P (ξ ⁻¹' (Sum.inl ⁻¹' sets 0)) :=
      congrArg P (by ext ω; simp [F])
    rw [h_inter, hξW.measure_inter_preimage_eq_mul _ _ (measurable_inl (hsets 0 h0)) hB_meas,
      hW_pre, hΔ.measure_inter_preimage_eq_mul S' fun j hj ↦
        measurable_inr (hsets j.succ (Finset.mem_erase.mp (Finset.mem_preimage.mp hj)).2),
      ← Finset.prod_erase_mul S (fun i ↦ P (F i ⁻¹' sets i)) h0, hF0, mul_comm _ (P _),
      ← Finset.prod_preimage Fin.succ (S.erase 0) (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
        (fun i ↦ P (F i ⁻¹' sets i)) fun i hi hni ↦ ?_]
    · exact congrArg (P (ξ ⁻¹' (Sum.inl ⁻¹' sets 0)) * ·)
        (Finset.prod_congr rfl fun j _ ↦ hFj j)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd rfl (Finset.mem_erase.mp hi).1
      · exact absurd ⟨j, rfl⟩ hni
  · let S' : Finset (Fin N) := S.preimage Fin.succ (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    have h_inter : (⋂ i ∈ S, F i ⁻¹' sets i) = ⋂ j ∈ S', Δ j ⁻¹' (Sum.inr ⁻¹' sets j.succ) := by
      ext ω; simp only [mem_iInter, mem_preimage]
      refine ⟨fun hω j hj ↦ by simpa [F, Δ] using hω j.succ (Finset.mem_preimage.mp hj),
        fun hω i hi ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd hi h0
      · simpa [F, Δ] using hω j (Finset.mem_preimage.mpr hi)
    rw [h_inter, hΔ.measure_inter_preimage_eq_mul S' fun j hj ↦
      measurable_inr (hsets j.succ (Finset.mem_preimage.mp hj)),
      ← Finset.prod_preimage Fin.succ S (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
        (fun i ↦ P (F i ⁻¹' sets i)) fun i hi hni ↦ ?_]
    · exact Finset.prod_congr rfl fun j _ ↦ hFj j
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd hi h0
      · exact absurd ⟨j, rfl⟩ hni

end IncrementMartingale

section PrefixMartingale

/-- Prefix sigma-algebra generated by coordinates `{i : Fin (N + 1) // i.1 ≤ k}` of `Z`. -/
abbrev prefixSigma {Ω α : Type*} [MeasurableSpace α]
    {N : ℕ} (Z : Fin (N + 1) → Ω → α) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : {i : Fin (N + 1) // i.1 ≤ k}) ↦ Z i.1 ω) inferInstance

/-- If every coordinate `Z i` is measurable, then `prefixSigma Z k ≤ mΩ`. -/
theorem prefixSigma_le {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {N : ℕ} {Z : Fin (N + 1) → Ω → α} (hZ : ∀ i, Measurable (Z i)) (k : ℕ) :
    prefixSigma Z k ≤ mΩ :=
  (measurable_pi_iff.mpr fun (i : {i : Fin (N + 1) // i.1 ≤ k}) ↦ hZ i.1).comap_le

/-- Monotonicity of `prefixSigma Z` with respect to the cutoff index `k`. -/
theorem prefixSigma_mono {Ω α : Type*} [MeasurableSpace α]
    {N : ℕ} (Z : Fin (N + 1) → Ω → α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixSigma Z k₁ ≤ prefixSigma Z k₂ := by
  have hm : Measurable[prefixSigma Z k₂]
      (fun ω (i : {i : Fin (N + 1) // i.1 ≤ k₁}) ↦ Z i.1 ω) :=
    (measurable_pi_iff.mpr fun (i : {i : Fin (N + 1) // i.1 ≤ k₁}) ↦
      measurable_pi_apply (⟨i.1, i.2.trans hk⟩ : {i : Fin (N + 1) // i.1 ≤ k₂})).comp
        (Measurable.of_comap_le (le_rfl : prefixSigma Z k₂ ≤ prefixSigma Z k₂))
  exact hm.comap_le

private lemma indep_prefixSigma_succ {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {N : ℕ} {Z : Fin (N + 1) → Ω → α} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ i, Measurable (Z i)) (j : Fin N) :
    Indep (prefixSigma Z j.1) (MeasurableSpace.comap (Z j.succ) inferInstance) P := by
  have hdisj : Disjoint {i : Fin (N + 1) | i.1 ≤ j.1} {j.succ} :=
    Set.disjoint_singleton_right.mpr fun h ↦ by
      simp only [Set.mem_ofPred_eq, Fin.val_succ] at h; omega
  exact (hZ_ind.indepFun_set _ _ hdisj hZ_meas).comp measurable_id
    (measurable_pi_apply (⟨j.succ, rfl⟩ : ({j.succ} : Set _)))

private lemma martingale_diff_memLp_and_orth {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {D N : ℕ} {Z : Fin (N + 1) → Ω → α}
    (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {v η : Fin N → Ω → EuclideanSpace ℝ (Fin D)}
    (hv_meas : ∀ j : Fin N, Measurable[prefixSigma Z j.1] (v j))
    (hv_mem : ∀ j : Fin N, MemLp (v j) 2 P)
    (hη_meas : ∀ j : Fin N, Measurable[MeasurableSpace.comap (Z j.succ) inferInstance] (η j))
    (hη_mem : ∀ j : Fin N, MemLp (η j) 2 P) (hη_zero : ∀ j : Fin N, ∫ ω, η j ω ∂P = 0)
    {σsq : ℝ} (hη_sq : ∀ j : Fin N, ∫ ω, ‖η j ω‖ ^ 2 ∂P ≤ σsq) (j : Fin N) :
    let d := fun ω ↦ ⟪v j ω, η j ω⟫_ℝ
    Measurable[prefixSigma Z (j.1 + 1)] d ∧ MemLp d 2 P ∧
      (∫ ω, d ω ^ 2 ∂P ≤ σsq * ∫ ω, ‖v j ω‖ ^ 2 ∂P) ∧
      ∀ {u : Ω → ℝ}, Measurable[prefixSigma Z j.1] u → MemLp u 2 P →
        ∫ ω, u ω * d ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  have hη_le : MeasurableSpace.comap (Z j.succ) inferInstance ≤ prefixSigma Z (j.1 + 1) := by
    have hm : Measurable[prefixSigma Z (j.1 + 1)] (Z j.succ) :=
      (measurable_pi_apply (⟨j.succ, by simp⟩ : {i : Fin (N + 1) // i.1 ≤ j.1 + 1})).comp
        (Measurable.of_comap_le (le_rfl : prefixSigma Z (j.1 + 1) ≤ prefixSigma Z (j.1 + 1)))
    exact hm.comap_le
  have hd_pref : Measurable[prefixSigma Z (j.1 + 1)] (fun ω ↦ ⟪v j ω, η j ω⟫_ℝ) :=
    continuous_inner.measurable.comp
      (((hv_meas j).mono (prefixSigma_mono Z (Nat.le_succ j.1)) le_rfl).prodMk
        ((hη_meas j).mono hη_le le_rfl))
  have hd_meas : Measurable (fun ω ↦ ⟪v j ω, η j ω⟫_ℝ) :=
    hd_pref.mono (prefixSigma_le hZ_meas _) le_rfl
  have hind : v j ⟂ᵢ[P] η j :=
    indep_of_indep_of_le (indep_prefixSigma_succ hZ_ind hZ_meas j)
      (hv_meas j).comap_le (hη_meas j).comap_le
  have hv2_m : Measurable (fun ω ↦ ‖v j ω‖ ^ 2) :=
    (((hv_meas j).mono (prefixSigma_le hZ_meas _) le_rfl).norm).pow_const 2
  have hη2_m : Measurable (fun ω ↦ ‖η j ω‖ ^ 2) :=
    (((hη_meas j).mono (hZ_meas j.succ).comap_le le_rfl).norm).pow_const 2
  have h_ind_sq : (fun ω ↦ ‖v j ω‖ ^ 2) ⟂ᵢ[P] (fun ω ↦ ‖η j ω‖ ^ 2) :=
    hind.comp (φ := fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)
      (ψ := fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) (by fun_prop) (by fun_prop)
  have hprod_int : Integrable (fun ω ↦ ‖v j ω‖ ^ 2 * ‖η j ω‖ ^ 2) P :=
    h_ind_sq.integrable_mul
      ((memLp_two_iff_integrable_sq_norm (hv_mem j).aestronglyMeasurable).mp (hv_mem j))
      ((memLp_two_iff_integrable_sq_norm (hη_mem j).aestronglyMeasurable).mp (hη_mem j))
  have hdom : ∀ ω, ⟪v j ω, η j ω⟫_ℝ ^ 2 ≤ ‖v j ω‖ ^ 2 * ‖η j ω‖ ^ 2 := fun ω ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v j ω) (η j ω)) 2
    rwa [sq_abs, mul_pow] at h1
  have hd2_int : Integrable (fun ω ↦ ⟪v j ω, η j ω⟫_ℝ ^ 2) P :=
    hprod_int.mono' (hd_meas.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hdom ω)
  have hd_mem : MemLp (fun ω ↦ ⟪v j ω, η j ω⟫_ℝ) 2 P :=
    (memLp_two_iff_integrable_sq_norm hd_meas.aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hd2_int)
  have hsq_le : ∫ ω, ⟪v j ω, η j ω⟫_ℝ ^ 2 ∂P ≤ σsq * ∫ ω, ‖v j ω‖ ^ 2 ∂P := by
    calc ∫ ω, ⟪v j ω, η j ω⟫_ℝ ^ 2 ∂P
        ≤ ∫ ω, ‖v j ω‖ ^ 2 * ‖η j ω‖ ^ 2 ∂P := integral_mono hd2_int hprod_int hdom
      _ = (∫ ω, ‖v j ω‖ ^ 2 ∂P) * ∫ ω, ‖η j ω‖ ^ 2 ∂P :=
          h_ind_sq.integral_fun_mul_eq_mul_integral
            hv2_m.aestronglyMeasurable hη2_m.aestronglyMeasurable
      _ ≤ (∫ ω, ‖v j ω‖ ^ 2 ∂P) * σsq :=
          mul_le_mul_of_nonneg_left (hη_sq j) (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = σsq * ∫ ω, ‖v j ω‖ ^ 2 ∂P := mul_comm _ _
  refine ⟨hd_pref, hd_mem, hsq_le, fun {u} hu_meas hu_mem ↦ ?_⟩
  have huv_meas : Measurable[prefixSigma Z j.1] (fun ω ↦ u ω • v j ω) := hu_meas.smul (hv_meas j)
  have huv_ind : (fun ω ↦ u ω • v j ω) ⟂ᵢ[P] η j :=
    indep_of_indep_of_le (indep_prefixSigma_succ hZ_ind hZ_meas j)
      huv_meas.comap_le (hη_meas j).comap_le
  have huv_int : Integrable (fun ω ↦ u ω • v j ω) P :=
    (hu_mem.norm.integrable_mul (hv_mem j).norm).mono'
      (huv_meas.mono (prefixSigma_le hZ_meas _) le_rfl).aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [norm_smul, Real.norm_eq_abs])
  have heq : (fun ω ↦ u ω * ⟪v j ω, η j ω⟫_ℝ) = fun ω ↦ innerSL ℝ (u ω • v j ω) (η j ω) :=
    funext fun ω ↦ by simp [innerSL_apply_apply]
  rw [heq, huv_ind.integral_bilin huv_int ((hη_mem j).integrable one_le_two) (innerSL ℝ),
    hη_zero j, map_zero]

/-- Discrete `L²` martingale bound and Kolmogorov maximal inequality for adapted inner-product
sums `M k ω = ∑ j < k, ⟪v j ω, η j ω⟫_ℝ`. -/
theorem martingale_sq_and_kolmogorov_max {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {D N : ℕ} {Z : Fin (N + 1) → Ω → α}
    (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {v η : Fin N → Ω → EuclideanSpace ℝ (Fin D)}
    (hv_meas : ∀ j : Fin N, Measurable[prefixSigma Z j.1] (v j))
    (hv_mem : ∀ j : Fin N, MemLp (v j) 2 P)
    (hη_meas : ∀ j : Fin N, Measurable[MeasurableSpace.comap (Z j.succ) inferInstance] (η j))
    (hη_mem : ∀ j : Fin N, MemLp (η j) 2 P) (hη_zero : ∀ j : Fin N, ∫ ω, η j ω ∂P = 0)
    {σsq : ℝ} (hη_sq : ∀ j : Fin N, ∫ ω, ‖η j ω‖ ^ 2 ∂P ≤ σsq) :
    let d : Fin N → Ω → ℝ := fun j ω ↦ ⟪v j ω, η j ω⟫_ℝ
    let M : ℕ → Ω → ℝ := fun k ω ↦ ∑ j : Fin N, if j.1 < k then d j ω else 0
    (∀ k, MemLp (M k) 2 P) ∧
      (∫ ω, M N ω ^ 2 ∂P ≤ σsq * ∑ j : Fin N, ∫ ω, ‖v j ω‖ ^ 2 ∂P) ∧
      ∀ {c : ℝ}, 0 < c → c ^ 2 * P.real {ω | ∃ k ≤ N, c ≤ |M k ω|} ≤ ∫ ω, M N ω ^ 2 ∂P := by
  classical
  have : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  intro d M
  have hdiff := fun j ↦ martingale_diff_memLp_and_orth hZ_ind hZ_meas hv_meas hv_mem
    hη_meas hη_mem hη_zero hη_sq j
  have hM_meas : ∀ k : ℕ, Measurable[prefixSigma Z k] (M k) := fun k ↦
    Finset.measurable_sum _ fun (j : Fin N) _ ↦ by
      by_cases hjk : j.1 < k
      · simpa [hjk] using (hdiff j).1.mono (prefixSigma_mono Z hjk) le_rfl
      · simp [hjk]
  have hM_mem : ∀ k, MemLp (M k) 2 P := fun k ↦ by
    rw [show M k = ∑ j : Fin N, fun ω ↦ if j.1 < k then d j ω else 0 by ext ω; simp [M]]
    refine memLp_finsetSum' (Finset.univ : Finset (Fin N)) fun (j : Fin N) _ ↦ ?_
    by_cases hjk : j.1 < k
    · simpa [hjk] using (hdiff j).2.1
    · simp [hjk]
  have hM_sq_le : ∫ ω, M N ω ^ 2 ∂P ≤ σsq * ∑ j : Fin N, ∫ ω, ‖v j ω‖ ^ 2 ∂P := by
    have hMN : ∀ ω, M N ω ^ 2 = ∑ i : Fin N, ∑ j : Fin N, d i ω * d j ω := fun ω ↦ by
      rw [show M N ω = ∑ j : Fin N, d j ω from
          Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt],
        sq, Finset.sum_mul_sum]
    have h_int_ij : ∀ i j : Fin N, Integrable (fun ω ↦ d i ω * d j ω) P := fun i j ↦
      (hdiff i).2.1.integrable_mul (hdiff j).2.1
    have h_off : ∀ i j : Fin N, i ≠ j → ∫ ω, d i ω * d j ω ∂P = 0 := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact (hdiff j).2.2.2 ((hdiff i).1.mono (prefixSigma_mono Z hlt) le_rfl) (hdiff i).2.1
      · simp_rw [mul_comm (d i _)]
        exact (hdiff i).2.2.2 ((hdiff j).1.mono (prefixSigma_mono Z hlt) le_rfl) (hdiff j).2.1
    simp_rw [hMN]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_int_ij i j]
    have hsum_eq : (∑ i : Fin N, ∫ ω, ∑ j : Fin N, d i ω * d j ω ∂P) =
        ∑ j : Fin N, ∫ ω, d j ω ^ 2 ∂P := Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_finsetSum _ fun j _ ↦ h_int_ij i j,
        Finset.sum_eq_single i (fun j _ hji ↦ h_off i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [sq]
    rw [hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hdiff j).2.2.1
  refine ⟨hM_mem, hM_sq_le, fun {c} hc ↦ ?_⟩
  let A : Fin (N + 1) → Set Ω := fun k ↦ {ω | c ≤ |M k.1 ω| ∧ ∀ m < k.1, |M m ω| < c}
  have hA_pref : ∀ k : Fin (N + 1), MeasurableSet[prefixSigma Z k.1] (A k) := fun k ↦ by
    have h2 : {ω | ∀ m < k.1, |M m ω| < c} =
        ⋂ m ∈ (Finset.range k.1 : Set ℕ), {ω | |M m ω| < c} := by
      ext ω; simp
    have h2m : MeasurableSet[prefixSigma Z k.1] {ω | ∀ m < k.1, |M m ω| < c} := by
      rw [h2]
      exact MeasurableSet.biInter (Finset.range k.1).countable_toSet fun m hm ↦
        (continuous_abs.measurable.comp
          ((hM_meas m).mono (prefixSigma_mono Z (Finset.mem_range.mp hm).le) le_rfl))
          measurableSet_Iio
    exact ((continuous_abs.measurable.comp (hM_meas k.1)) measurableSet_Ici).inter h2m
  have hA_meas : ∀ k : Fin (N + 1), MeasurableSet (A k) := fun k ↦
    prefixSigma_le hZ_meas k.1 _ (hA_pref k)
  have hA_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂) :=
    fun k₁ k₂ hk ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hlt
      · exact absurd h₁.1 (not_le_of_gt (h₂.2 k₁.1 hlt))
      · exact absurd h₂.1 (not_le_of_gt (h₁.2 k₂.1 hlt))
  have hA_union : {ω | ∃ k ≤ N, c ≤ |M k ω|} = ⋃ k : Fin (N + 1), A k := by
    ext ω; refine ⟨fun ⟨k, hkN, hkc⟩ ↦ ?_, fun hω ↦ ?_⟩
    · have hex : ∃ m, c ≤ |M m ω| := ⟨k, hkc⟩
      exact mem_iUnion.mpr ⟨⟨Nat.find hex, Nat.lt_succ_of_le ((Nat.find_min' hex hkc).trans hkN)⟩,
        Nat.find_spec hex, fun m hm ↦ not_le.mp (Nat.find_min hex hm)⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      exact ⟨k.1, Nat.lt_succ_iff.mp k.2, hk.1⟩
  have hMN2_int : Integrable (fun ω ↦ M N ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (hM_mem N).aestronglyMeasurable).mp (hM_mem N)
  have h_each : ∀ k : Fin (N + 1), c ^ 2 * P.real (A k) ≤ ∫ ω in A k, M N ω ^ 2 ∂P := fun k ↦ by
    have hkN : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
    have hint_term : ∀ j : Fin N, Integrable (fun ω ↦
        if k.1 ≤ j.1 then (A k).indicator (fun ω ↦ M k.1 ω * d j ω) ω else 0) P := fun j ↦ by
      by_cases hkj : k.1 ≤ j.1
      · simp only [hkj, ↓reduceIte]
        exact (((hM_mem k.1).integrable_mul (hdiff j).2.1).indicator (hA_meas k))
      · simp [hkj]
    have h_sum_zero : ∫ ω, ∑ j : Fin N,
        (if k.1 ≤ j.1 then (A k).indicator (fun ω ↦ M k.1 ω * d j ω) ω else 0) ∂P = 0 := by
      rw [integral_finsetSum _ fun j _ ↦ hint_term j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hkj : k.1 ≤ j.1
      · simp only [hkj, ↓reduceIte]
        have heq_fn : (fun ω ↦ (A k).indicator (fun ω ↦ M k.1 ω * d j ω) ω) =
            fun ω ↦ ((A k).indicator (M k.1) ω) * d j ω := by
          ext ω; by_cases hω : ω ∈ A k <;> simp [hω]
        rw [heq_fn]
        exact (hdiff j).2.2.2 (((hM_meas k.1).indicator (hA_pref k)).mono
          (prefixSigma_mono Z hkj) le_rfl)
          ((hM_mem k.1).indicator (hA_meas k).nullMeasurableSet)
      · simp [hkj]
    have h_pt : ∀ ω, (A k).indicator (fun _ ↦ c ^ 2) ω ≤
        (A k).indicator (fun ω ↦ M N ω ^ 2) ω - 2 * ∑ j : Fin N,
          (if k.1 ≤ j.1 then (A k).indicator (fun ω ↦ M k.1 ω * d j ω) ω else 0) := fun ω ↦ by
      by_cases hω : ω ∈ A k
      · have h_decomp : M N ω - M k.1 ω = ∑ j : Fin N, if k.1 ≤ j.1 then d j ω else 0 := by
          simp only [M, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by
            by_cases hjk : j.1 < k.1
            · simp [hjk, hjk.trans_le hkN, not_le.mpr hjk]
            · simp [hjk, j.isLt, le_of_not_gt hjk]
        have hmul_sum : M k.1 ω * (M N ω - M k.1 ω) = ∑ j : Fin N, if k.1 ≤ j.1 then
            M k.1 ω * d j ω else 0 := by
          rw [h_decomp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        simp only [indicator_of_mem hω]
        have hc_sq : c ^ 2 ≤ M k.1 ω ^ 2 := by
          have := pow_le_pow_left₀ hc.le hω.1 2; rwa [sq_abs] at this
        nlinarith [sq_nonneg (M N ω - M k.1 ω)]
      · simp [hω]
    have h_int := integral_mono ((integrable_const (c ^ 2)).indicator (hA_meas k))
      ((hMN2_int.indicator (hA_meas k)).sub
        ((integrable_finsetSum _ fun j _ ↦ hint_term j).const_mul 2))
      h_pt
    rw [integral_indicator (hA_meas k), setIntegral_const, smul_eq_mul, mul_comm] at h_int
    calc c ^ 2 * P.real (A k)
        ≤ ∫ ω, (A k).indicator (fun ω ↦ M N ω ^ 2) ω - 2 * ∑ j : Fin N,
            (if k.1 ≤ j.1 then (A k).indicator (fun ω ↦ M k.1 ω * d j ω) ω else 0) ∂P := h_int
      _ = (∫ ω, (A k).indicator (fun ω ↦ M N ω ^ 2) ω ∂P) - 2 * ∫ ω, ∑ j : Fin N,
            (if k.1 ≤ j.1 then (A k).indicator (fun ω ↦ M k.1 ω * d j ω) ω else 0) ∂P := by
          rw [integral_sub (hMN2_int.indicator (hA_meas k))
            ((integrable_finsetSum _ fun j _ ↦ hint_term j).const_mul 2),
            integral_const_mul]
      _ = ∫ ω in A k, M N ω ^ 2 ∂P := by
          rw [h_sum_zero, mul_zero, sub_zero, integral_indicator (hA_meas k)]
  calc c ^ 2 * P.real {ω | ∃ k ≤ N, c ≤ |M k ω|}
      = ∑ k : Fin (N + 1), c ^ 2 * P.real (A k) := by
        rw [hA_union, measureReal_iUnion_fintype hA_disj hA_meas, Finset.mul_sum]
    _ ≤ ∑ k : Fin (N + 1), ∫ ω in A k, M N ω ^ 2 ∂P := Finset.sum_le_sum fun k _ ↦ h_each k
    _ = ∫ ω in ⋃ k : Fin (N + 1), A k, M N ω ^ 2 ∂P := by
        rw [integral_iUnion hA_meas hA_disj hMN2_int.integrableOn, tsum_fintype]
    _ ≤ ∫ ω, M N ω ^ 2 ∂P :=
        setIntegral_le_integral hMN2_int (.of_forall fun _ ↦ sq_nonneg _)

end PrefixMartingale

end Papers.arxiv_2403_19587

end
end
