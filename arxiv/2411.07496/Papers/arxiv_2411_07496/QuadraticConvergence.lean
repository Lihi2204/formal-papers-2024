module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07496.IterateBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2411_07496.MajorizationAndTrajectories

/-!
# Global Convergence Analysis for `FADMM-Q` (`arXiv:2411.07496v2`)

Sufficient decrease of `modAugLagQ`, potential monotonicity and lower-boundedness,
`O(T^{(p-1)/2})` ergodic and best-iterate residual rates, pointwise step convergence, and a
negative-potential counterexample in Ganzhao Yuan, *ADMM for Structured Fractional Minimization*
(`arXiv:2411.07496v2`).

## Main declarations

* `epsXQ`, `epsYQ`, `epsZQ`, `potentialTQ`, `potentialUQ`, `potentialQ`, `potentialLowQ`:
  quadratic-transform decrease constants, potential function, and sharp lower bound.
* `lemma_suff_dec_QT_X_lambda`, `lemma_suff_dec_QT`: `(α, x)` and `(y, z, β, μ)` decrease.
* `lemma_suff_dec_QT_quad`, `lemma_suff_dec_QT_quad_pos_counterexample`: potential lower bound,
  decrease, and counterexample refuting `∃ P_low > 0`.
* `theorem_conv_Q`, `remark_5_19_Q`: `O(T^{(p-1)/2})` rate and convergence to `0`
  (Theorem 5.18, Remark 5.19).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07496

open Filter Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Gradient

/-! ### Quadratic-Transform Potential Constants and Definitions -/

/-- Step-decrease coefficient `ε_x = (1/2) α_² ℓ_ (θ - 1)` for `FADMM-Q` (`main.tex:607`). -/
def epsXQ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ θ z_up x_up d_low d_up F_up : ℝ) : ℝ :=
  (1 / 2) * (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 * ellLow A * (θ - 1)

theorem epsXQ_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ θ z_up x_up d_low d_up F_up : ℝ) :
    epsXQ A y₀ β₀ ξ θ z_up x_up d_low d_up F_up = (1 / 2) *
      (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 * ellLow A * (θ - 1) := by rfl

theorem epsX_Q_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ θ z_up x_up d_low d_up F_up : ℝ) :
    epsXQ A y₀ β₀ ξ θ z_up x_up d_low d_up F_up = (1 / 2) *
      (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 * ellLow A * (θ - 1) := by rfl

/-- Step-decrease coefficient `ε_y = (1/2) α_² (1 - 4 (1 + ξ) / χ²)` (`main.tex:607`). -/
def epsYQ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ χ z_up x_up d_low d_up F_up : ℝ) : ℝ :=
  (1 / 2) * (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 * (1 - 4 * (1 + ξ) / χ ^ 2)

theorem epsYQ_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ χ z_up x_up d_low d_up F_up : ℝ) :
    epsYQ A y₀ β₀ ξ χ z_up x_up d_low d_up F_up = (1 / 2) *
      (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 * (1 - 4 * (1 + ξ) / χ ^ 2) := by rfl

theorem epsY_Q_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ χ z_up x_up d_low d_up F_up : ℝ) :
    epsYQ A y₀ β₀ ξ χ z_up x_up d_low d_up F_up = (1 / 2) *
      (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 * (1 - 4 * (1 + ξ) / χ ^ 2) := by rfl

/-- Step-decrease coefficient `ε_z = (1/2) ξ α_²` for `FADMM-Q` (`main.tex:607`). -/
def epsZQ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ z_up x_up d_low d_up F_up : ℝ) : ℝ :=
  (1 / 2) * ξ * (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2

theorem epsZQ_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ z_up x_up d_low d_up F_up : ℝ) :
    epsZQ A y₀ β₀ ξ z_up x_up d_low d_up F_up =
      (1 / 2) * ξ * (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 := by rfl

theorem epsZ_Q_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ z_up x_up d_low d_up F_up : ℝ) :
    epsZQ A y₀ β₀ ξ z_up x_up d_low d_up F_up =
      (1 / 2) * ξ * (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 := by rfl

/-- Dual smoothing-drift potential term `T^t = 12 ᾱ² (1 + ξ) C_h² / (β^0 t)` (`main.tex:609`). -/
def potentialTQ (β₀ ξ χ C_h z_up d_low d_up F_low : ℝ) (t : ℕ) : ℝ :=
  12 * (alphaUp β₀ χ z_up d_low d_up F_low) ^ 2 * (1 + ξ) * C_h ^ 2 / (β₀ * (t : ℝ))

theorem potentialTQ_def (β₀ ξ χ C_h z_up d_low d_up F_low : ℝ) (t : ℕ) :
    potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low t = 12 *
      (alphaUp β₀ χ z_up d_low d_up F_low) ^ 2 * (1 + ξ) * C_h ^ 2 / (β₀ * (t : ℝ)) := by rfl

theorem potentialT_Q_def (β₀ ξ χ C_h z_up d_low d_up F_low : ℝ) (t : ℕ) :
    potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low t = 12 *
      (alphaUp β₀ χ z_up d_low d_up F_low) ^ 2 * (1 + ξ) * C_h ^ 2 / (β₀ * (t : ℝ)) := by rfl

/-- Smoothing parameter potential term `U^t = (1/2) ᾱ² C_h² μ^t` (`main.tex:609`). -/
def potentialUQ (β₀ ξ p χ C_h z_up d_low d_up F_low : ℝ) (t : ℕ) : ℝ :=
  (1 / 2) * (alphaUp β₀ χ z_up d_low d_up F_low) ^ 2 * C_h ^ 2 * smoothSeq β₀ ξ p χ t

theorem potentialUQ_def (β₀ ξ p χ C_h z_up d_low d_up F_low : ℝ) (t : ℕ) :
    potentialUQ β₀ ξ p χ C_h z_up d_low d_up F_low t = (1 / 2) *
      (alphaUp β₀ χ z_up d_low d_up F_low) ^ 2 * C_h ^ 2 * smoothSeq β₀ ξ p χ t := by rfl

theorem potentialU_Q_def (β₀ ξ p χ C_h z_up d_low d_up F_low : ℝ) (t : ℕ) :
    potentialUQ β₀ ξ p χ C_h z_up d_low d_up F_low t = (1 / 2) *
      (alphaUp β₀ χ z_up d_low d_up F_low) ^ 2 * C_h ^ 2 * smoothSeq β₀ ξ p χ t := by rfl

/-- Lyapunov potential `P^t = K^t + T^t + U^t` for `FADMM-Q` (`main.tex:609, 631–642`). -/
def potentialQ {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (f : X → ℝ) (δ : X → EReal) (g : X → ℝ)
    (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ) (C_h β₀ ξ p χ z_up d_low d_up F_low : ℝ)
    (α : ℕ → ℝ) (x : ℕ → X) (y z : ℕ → Y) (t : ℕ) : ℝ :=
  modAugLagQ f δ g A h d (α t) (x t) (y t) (z t) (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) +
    potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low t +
    potentialUQ β₀ ξ p χ C_h z_up d_low d_up F_low t

theorem potentialQ_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (f : X → ℝ) (δ : X → EReal) (g : X → ℝ)
    (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ) (C_h β₀ ξ p χ z_up d_low d_up F_low : ℝ)
    (α : ℕ → ℝ) (x : ℕ → X) (y z : ℕ → Y) (t : ℕ) :
    potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z t =
      modAugLagQ f δ g A h d (α t) (x t) (y t) (z t) (penaltySeq β₀ ξ p t)
        (smoothSeq β₀ ξ p χ t) + potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low t +
        potentialUQ β₀ ξ p χ C_h z_up d_low d_up F_low t := by rfl

/-- Sharp universal lower bound `P_ = -2 ᾱ √d̄ + α_² (F_ d_ - v_ / β^0)` for `potentialQ`. -/
def potentialLowQ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y) (β₀ ξ χ z_up x_up d_low d_up F_low F_up : ℝ) :
    ℝ :=
  -2 * alphaUp β₀ χ z_up d_low d_up F_low * Real.sqrt d_up +
    (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 * (F_low * d_low - vDown χ z_up / β₀)

theorem potentialLowQ_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y₀ : Y)
    (β₀ ξ χ z_up x_up d_low d_up F_low F_up : ℝ) :
    potentialLowQ A y₀ β₀ ξ χ z_up x_up d_low d_up F_low F_up =
      -2 * alphaUp β₀ χ z_up d_low d_up F_low * Real.sqrt d_up +
        (alphaDown A y₀ β₀ ξ z_up x_up d_low d_up F_up) ^ 2 *
          (F_low * d_low - vDown χ z_up / β₀) := by rfl

/-! ### Private Helpers -/

private lemma continuous_of_lipschitz_qc {E : Type*} [NormedAddCommGroup E] {φ : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlip : ∀ x y : E, |φ x - φ y| ≤ C * ‖x - y‖) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous

private lemma large_penalty_base_pos_qc {β₀ χ z_up d_low F_low : ℝ} (hd : 0 < d_low)
    (hF : 0 < F_low) (hβ₀ : 0 < β₀) (hpen : IsLargeInitialPenalty β₀ (vDown χ z_up) F_low d_low) :
    0 < F_low * d_low - vDown χ z_up / β₀ := by
  rw [isLargeInitialPenalty_def] at hpen; rw [sub_pos, div_lt_iff₀ hβ₀]
  nlinarith [(div_lt_iff₀ (mul_pos hF hd)).1 (by linarith : vDown χ z_up / (F_low * d_low) < β₀)]

private lemma convexOn_sub_le_inner_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : Differentiable ℝ φ) (y₁ y₂ : E) : φ y₁ + ⟪∇ φ y₁, y₂ - y₁⟫_ℝ ≤ φ y₂ := by
  have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y₂ - y₁)).const_add y₁
  have hf : HasFDerivAt φ (InnerProductSpace.toDual ℝ E (∇ φ y₁)) (y₁ + (0 : ℝ) • (y₂ - y₁)) := by
    simpa using hasGradientAt_iff_hasFDerivAt.1 (hdiff y₁).hasGradientAt
  have hd : HasDerivAt (fun s : ℝ ↦ φ (y₁ + s • (y₂ - y₁))) ⟪∇ φ y₁, y₂ - y₁⟫_ℝ 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt (0 : ℝ) hline
  have hslope : ∀ᶠ s : ℝ in 𝓝[>] 0, (φ (y₁ + s • (y₂ - y₁)) - φ y₁) / s ≤ φ y₂ - φ y₁ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
    have hle := hconv.2 (Set.mem_univ y₁) (Set.mem_univ y₂) (sub_nonneg.2 hs1.le) hs0.le
      (sub_add_cancel 1 s)
    rw [show (1 - s) • y₁ + s • y₂ = y₁ + s • (y₂ - y₁) by module] at hle
    rw [div_le_iff₀ hs0]; dsimp only [smul_eq_mul] at hle; linarith
  linarith [le_of_tendsto (by simpa [smul_eq_mul, div_eq_inv_mul] using
    hd.tendsto_slope_zero_right : Tendsto (fun s : ℝ ↦ (φ (y₁ + s • (y₂ - y₁)) - φ y₁) / s)
      (𝓝[>] 0) (𝓝 ⟪∇ φ y₁, y₂ - y₁⟫_ℝ)) hslope]

private lemma alpha_bounds_Q {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y} {h : Y → ℝ} {d : X → ℝ}
    {L_f W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ} (hδ_bot : ∀ u : X, δ u ≠ ⊥)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀) {α : ℕ → ℝ} {x : ℕ → X}
    {y z : ℕ → Y} (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    {s : ℕ} (hs : 1 ≤ s) :
    let z_up := dualBound (z 0) C_h
    0 < alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ∧
      alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ≤ α s ∧
      α s ≤ alphaUp β₀ χ z_up d_low d_up F_low := by
  intro z_up
  have htr := htraj; rw [isFADMMQTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2; have hξ := hsc.1
  have hbase := large_penalty_base_pos_qc hbd'.1 hbd'.2.1 hβ₀ hpen
  have hd_up : 0 < d_up := lt_of_lt_of_le hbd'.1 ((hbd'.2.2 0).2.1.trans (hbd'.2.2 0).2.2.1)
  have hF_up := lt_of_lt_of_le hbd'.2.1 ((hbd'.2.2 0).2.2.2.1.trans (hbd'.2.2 0).2.2.2.2)
  have hU0_le : modAugNumReal f δ g A h (x 0) (y 0) (z 0) (penaltySeq β₀ ξ p 0)
      (smoothSeq β₀ ξ p χ 0) ≤ F_up * d_up + 2 * z_up * (‖A‖ * x_up + ‖y 0‖) +
      (β₀ / 2) * (‖A‖ * x_up + ‖y 0‖) ^ 2 := by
    obtain ⟨hx0, hd0_ge, hd0_le, _, hF0_le⟩ := hbd'.2.2 0
    have hx0' := mem_effDom_fractionalObj_iff.1 hx0
    rw [toReal_fractionalObj (hδ_bot _) hx0'.1 hx0'.2] at hF0_le
    have hnum0 : f (x 0) + (δ (x 0)).toReal - g (x 0) ≤ F_up * d_up - h (A (x 0)) := by
      linarith [(div_le_iff₀ (lt_of_lt_of_le hbd'.1 hd0_ge)).1 hF0_le,
        mul_le_mul_of_nonneg_left hd0_le hF_up.le]
    have hsm0 := Optimization.nesterovSmooth_le hconv_h (continuous_of_lipschitz_qc hC hlip)
      (smoothSeq_pos hsched hβ₀ 0) (y 0)
    have hAx0 : ‖A (x 0) - y 0‖ ≤ ‖A‖ * x_up + ‖y 0‖ := by
      linarith [norm_sub_le (A (x 0)) (y 0), (A.le_opNorm (x 0)).trans (mul_le_mul_of_nonneg_left
        ((isBoundedEffectiveDomain_iff.1 hdom).2 (x 0) hx0) (norm_nonneg A))]
    have hzu_def : z_up = max ‖z 0‖ C_h := dualBound_def _ _
    have hlip0 : h (y 0) - h (A (x 0)) ≤ z_up * (‖A‖ * x_up + ‖y 0‖) := by
      have h1 := (abs_le.1 (hlip (y 0) (A (x 0)))).2; rw [norm_sub_rev] at h1
      exact h1.trans (mul_le_mul (hzu_def ▸ le_max_right _ _) hAx0 (norm_nonneg _)
        (hzu_def ▸ (norm_nonneg _).trans (le_max_left _ _)))
    have hin0 : ⟪A (x 0) - y 0, z 0⟫_ℝ ≤ z_up * (‖A‖ * x_up + ‖y 0‖) :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hAx0 (hzu_def ▸ le_max_left _ _) (norm_nonneg _)
        (add_nonneg (mul_nonneg (norm_nonneg A) (isBoundedEffectiveDomain_iff.1 hdom).1.le)
          (norm_nonneg _))).trans_eq (mul_comm _ _))
    have hq0 : (penaltySeq β₀ ξ p 0 / 2) * ‖A (x 0) - y 0‖ ^ 2 ≤
        (β₀ / 2) * (‖A‖ * x_up + ‖y 0‖) ^ 2 := by
      rw [penaltySeq_zero hsc.2.2.1.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAx0 2) (by positivity)
    rw [modAugNumReal_def, lagSmooth_def]; linarith
  set M_u := max (F_up * d_up + vUpGen ξ z_up / β₀)
    (F_up * d_up + 2 * z_up * (‖A‖ * x_up + ‖y 0‖) + (β₀ / 2) * (‖A‖ * x_up + ‖y 0‖) ^ 2)
  have hvu_nn : 0 ≤ vUpGen ξ z_up := by rw [vUpGen_def]; positivity
  have hM_pos : 0 < M_u := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have haD_pos : 0 < alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up := by
    rw [alphaDown_def]; exact div_pos (Real.sqrt_pos.2 hbd'.1) hM_pos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hUk_pos := modAugNumReal_pos hδ_bot hconv_h hC hlip hsched hβ₀ hbd hpen hy_min hz_upd k
  have hvd_nn : 0 ≤ vDown χ z_up := by rw [vDown_def]; positivity
  have hUk_ge : F_low * d_low - vDown χ z_up / β₀ ≤
      modAugNumReal f δ g A h (x k) (y k) (z k) (penaltySeq β₀ ξ p k) (smoothSeq β₀ ξ p χ k) := by
    linarith [modAugNumReal_ge_vDown hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd k,
      div_le_div_of_nonneg_left hvd_nn hβ₀ (penaltySeq_ge_initial hβ₀.le hξ.le p k)]
  have hUk_le : modAugNumReal f δ g A h (x k) (y k) (z k)
      (penaltySeq β₀ ξ p k) (smoothSeq β₀ ξ p χ k) ≤ M_u := by
    cases k with
    | zero => exact hU0_le.trans (le_max_right _ _)
    | succ m =>
      have h1 := modAugNumReal_le_vUpGen hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd
        (by omega : 1 ≤ m + 1)
      have h2 := div_le_div_of_nonneg_left hvu_nn hβ₀
        (penaltySeq_ge_initial hβ₀.le hξ.le p (m + 1))
      exact (by linarith : _ ≤ F_up * d_up + vUpGen ξ z_up / β₀).trans (le_max_left _ _)
  refine ⟨haD_pos, ?_, ?_⟩
  · rw [(htr k).1, alphaDown_def]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hbd'.2.2 k).2.1) hM_pos.le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hUk_pos hUk_le)
  · rw [(htr k).1, alphaUp_def]
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hbd'.2.2 k).2.2.1) hUk_pos.le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hbase hUk_ge)

private lemma sum_Icc_sub_succ (F : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (F t - F (t + 1)) = F 1 - F (T + 1) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private lemma penaltySeq_mono_qc {β₀ ξ p : ℝ} (hβ₀ : 0 ≤ β₀) (hξ : 0 ≤ ξ) (hp : 0 ≤ p)
    {s t : ℕ} (hst : s ≤ t) : penaltySeq β₀ ξ p s ≤ penaltySeq β₀ ξ p t := by
  rw [penaltySeq_def, penaltySeq_def]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg s) (Nat.cast_le.2 hst) hp) hξ)) hβ₀

/-! ### Sufficient Decrease and Potential Monotonicity for `FADMM-Q` -/

section ConvergenceAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Sufficient decrease of `modAugLagQ` in `(α, x)`. -/
theorem lemma_suff_dec_QT_X_lambda {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) (t : ℕ) :
    modAugLagQ f δ g A h d (α (t + 1)) (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t)
        (smoothSeq β₀ ξ p χ t) +
      epsXQ A (y 0) β₀ ξ θ (dualBound (z 0) C_h) x_up d_low d_up F_up *
        penaltySeq β₀ ξ p t * ‖x (t + 1) - x t‖ ^ 2 ≤
      modAugLagQ f δ g A h d (α t) (x t) (y t) (z t) (penaltySeq β₀ ξ p t)
        (smoothSeq β₀ ξ p χ t) := by
  have htr := htraj; rw [isFADMMQTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hd' := hd; rw [isDenomRegularQ_def] at hd'
  set β_t := penaltySeq β₀ ξ p t; set μ_t := smoothSeq β₀ ξ p χ t
  set z_up := dualBound (z 0) C_h
  have hβ := penaltySeq_pos hβ₀ hsc.1.le p t
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  obtain ⟨haD_pos, ha_lo, _, hell_pos, _⟩ :=
    lemma_beta_beta_Q hδ_bot (isLSmooth_iff.1 hf).1 hd'.2.1 hdom hconv_h hC hlip hA hsched hβ₀
      htraj hbd hpen (by omega : 1 ≤ t + 1)
  have hα_pos : 0 < α (t + 1) := lt_of_lt_of_le haD_pos ha_lo
  have hK_alpha : modAugLagQ f δ g A h d (α (t + 1)) (x t) (y t) (z t) β_t μ_t ≤
      modAugLagQ f δ g A h d (α t) (x t) (y t) (z t) β_t μ_t := by
    have hmin := (modAugLagQ_min_alpha_eq_neg_inv_modAugLagD f δ g A h d (x t) (y t) (z t) β_t μ_t
      (lt_of_lt_of_le hbd'.1 (hbd'.2.2 t).2.1)
      (modAugNumReal_pos hδ_bot hconv_h hC hlip hsched hβ₀ hbd hpen hy_min hz_upd t)).1
    rw [← (htr t).1] at hmin; exact hmin (α t)
  obtain ⟨ξ_g, hξ_g, ξ_sd, hξ_sd, hx_min⟩ := (htr t).2.1
  have hx_le : majObjQ f δ g A d L_f W_d θ (y t) (z t) β_t (α (t + 1)) (x t) ξ_g ξ_sd
      (x (t + 1)) ≤
      majObjQ f δ g A d L_f W_d θ (y t) (z t) β_t (α (t + 1)) (x t) ξ_g ξ_sd (x t) :=
    hx_min (Set.mem_univ (x t))
  rw [majObjQ_def, majObjQ_self,
    ← EReal.coe_toReal (ne_top_of_mem_effDom (mem_effDom_fractionalObj_iff.1
      (hbd'.2.2 (t + 1)).1).1) (hδ_bot (x (t + 1))),
    ← EReal.coe_toReal (ne_top_of_mem_effDom (mem_effDom_fractionalObj_iff.1
      (hbd'.2.2 t).1).1) (hδ_bot (x t)), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hx_le
  have hm1 := lagSmooth_le_majSmooth hf A (y t) (z t) hβ.le (x (t + 1)) (x t)
  have hm2 := neg_le_majConcave hg hξ_g (x (t + 1))
  have hm3 := mul_le_mul_of_nonneg_left (neg_sqrt_le_majDenomQ hd hξ_sd (x (t + 1)))
    (by positivity : 0 ≤ 2 / α (t + 1))
  have hnum_dec : modAugNumReal f δ g A h (x (t + 1)) (y t) (z t) β_t μ_t -
      (2 / α (t + 1)) * Real.sqrt (d (x (t + 1))) +
      ((θ - 1) / 2) * curvModulusQ A L_f W_d β_t (α (t + 1)) * ‖x (t + 1) - x t‖ ^ 2 ≤
      modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t -
      (2 / α (t + 1)) * Real.sqrt (d (x t)) := by
    rw [modAugNumReal_def, modAugNumReal_def]; linarith
  have hK_x : modAugLagQ f δ g A h d (α (t + 1)) (x (t + 1)) (y t) (z t) β_t μ_t +
      α (t + 1) ^ 2 * ((θ - 1) / 2) * curvModulusQ A L_f W_d β_t (α (t + 1)) *
        ‖x (t + 1) - x t‖ ^ 2 ≤
      modAugLagQ f δ g A h d (α (t + 1)) (x t) (y t) (z t) β_t μ_t := by
    have hm := mul_le_mul_of_nonneg_left hnum_dec (sq_nonneg (α (t + 1)))
    have hid : ∀ r : ℝ, α (t + 1) ^ 2 * (2 / α (t + 1) * r) = 2 * α (t + 1) * r :=
      fun r ↦ by field_simp [hα_pos.ne']
    rw [mul_sub, mul_add, mul_sub, hid, hid] at hm; rw [modAugLagQ_def, modAugLagQ_def]; linarith
  have hcurv_lo : β_t * ellLow A ≤ curvModulusQ A L_f W_d β_t (α (t + 1)) := by
    rw [ellLow_def, curvModulusQ_def]
    linarith [(isLSmooth_iff.1 hf).1, mul_nonneg (div_nonneg zero_le_two hα_pos.le) hd'.2.1]
  have hcurv_eps : epsXQ A (y 0) β₀ ξ θ z_up x_up d_low d_up F_up * β_t ≤
      α (t + 1) ^ 2 * ((θ - 1) / 2) * curvModulusQ A L_f W_d β_t (α (t + 1)) := by
    rw [epsXQ_def]
    have h1 := mul_le_mul (pow_le_pow_left₀ haD_pos.le ha_lo 2) hcurv_lo
      (mul_nonneg hβ.le hell_pos.le) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right h1 (by linarith [hsc.2.1] : 0 ≤ (θ - 1) / 2)]
  linarith [mul_le_mul_of_nonneg_right hcurv_eps (sq_nonneg ‖x (t + 1) - x t‖)]

/-- Sufficient decrease of `modAugLagQ` in `(y, z, β, μ)`. -/
theorem lemma_suff_dec_QT {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low)
    {t : ℕ} (ht : 1 ≤ t) :
    epsYQ A (y 0) β₀ ξ χ (dualBound (z 0) C_h) x_up d_low d_up F_up *
        penaltySeq β₀ ξ p t * ‖y (t + 1) - y t‖ ^ 2 +
      epsZQ A (y 0) β₀ ξ (dualBound (z 0) C_h) x_up d_low d_up F_up *
        penaltySeq β₀ ξ p t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 +
      modAugLagQ f δ g A h d (α (t + 1)) (x (t + 1)) (y (t + 1)) (z (t + 1))
        (penaltySeq β₀ ξ p (t + 1)) (smoothSeq β₀ ξ p χ (t + 1)) -
      modAugLagQ f δ g A h d (α (t + 1)) (x (t + 1)) (y t) (z t)
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) ≤
      potentialUQ β₀ ξ p χ C_h (dualBound (z 0) C_h) d_low d_up F_low t +
        potentialTQ β₀ ξ χ C_h (dualBound (z 0) C_h) d_low d_up F_low t -
        potentialUQ β₀ ξ p χ C_h (dualBound (z 0) C_h) d_low d_up F_low (t + 1) -
        potentialTQ β₀ ξ χ C_h (dualBound (z 0) C_h) d_low d_up F_low (t + 1) := by
  have htr := htraj; rw [isFADMMQTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  set β_t := penaltySeq β₀ ξ p t; set β_next := penaltySeq β₀ ξ p (t + 1)
  set μ_t := smoothSeq β₀ ξ p χ t; set μ_next := smoothSeq β₀ ξ p χ (t + 1)
  set α_next := α (t + 1); set z_up := dualBound (z 0) C_h
  have hβ := penaltySeq_pos hβ₀ hsc.1.le p t
  have hμ := smoothSeq_pos hsched hβ₀ t; have hμ_next := smoothSeq_pos hsched hβ₀ (t + 1)
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  obtain ⟨haD_pos, ha_lo, ha_hi⟩ :=
    alpha_bounds_Q hδ_bot hdom hconv_h hC hlip hsched hβ₀ htraj hbd hpen (by omega : 1 ≤ t + 1)
  have ha_sq := pow_le_pow_left₀ haD_pos.le ha_lo 2
  have ha_sq_up := pow_le_pow_left₀ (lt_of_lt_of_le haD_pos ha_lo).le ha_hi 2
  have hcont_h := continuous_of_lipschitz_qc hC hlip
  have hz_grad := (lemma_zz hconv_h hC hlip hsched hβ₀ hy_min hz_upd t).2.2.1
  have hstep1 : modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z t) β_t μ_t -
      modAugLagQ f δ g A h d α_next (x (t + 1)) (y t) (z t) β_t μ_t ≤
      -(1 / 2) * α_next ^ 2 * β_t * ‖y (t + 1) - y t‖ ^ 2 := by
    have h1 := convexOn_sub_le_inner_grad (Optimization.convexOn_nesterovSmooth hconv_h hcont_h hμ)
      (Optimization.differentiable_nesterovSmooth hconv_h hcont_h hμ) (y (t + 1)) (y t)
    rw [← hz_grad, show ⟪z (t + 1), y t - y (t + 1)⟫_ℝ = -⟪y (t + 1) - y t, z (t + 1)⟫_ℝ by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]] at h1
    have hpyth := norm_add_sq_real (A (x (t + 1)) - y (t + 1)) (y (t + 1) - y t)
    rw [show A (x (t + 1)) - y (t + 1) + (y (t + 1) - y t) = A (x (t + 1)) - y t by abel] at hpyth
    have hquad_y : (β_t / 2) * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 -
        (β_t / 2) * ‖A (x (t + 1)) - y t‖ ^ 2 = -(β_t / 2) * ‖y (t + 1) - y t‖ ^ 2 -
        β_t * ⟪A (x (t + 1)) - y (t + 1), y (t + 1) - y t⟫_ℝ := by rw [hpyth]; ring
    have hid : ⟪A (x (t + 1)) - y (t + 1), z t⟫_ℝ - ⟪A (x (t + 1)) - y t, z t⟫_ℝ +
        ⟪y (t + 1) - y t, z (t + 1)⟫_ℝ =
        β_t * ⟪A (x (t + 1)) - y (t + 1), y (t + 1) - y t⟫_ℝ := by
      rw [hz_upd t, inner_add_right, inner_smul_right, real_inner_comm (y (t + 1) - y t)]
      have hlin := congrArg (⟪·, z t⟫_ℝ) (by abel :
        A (x (t + 1)) - y (t + 1) - (A (x (t + 1)) - y t) + (y (t + 1) - y t) = 0)
      rw [inner_zero_left, inner_add_left, inner_sub_left] at hlin; linarith
    have hnum_y : modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z t) β_t μ_t -
        modAugNumReal f δ g A h (x (t + 1)) (y t) (z t) β_t μ_t ≤
        -(1 / 2) * β_t * ‖y (t + 1) - y t‖ ^ 2 := by
      rw [modAugNumReal_def, modAugNumReal_def, lagSmooth_def, lagSmooth_def]; linarith
    rw [modAugLagQ_def, modAugLagQ_def]
    exact (mul_le_mul_of_nonneg_left hnum_y (sq_nonneg α_next)).trans_eq' (by ring) |>.trans_eq
      (by ring)
  have hstep2 : epsZQ A (y 0) β₀ ξ z_up x_up d_low d_up F_up * β_t *
        ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 +
      (modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
        modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z t) β_t μ_t) ≤
      (1 / 2) * α_next ^ 2 * (4 * (1 + ξ) / χ ^ 2) * β_t * ‖y (t + 1) - y t‖ ^ 2 +
        potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low t -
        potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low (t + 1) := by
    have hz_diff : z (t + 1) - z t = β_t • (A (x (t + 1)) - y (t + 1)) := by rw [hz_upd t]; abel
    have hin_z : ⟪A (x (t + 1)) - y (t + 1), z (t + 1) - z t⟫_ℝ =
        β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 := by
      rw [hz_diff, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_z : ‖z (t + 1) - z t‖ ^ 2 = β_t ^ 2 * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 := by
      rw [hz_diff, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
    have hz_num : (1 / 2) * ξ * β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 +
        (modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
          modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z t) β_t μ_t) ≤
        ((1 + ξ) / β_t) * ‖z (t + 1) - z t‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left
        (by linarith [penaltySeq_succ_le hβ₀.le hsc.1.le hsc.2.2.1 t] : β_next - β_t ≤ ξ * β_t)
        (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2)
      have hsub : modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
          modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z t) β_t μ_t =
          ⟪A (x (t + 1)) - y (t + 1), z (t + 1) - z t⟫_ℝ +
            ((β_next - β_t) / 2) * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 := by
        rw [modAugNumReal_def, modAugNumReal_def, lagSmooth_def, lagSmooth_def, inner_sub_right]
        ring
      have h_eq : ((1 + ξ) / β_t) * (β_t ^ 2 * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2) =
          (1 / 2) * ξ * β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 +
            (β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 +
            (ξ * β_t) / 2 * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2) := by field_simp [hβ.ne']; ring
      rw [hsub, hin_z, hnorm_z, h_eq]; linarith
    have hepsZ : epsZQ A (y 0) β₀ ξ z_up x_up d_low d_up F_up * β_t *
        ‖A (x (t + 1)) - y (t + 1)‖ ^ 2 ≤
        α_next ^ 2 * ((1 / 2) * ξ * β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2) := by
      rw [epsZQ_def]
      have h1 : (1 / 2 : ℝ) * ξ * alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ^ 2 ≤
          (1 / 2 : ℝ) * ξ * α_next ^ 2 :=
        mul_le_mul_of_nonneg_left ha_sq (by linarith [hsc.1])
      calc ((1 / 2 : ℝ) * ξ * alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ^ 2) * β_t *
            ‖A (x (t + 1)) - y (t + 1)‖ ^ 2
          = ((1 / 2 : ℝ) * ξ * alphaDown A (y 0) β₀ ξ z_up x_up d_low d_up F_up ^ 2) *
              (β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2) := by ring
        _ ≤ ((1 / 2 : ℝ) * ξ * α_next ^ 2) * (β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = α_next ^ 2 * ((1 / 2) * ξ * β_t * ‖A (x (t + 1)) - y (t + 1)‖ ^ 2) := by ring
    have hdual_mul := mul_le_mul_of_nonneg_left
      (lemma_bound_dual hconv_h hC hlip hsched hβ₀ hy_min hz_upd ht)
      (by have := hsc.1; positivity : 0 ≤ α_next ^ 2 * ((1 + ξ) / β_t))
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
    have hinv_diff : 0 ≤ 6 / (t : ℝ) - 6 / ((t : ℝ) + 1) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) ht_pos]; linarith
    have hcoef_le := mul_le_mul_of_nonneg_right (mul_le_mul ha_sq_up
      (div_le_div_of_nonneg_left (by linarith [hsc.1] : 0 ≤ 1 + ξ) hβ₀
        (penaltySeq_ge_initial hβ₀.le hsc.1.le p t))
      (by have := hsc.1; positivity) (sq_nonneg _)) (by positivity : 0 ≤ 2 * C_h ^ 2)
    have hT_eq : alphaUp β₀ χ z_up d_low d_up F_low ^ 2 * ((1 + ξ) / β₀) * (2 * C_h ^ 2) *
        (6 / (t : ℝ) - 6 / ((t : ℝ) + 1)) = potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low t -
        potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low (t + 1) := by
      rw [potentialTQ_def, potentialTQ_def, Nat.cast_add, Nat.cast_one]
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hβ₀.ne', ht_pos.ne', ht1]; ring
    have hY_eq : α_next ^ 2 * ((1 + ξ) / β_t) * (2 * β_t ^ 2 / χ ^ 2 * ‖y (t + 1) - y t‖ ^ 2) =
        (1 / 2) * α_next ^ 2 * (4 * (1 + ξ) / χ ^ 2) * β_t * ‖y (t + 1) - y t‖ ^ 2 := by
      field_simp [hβ.ne', hχ.ne']; ring
    have hdiff_eq : modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
        modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z t) β_t μ_t =
        α_next ^ 2 * (modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t -
          modAugNumReal f δ g A h (x (t + 1)) (y (t + 1)) (z t) β_t μ_t) := by
      rw [modAugLagQ_def, modAugLagQ_def]; ring
    have hmul_z := mul_le_mul_of_nonneg_left hz_num (sq_nonneg α_next)
    have hmul_c := mul_le_mul_of_nonneg_right hcoef_le hinv_diff
    rw [mul_add, hY_eq] at hdual_mul; linarith
  have hstep3 : modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_next -
      modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t ≤
      potentialUQ β₀ ξ p χ C_h z_up d_low d_up F_low t -
        potentialUQ β₀ ξ p χ C_h z_up d_low d_up F_low (t + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (Optimization.nesterovSmooth_sub_nesterovSmooth_le
      hconv_h hC hlip hμ_next (smoothSeq_succ_le hsched hβ₀ t) (y (t + 1))) (sq_nonneg α_next)
    have h2 := mul_le_mul_of_nonneg_right ha_sq_up (mul_nonneg
      (by linarith [smoothSeq_succ_le hsched hβ₀ t] : 0 ≤ (μ_t - μ_next) / 2) (sq_nonneg C_h))
    rw [show modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_next -
        modAugLagQ f δ g A h d α_next (x (t + 1)) (y (t + 1)) (z (t + 1)) β_next μ_t =
        α_next ^ 2 * (Optimization.nesterovSmooth h μ_next (y (t + 1)) -
          Optimization.nesterovSmooth h μ_t (y (t + 1))) by
        rw [modAugLagQ_def, modAugLagQ_def, modAugNumReal_def, modAugNumReal_def]; ring,
      potentialUQ_def, potentialUQ_def]; linarith
  have hχ_sq : 4 * (1 + ξ) < χ ^ 2 := by
    have h1 : 0 ≤ 1 + ξ := by linarith [hsc.1]
    nlinarith [hsc.2.2.2, Real.sq_sqrt h1, Real.sqrt_nonneg (1 + ξ)]
  have hepsY : epsYQ A (y 0) β₀ ξ χ z_up x_up d_low d_up F_up * β_t * ‖y (t + 1) - y t‖ ^ 2 ≤
      (1 / 2) * α_next ^ 2 * β_t * ‖y (t + 1) - y t‖ ^ 2 -
        (1 / 2) * α_next ^ 2 * (4 * (1 + ξ) / χ ^ 2) * β_t * ‖y (t + 1) - y t‖ ^ 2 := by
    rw [epsYQ_def]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha_sq (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (sub_nonneg.2 ((div_le_one (sq_pos_of_pos hχ)).2 hχ_sq.le))
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hβ.le (sq_nonneg ‖y (t + 1) - y t‖))]
  linarith

/-- Potential lower bound and sufficient decrease for `FADMM-Q`. -/
theorem lemma_suff_dec_QT_quad {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    let z_up := dualBound (z 0) C_h
    let ε_x := epsXQ A (y 0) β₀ ξ θ z_up x_up d_low d_up F_up
    let ε_y := epsYQ A (y 0) β₀ ξ χ z_up x_up d_low d_up F_up
    let ε_z := epsZQ A (y 0) β₀ ξ z_up x_up d_low d_up F_up
    0 < ε_x ∧ 0 < ε_y ∧ 0 < ε_z ∧
      (∀ t : ℕ, 1 ≤ t →
        potentialLowQ A (y 0) β₀ ξ χ z_up x_up d_low d_up F_low F_up ≤
          potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z t) ∧
      (∀ t : ℕ, 1 ≤ t →
        min ε_x (min ε_y ε_z) * stepSqResidual A x y (penaltySeq β₀ ξ p) t ≤
          potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z t -
          potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z (t + 1)) := by
  intro z_up ε_x ε_y ε_z
  have htr := htraj; rw [isFADMMQTrajectory_def] at htr
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  have hbd' := hbd; rw [isBoundedTrajectoryObjective_def] at hbd'
  have hd' := hd; rw [isDenomRegularQ_def] at hd'
  have hy_min := fun k ↦ (htr k).2.2.1; have hz_upd := fun k ↦ (htr k).2.2.2
  obtain ⟨haD_pos, _, _, hell_pos, _, _, _, _, _⟩ :=
    lemma_beta_beta_Q hδ_bot (isLSmooth_iff.1 hf).1 hd'.2.1 hdom hconv_h hC hlip hA hsched hβ₀
      htraj hbd hpen le_rfl
  have hχ : 0 < χ := lt_of_le_of_lt (by positivity) hsc.2.2.2
  have hχ_sq : 4 * (1 + ξ) < χ ^ 2 := by
    have h1 : 0 ≤ 1 + ξ := by linarith [hsc.1]
    nlinarith [hsc.2.2.2, Real.sq_sqrt h1, Real.sqrt_nonneg (1 + ξ)]
  have hεx_pos : 0 < ε_x := by
    dsimp only [ε_x, z_up]; rw [epsXQ_def]
    have hθ : 0 < θ - 1 := by linarith [hsc.2.1]
    positivity
  have hεy_pos : 0 < ε_y := by
    dsimp only [ε_y, z_up]; rw [epsYQ_def]
    have hsub : 0 < 1 - 4 * (1 + ξ) / χ ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hχ)]; exact hχ_sq
    positivity
  have hεz_pos : 0 < ε_z := by
    dsimp only [ε_z, z_up]; rw [epsZQ_def]; have hξ := hsc.1; positivity
  refine ⟨hεx_pos, hεy_pos, hεz_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨_, ha_lo, ha_hi, _, _, _, _, _, _⟩ :=
      lemma_beta_beta_Q hδ_bot (isLSmooth_iff.1 hf).1 hd'.2.1 hdom hconv_h hC hlip hA hsched hβ₀
        htraj hbd hpen ht
    have hbase := large_penalty_base_pos_qc hbd'.1 hbd'.2.1 hβ₀ hpen
    have hvd_nn : 0 ≤ vDown χ z_up := by rw [vDown_def]; positivity
    have hU_ge : F_low * d_low - vDown χ z_up / β₀ ≤ modAugNumReal f δ g A h (x t) (y t) (z t)
        (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) := by
      linarith [modAugNumReal_ge_vDown hδ_bot hconv_h hC hlip hsched hβ₀ hbd hy_min hz_upd t,
        div_le_div_of_nonneg_left hvd_nn hβ₀ (penaltySeq_ge_initial hβ₀.le hsc.1.le p t)]
    have hquad_ge := mul_le_mul (pow_le_pow_left₀ haD_pos.le ha_lo 2) hU_ge hbase.le (sq_nonneg _)
    have hlin_ge := mul_le_mul ha_hi (Real.sqrt_le_sqrt (hbd'.2.2 t).2.2.1) (Real.sqrt_nonneg _)
      (haD_pos.le.trans (ha_lo.trans ha_hi))
    have hT_nn : 0 ≤ potentialTQ β₀ ξ χ C_h z_up d_low d_up F_low t := by
      rw [potentialTQ_def]; have hξ := hsc.1.le; positivity
    have hU_nn : 0 ≤ potentialUQ β₀ ξ p χ C_h z_up d_low d_up F_low t := by
      rw [potentialUQ_def]; exact mul_nonneg (by positivity) (smoothSeq_pos hsched hβ₀ t).le
    rw [potentialLowQ_def, potentialQ_def, modAugLagQ_def]; linarith
  · have hdec1 := lemma_suff_dec_QT_X_lambda hδ_bot hf hg hdom hconv_h hC hlip hd hA hsched hβ₀
      htraj hbd hpen t
    have hdec2 := lemma_suff_dec_QT hδ_bot hdom hconv_h hC hlip hsched hβ₀ htraj hbd hpen ht
    have hβ := penaltySeq_pos hβ₀ hsc.1.le p t
    have h1 := mul_le_mul_of_nonneg_right (min_le_left ε_x (min ε_y ε_z))
      (mul_nonneg hβ.le (sq_nonneg ‖x (t + 1) - x t‖))
    have h2 := mul_le_mul_of_nonneg_right ((min_le_right ε_x (min ε_y ε_z)).trans
      (min_le_left ε_y ε_z)) (mul_nonneg hβ.le (sq_nonneg ‖y (t + 1) - y t‖))
    have h3 := mul_le_mul_of_nonneg_right ((min_le_right ε_x (min ε_y ε_z)).trans
      (min_le_right ε_y ε_z)) (mul_nonneg hβ.le (sq_nonneg ‖A (x (t + 1)) - y (t + 1)‖))
    rw [stepSqResidual_def, potentialQ_def, potentialQ_def]
    dsimp only [ε_x, ε_y, ε_z] at h1 h2 h3; linarith

/-- Ergodic and best-iterate `O(T^{(p-1)/2})` convergence rate for `FADMM-Q`. -/
theorem theorem_conv_Q {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    let z_up := dualBound (z 0) C_h
    let ε_x := epsXQ A (y 0) β₀ ξ θ z_up x_up d_low d_up F_up
    let ε_y := epsYQ A (y 0) β₀ ξ χ z_up x_up d_low d_up F_up
    let ε_z := epsZQ A (y 0) β₀ ξ z_up x_up d_low d_up F_up
    let c₀ := (potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z 1 -
        potentialLowQ A (y 0) β₀ ξ χ z_up x_up d_low d_up F_low F_up) /
      min ε_x (min ε_y ε_z)
    (∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Icc 1 T, stepSqResidual A x y (penaltySeq β₀ ξ p) t) ≤ c₀) ∧
    (∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) ≤
        Real.sqrt (3 * c₀ * penaltySeq β₀ ξ p T * (T : ℝ))) ∧
    (∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) ≤
        Real.sqrt (3 * c₀ * β₀ * (1 + ξ)) * (T : ℝ) ^ ((p - 1) / 2)) ∧
    (∃ C > 0, ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) ≤
        C * (T : ℝ) ^ ((p - 1) / 2) ∧
      ∃ t_bar ∈ Finset.Icc 1 T,
        stepNormResidual A x y (penaltySeq β₀ ξ p) t_bar ≤ C * (T : ℝ) ^ ((p - 1) / 2)) := by
  intro z_up ε_x ε_y ε_z c₀
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  obtain ⟨hεx, hεy, hεz, hP_low, hP_dec⟩ :=
    lemma_suff_dec_QT_quad hδ_bot hf hg hdom hconv_h hC hlip hd hA hsched hβ₀ htraj hbd hpen
  have hε_min : 0 < min ε_x (min ε_y ε_z) := lt_min hεx (lt_min hεy hεz)
  have hc₀_nn : 0 ≤ c₀ := div_nonneg (sub_nonneg.2 (hP_low 1 le_rfl)) hε_min.le
  have hsum_sq : ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Icc 1 T, stepSqResidual A x y (penaltySeq β₀ ξ p) t) ≤ c₀ := by
    intro T hT
    have hle_sum : min ε_x (min ε_y ε_z) *
        (∑ t ∈ Finset.Icc 1 T, stepSqResidual A x y (penaltySeq β₀ ξ p) t) ≤
        ∑ t ∈ Finset.Icc 1 T,
          (potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z t -
            potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z (t + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht ↦ hP_dec t (Finset.mem_Icc.1 ht).1
    rw [sum_Icc_sub_succ _ hT] at hle_sum
    have hlow := hP_low (T + 1) (by omega); rw [le_div_iff₀' hε_min]; linarith
  have hsum_norm : ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) ≤
        Real.sqrt (3 * c₀ * penaltySeq β₀ ξ p T * (T : ℝ)) := by
    intro T hT
    have hβT := penaltySeq_pos hβ₀ hsc.1.le p T
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T) (fun _ ↦ (1 : ℝ))
      (fun t ↦ stepNormResidual A x y (penaltySeq β₀ ξ p) t)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hcs
    rw [show ((T + 1 - 1 : ℕ) : ℝ) = (T : ℝ) by simp] at hcs
    have hpt : ∀ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ^ 2 ≤
        3 * penaltySeq β₀ ξ p T * stepSqResidual A x y (penaltySeq β₀ ξ p) t := by
      intro t ht
      have hβt := penaltySeq_pos hβ₀ hsc.1.le p t
      have hβ_le := penaltySeq_mono_qc hβ₀.le hsc.1.le hsc.2.2.1.1.le (Finset.mem_Icc.1 ht).2
      rw [stepNormResidual_def, stepSqResidual_def]
      set a := ‖x (t + 1) - x t‖; set b := ‖y (t + 1) - y t‖
      set c := ‖A (x (t + 1)) - y (t + 1)‖
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      calc (penaltySeq β₀ ξ p t * (a + b + c)) ^ 2
          = penaltySeq β₀ ξ p t * (penaltySeq β₀ ξ p t * (a + b + c) ^ 2) := by ring
        _ ≤ penaltySeq β₀ ξ p T * (penaltySeq β₀ ξ p t * (3 * (a ^ 2 + b ^ 2 + c ^ 2))) :=
            mul_le_mul hβ_le (mul_le_mul_of_nonneg_left h3 hβt.le) (by positivity) hβT.le
        _ = _ := by ring
    have h1 : (∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t ^ 2) ≤
        3 * penaltySeq β₀ ξ p T * c₀ := by
      calc _ ≤ ∑ t ∈ Finset.Icc 1 T,
              3 * penaltySeq β₀ ξ p T * stepSqResidual A x y (penaltySeq β₀ ξ p) t :=
            Finset.sum_le_sum hpt
        _ = 3 * penaltySeq β₀ ξ p T *
              ∑ t ∈ Finset.Icc 1 T, stepSqResidual A x y (penaltySeq β₀ ξ p) t :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsum_sq T hT) (by positivity)
    exact Real.le_sqrt_of_sq_le
      (hcs.trans ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)).trans_eq (by ring)))
  have hrate : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t) ≤
        Real.sqrt (3 * c₀ * β₀ * (1 + ξ)) * (T : ℝ) ^ ((p - 1) / 2) := by
    intro T hT
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one hT1
    have hβ_bd : penaltySeq β₀ ξ p T ≤ β₀ * (1 + ξ) * (T : ℝ) ^ p := by
      rw [penaltySeq_def]; have hTp := Real.one_le_rpow hT1 hsc.2.2.1.1.le
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + ξ * (T : ℝ) ^ p ≤
        (1 + ξ) * (T : ℝ) ^ p) hβ₀.le]
    have hrad : 3 * c₀ * penaltySeq β₀ ξ p T * (T : ℝ) ≤
        (3 * c₀ * β₀ * (1 + ξ)) * (T : ℝ) ^ (p + 1) := by
      rw [Real.rpow_add hT_pos, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_bd (by positivity))
        hT_pos.le).trans_eq (by ring)
    have hsqrt_le : Real.sqrt (3 * c₀ * penaltySeq β₀ ξ p T * (T : ℝ)) ≤
        Real.sqrt (3 * c₀ * β₀ * (1 + ξ)) * Real.sqrt ((T : ℝ) ^ (p + 1)) := by
      rw [← Real.sqrt_mul (by have := hsc.1; positivity)]; exact Real.sqrt_le_sqrt hrad
    have hpow_div : (1 / (T : ℝ)) * Real.sqrt ((T : ℝ) ^ (p + 1)) = (T : ℝ) ^ ((p - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le,
        show (1 / (T : ℝ)) = (T : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div],
        ← Real.rpow_add hT_pos]; congr 1; ring
    calc _ ≤ (1 / (T : ℝ)) * Real.sqrt (3 * c₀ * penaltySeq β₀ ξ p T * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_norm T hT) (by positivity)
      _ ≤ (1 / (T : ℝ)) * (Real.sqrt (3 * c₀ * β₀ * (1 + ξ)) * Real.sqrt ((T : ℝ) ^ (p + 1))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = _ := by rw [← hpow_div]; ring
  refine ⟨hsum_sq, hsum_norm, hrate, Real.sqrt (3 * c₀ * β₀ * (1 + ξ)) + 1,
    by positivity, fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hr := (hrate T hT).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg hT_pos.le _))
  refine ⟨hr, ?_⟩
  by_contra hno; push Not at hno
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩ hno
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hlt
  rw [show ((T + 1 - 1 : ℕ) : ℝ) = (T : ℝ) by simp] at hlt
  rw [one_div, inv_mul_eq_div, div_le_iff₀' hT_pos] at hr; linarith

/-- Ergodic convergence of `stepNormResidual` and pointwise convergence of unscaled primal steps
to `0` (`main.tex:656–661`). -/
theorem remark_5_19_Q {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {L_f C_d W_d C_h x_up β₀ ξ θ p χ d_low d_up F_low F_up : ℝ}
    (hδ_bot : ∀ u : X, δ u ≠ ⊥) (hf : IsLSmooth f L_f) (hg : ConvexOn ℝ Set.univ g)
    (hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) x_up)
    (hconv_h : ConvexOn ℝ Set.univ h) (hC : 0 ≤ C_h)
    (hlip : ∀ y₁ y₂ : Y, |h y₁ - h y₂| ≤ C_h * ‖y₁ - y₂‖)
    (hd : IsDenomRegularQ d C_d W_d) (hA : A ≠ 0)
    (hsched : IsAdmissibleSchedule ξ θ p χ) (hβ₀ : 0 < β₀)
    {α : ℕ → ℝ} {x : ℕ → X} {y z : ℕ → Y}
    (htraj : IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z)
    (hbd : IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up)
    (hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) C_h)) F_low d_low) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, stepNormResidual A x y (penaltySeq β₀ ξ p) t)
      atTop (𝓝 0) ∧
    (∀ t : ℕ,
      ‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖ ≤
        β₀⁻¹ * stepNormResidual A x y (penaltySeq β₀ ξ p) t) ∧
    Tendsto (fun t : ℕ ↦
        ‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖)
      atTop (𝓝 0) := by
  have hsc := hsched; rw [isAdmissibleSchedule_def] at hsc
  obtain ⟨hsum_sq, _, _, C, _, hC_bd⟩ :=
    theorem_conv_Q hδ_bot hf hg hdom hconv_h hC hlip hd hA hsched hβ₀ htraj hbd hpen
  refine ⟨?_, ?_, ?_⟩
  · have hq : 0 < (1 - p) / 2 := by linarith [hsc.2.2.1.2]
    have h1 : Tendsto (fun T : ℕ ↦ C * (T : ℝ) ^ (-((1 - p) / 2))) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun T ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ by
        rw [stepNormResidual_def]; exact mul_nonneg (penaltySeq_pos hβ₀ hsc.1.le p t).le
          (by positivity))) (eventually_atTop.2 ⟨1, fun T hT ↦ (hC_bd T hT).1⟩)
      (by simpa only [show -((1 - p) / 2) = (p - 1) / 2 by ring] using h1)
  · intro t; rw [stepNormResidual_def]
    have h1 := mul_le_mul_of_nonneg_right (penaltySeq_ge_initial hβ₀.le hsc.1.le p t)
      (by positivity : 0 ≤ ‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖)
    simpa [inv_mul_cancel_left₀ hβ₀.ne'] using mul_le_mul_of_nonneg_left h1 (inv_pos.2 hβ₀).le
  · have hnn : ∀ t : ℕ, 0 ≤ stepSqResidual A x y (penaltySeq β₀ ξ p) (t + 1) := fun t ↦ by
      rw [stepSqResidual_def]
      exact mul_nonneg (penaltySeq_pos hβ₀ hsc.1.le p (t + 1)).le (by positivity)
    set z_up := dualBound (z 0) C_h
    set P₁ := potentialQ f δ g A h d C_h β₀ ξ p χ z_up d_low d_up F_low α x y z 1
    set P_low := potentialLowQ A (y 0) β₀ ξ χ z_up x_up d_low d_up F_low F_up
    set B := (P₁ - P_low) / min (epsXQ A (y 0) β₀ ξ θ z_up x_up d_low d_up F_up)
      (min (epsYQ A (y 0) β₀ ξ χ z_up x_up d_low d_up F_up)
        (epsZQ A (y 0) β₀ ξ z_up x_up d_low d_up F_up))
    have hbd_range : ∀ N : ℕ,
        ∑ t ∈ Finset.range N, stepSqResidual A x y (penaltySeq β₀ ξ p) (t + 1) ≤ B := by
      have heq : ∀ k : ℕ, ∑ t ∈ Finset.range k, stepSqResidual A x y (penaltySeq β₀ ξ p) (t + 1) =
          ∑ s ∈ Finset.Icc 1 k, stepSqResidual A x y (penaltySeq β₀ ξ p) s := by
        intro k; induction k with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      intro N; cases N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have h1 := hsum_sq 1 le_rfl; simp only [Finset.Icc_self, Finset.sum_singleton] at h1
        exact (hnn 0).trans h1
      | succ m => rw [heq (m + 1)]; exact hsum_sq (m + 1) (by omega)
    have hlim_sq : Tendsto (fun t : ℕ ↦ stepSqResidual A x y (penaltySeq β₀ ξ p) t) atTop (𝓝 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).1
        (summable_of_sum_range_le hnn hbd_range).tendsto_atTop_zero
    have hsq_tend : Tendsto (fun t : ℕ ↦
        (‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
        (by simpa using tendsto_const_nhds.mul hlim_sq :
          Tendsto (fun t : ℕ ↦ 3 * β₀⁻¹ * stepSqResidual A x y (penaltySeq β₀ ξ p) t) atTop (𝓝 0))
      set a := ‖x (t + 1) - x t‖; set b := ‖y (t + 1) - y t‖
      set c := ‖A (x (t + 1)) - y (t + 1)‖
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      rw [stepSqResidual_def]
      calc (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := h3
        _ = 3 * β₀⁻¹ * (β₀ * (a ^ 2 + b ^ 2 + c ^ 2)) := by field_simp [hβ₀.ne']
        _ ≤ 3 * β₀⁻¹ * (penaltySeq β₀ ξ p t * (a ^ 2 + b ^ 2 + c ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (penaltySeq_ge_initial hβ₀.le hsc.1.le p t) (by positivity)) (by positivity)
    simpa [Real.sqrt_sq (by positivity :
      0 ≤ ‖x (_ + 1) - x _‖ + ‖y (_ + 1) - y _‖ + ‖A (x (_ + 1)) - y (_ + 1)‖)] using
      hsq_tend.sqrt

end ConvergenceAnalysis

/-! ### Counterexample to Positive Potential Lower Bound -/

/-- Counterexample for Lemma 5.17(a) (`main.tex:631–642, 1887–1916`): on
`EuclideanSpace ℝ (Fin 1)` with `A = ContinuousLinearMap.id ℝ E` (`≠ 0`), all standing and
algorithmic assumptions hold while `potentialQ ... t = -1/2` for all `t ≥ 1`, refuting the
claimed existence of a positive lower bound `P_low > 0`. -/
theorem lemma_suff_dec_QT_quad_pos_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let f : E → ℝ := fun _ ↦ 2
    let δ : E → EReal := VariationalAnalysis.charIndicator ({0} : Set E)
    let g : E → ℝ := 0; let h : E → ℝ := 0; let d : E → ℝ := fun _ ↦ 1
    let ξ : ℝ := 1; let θ : ℝ := 2; let p : ℝ := 1 / 2; let χ : ℝ := 3; let β₀ : ℝ := 1
    let x : ℕ → E := 0; let y : ℕ → E := 0; let z : ℕ → E := 0
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 1 ∧
      IsLSmooth f 0 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧
      (∀ y₁ y₂ : E, |h y₁ - h y₂| ≤ (0 : ℝ) * ‖y₁ - y₂‖) ∧
      HasExactProximalOperators δ h ∧ IsDenomRegularQ d 0 0 ∧
      IsAdmissibleSchedule ξ θ p χ ∧ A ≠ 0 ∧
      IsFADMMQTrajectory f δ g A h d 0 0 β₀ ξ θ p χ α x y z ∧
      IsBoundedTrajectoryObjective f δ g A h d x 1 1 2 2 ∧
      IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 2 1 ∧
      (∀ t : ℕ, 1 ≤ t →
        potentialQ f δ g A h d 0 β₀ ξ p χ (dualBound (z 0) 0) 1 1 2 α x y z t = -1 / 2) ∧
      ¬ ∃ P_low > 0, ∀ t : ℕ, 1 ≤ t →
        P_low ≤ potentialQ f δ g A h d 0 β₀ ξ p χ (dualBound (z 0) 0) 1 1 2 α x y z t := by
  intro E A f δ g h d ξ θ p χ β₀ x y z α
  have hdom : IsBoundedEffectiveDomain (fractionalObj f δ g A h d) 1 := by
    rw [isBoundedEffectiveDomain_iff]; refine ⟨by norm_num, fun u hu ↦ ?_⟩
    rw [mem_effDom_fractionalObj_iff, mem_effDom_iff_ne_top] at hu
    have : u = 0 := by
      by_contra hne
      exact hu.1 (VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hne))
    subst this; norm_num
  have hf : IsLSmooth f 0 := isLSmooth_iff.2 ⟨le_rfl, differentiable_const _, fun u v ↦ by
    dsimp only [f]; rw [(hasGradientAt_const u (2 : ℝ)).gradient,
      (hasGradientAt_const v (2 : ℝ)).gradient, sub_self, norm_zero, zero_mul]⟩
  have hprox : HasExactProximalOperators δ h := by
    rw [hasExactProximalOperators_def]
    refine ⟨fun μ hμ y' ↦ ⟨y', fun u _ ↦ ?_⟩, fun μ _ x' ↦ ⟨0, fun u _ ↦ ?_⟩⟩
    · dsimp only [h]
      change (1 / (2 * μ)) * ‖y' - y'‖ ^ 2 + 0 ≤ (1 / (2 * μ)) * ‖u - y'‖ ^ 2 + 0
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, add_zero]
      exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hμ.le)) (sq_nonneg _)
    · by_cases hu : u = 0
      · subst hu; simp [δ]
      · change (((1 / (2 * μ)) * ‖(0 : E) - x'‖ ^ 2 : ℝ) : EReal) + δ 0 ≤
          (((1 / (2 * μ)) * ‖u - x'‖ ^ 2 : ℝ) : EReal) + δ u
        dsimp only [δ]
        rw [VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hu),
          EReal.coe_add_top]; exact le_top
  have hsqrt_d : (fun u : E ↦ Real.sqrt (d u)) = fun _ ↦ 1 := by
    funext _; dsimp only [d]; exact Real.sqrt_one
  have hd : IsDenomRegularQ d 0 0 := by
    rw [isDenomRegularQ_def]; refine ⟨le_rfl, le_rfl, fun _ _ ↦ by simp [d], ?_⟩
    rw [hsqrt_d]; exact (convexOn_const (1 : ℝ) convex_univ).isWeaklyConvexOn le_rfl
  have hsched : IsAdmissibleSchedule ξ θ p χ := by
    rw [isAdmissibleSchedule_def]
    refine ⟨by norm_num [ξ], by norm_num [θ], ⟨by norm_num [p], by norm_num [p]⟩, ?_⟩
    have hsq : Real.sqrt (1 + ξ) < (3 / 2 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num [ξ]
    calc 2 * Real.sqrt (1 + ξ) < 2 * (3 / 2 : ℝ) := by gcongr
      _ = χ := by norm_num [χ]
  have hA : A ≠ 0 := by
    intro h0
    have h1 : ‖A (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
      rw [ContinuousLinearMap.id_apply]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    rw [h0] at h1; simp at h1
  have hβ₀_pos : (0 : ℝ) < β₀ := by norm_num [β₀]
  have hns0 : ∀ {μ : ℝ}, 0 < μ → ∀ u : E, Optimization.nesterovSmooth h μ u = 0 := by
    intro μ hμ u
    have h1 : Optimization.nesterovSmooth (0 : E → ℝ) μ u ≤ 0 :=
      Optimization.nesterovSmooth_le (convexOn_const 0 convex_univ) continuous_const hμ u
    have h2 : 0 - Optimization.nesterovSmooth (0 : E → ℝ) μ u ≤ (μ / 2) * 0 ^ 2 :=
      Optimization.sub_nesterovSmooth_le (h := (0 : E → ℝ)) (convexOn_const 0 convex_univ)
        le_rfl (fun _ _ ↦ by simp) hμ u
    change Optimization.nesterovSmooth (0 : E → ℝ) μ u = 0; linarith
  have hU_eq : ∀ t : ℕ, modAugNumReal f δ g A h (x t) (y t) (z t)
      (penaltySeq β₀ ξ p t) (smoothSeq β₀ ξ p χ t) = 2 := by
    intro t; rw [modAugNumReal_def, lagSmooth_def]; dsimp only [x, y, z, Pi.zero_apply]
    rw [hns0 (smoothSeq_pos hsched hβ₀_pos t) 0,
      show δ 0 = 0 from VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton (0 : E)),
      EReal.toReal_zero]; simp [f, g, A]
  have h0g : (0 : E) ∈ realSubdiff g 0 :=
    (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 0 convex_univ)).2 (by simp)
  have h0sd : (0 : E) ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) 0 := by
    rw [hsqrt_d]
    exact (mem_realSubdiff_iff_forall_le_of_convexOn (convexOn_const 1 convex_univ)).2 (by simp)
  have htraj : IsFADMMQTrajectory f δ g A h d 0 0 β₀ ξ θ p χ α x y z := by
    rw [isFADMMQTrajectory_def]; intro t
    have hβ := penaltySeq_pos hβ₀_pos (by norm_num [ξ] : (0 : ℝ) ≤ ξ) p t
    have hμ := smoothSeq_pos hsched hβ₀_pos t
    refine ⟨?_, ⟨0, h0g, 0, h0sd, fun u _ ↦ ?_⟩, fun u _ ↦ ?_, by simp [x, y, z, A]⟩
    · rw [hU_eq t]; dsimp only [α, x, d, Pi.zero_apply]; norm_num
    · by_cases hu : u = 0
      · subst hu; simp [x, δ, majObjQ_def]
      · change majObjQ f δ g A d 0 0 θ (y t) (z t) _ _ (x t) 0 0 (x (t + 1)) ≤
          majObjQ f δ g A d 0 0 θ (y t) (z t) _ _ (x t) 0 0 u
        simp only [majObjQ_def]
        rw [show δ u = ⊤ from
          VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.2 hu),
          EReal.top_add_coe]; exact le_top
    · change Optimization.nesterovSmooth h _ (y (t + 1)) + _ ≤
        Optimization.nesterovSmooth h _ u + _
      rw [hns0 hμ, hns0 hμ, show yCenter A (x (t + 1)) (y t) (z t) (penaltySeq β₀ ξ p t) = 0 by
        simp [yCenter_def, lagSmoothGradY_def, x, y, z, A]]
      dsimp only [y, Pi.zero_apply]
      rw [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
      exact mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)
  have hbd : IsBoundedTrajectoryObjective f δ g A h d x 1 1 2 2 := by
    rw [isBoundedTrajectoryObjective_def]; refine ⟨by norm_num, by norm_num, fun _ ↦ ?_⟩
    have hm : (0 : E) ∈ effDom (fractionalObj f δ g A h d) := by
      rw [mem_effDom_fractionalObj_iff, mem_effDom_iff_ne_top]; exact ⟨by simp [δ], by simp [d]⟩
    have hF : (fractionalObj f δ g A h d 0).toReal = 2 := by
      rw [toReal_fractionalObj (VariationalAnalysis.charIndicator_ne_bot _ _)
        (mem_effDom_fractionalObj_iff.1 hm).1 (by simp [d]),
        VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton (0 : E)), EReal.toReal_zero]
      simp [f, g, h, d]
    exact ⟨hm, by norm_num [d], by norm_num [d], by simp [x, hF], by simp [x, hF]⟩
  have hpen : IsLargeInitialPenalty β₀ (vDown χ (dualBound (z 0) 0)) 2 1 := by
    rw [isLargeInitialPenalty_def, dualBound_def, vDown_def]; norm_num [z, β₀, χ]
  have hpot : ∀ t : ℕ, 1 ≤ t →
      potentialQ f δ g A h d 0 β₀ ξ p χ (dualBound (z 0) 0) 1 1 2 α x y z t = -1 / 2 := by
    intro t _; rw [potentialQ_def, modAugLagQ_def, potentialTQ_def, potentialUQ_def, hU_eq t]
    dsimp only [α, x, d, Pi.zero_apply]; norm_num
  refine ⟨hdom, hf, convexOn_const 0 convex_univ, convexOn_const 0 convex_univ,
    fun _ _ ↦ by simp [h], hprox, hd, hsched, hA, htraj, hbd, hpen, hpot, ?_⟩
  rintro ⟨P_low, hP_pos, hfor⟩; have h1 := hfor 1 le_rfl; rw [hpot 1 le_rfl] at h1; linarith

end Papers.arxiv_2411_07496

end
