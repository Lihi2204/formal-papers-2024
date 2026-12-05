/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Hsin Wang, Justin Baker, Cory Hauck,
   Bao Wang, "Learning to Control the Smoothness of Graph Convolutional Network Features",
   arXiv:2410.14604 (v1), https://arxiv.org/abs/2410.14604v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14604.ActivationGeometry

import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalized Smoothness Control for Linear and Leaky ReLU Activations

Formalizes the connected-graph normalized smoothness identities and exact range theorems for
linear and Leaky ReLU activations under eigenspace shifting
`\mathbf{z}(\alpha) = \mathbf{z} - \alpha \mathbf{e}` in `arXiv:2410.14604v1` using standard Lean
axioms:

1. **Connected-graph vector formulas**: eigenspace projection shift `shiftedVec_projVecM`,
   complement invariance `shiftedVec_projVecMPerp`, Pythagorean norm formula `norm_sq_shiftedVec`,
   connected normalized smoothness `normalizedSmoothness_of_connected_of_ne_zero`, complementarity
   `normalizedSmoothness_sq_add_div_norm_sq`, characterization `normalizedSmoothness_eq_one_iff`,
   and shifted normalized smoothness formulas.
2. **Linear smoothness control (`prop:smoothness-control-linear`)**: strict bound `< 1`, zero
   locus `α = ⟪G.augConstEigenvector, z⟫_ℝ`, level-set inversion
   `normalizedSmoothness_shiftedVec_eq_iff`, and full range `[0, 1)`
   (`prop_smoothness_control_linear`).
3. **Leaky ReLU smoothness control (`prop:smoothness-control-leaky-relu`)**: non-vanishing
   complement via the geometric lower bound, strict bound `< 1`, continuity, Intermediate Value
   attainment of `0` and all values in `[0, 1)`, minimum `0`, and supremum `1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.14604v1`):
- Section 4: connected-graph formulas for `shiftedVec` and
  `normalizedSmoothness`.
- Section 4 & Appendix C:
  `normalizedSmoothness_shiftedVec_lt_one`, `normalizedSmoothness_shiftedVec_eq_zero_iff`,
  `normalizedSmoothness_shiftedVec_eq_iff`, and `prop_smoothness_control_linear`.
- Section 4 & Appendix C:
  `projVecMPerp_actVec_leakyRelu_shiftedVec_ne_zero`, `actVec_leakyRelu_shiftedVec_ne_zero`,
  `normalizedSmoothness_actVec_leakyRelu_lt_one`, and `prop_smoothness_control_leaky_relu`.
-/

public section

namespace Papers.arxiv_2410_14604

open Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Connected-Graph Vector Formulas (`eq:node-feature-smoothness`) -/

private theorem inner_augConstEigenvector_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ⟪G.augConstEigenvector, G.augConstEigenvector⟫_ℝ = 1 := by
  have hne : Nonempty V := hconn.nonempty
  rw [real_inner_self_eq_norm_sq, G.norm_augConstEigenvector, one_pow]

section ConnectedSmoothnessFormulas

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Shifting `z` along `G.augConstEigenvector` shifts `projVecM G z` by `-α • e` on connected
graphs. -/
theorem shiftedVec_projVecM (hconn : G.Connected) (z : EuclideanSpace ℝ V) (α : ℝ) :
    projVecM G (shiftedVec G z α) = projVecM G z - α • G.augConstEigenvector := by
  rw [shiftedVec_def, projVecM_sub, projVecM_smul,
    projVecM_eq_of_connected hconn G.augConstEigenvector,
    inner_augConstEigenvector_self G hconn, one_smul]

/-- Shifting `z` along `G.augConstEigenvector` leaves the orthogonal complement `projVecMPerp G z`
invariant on connected graphs. -/
theorem shiftedVec_projVecMPerp (hconn : G.Connected) (z : EuclideanSpace ℝ V) (α : ℝ) :
    projVecMPerp G (shiftedVec G z α) = projVecMPerp G z := by
  rw [projVecMPerp_def, shiftedVec_projVecM G hconn, shiftedVec_def, projVecMPerp_def]
  abel

/-- Squared Euclidean norm decomposition for `shiftedVec G z α` on a connected graph. -/
theorem norm_sq_shiftedVec (hconn : G.Connected) (z : EuclideanSpace ℝ V) (α : ℝ) :
    ‖shiftedVec G z α‖ ^ 2 =
      ‖projVecMPerp G z‖ ^ 2 + (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2 := by
  have hne : Nonempty V := hconn.nonempty
  rw [norm_sq_eq_projVecM_add_projVecMPerp G (shiftedVec G z α), shiftedVec_projVecMPerp G hconn,
    shiftedVec_projVecM G hconn, projVecM_eq_of_connected hconn z, ← sub_smul, norm_smul,
    Real.norm_eq_abs, G.norm_augConstEigenvector, mul_one, sq_abs]
  ring

/-- On a connected graph, `normalizedSmoothness G z` equals `|⟪e, z⟫| / ‖z‖` for `z ≠ 0`. -/
theorem normalizedSmoothness_of_connected_of_ne_zero (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : z ≠ 0) :
    normalizedSmoothness G z = |⟪G.augConstEigenvector, z⟫_ℝ| / ‖z‖ := by
  rw [normalizedSmoothness_of_ne_zero G hz, norm_projVecM_eq_of_connected hconn z]

/-- Complementary Pythagorean identity `s(z)^2 + (‖z_{M^\perp}‖ / ‖z‖)^2 = 1` for `z ≠ 0`. -/
theorem normalizedSmoothness_sq_add_div_norm_sq {z : EuclideanSpace ℝ V} (hz : z ≠ 0) :
    normalizedSmoothness G z ^ 2 + (‖projVecMPerp G z‖ / ‖z‖) ^ 2 = 1 := by
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [normalizedSmoothness_of_ne_zero G hz, div_pow, div_pow, ← add_div,
    ← norm_sq_eq_projVecM_add_projVecMPerp G z, div_self (pow_ne_zero 2 hnorm)]

/-- Normalized smoothness reaches `1` if and only if the orthogonal complement `projVecMPerp G z`
vanishes. -/
theorem normalizedSmoothness_eq_one_iff (z : EuclideanSpace ℝ V) :
    normalizedSmoothness G z = 1 ↔ projVecMPerp G z = 0 := by
  by_cases hz : z = 0
  · subst hz
    have h0 : projVecM G (0 : EuclideanSpace ℝ V) = 0 := by
      rw [projVecM_def, map_zero]
    simp [projVecMPerp_def, h0]
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hpyth := normalizedSmoothness_sq_add_div_norm_sq G hz
    have hs_nn : 0 ≤ normalizedSmoothness G z := normalizedSmoothness_nonneg G z
    constructor
    · intro hs1
      have hdiv : (‖projVecMPerp G z‖ / ‖z‖) ^ 2 = 0 := by
        rw [hs1, one_pow] at hpyth
        linarith
      have hdiv0 : ‖projVecMPerp G z‖ / ‖z‖ = 0 := sq_eq_zero_iff.mp hdiv
      exact norm_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hnorm)
    · intro hperp
      have hsq : normalizedSmoothness G z ^ 2 = 1 := by
        rw [hperp, norm_zero, zero_div, zero_pow two_ne_zero, add_zero] at hpyth
        exact hpyth
      nlinarith

/-- If `projVecMPerp G z ≠ 0` on a connected graph, no shift `shiftedVec G z α` vanishes. -/
theorem shiftedVec_ne_zero_of_projVecMPerp_ne_zero (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) :
    ∀ α, shiftedVec G z α ≠ 0 := by
  intro α h0
  apply hz
  have hp : projVecM G (0 : EuclideanSpace ℝ V) = 0 := by rw [projVecM_def, map_zero]
  rw [← shiftedVec_projVecMPerp G hconn z α, h0, projVecMPerp_def, hp, sub_zero]

/-- Explicit ratio formula for `normalizedSmoothness G (shiftedVec G z α)` when `G` is connected
and `projVecMPerp G z ≠ 0`. -/
theorem normalizedSmoothness_shiftedVec_eq (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) (α : ℝ) :
    normalizedSmoothness G (shiftedVec G z α) =
      |⟪G.augConstEigenvector, z⟫_ℝ - α| /
        Real.sqrt (‖projVecMPerp G z‖ ^ 2 + (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2) := by
  have hne := shiftedVec_ne_zero_of_projVecMPerp_ne_zero G hconn hz α
  have hinner : ⟪G.augConstEigenvector, shiftedVec G z α⟫_ℝ =
      ⟪G.augConstEigenvector, z⟫_ℝ - α := by
    rw [shiftedVec_def, inner_sub_right, inner_smul_right, inner_augConstEigenvector_self G hconn,
      mul_one]
  rw [normalizedSmoothness_of_connected_of_ne_zero G hconn hne, hinner,
    ← Real.sqrt_sq (norm_nonneg (shiftedVec G z α)), norm_sq_shiftedVec G hconn z α]

/-- Radical form `s(z(α)) = √(1 - ‖z_{M^\perp}‖^2 / ‖z(α)‖^2)` when `G` is connected and
`projVecMPerp G z ≠ 0`. -/
theorem normalizedSmoothness_shiftedVec_eq_sqrt (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) (α : ℝ) :
    normalizedSmoothness G (shiftedVec G z α) =
      Real.sqrt (1 - ‖projVecMPerp G z‖ ^ 2 / ‖shiftedVec G z α‖ ^ 2) := by
  have hne := shiftedVec_ne_zero_of_projVecMPerp_ne_zero G hconn hz α
  have hpyth := normalizedSmoothness_sq_add_div_norm_sq G hne
  rw [shiftedVec_projVecMPerp G hconn z α, div_pow] at hpyth
  have hsq : normalizedSmoothness G (shiftedVec G z α) ^ 2 =
      1 - ‖projVecMPerp G z‖ ^ 2 / ‖shiftedVec G z α‖ ^ 2 := by
    linarith
  rw [← hsq, Real.sqrt_sq (normalizedSmoothness_nonneg G _)]

end ConnectedSmoothnessFormulas

/-! ### 2. Smoothness Control for Linear Activation (`prop:smoothness-control-linear`) -/

section SmoothnessControlLinear

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Under `G.Connected` and `projVecMPerp G z ≠ 0`, `normalizedSmoothness G (shiftedVec G z α)`
is strictly less than `1` for every shift `α`. -/
theorem normalizedSmoothness_shiftedVec_lt_one (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) :
    ∀ α, normalizedSmoothness G (shiftedVec G z α) < 1 := by
  intro α
  refine lt_of_le_of_ne (normalizedSmoothness_le_one G _) fun heq ↦ ?_
  have hperp := (normalizedSmoothness_eq_one_iff G (shiftedVec G z α)).mp heq
  rw [shiftedVec_projVecMPerp G hconn z α] at hperp
  exact hz hperp

/-- Under `G.Connected` and `projVecMPerp G z ≠ 0`, `normalizedSmoothness G (shiftedVec G z α)`
vanishes iff `α = ⟪G.augConstEigenvector, z⟫_ℝ`. -/
theorem normalizedSmoothness_shiftedVec_eq_zero_iff (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) (α : ℝ) :
    normalizedSmoothness G (shiftedVec G z α) = 0 ↔ α = ⟪G.augConstEigenvector, z⟫_ℝ := by
  rw [normalizedSmoothness_shiftedVec_eq G hconn hz α]
  have hpos : 0 < ‖projVecMPerp G z‖ ^ 2 + (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2 := by
    have hp : 0 < ‖projVecMPerp G z‖ := norm_pos_iff.mpr hz
    positivity
  have hsqrt : Real.sqrt (‖projVecMPerp G z‖ ^ 2 + (⟪G.augConstEigenvector, z⟫_ℝ - α) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  rw [div_eq_zero_iff, or_iff_left hsqrt, abs_eq_zero, sub_eq_zero, eq_comm]

/-- Level-set characterization for `normalizedSmoothness G (shiftedVec G z α) = t` when
`0 ≤ t < 1`. -/
theorem normalizedSmoothness_shiftedVec_eq_iff (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) (α : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    normalizedSmoothness G (shiftedVec G z α) = t ↔
      |α - ⟪G.augConstEigenvector, z⟫_ℝ| =
        Real.sqrt (t ^ 2 / (1 - t ^ 2)) * ‖projVecMPerp G z‖ := by
  rw [normalizedSmoothness_shiftedVec_eq G hconn hz α]
  set p : ℝ := ‖projVecMPerp G z‖
  set d : ℝ := ⟪G.augConstEigenvector, z⟫_ℝ - α
  have hp_pos : 0 < p := norm_pos_iff.mpr hz
  have hden_pos : 0 < p ^ 2 + d ^ 2 := by positivity
  have h1mt_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hdiv_nn : 0 ≤ t ^ 2 / (1 - t ^ 2) := div_nonneg (sq_nonneg t) h1mt_pos.le
  have hlhs_nn : 0 ≤ |d| / Real.sqrt (p ^ 2 + d ^ 2) := by positivity
  have hrhs_nn : 0 ≤ Real.sqrt (t ^ 2 / (1 - t ^ 2)) * p := by positivity
  rw [abs_sub_comm α ⟪G.augConstEigenvector, z⟫_ℝ]
  constructor
  · intro h
    have hsq : (|d| / Real.sqrt (p ^ 2 + d ^ 2)) ^ 2 = t ^ 2 := by rw [h]
    rw [div_pow, sq_abs, Real.sq_sqrt hden_pos.le, div_eq_iff hden_pos.ne'] at hsq
    have hd_sq : d ^ 2 = t ^ 2 / (1 - t ^ 2) * p ^ 2 := by
      rw [div_mul_eq_mul_div, eq_div_iff h1mt_pos.ne']
      linarith
    have hnorm_sq : |d| ^ 2 = (Real.sqrt (t ^ 2 / (1 - t ^ 2)) * p) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hdiv_nn, hd_sq]
    exact (sq_eq_sq₀ (abs_nonneg d) hrhs_nn).mp hnorm_sq
  · intro h
    have hnorm_sq : |d| ^ 2 = (Real.sqrt (t ^ 2 / (1 - t ^ 2)) * p) ^ 2 := by rw [h]
    rw [sq_abs, mul_pow, Real.sq_sqrt hdiv_nn] at hnorm_sq
    have hmul : (1 - t ^ 2) * d ^ 2 = t ^ 2 * p ^ 2 := by
      calc (1 - t ^ 2) * d ^ 2
          = (1 - t ^ 2) * (t ^ 2 / (1 - t ^ 2) * p ^ 2) := by rw [hnorm_sq]
        _ = t ^ 2 * p ^ 2 := by field_simp [h1mt_pos.ne']
    have hdiv_sq : (|d| / Real.sqrt (p ^ 2 + d ^ 2)) ^ 2 = t ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt hden_pos.le, div_eq_iff hden_pos.ne']
      linarith
    exact (sq_eq_sq₀ hlhs_nn ht0).mp hdiv_sq

/-- Proposition `prop:smoothness-control-linear`: for a connected graph and signal `z` with
`projVecMPerp G z ≠ 0`, `α ↦ normalizedSmoothness G (shiftedVec G z α)` uniquely achieves its
minimum `0` at `⟪G.augConstEigenvector, z⟫_ℝ`, stays strictly below `1`, has range `[0, 1)`, and
has supremum `1`. -/
theorem prop_smoothness_control_linear (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) :
    (normalizedSmoothness G (shiftedVec G z ⟪G.augConstEigenvector, z⟫_ℝ) = 0) ∧
      (∀ α, normalizedSmoothness G (shiftedVec G z α) = 0 ↔
        α = ⟪G.augConstEigenvector, z⟫_ℝ) ∧
      (∀ α, normalizedSmoothness G (shiftedVec G z α) < 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ α, normalizedSmoothness G (shiftedVec G z α) = t) ∧
      Set.range (fun α ↦ normalizedSmoothness G (shiftedVec G z α)) = Set.Ico 0 1 ∧
      IsLeast (Set.range fun α ↦ normalizedSmoothness G (shiftedVec G z α)) 0 ∧
      sSup (Set.range fun α ↦ normalizedSmoothness G (shiftedVec G z α)) = 1 := by
  have hzero_iff := normalizedSmoothness_shiftedVec_eq_zero_iff G hconn hz
  have hzero : normalizedSmoothness G (shiftedVec G z ⟪G.augConstEigenvector, z⟫_ℝ) = 0 :=
    (hzero_iff _).mpr rfl
  have hlt := normalizedSmoothness_shiftedVec_lt_one G hconn hz
  have hattain : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ∃ α, normalizedSmoothness G (shiftedVec G z α) = t := by
    rintro t ⟨ht0, ht1⟩
    let r := Real.sqrt (t ^ 2 / (1 - t ^ 2)) * ‖projVecMPerp G z‖
    refine ⟨⟪G.augConstEigenvector, z⟫_ℝ + r, ?_⟩
    rw [normalizedSmoothness_shiftedVec_eq_iff G hconn hz _ ht0 ht1]
    simp only [add_sub_cancel_left]
    exact abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hrange : Set.range (fun α ↦ normalizedSmoothness G (shiftedVec G z α)) = Set.Ico 0 1 := by
    ext t
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨normalizedSmoothness_nonneg G _, hlt α⟩
    · exact hattain t
  have hleast : IsLeast (Set.range fun α ↦ normalizedSmoothness G (shiftedVec G z α)) 0 := by
    refine ⟨⟨⟪G.augConstEigenvector, z⟫_ℝ, hzero⟩, ?_⟩
    rintro y ⟨α, rfl⟩
    exact normalizedSmoothness_nonneg G _
  have hsup : sSup (Set.range fun α ↦ normalizedSmoothness G (shiftedVec G z α)) = 1 := by
    rw [hrange, csSup_Ico (zero_lt_one' ℝ)]
  exact ⟨hzero, hzero_iff, hlt, hattain, hrange, hleast, hsup⟩

end SmoothnessControlLinear

/-! ### 3. Smoothness Control for Leaky ReLU Activation (`prop:smoothness-control-leaky-relu`) -/

private theorem continuous_actVec_leakyRelu_shiftedVec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : EuclideanSpace ℝ V) (a : ℝ) :
    Continuous (fun α : ℝ ↦ actVec (Real.leakyRelu a) (shiftedVec G z α)) := by
  have hcomp : Continuous (fun (α : ℝ) (v : V) ↦ Real.leakyRelu a (shiftedVec G z α v)) := by
    refine continuous_pi fun v ↦ ?_
    simp_rw [shiftedVec_apply, Real.leakyRelu_def]
    have hlin : Continuous (fun α : ℝ ↦ z v - α * G.augConstEigenvector v) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    exact hlin.max (continuous_const.mul hlin)
  have hfun : (fun α : ℝ ↦ actVec (Real.leakyRelu a) (shiftedVec G z α)) =
      WithLp.toLp 2 ∘ fun (α : ℝ) (v : V) ↦ Real.leakyRelu a (shiftedVec G z α v) := by
    funext α
    rw [actVec_def]
    rfl
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).comp hcomp

private theorem actVec_leakyRelu_of_pos {V : Type*} {a : ℝ} (ha1 : a < 1)
    (x : EuclideanSpace ℝ V) (hx : ∀ v, 0 < x v) :
    actVec (Real.leakyRelu a) x = x := by
  ext v
  rw [actVec_apply, Real.leakyRelu_def]
  exact max_eq_left (by nlinarith [hx v])

private theorem actVec_leakyRelu_apply_neg_of_neg {V : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (x : EuclideanSpace ℝ V) (v : V) (hv : x v < 0) :
    actVec (Real.leakyRelu a) x v < 0 := by
  rw [actVec_apply, Real.leakyRelu_def, max_eq_right (by nlinarith)]
  exact mul_neg_of_pos_of_neg ha0 hv

section SmoothnessControlLeakyRelu

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Under `G.Connected`, `projVecMPerp G z ≠ 0`, and `0 < a < 1`, the orthogonal complement of
`actVec (Real.leakyRelu a) (shiftedVec G z α)` never vanishes. -/
theorem projVecMPerp_actVec_leakyRelu_shiftedVec_ne_zero (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ α, projVecMPerp G (actVec (Real.leakyRelu a) (shiftedVec G z α)) ≠ 0 := by
  intro α
  have hbound :=
    (norm_projVecMPerp_actVec_leakyRelu_bounds G ha0.le ha1.le (shiftedVec G z α)).1
  rw [shiftedVec_projVecMPerp G hconn z α] at hbound
  have hpos : 0 < a * ‖projVecMPerp G z‖ := mul_pos ha0 (norm_pos_iff.mpr hz)
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le hpos hbound).ne'

/-- Under `G.Connected`, `projVecMPerp G z ≠ 0`, and `0 < a < 1`,
`actVec (Real.leakyRelu a) (shiftedVec G z α)` never vanishes. -/
theorem actVec_leakyRelu_shiftedVec_ne_zero (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ α, actVec (Real.leakyRelu a) (shiftedVec G z α) ≠ 0 := by
  intro α h0
  apply projVecMPerp_actVec_leakyRelu_shiftedVec_ne_zero G hconn hz ha0 ha1 α
  have hp : projVecM G (0 : EuclideanSpace ℝ V) = 0 := by rw [projVecM_def, map_zero]
  rw [h0, projVecMPerp_def, hp, sub_zero]

/-- Under `G.Connected`, `projVecMPerp G z ≠ 0`, and `0 < a < 1`, the normalized smoothness of
`actVec (Real.leakyRelu a) (shiftedVec G z α)` is strictly less than `1` for all `α`. -/
theorem normalizedSmoothness_actVec_leakyRelu_lt_one (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ α, normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α)) < 1 := by
  intro α
  refine lt_of_le_of_ne (normalizedSmoothness_le_one G _) fun heq ↦ ?_
  have hperp := (normalizedSmoothness_eq_one_iff G _).mp heq
  exact projVecMPerp_actVec_leakyRelu_shiftedVec_ne_zero G hconn hz ha0 ha1 α hperp

/-- Proposition `prop:smoothness-control-leaky-relu`: for a connected graph, `projVecMPerp G z ≠ 0`,
and `0 < a < 1`, the normalized smoothness of `actVec (Real.leakyRelu a) (shiftedVec G z α)`
attains `0`, has minimum `0`, has supremum `1`, and has range `[0, 1)`. -/
theorem prop_smoothness_control_leaky_relu (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∃ α₀, normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α₀)) = 0) ∧
      IsLeast
        (Set.range fun α ↦ normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α)))
        0 ∧
      sSup
        (Set.range fun α ↦ normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α))) =
        1 ∧
      Set.range (fun α ↦ normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α))) =
        Set.Ico 0 1 := by
  have hneV : Nonempty V := hconn.nonempty
  have hne_act := actVec_leakyRelu_shiftedVec_ne_zero G hconn hz ha0 ha1
  have hlt := normalizedSmoothness_actVec_leakyRelu_lt_one G hconn hz ha0 ha1
  let h : ℝ → EuclideanSpace ℝ V := fun α ↦ actVec (Real.leakyRelu a) (shiftedVec G z α)
  let f : ℝ → ℝ := fun α ↦ ⟪G.augConstEigenvector, h α⟫_ℝ
  let g : ℝ → ℝ := fun α ↦ normalizedSmoothness G (h α)
  have hh_cont : Continuous h := continuous_actVec_leakyRelu_shiftedVec G z a
  have hf_cont : Continuous f := continuous_const.inner hh_cont
  have hg_eq : ∀ α, g α = |f α| / ‖h α‖ := fun α ↦
    normalizedSmoothness_of_connected_of_ne_zero G hconn (hne_act α)
  have hg_cont : Continuous g := by
    have hg_fun : g = fun α ↦ |f α| / ‖h α‖ := funext hg_eq
    rw [hg_fun]
    exact (continuous_abs.comp hf_cont).div hh_cont.norm fun α ↦ norm_ne_zero_iff.mpr (hne_act α)
  let α_neg : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ z v / G.augConstEigenvector v) - 1
  let α_pos : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun v ↦ z v / G.augConstEigenvector v) + 1
  have hα_lt : α_neg < α_pos := by
    obtain ⟨v₀⟩ := hneV
    have h1 := Finset.inf'_le (fun v ↦ z v / G.augConstEigenvector v) (Finset.mem_univ v₀)
    have h2 := Finset.le_sup' (fun v ↦ z v / G.augConstEigenvector v) (Finset.mem_univ v₀)
    linarith
  have hpos_entries : ∀ α ≤ α_neg, ∀ v : V, 0 < shiftedVec G z α v := by
    intro α hα v
    have hev : 0 < G.augConstEigenvector v := G.augConstEigenvector_pos v
    have hle := Finset.inf'_le (fun u ↦ z u / G.augConstEigenvector u) (Finset.mem_univ v)
    have hdiv : α < z v / G.augConstEigenvector v := by linarith
    have hmul : α * G.augConstEigenvector v < z v := (lt_div_iff₀ hev).mp hdiv
    rw [shiftedVec_apply]
    linarith
  have hneg_entries : ∀ v : V, shiftedVec G z α_pos v < 0 := by
    intro v
    have hev : 0 < G.augConstEigenvector v := G.augConstEigenvector_pos v
    have hle := Finset.le_sup' (fun u ↦ z u / G.augConstEigenvector u) (Finset.mem_univ v)
    have hdiv : z v / G.augConstEigenvector v < α_pos := by linarith
    have hmul : z v < α_pos * G.augConstEigenvector v := (div_lt_iff₀ hev).mp hdiv
    rw [shiftedVec_apply]
    linarith
  have hf_pos : 0 < f α_neg := by
    have hact_neg : h α_neg = shiftedVec G z α_neg :=
      actVec_leakyRelu_of_pos ha1 _ (hpos_entries α_neg le_rfl)
    have hf_sum : f α_neg = ∑ v : V, G.augConstEigenvector v * h α_neg v := by
      simp only [f, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
    rw [hf_sum]
    refine Finset.sum_pos (fun v _ ↦ ?_) Finset.univ_nonempty
    rw [hact_neg]
    exact mul_pos (G.augConstEigenvector_pos v) (hpos_entries α_neg le_rfl v)
  have hf_neg : f α_pos < 0 := by
    have hf_sum : f α_pos = ∑ v : V, G.augConstEigenvector v * h α_pos v := by
      simp only [f, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
    rw [hf_sum]
    refine Finset.sum_neg (fun v _ ↦ ?_) Finset.univ_nonempty
    exact mul_neg_of_pos_of_neg (G.augConstEigenvector_pos v)
      (actVec_leakyRelu_apply_neg_of_neg ha0 ha1 _ v (hneg_entries v))
  obtain ⟨α₀, hα₀_mem, hfα₀⟩ :=
    intermediate_value_Icc' hα_lt.le hf_cont.continuousOn ⟨hf_neg.le, hf_pos.le⟩
  have hgα₀ : g α₀ = 0 := by
    rw [hg_eq, hfα₀, abs_zero, zero_div]
  have hattain : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ α, g α = t := by
    rintro t ⟨ht0, ht1⟩
    let p : ℝ := ‖projVecMPerp G z‖
    let r : ℝ := Real.sqrt (t ^ 2 / (1 - t ^ 2)) * p
    let α_hi : ℝ := min α_neg (⟪G.augConstEigenvector, z⟫_ℝ - r)
    have hα_hi_le_neg : α_hi ≤ α_neg := min_le_left _ _
    have hα_hi_le_α₀ : α_hi ≤ α₀ := hα_hi_le_neg.trans hα₀_mem.1
    have hact_hi : h α_hi = shiftedVec G z α_hi :=
      actVec_leakyRelu_of_pos ha1 _ (hpos_entries α_hi hα_hi_le_neg)
    have hg_hi_eq : g α_hi = normalizedSmoothness G (shiftedVec G z α_hi) := by
      simp only [g, hact_hi]
    have h1mt_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hdiv_nn : 0 ≤ t ^ 2 / (1 - t ^ 2) := div_nonneg (sq_nonneg t) h1mt_pos.le
    have hr_nn : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hd_ge : r ≤ ⟪G.augConstEigenvector, z⟫_ℝ - α_hi := by
      have hmin := min_le_right α_neg (⟪G.augConstEigenvector, z⟫_ℝ - r)
      linarith
    have hd_sq : r ^ 2 ≤ (⟪G.augConstEigenvector, z⟫_ℝ - α_hi) ^ 2 :=
      pow_le_pow_left₀ hr_nn hd_ge 2
    have hr_sq : r ^ 2 = t ^ 2 / (1 - t ^ 2) * p ^ 2 := by
      simp only [r, mul_pow, Real.sq_sqrt hdiv_nn]
    set d : ℝ := ⟪G.augConstEigenvector, z⟫_ℝ - α_hi
    have hden_pos : 0 < p ^ 2 + d ^ 2 := by
      have hp_pos : 0 < p := norm_pos_iff.mpr hz
      positivity
    have hmul_le : t ^ 2 * p ^ 2 ≤ (1 - t ^ 2) * d ^ 2 := by
      calc t ^ 2 * p ^ 2
          = (1 - t ^ 2) * (t ^ 2 / (1 - t ^ 2) * p ^ 2) := by field_simp [h1mt_pos.ne']
        _ = (1 - t ^ 2) * r ^ 2 := by rw [hr_sq]
        _ ≤ (1 - t ^ 2) * d ^ 2 := mul_le_mul_of_nonneg_left hd_sq h1mt_pos.le
    have ht_sq_le : t ^ 2 ≤ d ^ 2 / (p ^ 2 + d ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hg_hi_sq : g α_hi ^ 2 = d ^ 2 / (p ^ 2 + d ^ 2) := by
      rw [hg_hi_eq, normalizedSmoothness_shiftedVec_eq G hconn hz α_hi, div_pow, sq_abs,
        Real.sq_sqrt hden_pos.le]
    have ht_le_hi : t ≤ g α_hi := by
      have hg_nn : 0 ≤ g α_hi := normalizedSmoothness_nonneg G _
      exact (pow_le_pow_iff_left₀ ht0 hg_nn two_ne_zero).mp (hg_hi_sq ▸ ht_sq_le)
    obtain ⟨α, -, hα_eq⟩ :=
      intermediate_value_Icc' hα_hi_le_α₀ hg_cont.continuousOn ⟨hgα₀.symm ▸ ht0, ht_le_hi⟩
    exact ⟨α, hα_eq⟩
  have hrange : Set.range g = Set.Ico 0 1 := by
    ext t
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨normalizedSmoothness_nonneg G _, hlt α⟩
    · exact hattain t
  have hleast : IsLeast (Set.range g) 0 := by
    refine ⟨⟨α₀, hgα₀⟩, ?_⟩
    rintro y ⟨α, rfl⟩
    exact normalizedSmoothness_nonneg G _
  have hsup : sSup (Set.range g) = 1 := by
    rw [hrange, csSup_Ico (zero_lt_one' ℝ)]
  exact ⟨⟨α₀, hgα₀⟩, hleast, hsup, hrange⟩

end SmoothnessControlLeakyRelu

end Papers.arxiv_2410_14604
