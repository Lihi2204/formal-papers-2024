module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Positive Definite Operators and Operator-Weighted Hilbert Geometry

This module formalizes uniformly coercive symmetric bounded linear operators `IsPosDefOp` on a
real inner product space `H`, their induced inner product `innerL`, norm `normL`, point-to-set
distance `distL`, continuous linear invertibility `IsPosDefOp.equiv` / `posDefInv` on complete
Hilbert spaces, and the dual Cauchy–Schwarz inequality for `arXiv:2412.09077v1` (Section 1.1).

## Main declarations

* `Papers.arxiv_2412_09077.IsPosDefOp`: symmetric uniformly coercive operators.
* `Papers.arxiv_2412_09077.innerL`, `Papers.arxiv_2412_09077.normL`,
  `Papers.arxiv_2412_09077.distL`: `L`-weighted inner product, norm, polarization identities,
  curve differentiation rules, and point-to-set distance.
* `Papers.arxiv_2412_09077.IsPosDefOp.equiv`, `Papers.arxiv_2412_09077.posDefInv`,
  `Papers.arxiv_2412_09077.isPosDefOp_posDefInv`,
  `Papers.arxiv_2412_09077.abs_innerL_le_normL_mul_normL`,
  `Papers.arxiv_2412_09077.abs_inner_le_normL_posDefInv_mul_normL`: invertibility and dual norms.

## Source correspondence

* Section 1.1 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 90–108, `\eqref{eq:main}`):
  `Papers.arxiv_2412_09077.IsPosDefOp`, `Papers.arxiv_2412_09077.innerL`,
  `Papers.arxiv_2412_09077.normL`, `Papers.arxiv_2412_09077.distL`,
  `Papers.arxiv_2412_09077.posDefInv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section PosDefAndWeightedNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded linear operator `L : H →L[ℝ] H` on a real inner product space is *positive definite*
(strongly positive) if it is symmetric and uniformly coercive:
`∃ m > 0, ∀ x, m * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ`. -/
def IsPosDefOp (L : H →L[ℝ] H) : Prop :=
  L.IsSymmetric ∧ ∃ m : ℝ, 0 < m ∧ ∀ x : H, m * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ

/-- Definitional unfolding of `IsPosDefOp`. -/
theorem isPosDefOp_def (L : H →L[ℝ] H) :
    IsPosDefOp L ↔ L.IsSymmetric ∧ ∃ m : ℝ, 0 < m ∧ ∀ x : H, m * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ := (Iff.rfl)

@[simp, grind =]
theorem isPosDefOp_iff {L : H →L[ℝ] H} :
    IsPosDefOp L ↔ L.IsSymmetric ∧ ∃ m : ℝ, 0 < m ∧ ∀ x : H, m * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ := (Iff.rfl)

/-- A positive definite operator is symmetric. -/
theorem IsPosDefOp.isSymmetric {L : H →L[ℝ] H} (hL : IsPosDefOp L) : L.IsSymmetric := hL.1

/-- A positive definite operator admits a positive quadratic coercivity constant. -/
theorem IsPosDefOp.exists_coercive {L : H →L[ℝ] H} (hL : IsPosDefOp L) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : H, m * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ := hL.2

/-- The quadratic form `⟪L x, x⟫_ℝ` of a positive definite operator is nonnegative. -/
theorem IsPosDefOp.inner_nonneg {L : H →L[ℝ] H} (hL : IsPosDefOp L) (x : H) : 0 ≤ ⟪L x, x⟫_ℝ := by
  obtain ⟨m, hm, hcoer⟩ := hL.2
  exact (mul_nonneg hm.le (sq_nonneg ‖x‖)).trans (hcoer x)

/-- Every positive definite operator is positive (`ContinuousLinearMap.IsPositive`). -/
theorem IsPosDefOp.isPositive {L : H →L[ℝ] H} (hL : IsPosDefOp L) : L.IsPositive :=
  (ContinuousLinearMap.isPositive_iff L).2 ⟨hL.isSymmetric, hL.inner_nonneg⟩

/-- For a positive definite operator `L`, `⟪L x, x⟫_ℝ > 0` whenever `x ≠ 0`. -/
theorem IsPosDefOp.inner_pos_of_ne_zero {L : H →L[ℝ] H} (hL : IsPosDefOp L) {x : H} (hx : x ≠ 0) :
    0 < ⟪L x, x⟫_ℝ := by
  obtain ⟨m, hm, hcoer⟩ := hL.2
  exact (mul_pos hm (sq_pos_of_pos (norm_pos_iff.2 hx))).trans_le (hcoer x)

/-- For a positive definite operator `L`, `⟪L x, x⟫_ℝ = 0` iff `x = 0`. -/
theorem IsPosDefOp.inner_eq_zero_iff {L : H →L[ℝ] H} (hL : IsPosDefOp L) (x : H) :
    ⟪L x, x⟫_ℝ = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (hL.inner_pos_of_ne_zero hx).ne' h, fun h ↦ by simp [h]⟩

/-- The identity operator on any real inner product space is positive definite. -/
theorem isPosDefOp_id : IsPosDefOp (ContinuousLinearMap.id ℝ H) :=
  ⟨LinearMap.IsSymmetric.id, 1, zero_lt_one, fun x ↦ by simp⟩

/-- Scaling a positive definite operator by a positive real scalar preserves `IsPosDefOp`. -/
theorem IsPosDefOp.smul {L : H →L[ℝ] H} (hL : IsPosDefOp L) {c : ℝ} (hc : 0 < c) :
    IsPosDefOp (c • L) := by
  obtain ⟨m, hm, hcoer⟩ := hL.2
  refine ⟨hL.isSymmetric.smul (by simp), c * m, mul_pos hc hm, fun x ↦ ?_⟩
  rw [smul_apply, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcoer x) hc.le

/-- The `L`-weighted bilinear form `⟨x, y⟩_L = ⟪L x, y⟫_ℝ`. -/
def innerL (L : H →L[ℝ] H) (x y : H) : ℝ := ⟪L x, y⟫_ℝ

/-- Definitional formula for `innerL`. -/
theorem innerL_def (L : H →L[ℝ] H) (x y : H) : innerL L x y = ⟪L x, y⟫_ℝ := (rfl)

@[simp, grind =]
theorem innerL_zero_left (L : H →L[ℝ] H) (y : H) : innerL L 0 y = 0 := by simp [innerL_def]

@[simp, grind =]
theorem innerL_zero_right (L : H →L[ℝ] H) (x : H) : innerL L x 0 = 0 := by simp [innerL_def]

@[simp, grind =]
theorem innerL_add_left (L : H →L[ℝ] H) (x₁ x₂ y : H) :
    innerL L (x₁ + x₂) y = innerL L x₁ y + innerL L x₂ y := by simp [innerL_def, inner_add_left]

@[simp, grind =]
theorem innerL_add_right (L : H →L[ℝ] H) (x y₁ y₂ : H) :
    innerL L x (y₁ + y₂) = innerL L x y₁ + innerL L x y₂ := by simp [innerL_def, inner_add_right]

@[simp, grind =]
theorem innerL_sub_left (L : H →L[ℝ] H) (x₁ x₂ y : H) :
    innerL L (x₁ - x₂) y = innerL L x₁ y - innerL L x₂ y := by simp [innerL_def, inner_sub_left]

@[simp, grind =]
theorem innerL_sub_right (L : H →L[ℝ] H) (x y₁ y₂ : H) :
    innerL L x (y₁ - y₂) = innerL L x y₁ - innerL L x y₂ := by simp [innerL_def, inner_sub_right]

@[simp, grind =]
theorem innerL_neg_left (L : H →L[ℝ] H) (x y : H) : innerL L (-x) y = -innerL L x y := by
  simp [innerL_def]

@[simp, grind =]
theorem innerL_neg_right (L : H →L[ℝ] H) (x y : H) : innerL L x (-y) = -innerL L x y := by
  simp [innerL_def]

@[simp, grind =]
theorem innerL_smul_left (L : H →L[ℝ] H) (c : ℝ) (x y : H) :
    innerL L (c • x) y = c * innerL L x y := by simp [innerL_def, real_inner_smul_left]

@[simp, grind =]
theorem innerL_smul_right (L : H →L[ℝ] H) (c : ℝ) (x y : H) :
    innerL L x (c • y) = c * innerL L x y := by simp [innerL_def, real_inner_smul_right]

@[simp, grind =]
theorem innerL_id (x y : H) : innerL (ContinuousLinearMap.id ℝ H) x y = ⟪x, y⟫_ℝ := (rfl)

/-- Symmetry of `innerL L` whenever `L` is symmetric. -/
theorem innerL_comm {L : H →L[ℝ] H} (hL : L.IsSymmetric) (x y : H) :
    innerL L x y = innerL L y x := by
  rw [innerL_def, innerL_def, hL.apply_clm x y, real_inner_comm]

/-- The `L`-weighted norm (or seminorm) `‖x‖_L = √⟪L x, x⟫_ℝ`. -/
def normL (L : H →L[ℝ] H) (x : H) : ℝ := Real.sqrt ⟪L x, x⟫_ℝ

/-- Definitional formula for `normL`. -/
theorem normL_def (L : H →L[ℝ] H) (x : H) : normL L x = Real.sqrt ⟪L x, x⟫_ℝ := (rfl)

/-- `normL L x` is always nonnegative. -/
theorem normL_nonneg (L : H →L[ℝ] H) (x : H) : 0 ≤ normL L x := Real.sqrt_nonneg _

/-- For a positive operator `L`, `normL L x ^ 2 = ⟪L x, x⟫_ℝ`. -/
theorem normL_sq {L : H →L[ℝ] H} (hL : L.IsPositive) (x : H) : normL L x ^ 2 = ⟪L x, x⟫_ℝ :=
  Real.sq_sqrt (hL.inner_nonneg_left x)

/-- For a positive operator `L`, `normL L x ^ 2 = innerL L x x`. -/
theorem normL_sq_eq_innerL {L : H →L[ℝ] H} (hL : L.IsPositive) (x : H) :
    normL L x ^ 2 = innerL L x x := normL_sq hL x

@[simp, grind =]
theorem normL_zero (L : H →L[ℝ] H) : normL L 0 = 0 := by simp [normL_def]

@[simp, grind =]
theorem normL_neg (L : H →L[ℝ] H) (x : H) : normL L (-x) = normL L x := by simp [normL_def]

/-- Scalar homogeneity of `normL L`: `normL L (c • x) = |c| * normL L x`. -/
@[simp, grind =]
theorem normL_smul (L : H →L[ℝ] H) (c : ℝ) (x : H) : normL L (c • x) = |c| * normL L x := by
  rw [normL_def, normL_def, ContinuousLinearMap.map_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem normL_id (x : H) : normL (ContinuousLinearMap.id ℝ H) x = ‖x‖ := by
  rw [normL_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

/-- Symmetry of `normL L` under swapping subtraction arguments. -/
theorem normL_sub_comm (L : H →L[ℝ] H) (x y : H) : normL L (x - y) = normL L (y - x) := by
  rw [← neg_sub y x, normL_neg]

/-- For a positive definite operator `L`, `normL L x = 0` iff `x = 0`. -/
theorem normL_eq_zero_iff {L : H →L[ℝ] H} (hL : IsPosDefOp L) (x : H) :
    normL L x = 0 ↔ x = 0 := by
  rw [normL_def, Real.sqrt_eq_zero (hL.inner_nonneg x), hL.inner_eq_zero_iff x]

/-- For a positive definite operator `L`, `0 < normL L x` iff `x ≠ 0`. -/
theorem normL_pos_iff {L : H →L[ℝ] H} (hL : IsPosDefOp L) (x : H) :
    0 < normL L x ↔ x ≠ 0 :=
  ⟨fun h hx ↦ by simp [hx] at h,
    fun hx ↦ lt_of_le_of_ne (normL_nonneg L x) (Ne.symm ((normL_eq_zero_iff hL x).not.2 hx))⟩

/-- Upper bound `normL L x ^ 2 ≤ ‖L‖ * ‖x‖ ^ 2` for a positive operator `L`. -/
theorem normL_sq_le_opNorm_mul_sq {L : H →L[ℝ] H} (hL : L.IsPositive) (x : H) :
    normL L x ^ 2 ≤ ‖L‖ * ‖x‖ ^ 2 := by
  rw [normL_sq hL]
  exact (le_abs_self _).trans (L.abs_inner_apply_le x)

/-- Polarized expansion of `normL L (u + v) ^ 2` for a positive operator `L`. -/
theorem normL_add_sq {L : H →L[ℝ] H} (hL : L.IsPositive) (u v : H) :
    normL L (u + v) ^ 2 = normL L u ^ 2 + 2 * innerL L u v + normL L v ^ 2 := by
  simp only [normL_sq_eq_innerL hL, innerL_add_left, innerL_add_right,
    innerL_comm hL.isSymmetric v u]
  ring

/-- Polarized expansion of `normL L (u - v) ^ 2` for a positive operator `L`. -/
theorem normL_sub_sq {L : H →L[ℝ] H} (hL : L.IsPositive) (u v : H) :
    normL L (u - v) ^ 2 = normL L u ^ 2 - 2 * innerL L u v + normL L v ^ 2 := by
  simp only [normL_sq_eq_innerL hL, innerL_sub_left, innerL_sub_right,
    innerL_comm hL.isSymmetric v u]
  ring

/-- Three-point identity `(1/2) ‖u - w‖_L² - (1/2) ‖v - w‖_L² = ⟨u - v, v - w⟩_L + (1/2) ‖u - v‖_L²`
for a positive operator `L`. -/
theorem half_normL_sub_sq_sub_eq_add {L : H →L[ℝ] H} (hL : L.IsPositive) (u v w : H) :
    (1 / 2 : ℝ) * normL L (u - w) ^ 2 - (1 / 2) * normL L (v - w) ^ 2 =
      innerL L (u - v) (v - w) + (1 / 2) * normL L (u - v) ^ 2 := by
  rw [show u - w = (u - v) + (v - w) by abel, normL_add_sq hL (u - v) (v - w)]
  ring

/-- Three-point identity `(1/2) ‖u - w‖_L² - (1/2) ‖v - w‖_L² = ⟨u - v, u - w⟩_L - (1/2) ‖u - v‖_L²`
for a positive operator `L`. -/
theorem half_normL_sub_sq_sub_eq_sub {L : H →L[ℝ] H} (hL : L.IsPositive) (u v w : H) :
    (1 / 2 : ℝ) * normL L (u - w) ^ 2 - (1 / 2) * normL L (v - w) ^ 2 =
      innerL L (u - v) (u - w) - (1 / 2) * normL L (u - v) ^ 2 := by
  rw [show v - w = (u - w) - (u - v) by abel, normL_sub_sq hL (u - w) (u - v),
    innerL_comm hL.isSymmetric (u - w) (u - v)]
  ring

/-- Parallelogram upper bound `(1/2) ‖u + v‖_L² ≤ ‖u‖_L² + ‖v‖_L²` for a positive operator `L`. -/
theorem half_normL_add_sq_le {L : H →L[ℝ] H} (hL : L.IsPositive) (u v : H) :
    (1 / 2 : ℝ) * normL L (u + v) ^ 2 ≤ normL L u ^ 2 + normL L v ^ 2 := by
  have hadd := normL_add_sq hL u v
  have hsub := normL_sub_sq hL u v
  linarith [sq_nonneg (normL L (u - v))]

/-- Completion-of-the-square identity for the mixed Lyapunov quadratic form:
`(1/2) ‖z‖_L² + α ((1/2) ‖x‖_L² - ⟨x, z⟩_L) = ((α - α²)/2) ‖x‖_L² + (1/2) ‖z - α • x‖_L²`. -/
theorem lyapunov_mixed_quad_eq {L : H →L[ℝ] H} (hL : L.IsPositive) (α : ℝ) (x z : H) :
    (1 / 2 : ℝ) * normL L z ^ 2 + α * ((1 / 2) * normL L x ^ 2 - innerL L x z) =
      ((α - α ^ 2) / 2) * normL L x ^ 2 + (1 / 2) * normL L (z - α • x) ^ 2 := by
  rw [normL_sub_sq hL z (α • x), normL_smul, mul_pow, sq_abs, innerL_smul_right,
    innerL_comm hL.isSymmetric z x]
  ring

/-- Cauchy–Schwarz inequality `|innerL L x y| ≤ normL L x * normL L y` for a positive operator
`L`. -/
theorem abs_innerL_le_normL_mul_normL {L : H →L[ℝ] H} (hL : L.IsPositive) (x y : H) :
    |innerL L x y| ≤ normL L x * normL L y := by
  have hquad (t : ℝ) : 0 ≤ normL L x ^ 2 - 2 * t * innerL L x y + t ^ 2 * normL L y ^ 2 := by
    have h0 : 0 ≤ normL L (x - t • y) ^ 2 := sq_nonneg _
    rw [normL_sub_sq hL x (t • y), innerL_smul_right, normL_smul, mul_pow, sq_abs] at h0
    linarith
  rcases eq_or_ne (normL L y) 0 with hy | hy
  · have hxy : innerL L x y = 0 := by
      by_contra hne
      have hq := hquad ((normL L x ^ 2 + 1) / (2 * innerL L x y))
      rw [hy] at hq
      have hcancel : 2 * ((normL L x ^ 2 + 1) / (2 * innerL L x y)) * innerL L x y =
          normL L x ^ 2 + 1 := by field_simp
      linarith [show ((normL L x ^ 2 + 1) / (2 * innerL L x y)) ^ 2 * (0 : ℝ) ^ 2 = 0 by ring]
    simp [hy, hxy]
  · have hy2 : 0 < normL L y ^ 2 := sq_pos_of_ne_zero hy
    have hq := hquad (innerL L x y / normL L y ^ 2)
    have hle : innerL L x y ^ 2 ≤ (normL L x * normL L y) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hq hy2.le
      have hsimp : (normL L x ^ 2 - 2 * (innerL L x y / normL L y ^ 2) * innerL L x y +
          (innerL L x y / normL L y ^ 2) ^ 2 * normL L y ^ 2) * normL L y ^ 2 =
          (normL L x * normL L y) ^ 2 - innerL L x y ^ 2 := by
        field_simp
        ring
      linarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hle (mul_nonneg (normL_nonneg L x) (normL_nonneg L y)))

/-- Product differentiation rule for `τ ↦ innerL L (X τ) (Z τ)` within a set `s`. -/
theorem hasDerivWithinAt_innerL (L : H →L[ℝ] H) {X Z : ℝ → H} {X' Z' : H} {s : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' s t) (hZ : HasDerivWithinAt Z Z' s t) :
    HasDerivWithinAt (fun τ ↦ innerL L (X τ) (Z τ))
      (innerL L X' (Z t) + innerL L (X t) Z') s t := by
  have hLX : HasDerivWithinAt (fun τ ↦ L (X τ)) (L X') s t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hX
  simpa only [innerL_def, add_comm] using hLX.inner ℝ hZ

/-- Product differentiation rule for `τ ↦ innerL L (X τ) (Z τ)` at a point `t`. -/
theorem hasDerivAt_innerL (L : H →L[ℝ] H) {X Z : ℝ → H} {X' Z' : H} {t : ℝ}
    (hX : HasDerivAt X X' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun τ ↦ innerL L (X τ) (Z τ)) (innerL L X' (Z t) + innerL L (X t) Z') t := by
  simpa only [← hasDerivWithinAt_univ] using
    hasDerivWithinAt_innerL L hX.hasDerivWithinAt hZ.hasDerivWithinAt

/-- Chain rule for `τ ↦ (1 / 2) * normL L (Y τ - xStar) ^ 2` within a set `s` for positive `L`. -/
theorem hasDerivWithinAt_half_normL_sub_sq {L : H →L[ℝ] H} (hL : L.IsPositive)
    {Y : ℝ → H} {Y' : H} (xStar : H) {s : Set ℝ} {t : ℝ} (hY : HasDerivWithinAt Y Y' s t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * normL L (Y τ - xStar) ^ 2)
      (innerL L Y' (Y t - xStar)) s t := by
  have hsub : HasDerivWithinAt (fun τ ↦ Y τ - xStar) Y' s t := hY.sub_const xStar
  have hquad := (hasDerivWithinAt_innerL L hsub hsub).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (innerL L Y' (Y t - xStar) + innerL L (Y t - xStar) Y') =
      innerL L Y' (Y t - xStar) := by
    rw [innerL_comm hL.isSymmetric (Y t - xStar) Y']
    ring
  rw [hval] at hquad
  exact hquad.congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [normL_sq_eq_innerL hL])
    (by simp [normL_sq_eq_innerL hL])

/-- Chain rule for `τ ↦ (1 / 2) * normL L (Y τ - xStar) ^ 2` at a point `t` for positive `L`. -/
theorem hasDerivAt_half_normL_sub_sq {L : H →L[ℝ] H} (hL : L.IsPositive)
    {Y : ℝ → H} {Y' : H} (xStar : H) {t : ℝ} (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * normL L (Y τ - xStar) ^ 2)
      (innerL L Y' (Y t - xStar)) t := by
  simpa only [← hasDerivWithinAt_univ] using
    hasDerivWithinAt_half_normL_sub_sq hL xStar hY.hasDerivWithinAt

/-- The `L`-weighted point-to-set distance `dist_L(x₀, Ω) = inf_{x ∈ Ω} ‖x₀ - x‖_L`. -/
def distL (L : H →L[ℝ] H) (x₀ : H) (Ω : Set H) : ℝ :=
  sInf ((fun x ↦ normL L (x₀ - x)) '' Ω)

/-- Definitional formula for `distL`. -/
theorem distL_def (L : H →L[ℝ] H) (x₀ : H) (Ω : Set H) :
    distL L x₀ Ω = sInf ((fun x ↦ normL L (x₀ - x)) '' Ω) := (rfl)

private lemma bddBelow_image_normL_sub (L : H →L[ℝ] H) (x₀ : H) (Ω : Set H) :
    BddBelow ((fun x ↦ normL L (x₀ - x)) '' Ω) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact normL_nonneg L (x₀ - x)⟩

/-- For any nonempty set `Ω`, `0 ≤ distL L x₀ Ω`. -/
theorem distL_nonneg (L : H →L[ℝ] H) (x₀ : H) {Ω : Set H} (hΩ : Ω.Nonempty) :
    0 ≤ distL L x₀ Ω :=
  le_csInf (hΩ.image _) (by rintro _ ⟨x, _, rfl⟩; exact normL_nonneg L (x₀ - x))

/-- Pointwise upper bound `distL L x₀ Ω ≤ normL L (x₀ - x)` for `x ∈ Ω`. -/
theorem distL_le_normL_sub (L : H →L[ℝ] H) (x₀ : H) {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    distL L x₀ Ω ≤ normL L (x₀ - x) :=
  csInf_le (bddBelow_image_normL_sub L x₀ Ω) ⟨x, hx, rfl⟩

/-- Squared pointwise upper bound `distL L x₀ Ω ^ 2 ≤ normL L (x₀ - x) ^ 2` for `x ∈ Ω`. -/
theorem distL_sq_le_normL_sub_sq (L : H →L[ℝ] H) (x₀ : H) {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    distL L x₀ Ω ^ 2 ≤ normL L (x₀ - x) ^ 2 :=
  pow_le_pow_left₀ (distL_nonneg L x₀ ⟨x, hx⟩) (distL_le_normL_sub L x₀ hx) 2

/-- Infimum-taking rule for squared `L`-distances: if `C ≤ D + c * normL L (x₀ - xStar) ^ 2` for
every `xStar ∈ Ω`, with `Ω` nonempty and `0 ≤ c`, then `C ≤ D + c * distL L x₀ Ω ^ 2`. -/
theorem le_add_mul_distL_sq_of_forall {L : H →L[ℝ] H} {x₀ : H} {Ω : Set H} {C D c : ℝ}
    (hΩ : Ω.Nonempty) (hc : 0 ≤ c) (h : ∀ xStar ∈ Ω, C ≤ D + c * normL L (x₀ - xStar) ^ 2) :
    C ≤ D + c * distL L x₀ Ω ^ 2 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨xStar, hxStar⟩ := hΩ
    simpa using h xStar hxStar
  · by_cases hCD : C - D ≤ 0
    · linarith [mul_nonneg hc_pos.le (sq_nonneg (distL L x₀ Ω))]
    · push Not at hCD
      have hquot_pos : 0 < (C - D) / c := div_pos hCD hc_pos
      have hsqrt_le : Real.sqrt ((C - D) / c) ≤ distL L x₀ Ω := by
        refine le_csInf (hΩ.image _) ?_
        rintro _ ⟨xStar, hxStar, rfl⟩
        have hsq : (C - D) / c ≤ normL L (x₀ - xStar) ^ 2 :=
          (div_le_iff₀ hc_pos).2 (by linarith [h xStar hxStar])
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (normL_nonneg L (x₀ - xStar)))
      have hsq : (C - D) / c ≤ distL L x₀ Ω ^ 2 :=
        (Real.sq_sqrt hquot_pos.le).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2)
      linarith [(div_le_iff₀ hc_pos).1 hsq]

end PosDefAndWeightedNorm

/-! ### Invertibility of `IsPosDefOp` on a complete real Hilbert space -/

section PosDefComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a complete real Hilbert space, a positive definite operator is self-adjoint. -/
theorem IsPosDefOp.isSelfAdjoint {L : H →L[ℝ] H} (hL : IsPosDefOp L) : IsSelfAdjoint L :=
  hL.isPositive.isSelfAdjoint

/-- On a complete real Hilbert space, a positive definite operator is a unit in `H →L[ℝ] H`. -/
theorem IsPosDefOp.isUnit {L : H →L[ℝ] H} (hL : IsPosDefOp L) : IsUnit L := by
  obtain ⟨m, hm, hcoer⟩ := hL.2
  exact L.isUnit_of_coercive hm (by simpa using hcoer)

/-- Continuous linear equivalence `H ≃L[ℝ] H` induced by a positive definite operator `L` on a
complete real Hilbert space. -/
def IsPosDefOp.equiv {L : H →L[ℝ] H} (hL : IsPosDefOp L) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.ofUnit hL.isUnit.unit

@[simp, grind =]
theorem IsPosDefOp.coe_equiv {L : H →L[ℝ] H} (hL : IsPosDefOp L) :
    (hL.equiv : H →L[ℝ] H) = L := IsUnit.unit_spec hL.isUnit

@[simp, grind =]
theorem IsPosDefOp.equiv_apply {L : H →L[ℝ] H} (hL : IsPosDefOp L) (x : H) :
    hL.equiv x = L x := DFunLike.congr_fun hL.coe_equiv x

/-- The bounded linear inverse operator `L⁻¹ : H →L[ℝ] H` of a positive definite operator `L` on a
complete real Hilbert space. -/
def posDefInv (L : H →L[ℝ] H) (hL : IsPosDefOp L) : H →L[ℝ] H := (hL.equiv.symm : H →L[ℝ] H)

/-- Definitional formula for `posDefInv`. -/
theorem posDefInv_def (L : H →L[ℝ] H) (hL : IsPosDefOp L) :
    posDefInv L hL = (hL.equiv.symm : H →L[ℝ] H) := (rfl)

@[simp, grind =]
theorem apply_posDefInv (L : H →L[ℝ] H) (hL : IsPosDefOp L) (x : H) :
    L (posDefInv L hL x) = x := by
  rw [← hL.equiv_apply, posDefInv_def]
  exact hL.equiv.apply_symm_apply x

@[simp, grind =]
theorem posDefInv_apply (L : H →L[ℝ] H) (hL : IsPosDefOp L) (x : H) :
    posDefInv L hL (L x) = x := by
  rw [← hL.equiv_apply, posDefInv_def]
  exact hL.equiv.symm_apply_apply x

/-- The inverse `posDefInv L hL` of a positive definite operator `L` is itself positive definite. -/
theorem isPosDefOp_posDefInv {L : H →L[ℝ] H} (hL : IsPosDefOp L) :
    IsPosDefOp (posDefInv L hL) := by
  obtain ⟨m, hm, hcoer⟩ := hL.2
  have hsymm : (posDefInv L hL).IsSymmetric := fun x y ↦ by
    change ⟪posDefInv L hL x, y⟫_ℝ = ⟪x, posDefInv L hL y⟫_ℝ
    calc ⟪posDefInv L hL x, y⟫_ℝ
        = ⟪posDefInv L hL x, L (posDefInv L hL y)⟫_ℝ := by rw [apply_posDefInv]
      _ = ⟪L (posDefInv L hL x), posDefInv L hL y⟫_ℝ := (hL.isSymmetric.apply_clm _ _).symm
      _ = ⟪x, posDefInv L hL y⟫_ℝ := by rw [apply_posDefInv]
  refine ⟨hsymm, m / (‖L‖ + 1) ^ 2, by positivity, fun y ↦ ?_⟩
  set x := posDefInv L hL y
  have hLx : L x = y := apply_posDefInv L hL y
  have hy_le : ‖y‖ ≤ (‖L‖ + 1) * ‖x‖ := by
    calc ‖y‖ = ‖L x‖ := by rw [hLx]
      _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      _ ≤ (‖L‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
  have hsq : ‖y‖ ^ 2 ≤ (‖L‖ + 1) ^ 2 * ‖x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg y) hy_le 2).trans_eq (by ring)
  calc m / (‖L‖ + 1) ^ 2 * ‖y‖ ^ 2
      ≤ m / (‖L‖ + 1) ^ 2 * ((‖L‖ + 1) ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = m * ‖x‖ ^ 2 := by field_simp
    _ ≤ ⟪L x, x⟫_ℝ := hcoer x
    _ = ⟪x, y⟫_ℝ := by rw [hLx, real_inner_comm]

@[simp, grind =]
theorem posDefInv_id :
    posDefInv (ContinuousLinearMap.id ℝ H) isPosDefOp_id = ContinuousLinearMap.id ℝ H := by
  ext x; exact posDefInv_apply (ContinuousLinearMap.id ℝ H) isPosDefOp_id x

@[simp, grind =]
theorem posDefInv_posDefInv (L : H →L[ℝ] H) (hL : IsPosDefOp L) :
    posDefInv (posDefInv L hL) (isPosDefOp_posDefInv hL) = L := by
  ext x
  apply (isPosDefOp_posDefInv hL).equiv.injective
  simp

@[simp, grind =]
theorem innerL_posDefInv_left (L : H →L[ℝ] H) (hL : IsPosDefOp L) (g y : H) :
    innerL L (posDefInv L hL g) y = ⟪g, y⟫_ℝ := by rw [innerL_def, apply_posDefInv]

@[simp, grind =]
theorem innerL_posDefInv_right (L : H →L[ℝ] H) (hL : IsPosDefOp L) (x g : H) :
    innerL L x (posDefInv L hL g) = ⟪x, g⟫_ℝ := by
  rw [innerL_comm hL.isSymmetric, innerL_posDefInv_left, real_inner_comm]

/-- Isometric relation `‖L⁻¹ g‖_L = ‖g‖_{L⁻¹}` for a positive definite operator `L`. -/
@[simp, grind =]
theorem normL_posDefInv_apply {L : H →L[ℝ] H} (hL : IsPosDefOp L) (g : H) :
    normL L (posDefInv L hL g) = normL (posDefInv L hL) g := by
  rw [normL_def, normL_def, apply_posDefInv, real_inner_comm]

/-- Dual Cauchy–Schwarz inequality `|⟪g, x⟫_ℝ| ≤ normL (posDefInv L hL) g * normL L x`. -/
theorem abs_inner_le_normL_posDefInv_mul_normL {L : H →L[ℝ] H} (hL : IsPosDefOp L) (g x : H) :
    |⟪g, x⟫_ℝ| ≤ normL (posDefInv L hL) g * normL L x := by
  rw [← innerL_posDefInv_left L hL g x, ← normL_posDefInv_apply hL g]
  exact abs_innerL_le_normL_mul_normL hL.isPositive _ _

end PosDefComplete

end Papers.arxiv_2412_09077
