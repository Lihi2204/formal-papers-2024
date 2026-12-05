module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vinit Ranjan, Jisun Park, Stefano Gualandi, Andrea Lodi, and Bartolomeo Stellato,
"Exact Verification of First-Order Methods via Mixed-Integer Linear Programming",
arXiv:2412.11330, https://arxiv.org/abs/2412.11330.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Concrete Optimization Formulations and First-Order Step Models

This module formalizes the concrete optimization problem reformulations, first-order algorithm
iterations, fixed-point optimality characterizations, and sample-maximum lower bound from Ranjan,
Park, Gualandi, Lodi, and Stellato, *Exact Verification of First-Order Methods via Mixed-Integer
Linear Programming* (`arXiv:2412.11330`).

## Main declarations

- **Lasso / sparse coding QP reformulation**: `lassoObj`, `lassoQpObj`,
  `lassoObj_eq_lassoQpObj_add`, `lassoQp_minimizer_iff`, `lassoConicA`, `lassoConicP`,
  `lassoConicQ`, `lassoConicP_posSemidef`, `lassoConic_obj_eq`, `lassoConic_feasible_iff`.
- **ISTA and FISTA iterations**: `softThresh`, `istaStep`, `istaStep_apply`,
  `istaStep_eq_fromCols`, `istaStep_is_prox_minimizer`, `ista_fixedPoint_iff_minimizer`,
  `fistaBeta`, `fistaBeta_ge_one`, `fistaBeta_strictMono`, `fistaBeta_sq_sub`,
  `fistaBeta_ge_half_add_one`, `fistaMomentum_mem_Ico`, `fistaStep`, `fistaStep_apply`.
- **Projected gradient descent (orthant and box)**: `orthantPgdStep`, `orthantPgdStep_eq_fromCols`,
  `orthantProj_is_minimizer`, `orthantPgd_fixedPoint_iff_kkt`, `orthantPgd_fixedPoint_is_minimizer`,
  `boxPgdStep`, `boxPgdStep_eq_fromCols`, `boxProj_is_minimizer`,
  `boxPgd_fixedPoint_iff_vi`, `boxPgd_fixedPoint_is_minimizer`.
- **Minimum-cost network flow LP and PDHG**: `minCostFlowA`, `minCostFlowB`,
  `minCostFlow_conic_feasible_iff`, `pdhgVanillaStep`, `pdhgMomentumStep`,
  `pdhgMomentumStep_substituted`, `pdhgVanilla_decompose`, `pdhgVanilla_fixedPoint_kkt`,
  `pdhgVanilla_fixedPoint_primal_optimal`.
- **Sample-maximum lower bound**: `sampleMax_le_worstCase`, `sampleMax_iterate_le_worstCase`.
- **Non-vacuity witnesses**: `lasso_ista_witness`, `pdhg_lp_witness`.

## Source correspondence

- `eq:istastep` (Section 2.3): `istaStep`, `istaStep_eq_fromCols`, `istaStep_is_prox_minimizer`,
  `ista_fixedPoint_iff_minimizer`.
- ReLU / orthant PGD (Section 2.3): `orthantPgdStep`, `orthantPgdStep_eq_fromCols`,
  `orthantProj_is_minimizer`, `orthantPgd_fixedPoint_iff_kkt`.
- SatLin / box PGD (Section 2.3): `boxPgdStep`, `boxPgdStep_eq_fromCols`,
  `boxProj_is_minimizer`, `boxPgd_fixedPoint_iff_vi`.
- `ex:vanillamilp`, `prob:lasso`, `eq:lasso_qpprob` (Section 2.3): `lassoObj`, `lassoQpObj`,
  `lassoQp_minimizer_iff`, `lassoConic_obj_eq`, `lassoConic_feasible_iff`.
- Sample maximum lower bound (Section 4): `sampleMax_le_worstCase`,
  `sampleMax_iterate_le_worstCase`.
- `eq:fista_iter` (Section 4.1): `fistaBeta`, `fistaStep`, `fistaMomentum_mem_Ico`.
- `prob:mincostflow`, `eq:pdhg_vanilla`, `eq:pdhg_momentum` (Section 4.2): `minCostFlowA`,
  `minCostFlowB`, `minCostFlow_conic_feasible_iff`, `pdhgVanillaStep`, `pdhgMomentumStep`,
  `pdhgMomentumStep_substituted`, `pdhgVanilla_fixedPoint_primal_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2412_11330

section Helpers

private lemma dotProduct_transpose_mulVec {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    (u : Fin p → ℝ) (v : Fin n → ℝ) :
    dotProduct (Dᵀ *ᵥ u) v = dotProduct u (D *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma sum_sq_mulVec_eq {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ i, ((D *ᵥ z) i) ^ 2 = dotProduct z ((Dᵀ * D) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

private lemma sum_sq_sub_eq_quad {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    (x : Fin p → ℝ) (z : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ i, ((D *ᵥ z - x) i) ^ 2 =
      (1 / 2) * dotProduct z ((Dᵀ * D) *ᵥ z) - dotProduct (Dᵀ *ᵥ x) z +
        (1 / 2) * ∑ i, (x i) ^ 2 := by
  have hsq : ∑ i, ((D *ᵥ z - x) i) ^ 2 =
      ∑ i, ((D *ᵥ z) i) ^ 2 - 2 * dotProduct x (D *ᵥ z) + ∑ i, (x i) ^ 2 := by
    simp only [Pi.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct,
      Finset.mul_sum]
    have hcross : ∑ i, 2 * (D *ᵥ z) i * x i = ∑ i, 2 * (x i * (D *ᵥ z) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hcross]
  rw [hsq, sum_sq_mulVec_eq, dotProduct_transpose_mulVec]
  ring

private lemma quad_sub_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (q z zStar : Fin n → ℝ) :
    ((1 / 2 : ℝ) * dotProduct z (P *ᵥ z) + dotProduct q z) -
        ((1 / 2 : ℝ) * dotProduct zStar (P *ᵥ zStar) + dotProduct q zStar) =
      dotProduct (P *ᵥ zStar + q) (z - zStar) +
        (1 / 2 : ℝ) * dotProduct (z - zStar) (P *ᵥ (z - zStar)) := by
  have hsym' : dotProduct z (P *ᵥ zStar) = dotProduct zStar (P *ᵥ z) := by
    have hPeq : Pᵀ = P := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPeq, dotProduct_comm]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, add_dotProduct]
  linarith [hsym', dotProduct_comm (P *ᵥ zStar) z, dotProduct_comm (P *ᵥ zStar) zStar]

private lemma posSemidef_quad_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ dotProduct v (P *ᵥ v) := by
  simpa using hP.dotProduct_mulVec_nonneg v

end Helpers

/-! ## Section 1: Lasso / Sparse Coding QP Reformulation -/

section Lasso

/-- The Lasso / sparse coding objective `(1 / 2) ‖D z - x‖₂² + lam ‖z‖₁`. -/
noncomputable def lassoObj {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (x : Fin p → ℝ)
    (lam : ℝ) (z : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ((D *ᵥ z - x) i) ^ 2 + lam * ∑ j, |z j|

/-- The quadratic programming epigraph objective `(1 / 2) zᵀ Dᵀ D z - (Dᵀ x)ᵀ z + lam 1ᵀ μ`. -/
noncomputable def lassoQpObj {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (x : Fin p → ℝ)
    (lam : ℝ) (z mu : Fin n → ℝ) : ℝ :=
  (1 / 2) * dotProduct z ((Dᵀ * D) *ᵥ z) - dotProduct (Dᵀ *ᵥ x) z + lam * ∑ j, mu j

/-- Expanding the squared residual links `lassoObj` and `lassoQpObj` up to the constant
`(1 / 2) ‖x‖₂²`. -/
theorem lassoObj_eq_lassoQpObj_add {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    (x : Fin p → ℝ) (lam : ℝ) (z : Fin n → ℝ) :
    lassoObj D x lam z = lassoQpObj D x lam z (fun j ↦ |z j|) + (1 / 2) * ∑ i, (x i) ^ 2 := by
  simp only [lassoObj, lassoQpObj]
  linarith [sum_sq_sub_eq_quad D x z]

/-- Exact quadratic expansion of `(1 / 2) ‖D z - x‖₂²`. -/
theorem half_sum_sq_sub_eq {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    (x : Fin p → ℝ) (z : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ i, ((D *ᵥ z - x) i) ^ 2 =
      (1 / 2) * dotProduct z ((Dᵀ * D) *ᵥ z) - dotProduct (Dᵀ *ᵥ x) z +
        (1 / 2) * ∑ i, (x i) ^ 2 :=
  sum_sq_sub_eq_quad D x z

/-- For `lam > 0`, `(zStar, |zStar|)` minimizes the epigraph QP `lassoQpObj` over
`{(z, mu) | ∀ j, -mu j ≤ z j ∧ z j ≤ mu j}` if and only if `zStar` minimizes `lassoObj`
over `ℝ^n`. -/
theorem lassoQp_minimizer_iff {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    (x : Fin p → ℝ) {lam : ℝ} (hlam : 0 < lam) (zStar : Fin n → ℝ) :
    (∀ z mu : Fin n → ℝ, (∀ j, -mu j ≤ z j ∧ z j ≤ mu j) →
      lassoQpObj D x lam zStar (fun j ↦ |zStar j|) ≤ lassoQpObj D x lam z mu) ↔
    (∀ z : Fin n → ℝ, lassoObj D x lam zStar ≤ lassoObj D x lam z) := by
  constructor
  · intro hqp z
    have hfeas : ∀ j, -|z j| ≤ z j ∧ z j ≤ |z j| := fun j ↦
      ⟨neg_abs_le (z j), le_abs_self (z j)⟩
    have hle := hqp z (fun j ↦ |z j|) hfeas
    rw [lassoObj_eq_lassoQpObj_add, lassoObj_eq_lassoQpObj_add]
    linarith
  · intro hlasso z mu hfeas
    have hsum : ∑ j, |z j| ≤ ∑ j, mu j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact abs_le.mpr (hfeas j)
    have hobj := hlasso z
    rw [lassoObj_eq_lassoQpObj_add, lassoObj_eq_lassoQpObj_add] at hobj
    have hqp1 : lassoQpObj D x lam zStar (fun j ↦ |zStar j|) ≤
        lassoQpObj D x lam z (fun j ↦ |z j|) := by linarith
    have hqp2 : lassoQpObj D x lam z (fun j ↦ |z j|) ≤ lassoQpObj D x lam z mu := by
      simp only [lassoQpObj]
      have := mul_le_mul_of_nonneg_left hsum hlam.le
      linarith
    exact hqp1.trans hqp2

/-- Canonical conic-QP Hessian `blockDiag (Dᵀ * D) 0` for the Lasso epigraph QP. -/
def lassoConicP {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Dᵀ * D) 0 0 0

/-- Canonical conic-QP constraint matrix `[[I, -I], [-I, -I]]` for the Lasso epigraph QP. -/
def lassoConicA (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-1) (-1) (-1)

/-- Canonical conic-QP linear cost vector `(-Dᵀ x, lam • 1)` for the Lasso epigraph QP. -/
def lassoConicQ {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (x : Fin p → ℝ) (lam : ℝ) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim (-(Dᵀ *ᵥ x)) (fun _ ↦ lam)

/-- The canonical conic-QP Hessian `lassoConicP D` is positive semidefinite. -/
theorem lassoConicP_posSemidef {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) :
    (lassoConicP D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext (i | i) (j | j) <;> simp [lassoConicP, Matrix.conjTranspose_apply,
      Matrix.mul_apply, mul_comm]
  · intro u
    simp only [lassoConicP, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, star_trivial]
    have hdot : dotProduct u (Sum.elim ((Dᵀ * D) *ᵥ (u ∘ Sum.inl)) 0) =
        dotProduct (u ∘ Sum.inl) ((Dᵀ * D) *ᵥ (u ∘ Sum.inl)) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot, ← sum_sq_mulVec_eq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The canonical conic-QP objective `(1 / 2) uᵀ P u + q(x)ᵀ u` at `u = (z, mu)` equals
`lassoQpObj D x lam z mu`. -/
theorem lassoConic_obj_eq {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (x : Fin p → ℝ)
    (lam : ℝ) (z mu : Fin n → ℝ) :
    (1 / 2) * dotProduct (Sum.elim z mu) (lassoConicP D *ᵥ Sum.elim z mu) +
        dotProduct (lassoConicQ D x lam) (Sum.elim z mu) =
      lassoQpObj D x lam z mu := by
  have hP : dotProduct (Sum.elim z mu) (lassoConicP D *ᵥ Sum.elim z mu) =
      dotProduct z ((Dᵀ * D) *ᵥ z) := by
    simp [lassoConicP, Matrix.fromBlocks_mulVec, Function.comp_def, dotProduct,
      Fintype.sum_sum_type]
  have hQ : dotProduct (lassoConicQ D x lam) (Sum.elim z mu) =
      -dotProduct (Dᵀ *ᵥ x) z + lam * ∑ j, mu j := by
    simp [lassoConicQ, dotProduct, Fintype.sum_sum_type, Finset.mul_sum]
  rw [hP, hQ, lassoQpObj]
  ring

/-- Feasibility in the canonical conic QP (`-(A *ᵥ (z, mu)) ∈ ℝ_+^{2n}`) is equivalent to
`-mu j ≤ z j ∧ z j ≤ mu j` for every coordinate `j`. -/
theorem lassoConic_feasible_iff {n : ℕ} (z mu : Fin n → ℝ) :
    (∀ k : Fin n ⊕ Fin n, 0 ≤ -(lassoConicA n *ᵥ Sum.elim z mu) k) ↔
      (∀ j : Fin n, -mu j ≤ z j ∧ z j ≤ mu j) := by
  have hmul : lassoConicA n *ᵥ Sum.elim z mu = Sum.elim (z - mu) (-z - mu) := by
    simp [lassoConicA, Matrix.fromBlocks_mulVec, Function.comp_def, sub_eq_add_neg,
      Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hmul]
  constructor
  · intro h j
    have h1 := h (Sum.inl j)
    have h2 := h (Sum.inr j)
    simp only [Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro h k
    rcases k with j | j
    · simp only [Sum.elim_inl, Pi.sub_apply]
      linarith [(h j).2]
    · simp only [Pi.neg_apply, Sum.elim_inr, Pi.sub_apply]
      linarith [(h j).1]

end Lasso

/-! ## Section 2: ISTA and FISTA Iterations -/

section IstaFista

/-- Scalar soft-thresholding operator `T_tau(u)` with threshold `tau`. -/
noncomputable def softThresh (tau u : ℝ) : ℝ :=
  if tau < u then u - tau else if u < -tau then u + tau else 0

/-- Evaluation of `softThresh` for nonnegative threshold `tau` as
`max (u - tau) 0 - max (-u - tau) 0`. -/
theorem softThresh_eq_max_sub_max {tau : ℝ} (htau : 0 ≤ tau) (u : ℝ) :
    softThresh tau u = max (u - tau) 0 - max (-u - tau) 0 := by
  unfold softThresh
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · push Not at h1 h2
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- Soft-thresholding is the unique scalar minimizer of `tau |y| + (1 / 2) (y - u)²`
for `tau ≥ 0`. -/
theorem softThresh_scalar_minimizer {tau : ℝ} (htau : 0 ≤ tau) (u y : ℝ) :
    tau * |softThresh tau u| + (1 / 2) * (softThresh tau u - u) ^ 2 ≤
      tau * |y| + (1 / 2) * (y - u) ^ 2 := by
  unfold softThresh
  split_ifs with h1 h2
  · have habs : |u - tau| = u - tau := abs_of_pos (by linarith)
    rw [habs]
    have hy : y ≤ |y| := le_abs_self y
    have hmul : tau * y ≤ tau * |y| := mul_le_mul_of_nonneg_left hy htau
    nlinarith [sq_nonneg (y - (u - tau))]
  · have habs : |u + tau| = -(u + tau) := abs_of_neg (by linarith)
    rw [habs]
    have hy : -y ≤ |y| := neg_le_abs y
    have hmul : tau * (-y) ≤ tau * |y| := mul_le_mul_of_nonneg_left hy htau
    nlinarith [sq_nonneg (y - (u + tau))]
  · push Not at h1 h2
    simp only [abs_zero, mul_zero, zero_add, zero_sub, neg_sq]
    have hbound : u * y ≤ tau * |y| := by
      have habs : |u| ≤ tau := abs_le.mpr ⟨h2, h1⟩
      calc u * y ≤ |u * y| := le_abs_self _
        _ = |u| * |y| := abs_mul u y
        _ ≤ tau * |y| := mul_le_mul_of_nonneg_right habs (abs_nonneg y)
    nlinarith [sq_nonneg y]

/-- Scalar optimality characterization: `z = softThresh tau u` iff `u - z ∈ tau * ∂|z|`
(i.e. `|u - z| ≤ tau`, `u - z = tau` if `z > 0`, and `u - z = -tau` if `z < 0`). -/
theorem eq_softThresh_iff {tau : ℝ} (htau : 0 ≤ tau) (u z : ℝ) :
    z = softThresh tau u ↔
      |u - z| ≤ tau ∧ (0 < z → u - z = tau) ∧ (z < 0 → u - z = -tau) := by
  constructor
  · intro hz
    subst hz
    unfold softThresh
    split_ifs with h1 h2
    · refine ⟨by rw [show u - (u - tau) = tau by ring, abs_of_nonneg htau],
        fun _ ↦ by ring, fun h ↦ by linarith⟩
    · refine ⟨by rw [show u - (u + tau) = -tau by ring, abs_neg, abs_of_nonneg htau],
        fun h ↦ by linarith, fun _ ↦ by ring⟩
    · push Not at h1 h2
      refine ⟨by simpa using abs_le.mpr ⟨h2, h1⟩, fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rintro ⟨habs, hpos, hneg⟩
    rw [abs_le] at habs
    unfold softThresh
    split_ifs with h1 h2
    · have hzpos : 0 < z := by linarith
      linarith [hpos hzpos]
    · have hzneg : z < 0 := by linarith
      linarith [hneg hzneg]
    · push Not at h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hneg hlt]
      · linarith [hpos hgt]

/-- Single ISTA iteration for the Lasso problem:
`istaStep D eta lam v x = T_{lam * eta}((I - eta Dᵀ D) v + eta Dᵀ x)`. -/
noncomputable def istaStep {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (eta lam : ℝ)
    (v : Fin n → ℝ) (x : Fin p → ℝ) : Fin n → ℝ :=
  fun i ↦ softThresh (lam * eta)
    ((((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) *ᵥ v + (eta • Dᵀ) *ᵥ x) i)

/-- Coordinatewise formula for `istaStep`. -/
@[simp]
theorem istaStep_apply {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (eta lam : ℝ)
    (v : Fin n → ℝ) (x : Fin p → ℝ) (i : Fin n) :
    istaStep D eta lam v x i =
      softThresh (lam * eta)
        ((((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) *ᵥ v + (eta • Dᵀ) *ᵥ x) i) := rfl

/-- Coordinatewise separable piecewise-affine form of ISTA with row vector taken from the
concatenated block matrix `[I - eta Dᵀ D | eta Dᵀ]` acting on `(v, x)`. -/
theorem istaStep_eq_fromCols {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (eta lam : ℝ)
    (v : Fin n → ℝ) (x : Fin p → ℝ) (i : Fin n) :
    istaStep D eta lam v x i =
      softThresh (lam * eta)
        (dotProduct
          (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
          (Sum.elim v x)) := by
  have hrow : dotProduct
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) i)
        (Sum.elim v x) =
      (((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) *ᵥ v + (eta • Dᵀ) *ᵥ x) i := by
    change (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) (eta • Dᵀ) *ᵥ
      Sum.elim v x) i = _
    rw [Matrix.fromCols_mulVec_sumElim]
  rw [hrow, istaStep_apply]

/-- The ISTA iterate is the exact proximal-gradient minimizer of
`y ↦ lam ‖y‖₁ + (1 / (2 eta)) ‖y - (v - eta Dᵀ (D v - x))‖₂²` for `eta > 0` and `lam ≥ 0`. -/
theorem istaStep_is_prox_minimizer {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    {eta lam : ℝ} (heta : 0 < eta) (hlam : 0 ≤ lam)
    (v : Fin n → ℝ) (x : Fin p → ℝ) (y : Fin n → ℝ) :
    lam * ∑ i, |istaStep D eta lam v x i| +
        (1 / (2 * eta)) * ∑ i, (istaStep D eta lam v x i -
          (v - eta • (Dᵀ *ᵥ (D *ᵥ v - x))) i) ^ 2 ≤
      lam * ∑ i, |y i| +
        (1 / (2 * eta)) * ∑ i, (y i - (v - eta • (Dᵀ *ᵥ (D *ᵥ v - x))) i) ^ 2 := by
  have hgrad : v - eta • (Dᵀ *ᵥ (D *ᵥ v - x)) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) *ᵥ v + (eta • Dᵀ) *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_sub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hgrad]
  simp only [istaStep_apply]
  set u := ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) *ᵥ v + (eta • Dᵀ) *ᵥ x
  have hterm : ∀ i : Fin n,
      lam * |softThresh (lam * eta) (u i)| +
          (1 / (2 * eta)) * (softThresh (lam * eta) (u i) - u i) ^ 2 ≤
        lam * |y i| + (1 / (2 * eta)) * (y i - u i) ^ 2 := by
    intro i
    set s := softThresh (lam * eta) (u i)
    have hdiv := div_le_div_of_nonneg_right
      (softThresh_scalar_minimizer (mul_nonneg hlam heta.le) (u i) (y i)) heta.le
    have h1 : (lam * eta * |s| + 1 / 2 * (s - u i) ^ 2) / eta =
        lam * |s| + 1 / (2 * eta) * (s - u i) ^ 2 := by field_simp
    have h2 : (lam * eta * |y i| + 1 / 2 * (y i - u i) ^ 2) / eta =
        lam * |y i| + 1 / (2 * eta) * (y i - u i) ^ 2 := by field_simp
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact hsum

/-- Fixed-point optimality of ISTA: for `eta > 0` and `lam ≥ 0`, `z` is a fixed point of
`istaStep D eta lam · x` if and only if `z` is a global minimizer of `lassoObj D x lam`. -/
theorem ista_fixedPoint_iff_minimizer {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ)
    {eta lam : ℝ} (heta : 0 < eta) (hlam : 0 ≤ lam) (x : Fin p → ℝ) (z : Fin n → ℝ) :
    z = istaStep D eta lam z x ↔ ∀ y : Fin n → ℝ, lassoObj D x lam z ≤ lassoObj D x lam y := by
  have hu : ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • (Dᵀ * D)) *ᵥ z + (eta • Dᵀ) *ᵥ x =
      z - eta • (Dᵀ *ᵥ (D *ᵥ z - x)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_sub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  set g : Fin n → ℝ := Dᵀ *ᵥ (D *ᵥ z - x)
  have hdiff : ∀ y : Fin n → ℝ,
      lassoObj D x lam y - lassoObj D x lam z =
        dotProduct g (y - z) + lam * (∑ i, |y i| - ∑ i, |z i|) +
          (1 / 2) * ∑ i, ((D *ᵥ (y - z)) i) ^ 2 := by
    intro y
    have h1 : lassoObj D x lam y - lassoObj D x lam z =
        (1 / 2) * (∑ i, ((D *ᵥ y - x) i) ^ 2 - ∑ i, ((D *ᵥ z - x) i) ^ 2) +
          lam * (∑ i, |y i| - ∑ i, |z i|) := by
      simp only [lassoObj]
      ring
    have h2 : ∑ i, ((D *ᵥ y - x) i) ^ 2 - ∑ i, ((D *ᵥ z - x) i) ^ 2 =
        2 * dotProduct g (y - z) + ∑ i, ((D *ᵥ (y - z)) i) ^ 2 := by
      have hdot : dotProduct g (y - z) = dotProduct (D *ᵥ z - x) (D *ᵥ (y - z)) :=
        dotProduct_transpose_mulVec D (D *ᵥ z - x) (y - z)
      rw [hdot, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlin : (D *ᵥ (y - z)) i = (D *ᵥ y) i - (D *ᵥ z) i := by
        rw [Matrix.mulVec_sub]; rfl
      simp only [Pi.sub_apply, hlin]
      ring
    rw [h1, h2]
    ring
  constructor
  · intro hfix y
    have hcoord : ∀ i, -g i * (y i - z i) ≤ lam * (|y i| - |z i|) := by
      intro i
      have hi : z i = softThresh (lam * eta) (z i - eta * g i) := by
        have := congr_fun hfix i
        rw [istaStep_apply, hu] at this
        simpa [g] using this
      have ⟨habs, hpos, hneg⟩ := (eq_softThresh_iff (mul_nonneg hlam heta.le) _ _).mp hi
      have hsub : (z i - eta * g i) - z i = -(eta * g i) := by ring
      rw [hsub] at habs hpos hneg
      have hga : |g i| ≤ lam := by
        rw [abs_neg, abs_mul, abs_of_pos heta] at habs
        exact (mul_le_mul_iff_right₀ heta).mp (by linarith)
      by_cases hzpos : 0 < z i
      · have hgi : g i = -lam := by
          have := hpos hzpos
          nlinarith
        rw [hgi, abs_of_pos hzpos]
        have := le_abs_self (y i)
        nlinarith
      · by_cases hzneg : z i < 0
        · have hgi : g i = lam := by
            have := hneg hzneg
            nlinarith
          rw [hgi, abs_of_neg hzneg]
          have := neg_le_abs (y i)
          nlinarith
        · have hz0 : z i = 0 := by linarith
          rw [hz0, abs_zero, sub_zero, sub_zero]
          calc -g i * y i ≤ |-g i * y i| := le_abs_self _
            _ = |g i| * |y i| := by rw [abs_mul, abs_neg]
            _ ≤ lam * |y i| := mul_le_mul_of_nonneg_right hga (abs_nonneg (y i))
    have hsum : -dotProduct g (y - z) ≤ lam * (∑ i, |y i| - ∑ i, |z i|) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
      simp only [dotProduct, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib, ← Finset.mul_sum] at hs ⊢
      exact hs
    have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ i, ((D *ᵥ (y - z)) i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith [hdiff y]
  · intro hmin
    ext i
    rw [istaStep_apply, hu]
    change z i = softThresh (lam * eta) (z i - eta * g i)
    rw [eq_softThresh_iff (mul_nonneg hlam heta.le)]
    have hsub : (z i - eta * g i) - z i = -(eta * g i) := by ring
    rw [hsub]
    -- Directional optimality along coordinate `e_i`
    have hdir : ∀ t : ℝ, 0 ≤ t * g i + lam * (|z i + t| - |z i|) +
        (1 / 2) * t ^ 2 * ∑ k, (D k i) ^ 2 := by
      intro t
      let y : Fin n → ℝ := Function.update z i (z i + t)
      have h0 : 0 ≤ lassoObj D x lam y - lassoObj D x lam z := sub_nonneg.mpr (hmin y)
      rw [hdiff y] at h0
      have hyz : y - z = fun j ↦ if j = i then t else 0 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [y]
        · simp [y, hji]
      have hdot : dotProduct g (y - z) = t * g i := by
        rw [hyz, dotProduct]
        simp [mul_comm]
      have habs : ∑ j, |y j| - ∑ j, |z j| = |z i + t| - |z i| := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hji; simp [y, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hD : ∑ k, ((D *ᵥ (y - z)) k) ^ 2 = t ^ 2 * ∑ k, (D k i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (D *ᵥ (y - z)) k = D k i * t := by
          rw [hyz, Matrix.mulVec, dotProduct]
          simp
        rw [hk]; ring
      rw [hdot, habs, hD] at h0
      linarith
    set c : ℝ := ∑ k, (D k i) ^ 2
    have hc : 0 ≤ c := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    -- First-order directional derivative bounds from `hdir`
    have hright : -(lam) ≤ g i := by
      by_contra hlt
      push Not at hlt
      set eps : ℝ := -(g i + lam)
      have heps : 0 < eps := by linarith
      set t : ℝ := eps / (c + 1)
      have ht : 0 < t := div_pos heps (by linarith)
      have htri : |z i + t| - |z i| ≤ t := by
        have := abs_add_le (z i) t
        rw [abs_of_pos ht] at this
        linarith
      have h1 := hdir t
      have h2 : lam * (|z i + t| - |z i|) ≤ lam * t := mul_le_mul_of_nonneg_left htri hlam
      have h3 : (1 / 2) * t ^ 2 * c ≤ (1 / 2) * t * eps := by
        have htc : t * c ≤ eps := by
          rw [show t * c = eps * (c / (c + 1)) by dsimp only [t]; ring]
          have hfrac : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          nlinarith
        nlinarith
      nlinarith
    have hleft : g i ≤ lam := by
      by_contra hgt
      push Not at hgt
      set eps : ℝ := g i - lam
      have heps : 0 < eps := by linarith
      set t : ℝ := eps / (c + 1)
      have ht : 0 < t := div_pos heps (by linarith)
      have htri : |z i + (-t)| - |z i| ≤ t := by
        have := abs_add_le (z i) (-t)
        rw [abs_neg, abs_of_pos ht] at this
        linarith
      have h1 := hdir (-t)
      have h2 : lam * (|z i + (-t)| - |z i|) ≤ lam * t := mul_le_mul_of_nonneg_left htri hlam
      have h3 : (1 / 2) * (-t) ^ 2 * c ≤ (1 / 2) * t * eps := by
        have htc : t * c ≤ eps := by
          rw [show t * c = eps * (c / (c + 1)) by dsimp only [t]; ring]
          have hfrac : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          nlinarith
        nlinarith
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_neg, abs_mul, abs_of_pos heta]
      have hga : |g i| ≤ lam := abs_le.mpr ⟨hright, hleft⟩
      nlinarith
    · intro hzpos
      have hle : g i ≤ -lam := by
        by_contra hgt
        push Not at hgt
        set eps : ℝ := g i + lam
        have heps : 0 < eps := by linarith
        set t : ℝ := min (z i) (eps / (c + 1))
        have ht : 0 < t := lt_min hzpos (div_pos heps (by linarith))
        have htz : t ≤ z i := min_le_left _ _
        have hte : t ≤ eps / (c + 1) := min_le_right _ _
        have habs : |z i + (-t)| - |z i| = -t := by
          rw [abs_of_nonneg (by linarith), abs_of_pos hzpos]; ring
        have h1 := hdir (-t)
        rw [habs] at h1
        have htc : t * c ≤ eps := by
          have : t * (c + 1) ≤ eps := (le_div_iff₀ (by linarith)).mp hte
          nlinarith
        nlinarith
      have hgi : g i = -lam := le_antisymm hle hright
      rw [hgi]; ring
    · intro hzneg
      have hge : lam ≤ g i := by
        by_contra hlt
        push Not at hlt
        set eps : ℝ := lam - g i
        have heps : 0 < eps := by linarith
        set t : ℝ := min (-z i) (eps / (c + 1))
        have ht : 0 < t := lt_min (by linarith) (div_pos heps (by linarith))
        have htz : t ≤ -z i := min_le_left _ _
        have hte : t ≤ eps / (c + 1) := min_le_right _ _
        have habs : |z i + t| - |z i| = -t := by
          rw [abs_of_nonpos (by linarith), abs_of_neg hzneg]; ring
        have h1 := hdir t
        rw [habs] at h1
        have htc : t * c ≤ eps := by
          have : t * (c + 1) ≤ eps := (le_div_iff₀ (by linarith)).mp hte
          nlinarith
        nlinarith
      have hgi : g i = lam := le_antisymm hleft hge
      rw [hgi]; ring

/-- Nesterov / Beck–Teboulle FISTA scalar sequence `β_0 = 1`,
`β_{k+1} = (1 + √(1 + 4 β_k²)) / 2`. -/
noncomputable def fistaBeta : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * (fistaBeta k) ^ 2)) / 2

/-- Base value `fistaBeta 0 = 1`. -/
@[simp]
theorem fistaBeta_zero : fistaBeta 0 = 1 := rfl

/-- Recurrence relation for `fistaBeta (k + 1)`. -/
theorem fistaBeta_succ (k : ℕ) :
    fistaBeta (k + 1) = (1 + Real.sqrt (1 + 4 * (fistaBeta k) ^ 2)) / 2 := rfl

/-- The quadratic identity `β_{k+1}² - β_{k+1} = β_k²`. -/
theorem fistaBeta_sq_sub (k : ℕ) :
    (fistaBeta (k + 1)) ^ 2 - fistaBeta (k + 1) = (fistaBeta k) ^ 2 := by
  rw [fistaBeta_succ]
  have hnonneg : 0 ≤ 1 + 4 * (fistaBeta k) ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + 4 * (fistaBeta k) ^ 2)) ^ 2 = 1 + 4 * (fistaBeta k) ^ 2 :=
    Real.sq_sqrt hnonneg
  nlinarith

/-- Lower bound `1 ≤ fistaBeta k` for all `k : ℕ`. -/
theorem fistaBeta_ge_one (k : ℕ) : 1 ≤ fistaBeta k := by
  induction k with
  | zero => simp [fistaBeta]
  | succ k ih =>
    rw [fistaBeta_succ]
    have h1 : 1 ≤ Real.sqrt (1 + 4 * (fistaBeta k) ^ 2) := by
      calc (1 : ℝ) = Real.sqrt (1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
        _ ≤ Real.sqrt (1 + 4 * (fistaBeta k) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    linarith

/-- Strict monotonicity `fistaBeta k < fistaBeta (k + 1)`. -/
theorem fistaBeta_strictMono (k : ℕ) : fistaBeta k < fistaBeta (k + 1) := by
  rw [fistaBeta_succ]
  have hge : 1 ≤ fistaBeta k := fistaBeta_ge_one k
  have hsq : (2 * fistaBeta k - 1) ^ 2 < 1 + 4 * (fistaBeta k) ^ 2 := by nlinarith
  have hlt : 2 * fistaBeta k - 1 < Real.sqrt (1 + 4 * (fistaBeta k) ^ 2) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * fistaBeta k - 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- Linear growth bound `(k : ℝ) / 2 + 1 ≤ fistaBeta k`. -/
theorem fistaBeta_ge_half_add_one (k : ℕ) : (k : ℝ) / 2 + 1 ≤ fistaBeta k := by
  induction k with
  | zero => simp [fistaBeta]
  | succ k ih =>
    rw [fistaBeta_succ]
    have hge : 1 ≤ fistaBeta k := fistaBeta_ge_one k
    have hsq : (2 * fistaBeta k) ^ 2 ≤ 1 + 4 * (fistaBeta k) ^ 2 := by nlinarith
    have hle : 2 * fistaBeta k ≤ Real.sqrt (1 + 4 * (fistaBeta k) ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * fistaBeta k)]
      exact Real.sqrt_le_sqrt hsq
    push_cast
    linarith

/-- The FISTA extrapolation coefficient `(β_k - 1) / β_{k+1}` lies in `[0, 1)`. -/
theorem fistaMomentum_mem_Ico (k : ℕ) :
    0 ≤ (fistaBeta k - 1) / fistaBeta (k + 1) ∧ (fistaBeta k - 1) / fistaBeta (k + 1) < 1 := by
  have hk : 1 ≤ fistaBeta k := fistaBeta_ge_one k
  have hk1 : 1 ≤ fistaBeta (k + 1) := fistaBeta_ge_one (k + 1)
  have hlt : fistaBeta k < fistaBeta (k + 1) := fistaBeta_strictMono k
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Single FISTA iteration mapping `(s^k, w^k)` to `(s^{k+1}, w^{k+1})`:
`s^{k+1} = T_{lam * eta}((I - eta Dᵀ D) w^k + eta Dᵀ x)`,
`w^{k+1} = s^{k+1} + ((β_k - 1) / β_{k+1}) (s^{k+1} - s^k)`. -/
noncomputable def fistaStep {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (eta lam : ℝ)
    (k : ℕ) (s w : Fin n → ℝ) (x : Fin p → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  let sNext := istaStep D eta lam w x
  let wNext := sNext + ((fistaBeta k - 1) / fistaBeta (k + 1)) • (sNext - s)
  (sNext, wNext)

/-- Explicit decomposition of `fistaStep` into a soft-thresholding step (`istaStep`) followed by
an affine extrapolation step. -/
theorem fistaStep_apply {p n : ℕ} (D : Matrix (Fin p) (Fin n) ℝ) (eta lam : ℝ)
    (k : ℕ) (s w : Fin n → ℝ) (x : Fin p → ℝ) :
    fistaStep D eta lam k s w x =
      (istaStep D eta lam w x,
        (1 + (fistaBeta k - 1) / fistaBeta (k + 1)) • istaStep D eta lam w x -
          ((fistaBeta k - 1) / fistaBeta (k + 1)) • s) := by
  ext i
  · rfl
  · simp only [fistaStep, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

end IstaFista

/-! ## Section 3: Projected Gradient Descent on the Nonnegative Orthant and Box -/

section ProjectedGradient

/-- Projected gradient descent step on the nonnegative orthant `ℝ_+^n`:
`orthantPgdStep P eta v x = max ((I - eta P) v - eta x) 0`. -/
def orthantPgdStep {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (v x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max ((((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P) *ᵥ v - eta • x) i) 0

/-- Coordinatewise ReLU representation of `orthantPgdStep` with row vector from
`[I - eta P | -eta I]`. -/
theorem orthantPgdStep_eq_fromCols {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (v x : Fin n → ℝ) (i : Fin n) :
    orthantPgdStep P eta v x i =
      max (dotProduct
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        (Sum.elim v x)) 0 := by
  have hrow : dotProduct
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        (Sum.elim v x) = (((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P) *ᵥ v - eta • x) i := by
    change (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
      (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ Sum.elim v x) i = _
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [sub_eq_add_neg]
  rw [hrow, orthantPgdStep]

/-- Elementwise ReLU `fun i ↦ max (u i) 0` is the exact Euclidean projection onto `ℝ_+^n`. -/
theorem orthantProj_is_minimizer {n : ℕ} (u z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∑ i, (max (u i) 0 - u i) ^ 2 ≤ ∑ i, (z i - u i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hzi := hz i
  rcases le_total (u i) 0 with hle | hge
  · rw [max_eq_right hle]
    nlinarith
  · rw [max_eq_left hge]
    nlinarith [sq_nonneg (z i - u i)]

/-- Fixed points of ReLU PGD (for `eta > 0`) coincide exactly with KKT optimality conditions for
`min_{z ≥ 0} (1 / 2) zᵀ P z + xᵀ z`. -/
theorem orthantPgd_fixedPoint_iff_kkt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {eta : ℝ} (heta : 0 < eta) (x z : Fin n → ℝ) :
    z = orthantPgdStep P eta z x ↔
      (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (P *ᵥ z + x) i) ∧ (∀ i, z i * (P *ᵥ z + x) i = 0) := by
  have hu : ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P) *ᵥ z - eta • x =
      z - eta • (P *ᵥ z + x) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_add]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro hfix
    have hcoord : ∀ i, z i = max (z i - eta * (P *ᵥ z + x) i) 0 := by
      intro i
      have := congr_fun hfix i
      rw [orthantPgdStep, hu] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    refine ⟨fun i ↦ by rw [hcoord i]; exact le_max_right _ _, ?_, ?_⟩
    · intro i
      have hle : z i - eta * (P *ᵥ z + x) i ≤ z i :=
        (le_max_left _ _).trans_eq (hcoord i).symm
      nlinarith
    · intro i
      have hi := hcoord i
      rcases le_total (z i - eta * (P *ᵥ z + x) i) 0 with hle | hge
      · rw [max_eq_right hle] at hi
        rw [hi, zero_mul]
      · rw [max_eq_left hge] at hi
        have hg : (P *ᵥ z + x) i = 0 := by nlinarith
        rw [hg, mul_zero]
  · rintro ⟨hz, hg, hcomp⟩
    ext i
    rw [orthantPgdStep, hu]
    change z i = max (z i - eta * (P *ᵥ z + x) i) 0
    rcases mul_eq_zero.mp (hcomp i) with hzi | hgi
    · rw [hzi, zero_sub]
      exact (max_eq_right (by nlinarith [hg i])).symm
    · rw [hgi, mul_zero, sub_zero]
      exact (max_eq_left (hz i)).symm

/-- When `P` is positive semidefinite and `eta > 0`, every fixed point of `orthantPgdStep` is a
global minimizer of `(1 / 2) zᵀ P z + xᵀ z` over `ℝ_+^n`. -/
theorem orthantPgd_fixedPoint_is_minimizer {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {eta : ℝ} (heta : 0 < eta) (x zStar : Fin n → ℝ)
    (hfix : zStar = orthantPgdStep P eta zStar x) :
    (∀ i, 0 ≤ zStar i) ∧
      ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) →
        (1 / 2) * dotProduct zStar (P *ᵥ zStar) + dotProduct x zStar ≤
          (1 / 2) * dotProduct z (P *ᵥ z) + dotProduct x z := by
  have ⟨hzStar, hg, hcomp⟩ := (orthantPgd_fixedPoint_iff_kkt P heta x zStar).mp hfix
  refine ⟨hzStar, fun z hz ↦ ?_⟩
  have hq := quad_sub_eq hP x z zStar
  have hlin : 0 ≤ dotProduct (P *ᵥ zStar + x) (z - zStar) := by
    rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    have h1 : 0 ≤ (P *ᵥ zStar + x) i * z i := mul_nonneg (hg i) (hz i)
    have h2 : (P *ᵥ zStar + x) i * zStar i = 0 := by rw [mul_comm]; exact hcomp i
    linarith
  have hquad : 0 ≤ (1 / 2 : ℝ) * dotProduct (z - zStar) (P *ᵥ (z - zStar)) :=
    mul_nonneg (by norm_num) (posSemidef_quad_nonneg hP (z - zStar))
  linarith

/-- Projected gradient descent step on a box `[b, c]`:
`boxPgdStep P eta b c v x = min (max ((I - eta P) v - eta x) b) c`. -/
def boxPgdStep {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (b c v x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ min (max ((((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P) *ᵥ v - eta • x) i) (b i)) (c i)

/-- Coordinatewise SatLin representation of `boxPgdStep` with row vector from
`[I - eta P | -eta I]`. -/
theorem boxPgdStep_eq_fromCols {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eta : ℝ)
    (b c v x : Fin n → ℝ) (i : Fin n) :
    boxPgdStep P eta b c v x i =
      min (max (dotProduct
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        (Sum.elim v x)) (b i)) (c i) := by
  have hrow : dotProduct
        (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
          (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) i)
        (Sum.elim v x) = (((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P) *ᵥ v - eta • x) i := by
    change (Matrix.fromCols ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P)
      (-(eta • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ Sum.elim v x) i = _
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [sub_eq_add_neg]
  rw [hrow, boxPgdStep]

/-- Elementwise saturated linear unit `fun i ↦ min (max (u i) (b i)) (c i)` is the exact
Euclidean projection onto `[b, c]` when `∀ i, b i ≤ c i`. -/
theorem boxProj_is_minimizer {n : ℕ} (b c u z : Fin n → ℝ)
    (hbc : ∀ i, b i ≤ c i) (hz : ∀ i, b i ≤ z i ∧ z i ≤ c i) :
    ∑ i, (min (max (u i) (b i)) (c i) - u i) ^ 2 ≤ ∑ i, (z i - u i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hbci := hbc i
  have ⟨hbl, hcu⟩ := hz i
  rcases le_total (u i) (b i) with h1 | h1
  · rw [max_eq_right h1, min_eq_left hbci]
    nlinarith
  · rw [max_eq_left h1]
    rcases le_total (u i) (c i) with h2 | h2
    · rw [min_eq_left h2]
      nlinarith [sq_nonneg (z i - u i)]
    · rw [min_eq_right h2]
      nlinarith

/-- Fixed points of box PGD (for `b ≤ c`, `eta > 0`) coincide with the variational inequality
optimality condition `∀ y ∈ [b, c], (P z + x)ᵀ (y - z) ≥ 0` with `z ∈ [b, c]`. -/
theorem boxPgd_fixedPoint_iff_vi {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {eta : ℝ} (heta : 0 < eta) (b c x z : Fin n → ℝ) (hbc : ∀ i, b i ≤ c i) :
    z = boxPgdStep P eta b c z x ↔
      (∀ i, b i ≤ z i ∧ z i ≤ c i) ∧
        ∀ y : Fin n → ℝ, (∀ i, b i ≤ y i ∧ y i ≤ c i) →
          0 ≤ dotProduct (P *ᵥ z + x) (y - z) := by
  have hu : ((1 : Matrix (Fin n) (Fin n) ℝ) - eta • P) *ᵥ z - eta • x =
      z - eta • (P *ᵥ z + x) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_add]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro hfix
    have hcoord : ∀ i, z i = min (max (z i - eta * (P *ᵥ z + x) i) (b i)) (c i) := by
      intro i
      have := congr_fun hfix i
      rw [boxPgdStep, hu] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    have hz : ∀ i, b i ≤ z i ∧ z i ≤ c i := by
      intro i
      rw [hcoord i]
      exact ⟨le_min (le_max_right _ _) (hbc i), min_le_right _ _⟩
    refine ⟨hz, fun y hy ↦ ?_⟩
    rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    have hi := hcoord i
    have ⟨hbl, hcu⟩ := hy i
    rcases le_total (z i - eta * (P *ᵥ z + x) i) (b i) with h1 | h1
    · rw [max_eq_right h1, min_eq_left (hbc i)] at hi
      have hg : 0 ≤ (P *ᵥ z + x) i := by nlinarith
      exact mul_nonneg hg (by linarith)
    · rw [max_eq_left h1] at hi
      rcases le_total (z i - eta * (P *ᵥ z + x) i) (c i) with h2 | h2
      · rw [min_eq_left h2] at hi
        have hg : (P *ᵥ z + x) i = 0 := by nlinarith
        rw [hg, zero_mul]
      · rw [min_eq_right h2] at hi
        have hg : (P *ᵥ z + x) i ≤ 0 := by nlinarith
        nlinarith
  · rintro ⟨hz, hvi⟩
    ext i
    rw [boxPgdStep, hu]
    change z i = min (max (z i - eta * (P *ᵥ z + x) i) (b i)) (c i)
    have h1d : ∀ t : ℝ, b i ≤ t → t ≤ c i → 0 ≤ (P *ᵥ z + x) i * (t - z i) := by
      intro t hbt htc
      let y : Fin n → ℝ := Function.update z i t
      have hy : ∀ j, b j ≤ y j ∧ y j ≤ c j := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [y, hbt, htc]
        · simpa [y, hji] using hz j
      have hdot := hvi y hy
      rw [dotProduct, Finset.sum_eq_single i] at hdot
      · simpa [y] using hdot
      · intro j _ hji; simp [y, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have ⟨hbz, hzc⟩ := hz i
    rcases lt_trichotomy ((P *ᵥ z + x) i) 0 with hneg | hzero | hpos
    · have hzc_eq : z i = c i := by
        have := h1d (c i) (hbc i) le_rfl
        nlinarith
      rw [hzc_eq]
      rw [max_eq_left (by nlinarith [hbc i]), min_eq_right (by nlinarith)]
    · rw [hzero, mul_zero, sub_zero, max_eq_left hbz, min_eq_left hzc]
    · have hbz_eq : z i = b i := by
        have := h1d (b i) le_rfl (hbc i)
        nlinarith
      rw [hbz_eq]
      rw [max_eq_right (by nlinarith), min_eq_left (hbc i)]

/-- When `P` is positive semidefinite, `b ≤ c`, and `eta > 0`, every fixed point of `boxPgdStep`
is a global minimizer of `(1 / 2) zᵀ P z + xᵀ z` over `[b, c]`. -/
theorem boxPgd_fixedPoint_is_minimizer {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {eta : ℝ} (heta : 0 < eta) (b c x zStar : Fin n → ℝ)
    (hbc : ∀ i, b i ≤ c i) (hfix : zStar = boxPgdStep P eta b c zStar x) :
    (∀ i, b i ≤ zStar i ∧ zStar i ≤ c i) ∧
      ∀ z : Fin n → ℝ, (∀ i, b i ≤ z i ∧ z i ≤ c i) →
        (1 / 2) * dotProduct zStar (P *ᵥ zStar) + dotProduct x zStar ≤
          (1 / 2) * dotProduct z (P *ᵥ z) + dotProduct x z := by
  have ⟨hzStar, hvi⟩ := (boxPgd_fixedPoint_iff_vi P heta b c x zStar hbc).mp hfix
  refine ⟨hzStar, fun z hz ↦ ?_⟩
  have hq := quad_sub_eq hP x z zStar
  have hlin := hvi z hz
  have hquad : 0 ≤ (1 / 2 : ℝ) * dotProduct (z - zStar) (P *ᵥ (z - zStar)) :=
    mul_nonneg (by norm_num) (posSemidef_quad_nonneg hP (z - zStar))
  linarith

end ProjectedGradient

/-! ## Section 4: Minimum-Cost Network Flow LP, PDHG, and Sample Maximum -/

section NetworkFlowPdhg

/-- Stacked constraint matrix `[-I; I; A_s; A_d]` for the canonical conic LP representation of the
minimum-cost network flow problem. -/
def minCostFlowA {nS nD nE : ℕ} (aS : Matrix (Fin nS) (Fin nE) ℝ)
    (aD : Matrix (Fin nD) (Fin nE) ℝ) :
    Matrix ((Fin nE ⊕ Fin nE) ⊕ (Fin nS ⊕ Fin nD)) (Fin nE) ℝ :=
  Matrix.fromRows
    (Matrix.fromRows (-(1 : Matrix (Fin nE) (Fin nE) ℝ)) 1)
    (Matrix.fromRows aS aD)

/-- Stacked right-hand side vector `(0, c, b_s, x)` for the canonical conic LP representation of
the minimum-cost network flow problem. -/
def minCostFlowB {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (x : Fin nD → ℝ) :
    (Fin nE ⊕ Fin nE) ⊕ (Fin nS ⊕ Fin nD) → ℝ :=
  Sum.elim (Sum.elim 0 c) (Sum.elim bS x)

@[simp]
theorem minCostFlowA_mulVec {nS nD nE : ℕ} (aS : Matrix (Fin nS) (Fin nE) ℝ)
    (aD : Matrix (Fin nD) (Fin nE) ℝ) (f : Fin nE → ℝ) :
    minCostFlowA aS aD *ᵥ f = Sum.elim (Sum.elim (-f) f) (Sum.elim (aS *ᵥ f) (aD *ᵥ f)) := by
  simp [minCostFlowA, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]

@[simp]
theorem minCostFlowB_inl_inl {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (x : Fin nD → ℝ)
    (i : Fin nE) : minCostFlowB c bS x (Sum.inl (Sum.inl i)) = 0 := rfl

@[simp]
theorem minCostFlowB_inl_inr {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (x : Fin nD → ℝ)
    (i : Fin nE) : minCostFlowB c bS x (Sum.inl (Sum.inr i)) = c i := rfl

@[simp]
theorem minCostFlowB_inr_inl {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (x : Fin nD → ℝ)
    (j : Fin nS) : minCostFlowB c bS x (Sum.inr (Sum.inl j)) = bS j := rfl

@[simp]
theorem minCostFlowB_inr_inr {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (x : Fin nD → ℝ)
    (k : Fin nD) : minCostFlowB c bS x (Sum.inr (Sum.inr k)) = x k := rfl

theorem minCostFlowB_add {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (x y : Fin nD → ℝ)
    (idx : (Fin nE ⊕ Fin nE) ⊕ (Fin nS ⊕ Fin nD)) :
    minCostFlowB c bS (x + y) idx =
      minCostFlowB c bS x idx + minCostFlowB c bS y idx -
        (match idx with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr i) => c i
        | Sum.inr (Sum.inl j) => bS j
        | Sum.inr (Sum.inr _) => 0) := by
  rcases idx with (i | i) | (j | k) <;> simp

theorem minCostFlowB_smul {nS nD nE : ℕ} (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (r : ℝ)
    (x : Fin nD → ℝ) (idx : (Fin nE ⊕ Fin nE) ⊕ (Fin nS ⊕ Fin nD)) :
    minCostFlowB c bS (r • x) idx =
      r * minCostFlowB c bS x idx +
        (match idx with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr i) => (1 - r) * c i
        | Sum.inr (Sum.inl j) => (1 - r) * bS j
        | Sum.inr (Sum.inr _) => 0) := by
  rcases idx with (i | i) | (j | k) <;> simp <;> ring

/-- Exact equivalence between the minimum-cost network flow constraints
`A_s f ≤ b_s, A_d f = x, 0 ≤ f ≤ c` and the canonical conic LP constraint
`b_stack(x) - A_stack f ∈ ℝ_+^{2 n_e + n_s} × {0}^{n_d}`. -/
theorem minCostFlow_conic_feasible_iff {nS nD nE : ℕ}
    (aS : Matrix (Fin nS) (Fin nE) ℝ) (aD : Matrix (Fin nD) (Fin nE) ℝ)
    (c : Fin nE → ℝ) (bS : Fin nS → ℝ) (x : Fin nD → ℝ) (f : Fin nE → ℝ) :
    ((∀ i : Fin nE, 0 ≤ (minCostFlowB c bS x - minCostFlowA aS aD *ᵥ f) (Sum.inl (Sum.inl i))) ∧
     (∀ i : Fin nE, 0 ≤ (minCostFlowB c bS x - minCostFlowA aS aD *ᵥ f) (Sum.inl (Sum.inr i))) ∧
     (∀ i : Fin nS, 0 ≤ (minCostFlowB c bS x - minCostFlowA aS aD *ᵥ f) (Sum.inr (Sum.inl i))) ∧
     (∀ i : Fin nD, (minCostFlowB c bS x - minCostFlowA aS aD *ᵥ f) (Sum.inr (Sum.inr i)) = 0)) ↔
    ((∀ i, (aS *ᵥ f) i ≤ bS i) ∧ aD *ᵥ f = x ∧ ∀ i, 0 ≤ f i ∧ f i ≤ c i) := by
  have hmul : minCostFlowA aS aD *ᵥ f =
      Sum.elim (Sum.elim (-f) f) (Sum.elim (aS *ᵥ f) (aD *ᵥ f)) := by
    simp [minCostFlowA, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hmul]
  simp only [minCostFlowB, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply,
    sub_neg_eq_add, zero_add, sub_nonneg, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, funext fun i ↦ (h4 i).symm, fun i ↦ ⟨h1 i, h2 i⟩⟩
  · rintro ⟨hS, hD, hfc⟩
    exact ⟨fun i ↦ (hfc i).1, fun i ↦ (hfc i).2, hS, fun i ↦ (congr_fun hD i).symm⟩

/-- Standard Primal-Dual Hybrid Gradient (PDHG) iteration for LPs
`min {qᵀ z | A z ≤ b}`:
`w^{k+1} = max(w^k - eta (b - A z^k), 0)`,
`z^{k+1} = z^k - eta (Aᵀ (2 w^{k+1} - w^k) + q)`. -/
def pdhgVanillaStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℝ) (eta : ℝ) (z : Fin n → ℝ) (w : Fin m → ℝ) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  let wNext : Fin m → ℝ := fun i ↦ max ((w - eta • (b - A *ᵥ z)) i) 0
  let zNext : Fin n → ℝ := z - eta • (Aᵀ *ᵥ ((2 : ℝ) • wNext - w) + q)
  (zNext, wNext)

/-- Momentum-accelerated PDHG iteration with Nesterov coefficient `k / (k + 3)`. -/
noncomputable def pdhgMomentumStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (q : Fin n → ℝ) (eta : ℝ) (k : ℕ) (z : Fin n → ℝ) (w : Fin m → ℝ) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  let wNext : Fin m → ℝ := fun i ↦ max ((w - eta • (b - A *ᵥ z)) i) 0
  let wTilde : Fin m → ℝ := wNext + ((k : ℝ) / ((k : ℝ) + 3)) • (wNext - w)
  let zNext : Fin n → ℝ := z - eta • (Aᵀ *ᵥ ((2 : ℝ) • wTilde - w) + q)
  (zNext, wNext)

/-- Substituted form of `pdhgMomentumStep` eliminating the intermediate extrapolated dual
variable `wTilde`, matching the MILP verification encoding. -/
theorem pdhgMomentumStep_substituted {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (q : Fin n → ℝ) (eta : ℝ) (k : ℕ) (z : Fin n → ℝ) (w : Fin m → ℝ) :
    let wNext : Fin m → ℝ := fun i ↦ max ((w - eta • (b - A *ᵥ z)) i) 0
    pdhgMomentumStep A b q eta k z w =
      (z - eta • (Aᵀ *ᵥ (((2 + 2 * ((k : ℝ) / ((k : ℝ) + 3))) • wNext) -
        ((1 + 2 * ((k : ℝ) / ((k : ℝ) + 3))) • w)) + q), wNext) := by
  intro wNext
  ext i
  · simp only [pdhgMomentumStep]
    have hvec : (2 : ℝ) • (wNext + ((k : ℝ) / ((k : ℝ) + 3)) • (wNext - w)) - w =
        (2 + 2 * ((k : ℝ) / ((k : ℝ) + 3))) • wNext -
          (1 + 2 * ((k : ℝ) / ((k : ℝ) + 3))) • w := by
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hvec]
  · rfl

/-- Decomposition of `pdhgVanillaStep` into one ReLU step on `w` followed by one explicit affine
step on `z`. -/
theorem pdhgVanilla_decompose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (q : Fin n → ℝ) (eta : ℝ) (z : Fin n → ℝ) (w : Fin m → ℝ) :
    let wNext : Fin m → ℝ := fun i ↦ max ((w + eta • (A *ᵥ z) - eta • b) i) 0
    pdhgVanillaStep A b q eta z w =
      (z - (2 * eta) • (Aᵀ *ᵥ wNext) + eta • (Aᵀ *ᵥ w) - eta • q, wNext) := by
  intro wNext
  have hw : (fun i ↦ max ((w - eta • (b - A *ᵥ z)) i) 0) = wNext := by
    ext i
    simp only [wNext, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; ring
  dsimp only [pdhgVanillaStep]
  rw [hw]
  ext i
  · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rfl

/-- Every fixed point `(zStar, wStar)` of `pdhgVanillaStep` (for `eta > 0`) satisfies the exact
primal-dual LP KKT conditions: primal feasibility `A zStar ≤ b`, dual feasibility `0 ≤ wStar`,
stationarity `Aᵀ wStar + q = 0`, and complementary slackness `wStarᵀ (b - A zStar) = 0`. -/
theorem pdhgVanilla_fixedPoint_kkt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (q : Fin n → ℝ) {eta : ℝ} (heta : 0 < eta)
    (zStar : Fin n → ℝ) (wStar : Fin m → ℝ)
    (hfix : pdhgVanillaStep A b q eta zStar wStar = (zStar, wStar)) :
    (∀ i, (A *ᵥ zStar) i ≤ b i) ∧
      (∀ i, 0 ≤ wStar i) ∧
      Aᵀ *ᵥ wStar + q = 0 ∧
      dotProduct wStar (b - A *ᵥ zStar) = 0 := by
  have hw : (fun i ↦ max ((wStar - eta • (b - A *ᵥ zStar)) i) 0) = wStar :=
    congr_arg Prod.snd hfix
  have hz : zStar - eta • (Aᵀ *ᵥ ((2 : ℝ) • wStar - wStar) + q) = zStar := by
    have hz0 := congr_arg Prod.fst hfix
    simp only [pdhgVanillaStep] at hz0
    rwa [hw] at hz0
  have h2w : (2 : ℝ) • wStar - wStar = wStar := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h2w] at hz
  have hstat : Aᵀ *ᵥ wStar + q = 0 := by
    ext i
    have hi := congr_fun hz i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    change (Aᵀ *ᵥ wStar + q) i = 0
    nlinarith
  have hdual : ∀ i, 0 ≤ wStar i := fun i ↦ by
    rw [← congr_fun hw i]
    exact le_max_right _ _
  have hprimal : ∀ i, (A *ᵥ zStar) i ≤ b i := by
    intro i
    have hi := congr_fun hw i
    have hle : (wStar - eta • (b - A *ᵥ zStar)) i ≤ wStar i := by
      rw [← hi]; exact le_max_left _ _
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hle
    nlinarith
  have hcs_coord : ∀ i, wStar i * (b - A *ᵥ zStar) i = 0 := by
    intro i
    have hi := congr_fun hw i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rcases le_total (wStar i - eta * (b i - (A *ᵥ zStar) i)) 0 with hle | hge
    · rw [max_eq_right hle] at hi
      rw [← hi, zero_mul]
    · rw [max_eq_left hge] at hi
      have hbi : b i - (A *ᵥ zStar) i = 0 := by nlinarith
      rw [hbi, mul_zero]
  refine ⟨hprimal, hdual, hstat, ?_⟩
  rw [dotProduct]
  exact Finset.sum_eq_zero fun i _ ↦ hcs_coord i

/-- Every fixed point `(zStar, wStar)` of `pdhgVanillaStep` (for `eta > 0`) yields a globally
optimal primal solution `zStar` to `min {qᵀ z | A z ≤ b}`. -/
theorem pdhgVanilla_fixedPoint_primal_optimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (q : Fin n → ℝ) {eta : ℝ} (heta : 0 < eta)
    (zStar : Fin n → ℝ) (wStar : Fin m → ℝ)
    (hfix : pdhgVanillaStep A b q eta zStar wStar = (zStar, wStar)) :
    (∀ i, (A *ᵥ zStar) i ≤ b i) ∧
      ∀ z : Fin n → ℝ, (∀ i, (A *ᵥ z) i ≤ b i) → dotProduct q zStar ≤ dotProduct q z := by
  have ⟨hprimal, hdual, hstat, hcs⟩ := pdhgVanilla_fixedPoint_kkt A b q heta zStar wStar hfix
  refine ⟨hprimal, fun z hz ↦ ?_⟩
  have hq : q = -(Aᵀ *ᵥ wStar) := eq_neg_of_add_eq_zero_right hstat
  rw [hq, neg_dotProduct, neg_dotProduct, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  have hdiff : dotProduct wStar (b - A *ᵥ z) ≥ 0 := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdual i) (sub_nonneg.mpr (hz i))
  simp only [dotProduct_sub] at hcs hdiff
  linarith

/-- **Sample Maximum (SM) lower bound**: for any nonempty finite sample set `{x_i}_{i ∈ F} ⊆ X`
and initial iterate `s0 ∈ S`, the maximum fixed-point residual norm over the sample set is a
lower bound on the worst-case verification problem supremum over `S × X`. -/
theorem sampleMax_le_worstCase {d p ι : ℕ}
    (res : (Fin d → ℝ) → (Fin p → ℝ) → Fin d → ℝ)
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (F : Finset (Fin ι)) (hF : F.Nonempty)
    (sample : Fin ι → Fin p → ℝ) (hsample : ∀ i ∈ F, sample i ∈ X)
    (s0 : Fin d → ℝ) (hs0 : s0 ∈ S)
    (hbdd : BddAbove {r : ℝ | ∃ s ∈ S, ∃ x ∈ X, r = ‖res s x‖}) :
    F.sup' hF (fun i ↦ ‖res s0 (sample i)‖) ≤
      sSup {r : ℝ | ∃ s ∈ S, ∃ x ∈ X, r = ‖res s x‖} := by
  refine Finset.sup'_le hF _ fun i hi ↦ ?_
  exact le_csSup hbdd ⟨s0, hs0, sample i, hsample i hi, rfl⟩

/-- Specialization of `sampleMax_le_worstCase` to the `(K + 1)`-step fixed-point residual
`T^[K + 1](s0, x) - T^[K](s0, x)` of a parametric first-order operator `T`. -/
theorem sampleMax_iterate_le_worstCase {d p ι : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → Fin d → ℝ) (K : ℕ)
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (F : Finset (Fin ι)) (hF : F.Nonempty)
    (sample : Fin ι → Fin p → ℝ) (hsample : ∀ i ∈ F, sample i ∈ X)
    (s0 : Fin d → ℝ) (hs0 : s0 ∈ S)
    (hbdd : BddAbove {r : ℝ | ∃ s ∈ S, ∃ x ∈ X,
      r = ‖(fun u ↦ T u x)^[K + 1] s - (fun u ↦ T u x)^[K] s‖}) :
    F.sup' hF (fun i ↦
        ‖(fun u ↦ T u (sample i))^[K + 1] s0 - (fun u ↦ T u (sample i))^[K] s0‖) ≤
      sSup {r : ℝ | ∃ s ∈ S, ∃ x ∈ X,
        r = ‖(fun u ↦ T u x)^[K + 1] s - (fun u ↦ T u x)^[K] s‖} :=
  sampleMax_le_worstCase (fun s x ↦ (fun u ↦ T u x)^[K + 1] s - (fun u ↦ T u x)^[K] s)
    S X F hF sample hsample s0 hs0 hbdd

end NetworkFlowPdhg

/-! ## Section 5: Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness for `n = 2, p = 1` Lasso / ISTA: with `D = [1, 0]`, `x = [3]`,
`lam = 1`, `eta = 1 / 2`, the sparse vector `zStar = (2, 0)` is an exact fixed point of `istaStep`
and therefore a global minimizer of `lassoObj` and `lassoQpObj`. -/
theorem lasso_ista_witness :
    let D : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let x : Fin 1 → ℝ := fun _ ↦ 3
    let zStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
    zStar = istaStep D (1 / 2) 1 zStar x ∧
      (∀ z : Fin 2 → ℝ, lassoObj D x 1 zStar ≤ lassoObj D x 1 z) ∧
      (∀ z mu : Fin 2 → ℝ, (∀ j, -mu j ≤ z j ∧ z j ≤ mu j) →
        lassoQpObj D x 1 zStar (fun j ↦ |zStar j|) ≤ lassoQpObj D x 1 z mu) := by
  intro D x zStar
  have hfix : zStar = istaStep D (1 / 2) 1 zStar x := by
    ext j
    fin_cases j <;>
      simp only [zStar, istaStep_apply, softThresh, D, x, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] <;>
      norm_num
  have hlasso := (ista_fixedPoint_iff_minimizer D (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1) x zStar).mp hfix
  have hqp := (lassoQp_minimizer_iff D x (by norm_num : (0 : ℝ) < 1) zStar).mpr hlasso
  exact ⟨hfix, hlasso, hqp⟩

/-- Concrete non-vacuity witness for `n = 2, m = 2` PDHG: minimizing `-z₀ - 2 z₁` subject to
`z₀ ≤ 2, z₁ ≤ 1` with step size `eta = 1 / 2` has exact PDHG fixed point
`(zStar, wStar) = ((2, 1), (1, 2))`, verifying global primal optimality. -/
theorem pdhg_lp_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    let q : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else -2
    let zStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
    let wStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    pdhgVanillaStep A b q (1 / 2) zStar wStar = (zStar, wStar) ∧
      (∀ i, (A *ᵥ zStar) i ≤ b i) ∧
      ∀ z : Fin 2 → ℝ, (∀ i, (A *ᵥ z) i ≤ b i) → dotProduct q zStar ≤ dotProduct q z := by
  intro A b q zStar wStar
  have hfix : pdhgVanillaStep A b q (1 / 2) zStar wStar = (zStar, wStar) := by
    ext i
    · fin_cases i <;>
        simp only [pdhgVanillaStep, A, b, q, zStar, wStar, Matrix.one_mulVec, Matrix.transpose_one,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
        norm_num
    · fin_cases i <;>
        simp only [pdhgVanillaStep, A, b, q, zStar, wStar, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
        norm_num
  have ⟨hfeas, hopt⟩ := pdhgVanilla_fixedPoint_primal_optimal A b q
    (by norm_num : (0 : ℝ) < 1 / 2) zStar wStar hfix
  exact ⟨hfix, hfeas, hopt⟩

end NonVacuity

end Papers.arxiv_2412_11330
