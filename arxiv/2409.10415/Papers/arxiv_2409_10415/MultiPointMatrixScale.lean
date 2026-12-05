module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bufetov, Kailun Chen, "Local central
   limit theorem for Mallows measure", arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2409_10415.MultiPointMatrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congruence-Scaled Multi-Point Covariance Matrix and Errata Counterexamples

Congruence-scaled Markov covariance matrix
$$C(i, j) = \frac{\sqrt{w_{\min(i, j)} / w_{\max(i, j)}}}{s_i s_j},$$
its determinant, inverse, and Markov quadratic-form decomposition, together with concrete
counterexamples documenting sign and normalization discrepancies in the literal off-diagonal
and determinant formulas of `arXiv:2409.10415v1`, Section 4.4.

## Main declarations

- `Papers.arxiv_2409_10415.scaledMinMatrix`,
  `Papers.arxiv_2409_10415.scaledMinMatrix_eq_diagonal_mul_minMatrix_mul_diagonal`,
  `Papers.arxiv_2409_10415.det_scaledMinMatrix`,
  `Papers.arxiv_2409_10415.det_scaledMinMatrix_pos`,
  `Papers.arxiv_2409_10415.inv_scaledMinMatrix`,
  `Papers.arxiv_2409_10415.quadForm_inv_scaledMinMatrix`:
  the congruence-scaled covariance matrix $C$ and its determinant, inverse, and Markov
  quadratic-form decomposition.
- `Papers.arxiv_2409_10415.paper_offdiag_radicand_neg`,
  `Papers.arxiv_2409_10415.paper_flipped_offdiag_det_neg`,
  `Papers.arxiv_2409_10415.paper_det_formula_neg`:
  counterexamples for the literal off-diagonal entry and determinant equations of Section 4.4.

## Source correspondence

- `arXiv:2409.10415v1`, Section 4.4, proof of `\label{th:CLT-multi}`:
  determinant and quadratic-form reduction of the multi-point covariance matrix
  (`det_scaledMinMatrix`, `quadForm_inv_scaledMinMatrix`).

## Formalization Notes

In `arXiv:2409.10415v1`, Section 4.4, the displayed off-diagonal entry of $C_{y_1,\dots,y_r}$ has
radicand $(e^{-\beta} - e^{-\beta(1 - y_i)}) / (1 - e^{-\beta(1 - y_i)})$, which is strictly
negative for every $\beta > 0$ and $y_i \in (0, 1)$ (`paper_offdiag_radicand_neg`); even after
reversing the numerator sign, omitting the $y_j$-dependent denominator factor produces a
$2 \times 2$ matrix with negative determinant (`paper_flipped_offdiag_det_neg`); and the displayed
determinant identity evaluates to a strictly negative number for every $r \ge 1$, $\beta > 0$, and
$0 < y_1 < \dots < y_r < 1$ (`paper_det_formula_neg`). The congruence-scaled covariance matrix
`scaledMinMatrix` with $w(y) = (e^{-\beta(1 - y)} - e^{-\beta}) / (1 - e^{-\beta(1 - y)})$
recovers the positive-definite covariance matrix matching the Markov product in the proof.
-/

@[expose] public section

namespace Papers.arxiv_2409_10415

open Matrix Finset

section ScaledMinMatrix

/-- The congruence-scaled Markov covariance matrix
$$C(i, j) = \frac{\sqrt{w_{\min(i, j)} / w_{\max(i, j)}}}{s_i s_j}.$$ -/
noncomputable def scaledMinMatrix {r : ℕ} (w s : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (w (min i j) / w (max i j)) / (s i * s j)

/-- Definitional unfolding lemma for `scaledMinMatrix`. -/
theorem scaledMinMatrix_def {r : ℕ} (w s : Fin r → ℝ) :
    scaledMinMatrix w s =
      Matrix.of fun i j ↦ Real.sqrt (w (min i j) / w (max i j)) / (s i * s j) :=
  rfl

@[simp, grind =]
theorem scaledMinMatrix_apply {r : ℕ} (w s : Fin r → ℝ) (i j : Fin r) :
    scaledMinMatrix w s i j = Real.sqrt (w (min i j) / w (max i j)) / (s i * s j) :=
  rfl

/-- On the diagonal, `scaledMinMatrix w s i i = (s i ^ 2)⁻¹` whenever `w i > 0`. -/
theorem scaledMinMatrix_diag {r : ℕ} {w : Fin r → ℝ} (s : Fin r → ℝ) {i : Fin r}
    (hwi : 0 < w i) :
    scaledMinMatrix w s i i = (s i ^ 2)⁻¹ := by
  simp only [scaledMinMatrix_apply, min_self, max_self, div_self (ne_of_gt hwi), Real.sqrt_one,
    one_div, sq]

/-- `scaledMinMatrix w s` is symmetric. -/
theorem scaledMinMatrix_isSymm {r : ℕ} (w s : Fin r → ℝ) : (scaledMinMatrix w s).IsSymm := by
  ext i j
  simp [min_comm, max_comm, mul_comm]

/-- Congruence identity relating `scaledMinMatrix w s` to `minMatrix w`:
$$C = \mathrm{diag}((\sqrt{w_i} s_i)^{-1})\, \tilde C_w\, \mathrm{diag}((\sqrt{w_i} s_i)^{-1}).$$ -/
theorem scaledMinMatrix_eq_diagonal_mul_minMatrix_mul_diagonal {r : ℕ} {w s : Fin r → ℝ}
    (hw_pos : ∀ i, 0 < w i) :
    scaledMinMatrix w s =
      Matrix.diagonal (fun i ↦ (Real.sqrt (w i) * s i)⁻¹) * minMatrix w *
        Matrix.diagonal (fun i ↦ (Real.sqrt (w i) * s i)⁻¹) := by
  ext i j
  simp only [scaledMinMatrix_apply, diagonal_mul, mul_diagonal, minMatrix_apply]
  have hwi : 0 < w i := hw_pos i
  have hwj : 0 < w j := hw_pos j
  have hmin : 0 < w (min i j) := hw_pos (min i j)
  have hmax : 0 < w (max i j) := hw_pos (max i j)
  have hsqrt_min : Real.sqrt (w (min i j)) ^ 2 = w (min i j) := Real.sq_sqrt hmin.le
  have hprod : Real.sqrt (w i) * Real.sqrt (w j) =
      Real.sqrt (w (min i j)) * Real.sqrt (w (max i j)) := by
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji, mul_comm]
  rw [Real.sqrt_div hmin.le]
  have hsq_i : Real.sqrt (w i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hwi)
  have hsq_j : Real.sqrt (w j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hwj)
  have hsq_max : Real.sqrt (w (max i j)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmax)
  by_cases hsi : s i = 0
  · simp [hsi]
  · by_cases hsj : s j = 0
    · simp [hsj]
    · field_simp [hsq_i, hsq_j, hsq_max, hsi, hsj]
      calc
        Real.sqrt (w (min i j)) * Real.sqrt (w i) * Real.sqrt (w j)
          = Real.sqrt (w (min i j)) * (Real.sqrt (w i) * Real.sqrt (w j)) := by ring
        _ = Real.sqrt (w (min i j)) * (Real.sqrt (w (min i j)) * Real.sqrt (w (max i j))) := by
            rw [hprod]
        _ = Real.sqrt (w (min i j)) ^ 2 * Real.sqrt (w (max i j)) := by ring
        _ = Real.sqrt (w (max i j)) * w (min i j) := by rw [hsqrt_min]; ring

/-- Exact determinant of `scaledMinMatrix w s` for `r = 0`. -/
theorem det_scaledMinMatrix_zero (w s : Fin 0 → ℝ) : (scaledMinMatrix w s).det = 1 :=
  Matrix.det_isEmpty

/-- Exact determinant of `scaledMinMatrix w s` for `r ≥ 1`:
$$\det C = \left(\prod_{i = 0}^{r - 1} s_i^{-2}\right)
\prod_{i = 0}^{r - 2} \left(1 - \frac{w_i}{w_{i + 1}}\right).$$ -/
theorem det_scaledMinMatrix {r : ℕ} (hr : 0 < r) {w s : Fin r → ℝ}
    (hw_pos : ∀ i, 0 < w i) :
    (scaledMinMatrix w s).det =
      (∏ i : Fin r, (s i ^ 2)⁻¹) *
        ∏ i : Fin (r - 1), (1 - w ⟨i.val, by omega⟩ / w ⟨i.val + 1, by omega⟩) := by
  rw [scaledMinMatrix_eq_diagonal_mul_minMatrix_mul_diagonal hw_pos,
    det_mul, det_mul, det_diagonal, det_minMatrix hr]
  have hdiag : (∏ i : Fin r, (Real.sqrt (w i) * s i)⁻¹) *
      (∏ i : Fin r, (Real.sqrt (w i) * s i)⁻¹) =
      (∏ i : Fin r, (s i ^ 2)⁻¹) * (∏ i : Fin r, (w i)⁻¹) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw_pos i).le
    rw [mul_inv]
    calc
      (Real.sqrt (w i))⁻¹ * (s i)⁻¹ * ((Real.sqrt (w i))⁻¹ * (s i)⁻¹)
        = ((s i)⁻¹ * (s i)⁻¹) * ((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i))⁻¹) := by ring
      _ = (s i ^ 2)⁻¹ * (w i)⁻¹ := by
          rw [← mul_inv, ← mul_inv, ← sq, hsq]
  have hratio : (∏ i : Fin r, (w i)⁻¹) *
      (w ⟨0, hr⟩ * ∏ i : Fin (r - 1), (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩)) =
      ∏ i : Fin (r - 1), (1 - w ⟨i.val, by omega⟩ / w ⟨i.val + 1, by omega⟩) := by
    cases r with
    | zero => exact absurd hr (Nat.lt_irrefl 0)
    | succ m =>
      rw [Fin.prod_univ_succ]
      have hw0 : (w 0)⁻¹ * w 0 = 1 := inv_mul_cancel₀ (ne_of_gt (hw_pos 0))
      calc
        (w 0)⁻¹ * (∏ i : Fin m, (w i.succ)⁻¹) *
            (w 0 * ∏ i : Fin m, (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩))
          = ((w 0)⁻¹ * w 0) * ((∏ i : Fin m, (w i.succ)⁻¹) *
              ∏ i : Fin m, (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩)) := by ring
        _ = ∏ i : Fin m, ((w i.succ)⁻¹ *
              (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩)) := by
            rw [hw0, one_mul, Finset.prod_mul_distrib]
        _ = ∏ i : Fin m, (1 - w ⟨i.val, by omega⟩ / w ⟨i.val + 1, by omega⟩) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hne : w ⟨i.val + 1, by omega⟩ ≠ 0 := ne_of_gt (hw_pos ⟨i.val + 1, by omega⟩)
            change (w ⟨i.val + 1, by omega⟩)⁻¹ *
              (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩) = _
            field_simp [hne]
  calc
    (∏ i : Fin r, (Real.sqrt (w i) * s i)⁻¹) *
        (w ⟨0, hr⟩ * ∏ i : Fin (r - 1), (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩)) *
        (∏ i : Fin r, (Real.sqrt (w i) * s i)⁻¹)
      = ((∏ i : Fin r, (Real.sqrt (w i) * s i)⁻¹) *
          (∏ i : Fin r, (Real.sqrt (w i) * s i)⁻¹)) *
        (w ⟨0, hr⟩ * ∏ i : Fin (r - 1), (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩)) := by
        ring
    _ = (∏ i : Fin r, (s i ^ 2)⁻¹) *
        ((∏ i : Fin r, (w i)⁻¹) *
          (w ⟨0, hr⟩ * ∏ i : Fin (r - 1), (w ⟨i.val + 1, by omega⟩ - w ⟨i.val, by omega⟩))) := by
        rw [hdiag, mul_assoc]
    _ = (∏ i : Fin r, (s i ^ 2)⁻¹) *
        ∏ i : Fin (r - 1), (1 - w ⟨i.val, by omega⟩ / w ⟨i.val + 1, by omega⟩) := by
        rw [hratio]

/-- The determinant of `scaledMinMatrix w s` is strictly positive whenever `w` is positive and
strictly increasing and `s` is positive. -/
theorem det_scaledMinMatrix_pos {r : ℕ} {w s : Fin r → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) (hs_pos : ∀ i, 0 < s i) :
    0 < (scaledMinMatrix w s).det := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [det_scaledMinMatrix_zero]
    norm_num
  · rw [det_scaledMinMatrix hr hw_pos]
    refine mul_pos (Finset.prod_pos fun i _ ↦ inv_pos.mpr (sq_pos_of_pos (hs_pos i)))
      (Finset.prod_pos fun i _ ↦ ?_)
    have hlt : w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ :=
      hw_mono (show (⟨i.val, by omega⟩ : Fin r) < ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self _)
    have hdiv : w ⟨i.val, by omega⟩ / w ⟨i.val + 1, by omega⟩ < 1 :=
      (div_lt_one (hw_pos ⟨i.val + 1, by omega⟩)).mpr hlt
    linarith

/-- Explicit inverse of `scaledMinMatrix w s` via congruence with `(minMatrix w)⁻¹`. -/
theorem inv_scaledMinMatrix {r : ℕ} {w s : Fin r → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) (hs_pos : ∀ i, 0 < s i) :
    (scaledMinMatrix w s)⁻¹ =
      Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i) * (minMatrix w)⁻¹ *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [scaledMinMatrix_eq_diagonal_mul_minMatrix_mul_diagonal hw_pos]
  have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt (w i) * s i)⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : Real.sqrt (w i) * s i ≠ 0 :=
        mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hw_pos i))) (ne_of_gt (hs_pos i))
      simp only [diagonal_apply_eq, one_apply_eq]
      exact inv_mul_cancel₀ hne
    · simp [hij]
  have hmin : minMatrix w * (minMatrix w)⁻¹ = 1 := by
    rw [inv_minMatrix hw_pos hw_mono]
    exact minMatrix_mul_minMatrixInv hw_pos hw_mono
  calc
    Matrix.diagonal (fun i ↦ (Real.sqrt (w i) * s i)⁻¹) * minMatrix w *
        Matrix.diagonal (fun i ↦ (Real.sqrt (w i) * s i)⁻¹) *
        (Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i) * (minMatrix w)⁻¹ *
          Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i))
      = Matrix.diagonal (fun i ↦ (Real.sqrt (w i) * s i)⁻¹) *
          (minMatrix w *
            (Matrix.diagonal (fun i ↦ (Real.sqrt (w i) * s i)⁻¹) *
              Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i)) *
            (minMatrix w)⁻¹) *
          Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hdiag, Matrix.mul_one, hmin, Matrix.mul_one, hdiag]

/-- Exact algebraic identity equating the inverse-covariance quadratic form
$\alpha^{\top} C^{-1} \alpha$ to the sum of conditional Markov Gaussian squares appearing in the
proof of the multi-point Mallows local CLT. -/
theorem quadForm_inv_scaledMinMatrix {r : ℕ} (hr : 0 < r) {w s : Fin r → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : StrictMono w) (hs_pos : ∀ i, 0 < s i)
    (α : Fin r → ℝ) :
    α ⬝ᵥ (scaledMinMatrix w s)⁻¹.mulVec α =
      (s ⟨0, hr⟩ * α ⟨0, hr⟩) ^ 2 +
        ∑ i : Fin (r - 1),
          (s ⟨i.val + 1, by omega⟩ ^ 2 /
            (1 - w ⟨i.val, by omega⟩ / w ⟨i.val + 1, by omega⟩)) *
          (α ⟨i.val + 1, by omega⟩ -
            (s ⟨i.val, by omega⟩ / s ⟨i.val + 1, by omega⟩) *
            Real.sqrt (w ⟨i.val, by omega⟩ / w ⟨i.val + 1, by omega⟩) *
            α ⟨i.val, by omega⟩) ^ 2 := by
  let v : Fin r → ℝ := fun i ↦ Real.sqrt (w i) * s i * α i
  have hstep : α ⬝ᵥ (scaledMinMatrix w s)⁻¹.mulVec α = v ⬝ᵥ (minMatrix w)⁻¹.mulVec v := by
    rw [inv_scaledMinMatrix hw_pos hw_mono hs_pos, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec]
    have hleft : α ᵥ* Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i) = v := by
      ext i
      simp [v, vecMul_diagonal, mul_comm, mul_left_comm]
    have hright : (Matrix.diagonal (fun i ↦ Real.sqrt (w i) * s i)).mulVec α = v := by
      ext i
      simp [v, mulVec_diagonal]
    rw [hleft, hright]
  rw [hstep, quadForm_minMatrixInv hr hw_pos hw_mono v]
  congr 1
  · have hw0 : w ⟨0, hr⟩ ≠ 0 := ne_of_gt (hw_pos ⟨0, hr⟩)
    have hsq0 : Real.sqrt (w ⟨0, hr⟩) ^ 2 = w ⟨0, hr⟩ := Real.sq_sqrt (hw_pos ⟨0, hr⟩).le
    dsimp only [v]
    calc
      (Real.sqrt (w ⟨0, hr⟩) * s ⟨0, hr⟩ * α ⟨0, hr⟩) ^ 2 / w ⟨0, hr⟩
        = (Real.sqrt (w ⟨0, hr⟩) ^ 2 * (s ⟨0, hr⟩ * α ⟨0, hr⟩) ^ 2) / w ⟨0, hr⟩ := by ring
      _ = (w ⟨0, hr⟩ * (s ⟨0, hr⟩ * α ⟨0, hr⟩) ^ 2) / w ⟨0, hr⟩ := by rw [hsq0]
      _ = (s ⟨0, hr⟩ * α ⟨0, hr⟩) ^ 2 := mul_div_cancel_left₀ _ hw0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    set a := w ⟨i.val, by omega⟩
    set b := w ⟨i.val + 1, by omega⟩
    set si := s ⟨i.val, by omega⟩
    set sj := s ⟨i.val + 1, by omega⟩
    set ai := α ⟨i.val, by omega⟩
    set aj := α ⟨i.val + 1, by omega⟩
    have ha : 0 < a := hw_pos ⟨i.val, by omega⟩
    have hb : 0 < b := hw_pos ⟨i.val + 1, by omega⟩
    have hab : a < b :=
      hw_mono (show (⟨i.val, by omega⟩ : Fin r) < ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self _)
    have hsj : 0 < sj := hs_pos ⟨i.val + 1, by omega⟩
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have hbne : b ≠ 0 := ne_of_gt hb
    have hden : 1 - a / b ≠ 0 := by
      have : 1 - a / b = (b - a) / b := by field_simp [hbne]
      rw [this]
      exact div_ne_zero hba hbne
    have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hsq_b_ne : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
    have hsq_div : Real.sqrt (a / b) = Real.sqrt a / Real.sqrt b := Real.sqrt_div ha.le b
    dsimp only [v]
    rw [hsq_div]
    field_simp [hbne, hsj.ne', hba, hden, hsq_b_ne]
    nlinarith [hsq_b]

end ScaledMinMatrix

section ErrataCounterexamples

/-- For every $\beta > 0$ and $y \in (0, 1)$, the quotient
$(e^{-\beta} - e^{-\beta(1 - y)}) / (1 - e^{-\beta(1 - y)})$ is strictly negative. -/
theorem paper_offdiag_radicand_neg {β y : ℝ} (hβ : 0 < β) (hy0 : 0 < y) (hy1 : y < 1) :
    (Real.exp (-β) - Real.exp (-β * (1 - y))) / (1 - Real.exp (-β * (1 - y))) < 0 := by
  have hnum : Real.exp (-β) - Real.exp (-β * (1 - y)) < 0 := by
    apply sub_neg.mpr
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hden : 0 < 1 - Real.exp (-β * (1 - y)) := by
    apply sub_pos.mpr
    rw [Real.exp_lt_one_iff]
    nlinarith
  exact div_neg_of_neg_of_pos hnum hden

/-- For the symmetric $2 \times 2$ matrix with diagonal entries $s_1^{-2}$ and $s_2^{-2}$ and
off-diagonal entry
$\sqrt{(e^{-\beta(1 - y_1)} - e^{-\beta}) / ((1 - e^{-\beta(1 - y_1)}) s_1^2 s_2^2)}$
(omitting the $y_2$-dependent denominator factor), the determinant is strictly negative at
$\beta = 1$ and $y_1 = 3 / 4$ for all $s_1, s_2 > 0$. -/
theorem paper_flipped_offdiag_det_neg {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    let β : ℝ := 1
    let y₁ : ℝ := 3 / 4
    let off : ℝ :=
      Real.sqrt
        ((Real.exp (-β * (1 - y₁)) - Real.exp (-β)) /
          ((1 - Real.exp (-β * (1 - y₁))) * s₁ ^ 2 * s₂ ^ 2))
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (s₁ ^ 2)⁻¹
        else if i = 1 ∧ j = 1 then (s₂ ^ 2)⁻¹
        else off
    M.det < 0 := by
  intro β y₁ off M
  have hdet : M.det = (s₁ ^ 2)⁻¹ * (s₂ ^ 2)⁻¹ - off ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [M, sq]
  rw [hdet]
  have h1 : Real.exp (-(1 / 4 : ℝ)) = Real.exp (-β * (1 - y₁)) := by
    norm_num [β, y₁]
  have hpos_den : 0 < 1 - Real.exp (-β * (1 - y₁)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    norm_num [β, y₁]
  have hpos_num : 0 < Real.exp (-β * (1 - y₁)) - Real.exp (-β) := by
    rw [sub_pos, Real.exp_lt_exp]
    norm_num [β, y₁]
  have hrad_nonneg : 0 ≤ (Real.exp (-β * (1 - y₁)) - Real.exp (-β)) /
      ((1 - Real.exp (-β * (1 - y₁))) * s₁ ^ 2 * s₂ ^ 2) := by
    positivity
  have hoff_sq : off ^ 2 =
      (Real.exp (-β * (1 - y₁)) - Real.exp (-β)) /
        ((1 - Real.exp (-β * (1 - y₁))) * s₁ ^ 2 * s₂ ^ 2) :=
    Real.sq_sqrt hrad_nonneg
  rw [hoff_sq]
  have hexp_quarter : (3 / 4 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
    have h := Real.add_one_lt_exp (show (-(1 / 4 : ℝ)) ≠ 0 by norm_num)
    linarith
  have hexp_one : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hgt_one : 1 < (Real.exp (-β * (1 - y₁)) - Real.exp (-β)) /
      (1 - Real.exp (-β * (1 - y₁))) := by
    rw [one_lt_div hpos_den]
    rw [← h1]
    have hβ1 : -β = (-1 : ℝ) := by norm_num [β]
    rw [hβ1]
    linarith
  have hscale : 0 < (s₁ ^ 2)⁻¹ * (s₂ ^ 2)⁻¹ :=
    mul_pos (inv_pos.mpr (sq_pos_of_pos hs₁)) (inv_pos.mpr (sq_pos_of_pos hs₂))
  have hmul : (s₁ ^ 2)⁻¹ * (s₂ ^ 2)⁻¹ <
      ((Real.exp (-β * (1 - y₁)) - Real.exp (-β)) / (1 - Real.exp (-β * (1 - y₁)))) *
        ((s₁ ^ 2)⁻¹ * (s₂ ^ 2)⁻¹) :=
    lt_mul_of_one_lt_left hscale hgt_one
  have hrew : ((Real.exp (-β * (1 - y₁)) - Real.exp (-β)) / (1 - Real.exp (-β * (1 - y₁)))) *
      ((s₁ ^ 2)⁻¹ * (s₂ ^ 2)⁻¹) =
      (Real.exp (-β * (1 - y₁)) - Real.exp (-β)) /
        ((1 - Real.exp (-β * (1 - y₁))) * s₁ ^ 2 * s₂ ^ 2) := by
    field_simp [hpos_den.ne', hs₁.ne', hs₂.ne']
  linarith

/-- For every $r \ge 1$, $\beta > 0$, strictly increasing $0 < y_0 < \dots < y_{r-1} < 1$, and
$s_i > 0$, with $f(t) = (e^{-\beta} - e^{-\beta(1 - t)}) / (1 - e^{-\beta(1 - t)})$, the product
$f(y_0) \prod_{i = 0}^{r - 2} (f(y_i) - f(y_{i + 1})) \prod_{i = 0}^{r - 1} s_i^{-2}$ is strictly
negative: its first factor is negative while every remaining factor is strictly positive. -/
theorem paper_det_formula_neg {r : ℕ} (hr : 0 < r) {β : ℝ} (hβ : 0 < β)
    {y s : Fin r → ℝ} (hy0 : ∀ i, 0 < y i) (hy1 : ∀ i, y i < 1) (hy_mono : StrictMono y)
    (hs_pos : ∀ i, 0 < s i) :
    let f : ℝ → ℝ := fun t ↦
      (Real.exp (-β) - Real.exp (-β * (1 - t))) / (1 - Real.exp (-β * (1 - t)))
    f (y ⟨0, hr⟩) *
      (∏ i : Fin (r - 1), (f (y ⟨i.val, by omega⟩) - f (y ⟨i.val + 1, by omega⟩))) *
      (∏ i : Fin r, (s i ^ 2)⁻¹) < 0 := by
  intro f
  have hf_neg : f (y ⟨0, hr⟩) < 0 :=
    paper_offdiag_radicand_neg hβ (hy0 ⟨0, hr⟩) (hy1 ⟨0, hr⟩)
  have hf_anti : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 → 0 < f a - f b := by
    intro a b ha hab hb
    have hda : 0 < 1 - Real.exp (-β * (1 - a)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      nlinarith
    have hdb : 0 < 1 - Real.exp (-β * (1 - b)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      nlinarith
    have hexp_lt : Real.exp (-β * (1 - a)) < Real.exp (-β * (1 - b)) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    have h1 : 0 < 1 - Real.exp (-β) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      linarith
    have hdiff : f a - f b =
        (1 - Real.exp (-β)) * (Real.exp (-β * (1 - b)) - Real.exp (-β * (1 - a))) /
          ((1 - Real.exp (-β * (1 - a))) * (1 - Real.exp (-β * (1 - b)))) := by
      dsimp only [f]
      set ea := Real.exp (-β * (1 - a))
      set eb := Real.exp (-β * (1 - b))
      have hda' : 1 - ea ≠ 0 := hda.ne'
      have hdb' : 1 - eb ≠ 0 := hdb.ne'
      field_simp [hda', hdb']
      ring
    rw [hdiff]
    exact div_pos (mul_pos h1 (sub_pos.mpr hexp_lt)) (mul_pos hda hdb)
  have hprod1 : 0 < ∏ i : Fin (r - 1), (f (y ⟨i.val, by omega⟩) - f (y ⟨i.val + 1, by omega⟩)) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have hlt : y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩ :=
      hy_mono (show (⟨i.val, by omega⟩ : Fin r) < ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self _)
    exact hf_anti (hy0 ⟨i.val, by omega⟩) hlt (hy1 ⟨i.val + 1, by omega⟩)
  have hprod2 : 0 < ∏ i : Fin r, (s i ^ 2)⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_pos.mpr (sq_pos_of_pos (hs_pos i))
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hf_neg hprod1) hprod2

end ErrataCounterexamples

end Papers.arxiv_2409_10415
