module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, John Urschel, "On the
   Frobenius norm of the inverse of a non-negative matrix", arXiv:2409.04354 (v1),
   https://arxiv.org/abs/2409.04354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_04354.Basic

import Mathlib.Tactic.Positivity

/-!
# Cheng–Drnovšek's Odd-Dimension Theorem (`arXiv:2409.04354`)

Formalization under standard Lean axioms of Cheng–Drnovšek's sharp lower bound on $\|A^{-1}\|_F$
for nonnegative nonsingular $n \times n$ real matrices when $n$ is odd, together with equality
characterization via combinatorial $S$-matrices and a concrete $3 \times 3$ equality witness,
following Section 2 of
Elsa Frankel and John Urschel, *On the Frobenius Norm of the Inverse of a Non-Negative Matrix*
(`arXiv:2409.04354v1`).

## Main declarations

* `cheng_odd_inv_maxNorm_le_frobenius_norm_inv`: for odd $n$ and nonnegative nonsingular
  $A \in \mathbb{R}^{n \times n}$, $\|A^{-1}\|_F \ge \frac{2n}{n+1}\|A\|_{\max}^{-1}$, with
  equality if and only if $A = c S$ for some $c > 0$ and combinatorial $S$-matrix $S$.
* `cheng_odd_equality_witness_fin3`: explicit $3 \times 3$ equality witness
  $A = 2 S_3$ constructed from `isSMatrix_complement_fin3`.

## Source correspondence

* `arXiv:2409.04354v1`:
  - Section 1 & Section 2 (lines 175, 193--194): Cheng–Drnovšek odd-dimensional theorem via
    block-matrix Cauchy--Schwarz (`cheng_odd_inv_maxNorm_le_frobenius_norm_inv`), and a
    concrete $3 \times 3$ equality witness (`cheng_odd_equality_witness_fin3`).
-/

public section

namespace Papers.arxiv_2409_04354

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Block-matrix Frobenius helpers and Drnovšek's odd-dimension kernel -/

section Helpers

private noncomputable def chengK (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
    (2 / (n + 1 : ℝ)) • Matrix.vecMulVec (1 : Fin n → ℝ) 1

private lemma chengK_transpose (n : ℕ) : (chengK n)ᵀ = chengK n := by
  rw [chengK, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec]

private lemma chengK_trace (n : ℕ) :
    (chengK n).trace = 2 * (n : ℝ) - 2 * (n : ℝ) / (n + 1) := by
  rw [chengK, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_smul, Matrix.trace_vecMulVec, _root_.one_dotProduct_one, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma chengK_mul_self (n : ℕ) :
    chengK n * chengK n = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) • Matrix.vecMulVec (1 : Fin n → ℝ) 1 := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec (1 : Fin n → ℝ) 1
  have hJJ : J * J = (n : ℝ) • J := by
    rw [Matrix.vecMulVec_mul_vecMulVec, _root_.one_dotProduct_one, Fintype.card_fin,
      Matrix.vecMulVec_smul]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  calc
    chengK n * chengK n
      = ((2 : ℝ) • 1 - (2 / (n + 1 : ℝ)) • J) * ((2 : ℝ) • 1 - (2 / (n + 1 : ℝ)) • J) := rfl
    _ = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (-(4 / (n + 1 : ℝ)) - 4 / (n + 1 : ℝ) +
            (2 / (n + 1 : ℝ)) * (2 / (n + 1 : ℝ)) * (n : ℝ)) • J := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, hJJ, smul_smul]
        module
    _ = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) • J := by
        have hcoeff : -(4 / (n + 1 : ℝ)) - 4 / (n + 1 : ℝ) +
            (2 / (n + 1 : ℝ)) * (2 / (n + 1 : ℝ)) * (n : ℝ) =
            -(4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) := by
          field_simp
          ring
        rw [hcoeff, neg_smul, sub_eq_add_neg]

private lemma leftHalfOnePlusJ_mul_chengK (n : ℕ) :
    ((1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec (1 : Fin n → ℝ) 1)) *
      chengK n = 1 := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec (1 : Fin n → ℝ) 1
  have hJJ : J * J = (n : ℝ) • J := by
    rw [Matrix.vecMulVec_mul_vecMulVec, _root_.one_dotProduct_one, Fintype.card_fin,
      Matrix.vecMulVec_smul]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hprod : (1 + J) * chengK n = (2 : ℝ) • 1 := by
    calc
      (1 + J) * chengK n
        = (1 + J) * ((2 : ℝ) • 1 - (2 / (n + 1 : ℝ)) • J) := rfl
      _ = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (2 - 2 / (n + 1 : ℝ) - (2 / (n + 1 : ℝ)) * (n : ℝ)) • J := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_smul, hJJ]
          module
      _ = (2 : ℝ) • 1 := by
          have hcoeff : 2 - 2 / (n + 1 : ℝ) - (2 / (n + 1 : ℝ)) * (n : ℝ) = 0 := by
            field_simp
            ring
          rw [hcoeff, zero_smul, add_zero]
  rw [Matrix.smul_mul, hprod, smul_smul]
  norm_num

private lemma frobenius_real_inner_fromBlocks
    {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (A₁ : Matrix ι₁ κ₁ ℝ) (B₁ : Matrix ι₁ κ₂ ℝ) (C₁ : Matrix ι₂ κ₁ ℝ) (D₁ : Matrix ι₂ κ₂ ℝ)
    (A₂ : Matrix ι₁ κ₁ ℝ) (B₂ : Matrix ι₁ κ₂ ℝ) (C₂ : Matrix ι₂ κ₁ ℝ) (D₂ : Matrix ι₂ κ₂ ℝ) :
    ⟪Matrix.fromBlocks A₁ B₁ C₁ D₁, Matrix.fromBlocks A₂ B₂ C₂ D₂⟫_ℝ =
      ⟪A₁, A₂⟫_ℝ + ⟪B₁, B₂⟫_ℝ + ⟪C₁, C₂⟫_ℝ + ⟪D₁, D₂⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring

private lemma frobenius_norm_sq_fromBlocks
    {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₁ κ₂ ℝ) (C : Matrix ι₂ κ₁ ℝ) (D : Matrix ι₂ κ₂ ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, frobenius_real_inner_fromBlocks]

private lemma ones_norm_sq_unit_fin (n : ℕ) :
    ‖(Matrix.of fun (_ : Unit) (_ : Fin n) ↦ (1 : ℝ))‖ ^ 2 = (n : ℝ) := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp

private lemma ones_norm_sq_fin_unit (n : ℕ) :
    ‖(Matrix.of fun (_ : Fin n) (_ : Unit) ↦ (1 : ℝ))‖ ^ 2 = (n : ℝ) := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp

private lemma one_norm_sq_unit :
    ‖(1 : Matrix Unit Unit ℝ)‖ ^ 2 = 1 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp

private lemma cheng_inner_F_G {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) :
    let F := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
      (Matrix.of fun _ _ ↦ 1) (-(((n + 1 : ℝ) / 2) • B⁻¹))
    let G := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
      (Matrix.of fun _ _ ↦ 1) (-(chengK n * Bᵀ))
    ⟪F, G⟫_ℝ = (n + 1 : ℝ) ^ 2 := by
  intro F G
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have htrace_block : ⟪-(((n + 1 : ℝ) / 2) • B⁻¹), -(chengK n * Bᵀ)⟫_ℝ = (n : ℝ) ^ 2 := by
    rw [inner_neg_neg, frobenius_inner_smul_left, conj_trivial, real_inner_comm]
    have hinner : ⟪chengK n * Bᵀ, B⁻¹⟫_ℝ = (chengK n).trace := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose, chengK_transpose, Matrix.mul_assoc,
        Matrix.trace_mul_comm B, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one]
    rw [hinner, chengK_trace]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [frobenius_real_inner_fromBlocks, real_inner_self_eq_norm_sq, one_norm_sq_unit,
    real_inner_self_eq_norm_sq, ones_norm_sq_unit_fin, real_inner_self_eq_norm_sq,
    ones_norm_sq_fin_unit, htrace_block]
  ring

private lemma cheng_norm_sq_F {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    let F := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
      (Matrix.of fun _ _ ↦ 1) (-(((n + 1 : ℝ) / 2) • B⁻¹))
    ‖F‖ ^ 2 = 1 + 2 * (n : ℝ) + ((n + 1 : ℝ) / 2) ^ 2 * ‖B⁻¹‖ ^ 2 := by
  intro F
  rw [frobenius_norm_sq_fromBlocks, one_norm_sq_unit, ones_norm_sq_unit_fin,
    ones_norm_sq_fin_unit, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) / 2), mul_pow]
  ring

private lemma cheng_norm_sq_G {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    let G := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
      (Matrix.of fun _ _ ↦ 1) (-(chengK n * Bᵀ))
    ‖G‖ ^ 2 = 1 + 2 * (n : ℝ) + ∑ i : Fin n,
      (4 * (∑ j, B i j ^ 2) - (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2) := by
  intro G
  have hKB : ‖-(chengK n * Bᵀ)‖ ^ 2 = ∑ i : Fin n,
      (4 * (∑ j, B i j ^ 2) - (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2) := by
    rw [norm_neg, ← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, chengK_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (chengK n),
      chengK_mul_self]
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec (1 : Fin n → ℝ) 1
    have hsplit : B * (((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) • J) * Bᵀ) =
        (4 : ℝ) • (B * Bᵀ) - (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) • (B * J * Bᵀ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_assoc]
    rw [hsplit, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hBBt : (B * Bᵀ).trace = ∑ i : Fin n, ∑ j : Fin n, B i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    have hBJBt : (B * J * Bᵀ).trace = ∑ i : Fin n, (∑ j : Fin n, B i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, J,
        Matrix.vecMulVec_apply, Pi.one_apply, mul_one, ← Finset.mul_sum, sq]
    rw [hBBt, hBJBt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [frobenius_norm_sq_fromBlocks, one_norm_sq_unit, ones_norm_sq_unit_fin,
    ones_norm_sq_fin_unit, hKB]
  ring

private lemma binary_quad_le_dim {p : ℕ} {y : Fin (2 * p + 1) → ℝ}
    (hy : ∀ j, y j = 0 ∨ y j = 1) :
    4 * (∑ j, y j ^ 2) -
      (4 * ((2 * p + 1 : ℕ) + 2 : ℝ) / ((2 * p + 1 : ℕ) + 1 : ℝ) ^ 2) * (∑ j, y j) ^ 2 ≤
        ((2 * p + 1 : ℕ) : ℝ) := by
  let n : ℕ := 2 * p + 1
  let S : ℕ := (Finset.univ.filter fun j : Fin n ↦ y j = 1).card
  have hsum : ∑ j : Fin n, y j = (S : ℝ) := by
    calc
      ∑ j : Fin n, y j = ∑ j : Fin n, (if y j = 1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by rcases hy j with h | h <;> simp [h]
      _ = (S : ℝ) := by rw [Finset.sum_boole]
  have hsum_sq : ∑ j : Fin n, y j ^ 2 = (S : ℝ) := by
    calc
      ∑ j : Fin n, y j ^ 2 = ∑ j : Fin n, y j :=
        Finset.sum_congr rfl fun j _ ↦ by rcases hy j with h | h <;> simp [h]
      _ = (S : ℝ) := hsum
  let d : ℤ := (S : ℤ) - (p + 1 : ℤ)
  have h_id : (n + 1 : ℝ) ^ 2 * ((n : ℝ) -
      (4 * (S : ℝ) - (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) * (S : ℝ) ^ 2)) =
      4 * (d : ℝ) * ((n + 2 : ℝ) * (d : ℝ) + (n + 1 : ℝ)) := by
    have hn_cast : (n : ℝ) = 2 * (p : ℝ) + 1 := by
      simp only [n]
      push_cast
      ring
    have hd_cast : (d : ℝ) = (S : ℝ) - ((p : ℝ) + 1) := by
      simp only [d, Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_one]
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    rw [hn_cast, hd_cast]
    ring
  have h_nonneg_rhs : 0 ≤ 4 * (d : ℝ) * ((n + 2 : ℝ) * (d : ℝ) + (n + 1 : ℝ)) := by
    rcases lt_trichotomy d 0 with hd | hd | hd
    · have hd_le : (d : ℝ) ≤ -1 := by exact_mod_cast (by omega : d ≤ -1)
      have hfac1 : 4 * (d : ℝ) ≤ 0 := by linarith
      have hfac2 : (n + 2 : ℝ) * (d : ℝ) + (n + 1 : ℝ) ≤ 0 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos hfac1 hfac2
    · simp [hd]
    · have hd_ge : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
      positivity
  have h_diff_nn : 0 ≤ (n : ℝ) -
      (4 * (S : ℝ) - (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) * (S : ℝ) ^ 2) := by
    have hprod_nn : 0 ≤ (n + 1 : ℝ) ^ 2 * ((n : ℝ) -
        (4 * (S : ℝ) - (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) * (S : ℝ) ^ 2)) := by
      rw [h_id]
      exact h_nonneg_rhs
    exact nonneg_of_mul_nonneg_right hprod_nn (by positivity)
  rw [hsum, hsum_sq]
  linarith

private lemma unit_box_row_quad_bound {p : ℕ} {x : Fin (2 * p + 1) → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    let n : ℕ := 2 * p + 1
    let q : (Fin n → ℝ) → ℝ := fun z ↦
      4 * (∑ j, z j ^ 2) - (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) * (∑ j, z j) ^ 2
    q x ≤ (n : ℝ) ∧ ((∃ j, x j ≠ 0 ∧ x j ≠ 1) → q x < (n : ℝ)) := by
  intro n q
  have hba : 4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2 < 4 := by
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
    rw [div_lt_iff₀ hn1]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  obtain ⟨y, hy_bin, hle, hlt⟩ := sum_sq_sub_sq_sum_le_max_binary 4
    (4 * (n + 2 : ℝ) / (n + 1 : ℝ) ^ 2) hba x hx
  have hy_dim : q y ≤ (n : ℝ) := binary_quad_le_dim hy_bin
  exact ⟨le_trans hle hy_dim, fun hnonbin ↦ lt_of_lt_of_le (hlt hnonbin) hy_dim⟩

private lemma ne_zero_of_isUnit_fin {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : A ≠ 0 := by
  rintro rfl
  have h01 : (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa only [hA.unit_spec, Matrix.zero_mul] using hA.unit.mul_inv
  have h01e := congrFun (congrFun h01 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h01e

private lemma sMatrix_of_inv_eq_chengK_mul_transpose {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_unit : IsUnit B) (hbin : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hinv_eq : ((n + 1 : ℝ) / 2) • B⁻¹ = chengK n * Bᵀ) :
    IsSMatrix B := by
  let L : Matrix (Fin n) (Fin n) ℝ :=
    (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec (1 : Fin n → ℝ) 1)
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hmul : L * (((n + 1 : ℝ) / 2) • B⁻¹) * B = L * (chengK n * Bᵀ) * B := by
    rw [hinv_eq]
  have hLHS : L * (((n + 1 : ℝ) / 2) • B⁻¹) * B =
      ((Fintype.card (Fin n) + 1 : ℝ) / 4) •
        ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec (1 : Fin n → ℝ) 1) := by
    calc
      L * (((n + 1 : ℝ) / 2) • B⁻¹) * B
        = ((n + 1 : ℝ) / 2) • (L * (B⁻¹ * B)) := by
          rw [Matrix.mul_smul L (((n + 1 : ℝ) / 2)) B⁻¹,
            Matrix.smul_mul (((n + 1 : ℝ) / 2)) (L * B⁻¹) B, Matrix.mul_assoc]
      _ = ((n + 1 : ℝ) / 2) • L := by
          rw [Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one]
      _ = ((Fintype.card (Fin n) + 1 : ℝ) / 4) •
            ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec (1 : Fin n → ℝ) 1) := by
          simp only [L, smul_smul, Fintype.card_fin]
          ring_nf
  have hRHS : L * (chengK n * Bᵀ) * B = Bᵀ * B := by
    rw [← Matrix.mul_assoc L (chengK n) Bᵀ,
      show L * chengK n = 1 from leftHalfOnePlusJ_mul_chengK n, Matrix.one_mul]
  exact ⟨hbin, by rw [← hLHS, hmul, hRHS]⟩

private lemma cheng_odd_normalized {p : ℕ} {B : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ}
    (hB_box : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (hB_unit : IsUnit B) :
    (2 * (2 * p + 1 : ℕ) : ℝ) / ((2 * p + 1 : ℕ) + 1) ≤ ‖B⁻¹‖ ∧
      (‖B⁻¹‖ = (2 * (2 * p + 1 : ℕ) : ℝ) / ((2 * p + 1 : ℕ) + 1) → IsSMatrix B) := by
  let n' : ℕ := 2 * p + 1
  let F : Matrix (Unit ⊕ Fin n') (Unit ⊕ Fin n') ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
      (Matrix.of fun _ _ ↦ 1) (-(((n' + 1 : ℝ) / 2) • B⁻¹))
  let G : Matrix (Unit ⊕ Fin n') (Unit ⊕ Fin n') ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
      (Matrix.of fun _ _ ↦ 1) (-(chengK n' * Bᵀ))
  have hinner : ⟪F, G⟫_ℝ = (n' + 1 : ℝ) ^ 2 := cheng_inner_F_G hB_unit
  have hnormF_sq : ‖F‖ ^ 2 = 1 + 2 * (n' : ℝ) + ((n' + 1 : ℝ) / 2) ^ 2 * ‖B⁻¹‖ ^ 2 :=
    cheng_norm_sq_F B
  have hnormG_sq : ‖G‖ ^ 2 = 1 + 2 * (n' : ℝ) + ∑ i : Fin n',
      (4 * (∑ j, B i j ^ 2) - (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2) :=
    cheng_norm_sq_G B
  have hrow : ∀ i : Fin n',
      (4 * (∑ j, B i j ^ 2) - (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2) ≤
        (n' : ℝ) := fun i ↦ (unit_box_row_quad_bound (hB_box i)).1
  have hG_le : ‖G‖ ^ 2 ≤ (n' + 1 : ℝ) ^ 2 := by
    rw [hnormG_sq]
    have hsum_le : ∑ i : Fin n',
        (4 * (∑ j, B i j ^ 2) - (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2) ≤
        (n' : ℝ) ^ 2 := by
      calc
        ∑ i : Fin n',
            (4 * (∑ j, B i j ^ 2) - (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2)
          ≤ ∑ _i : Fin n', (n' : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (n' : ℝ) ^ 2 := by simp [sq]
    linarith
  have hcs : (n' + 1 : ℝ) ^ 2 ≤ ‖F‖ * ‖G‖ := hinner ▸ real_inner_le_norm F G
  have hcs_sq : (n' + 1 : ℝ) ^ 4 ≤ ‖F‖ ^ 2 * ‖G‖ ^ 2 := by
    have hsq := sq_le_sq₀ (by positivity : 0 ≤ (n' + 1 : ℝ) ^ 2) (by positivity) |>.mpr hcs
    linarith [show ((n' + 1 : ℝ) ^ 2) ^ 2 = (n' + 1 : ℝ) ^ 4 by ring,
      show (‖F‖ * ‖G‖) ^ 2 = ‖F‖ ^ 2 * ‖G‖ ^ 2 by ring]
  have hF_ge : (n' + 1 : ℝ) ^ 2 ≤ ‖F‖ ^ 2 := by
    have hmul : (n' + 1 : ℝ) ^ 4 ≤ ‖F‖ ^ 2 * (n' + 1 : ℝ) ^ 2 :=
      le_trans hcs_sq (mul_le_mul_of_nonneg_left hG_le (sq_nonneg ‖F‖))
    have hpos : (0 : ℝ) < (n' + 1 : ℝ) ^ 2 := by positivity
    exact (mul_le_mul_iff_left₀ hpos).mp (by linarith)
  have hBinv_ge : (2 * n' : ℝ) / (n' + 1) ≤ ‖B⁻¹‖ := by
    have hn1_ne : (n' + 1 : ℝ) ≠ 0 := by positivity
    have hsq_diff : ((2 * n' : ℝ) / (n' + 1)) ^ 2 ≤ ‖B⁻¹‖ ^ 2 := by
      have hscale : ((n' + 1 : ℝ) / 2) ^ 2 * ((2 * n' : ℝ) / (n' + 1)) ^ 2 ≤
          ((n' + 1 : ℝ) / 2) ^ 2 * ‖B⁻¹‖ ^ 2 := by
        have hid : ((n' + 1 : ℝ) / 2) ^ 2 * ((2 * n' : ℝ) / (n' + 1)) ^ 2 = (n' : ℝ) ^ 2 := by
          field_simp
        rw [hid]
        linarith [hnormF_sq, hF_ge]
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((n' + 1 : ℝ) / 2) ^ 2)).mp hscale
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_diff
  refine ⟨by simpa [n'] using hBinv_ge, fun hB_inv_eq ↦ ?_⟩
  change ‖B⁻¹‖ = (2 * n' : ℝ) / (n' + 1) at hB_inv_eq
  have hF_sq_eq : ‖F‖ ^ 2 = (n' + 1 : ℝ) ^ 2 := by
    rw [hnormF_sq, hB_inv_eq]
    have hn1_ne : (n' + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hF_eq : ‖F‖ = (n' + 1 : ℝ) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hF_sq_eq
  have hG_ge : (n' + 1 : ℝ) ≤ ‖G‖ := by
    have hpos : (0 : ℝ) < (n' + 1 : ℝ) := by positivity
    rw [hF_eq] at hcs
    exact (mul_le_mul_iff_right₀ hpos).mp (by linarith)
  have hG_le1 : ‖G‖ ≤ (n' + 1 : ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hG_le
  have hG_eq : ‖G‖ = (n' + 1 : ℝ) := le_antisymm hG_le1 hG_ge
  have hG_sq_eq : ‖G‖ ^ 2 = (n' + 1 : ℝ) ^ 2 := by rw [hG_eq]
  have hbin : ∀ i j : Fin n', B i j = 0 ∨ B i j = 1 := by
    have hdiff_sum : ∑ i : Fin n', ((n' : ℝ) -
        (4 * (∑ j, B i j ^ 2) -
          (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2)) = 0 := by
      rw [hnormG_sq] at hG_sq_eq
      calc
        ∑ i : Fin n', ((n' : ℝ) -
            (4 * (∑ j, B i j ^ 2) -
              (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2))
          = (n' : ℝ) ^ 2 - ∑ i : Fin n', (4 * (∑ j, B i j ^ 2) -
              (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← sq]
        _ = 0 := by linarith
    have hrow_eq : ∀ i ∈ (Finset.univ : Finset (Fin n')),
        (n' : ℝ) - (4 * (∑ j, B i j ^ 2) -
          (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ j, B i j) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hrow i)).mp hdiff_sum
    intro i j
    by_contra hnot
    rw [not_or] at hnot
    have hlt : 4 * (∑ k, B i k ^ 2) -
        (4 * (n' + 2 : ℝ) / (n' + 1 : ℝ) ^ 2) * (∑ k, B i k) ^ 2 < (n' : ℝ) :=
      (unit_box_row_quad_bound (hB_box i)).2 ⟨j, hnot⟩
    have hzero := hrow_eq i (Finset.mem_univ i)
    linarith
  have hFG_sub : ‖F - G‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hF_eq, hG_eq, hinner]
    ring
  have hFG_eq : F = G := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hFG_sub))
  have hblock22 : -(((n' + 1 : ℝ) / 2) • B⁻¹) = -(chengK n' * Bᵀ) := by
    have h22 := congrArg Matrix.toBlocks₂₂ hFG_eq
    simpa only [F, G, Matrix.toBlocks_fromBlocks₂₂] using h22
  exact sMatrix_of_inv_eq_chengK_mul_transpose hB_unit hbin (neg_inj.mp hblock22)

end Helpers

/-! ### Cheng–Drnovšek's odd-dimension theorem and 3×3 witness -/

section OddDimension

/-- **Cheng–Drnovšek Odd-Dimension Theorem**: for odd `n` and any nonnegative nonsingular
`n × n` real matrix `A`, $\|A^{-1}\|_F \ge \frac{2n}{n+1}\|A\|_{\max}^{-1}$, with equality if and
only if `A` is a positive scalar multiple of a combinatorial $S$-matrix
(source lines 175 and 193--194). -/
theorem cheng_odd_inv_maxNorm_le_frobenius_norm_inv
    (n : ℕ) (hn_odd : Odd n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_unit : IsUnit A) :
    (2 * n : ℝ) / (n + 1) * (Matrix.maxNorm A)⁻¹ ≤ ‖A⁻¹‖ ∧
      (‖A⁻¹‖ = (2 * n : ℝ) / (n + 1) * (Matrix.maxNorm A)⁻¹ ↔
        ∃ c : ℝ, 0 < c ∧ ∃ S : Matrix (Fin n) (Fin n) ℝ, IsSMatrix S ∧ A = c • S) := by
  rcases hn_odd with ⟨p, rfl⟩
  have hn_pos : 0 < 2 * p + 1 := by omega
  have hne : Nonempty (Fin (2 * p + 1)) := ⟨⟨0, hn_pos⟩⟩
  have hAne : A ≠ 0 := ne_zero_of_isUnit_fin hn_pos hA_unit
  have hm_pos : 0 < Matrix.maxNorm A := maxNorm_pos_of_ne_zero hAne
  set m : ℝ := Matrix.maxNorm A
  set B : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ := m⁻¹ • A
  have hmB : Matrix.maxNorm B = 1 := by
    rw [Matrix.maxNorm_smul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_cancel₀ hm_pos.ne']
  have hB_box : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1 := fun i j ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) (hA_nn i j), ?_⟩
    exact le_trans (le_abs_self _) (hmB ▸ Matrix.abs_apply_le_maxNorm B i j)
  obtain ⟨hB_unit, hB_inv⟩ := isUnit_smul_and_inv (inv_ne_zero hm_pos.ne') hA_unit
  rw [inv_inv] at hB_inv
  have hB_inv_norm : ‖B⁻¹‖ = m * ‖A⁻¹‖ := by
    rw [hB_inv, norm_smul, Real.norm_of_nonneg hm_pos.le]
  obtain ⟨hBinv_ge, hBinv_eq_to_sMatrix⟩ := cheng_odd_normalized hB_box hB_unit
  have hineq : (2 * (2 * p + 1 : ℕ) : ℝ) / ((2 * p + 1 : ℕ) + 1) * m⁻¹ ≤ ‖A⁻¹‖ := by
    rw [hB_inv_norm] at hBinv_ge
    exact (mul_inv_le_iff₀ hm_pos).mpr (by linarith)
  refine ⟨hineq, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hB_inv_eq : ‖B⁻¹‖ = (2 * (2 * p + 1 : ℕ) : ℝ) / ((2 * p + 1 : ℕ) + 1) := by
      rw [hB_inv_norm, heq]
      field_simp [hm_pos.ne']
    refine ⟨m, hm_pos, B, hBinv_eq_to_sMatrix hB_inv_eq, ?_⟩
    simp only [B, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  · rintro ⟨c, hc, S, hS, hAeq⟩
    have hS_unit : IsUnit S := hS.isUnit
    have hS_max : Matrix.maxNorm S = 1 := hS.maxNorm_eq_one
    have hS_normInv : ‖S⁻¹‖ = (2 * (2 * p + 1 : ℕ) : ℝ) / ((2 * p + 1 : ℕ) + 1) := by
      simpa only [Fintype.card_fin] using hS.frobenius_norm_inv
    obtain ⟨_, hA_inv⟩ := isUnit_smul_and_inv hc.ne' hS_unit
    dsimp only [m]
    rw [hAeq, hA_inv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hS_normInv,
      Matrix.maxNorm_smul, abs_of_pos hc, hS_max, mul_one, mul_comm]

/-- Concrete `3 × 3` equality witness for `cheng_odd_inv_maxNorm_le_frobenius_norm_inv` using
`isSMatrix_complement_fin3` and `c = 2`. -/
theorem cheng_odd_equality_witness_fin3 :
    let S₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ℝ) else 1
    let A : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • S₃
    Odd 3 ∧ (∀ i j, 0 ≤ A i j) ∧ IsUnit A ∧ IsSMatrix S₃ ∧
      ‖A⁻¹‖ = (2 * 3 : ℝ) / (3 + 1) * (Matrix.maxNorm A)⁻¹ := by
  intro S₃ A
  have hS₃ : IsSMatrix S₃ := isSMatrix_complement_fin3
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦
    mul_nonneg (by norm_num) (hS₃.nonneg i j)
  have hA_unit : IsUnit A :=
    (isUnit_smul_and_inv (c := (2 : ℝ)) (by norm_num) hS₃.isUnit).1
  have heq : ‖A⁻¹‖ = (2 * 3 : ℝ) / (3 + 1) * (Matrix.maxNorm A)⁻¹ := by
    have h := (cheng_odd_inv_maxNorm_le_frobenius_norm_inv 3 hodd A hA_nn hA_unit).2.mpr
      ⟨2, by norm_num, S₃, hS₃, rfl⟩
    simpa only [Nat.cast_ofNat] using h
  exact ⟨hodd, hA_nn, hA_unit, hS₃, heq⟩

end OddDimension

end Papers.arxiv_2409_04354
