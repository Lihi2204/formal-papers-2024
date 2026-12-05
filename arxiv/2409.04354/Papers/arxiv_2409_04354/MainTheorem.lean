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

import Papers.arxiv_2409_04354.LargeImpossibility
import Papers.arxiv_2409_04354.LargeStructure
import Papers.arxiv_2409_04354.OddDimension

/-!
# Main Theorem: Sharp Frobenius Norm Lower Bound on Nonnegative Matrix Inverses (`arXiv:2409.04354`)

Formalization under standard Lean axioms of the main theorem of Elsa Frankel and John Urschel,
*On the Frobenius Norm of the Inverse of a Non-Negative Matrix*
(`arXiv:2409.04354v1`), resolving the Harwitz--Sloane $S$-matrix conjecture
for all dimensions $n \ge 1000$, together with explicit $1000 \times 1000$ and $1001 \times 1001$
non-diagonal invertible nonnegative witnesses.

## Main declarations

* `even_strict_inv_maxNorm_lt_frobenius_norm_inv`: for even $n \ge 1000$ and any
  nonnegative nonsingular $A \in \mathbb{R}^{n \times n}$,
  $\|A^{-1}\|_F > \frac{2n}{n+1}\|A\|_{\max}^{-1}$.
* `frobenius_norm_inv_nonneg_le_and_eq_iff`: for $n \ge 1000$ and any nonnegative
  nonsingular $A \in \mathbb{R}^{n \times n}$,
  $\|A^{-1}\|_F \ge \frac{2n}{n+1}\|A\|_{\max}^{-1}$, with equality if and only if $A = c S$ for
  some $c > 0$ and combinatorial $S$-matrix $S$.
* `main_theorem_witness_fin1000`, `main_theorem_witness_fin1001`: explicit
  non-diagonal invertible nonnegative $1000 \times 1000$ and $1001 \times 1001$ joint non-vacuity
  witnesses.

## Source correspondence

* `arXiv:2409.04354v1`:
  - Section 3 (line 334): strict lower bound $\|B^{-1}\|_F > \frac{2n}{n+1}$ for normalized
    matrices when $n \ge 1000$ is even (`even_strict_inv_maxNorm_lt_frobenius_norm_inv`).
  - Section 1, Theorem 1.2 (lines 170--173) and Section 3 (line 334): main theorem
    combining the even-dimension strict lower bound with Cheng--Drnovšek's odd-dimension theorem
    (`frobenius_norm_inv_nonneg_le_and_eq_iff`).
-/

public section

namespace Papers.arxiv_2409_04354

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Even-dimension strict lower bound for `n ≥ 1000` -/

section MainTheorem

/-- For even $n \ge 1000$ and any nonnegative nonsingular $n \times n$ real matrix $A$,
$\|A^{-1}\|_F > \frac{2n}{n+1}\|A\|_{\max}^{-1}$ (source Section 3, line 334). -/
theorem even_strict_inv_maxNorm_lt_frobenius_norm_inv
    (n : ℕ) (hn : 1000 ≤ n) (hn_even : Even n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_unit : IsUnit A) :
    (2 * n : ℝ) / (n + 1) * (Matrix.maxNorm A)⁻¹ < ‖A⁻¹‖ := by
  by_contra hnot
  have hA_inv_le : ‖A⁻¹‖ ≤ (2 * n : ℝ) / (n + 1) * (Matrix.maxNorm A)⁻¹ := le_of_not_gt hnot
  have hn_pos : 0 < n := by omega
  have hAne : A ≠ 0 := by
    rintro rfl
    have h01 : (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa only [hA_unit.unit_spec, Matrix.zero_mul] using hA_unit.unit.mul_inv
    have h01e := congrFun (congrFun h01 ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
    simp at h01e
  have hm_pos : 0 < Matrix.maxNorm A := maxNorm_pos_of_ne_zero hAne
  set m : ℝ := Matrix.maxNorm A
  set B : Matrix (Fin n) (Fin n) ℝ := m⁻¹ • A
  have hmB : Matrix.maxNorm B = 1 := by
    rw [Matrix.maxNorm_smul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_cancel₀ hm_pos.ne']
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le) (hA_nn i j)
  obtain ⟨hB_unit, hB_inv⟩ := isUnit_smul_and_inv (inv_ne_zero hm_pos.ne') hA_unit
  rw [inv_inv] at hB_inv
  have hB_inv_norm : ‖B⁻¹‖ = m * ‖A⁻¹‖ := by
    rw [hB_inv, norm_smul, Real.norm_of_nonneg hm_pos.le]
  have hB_inv_le : ‖B⁻¹‖ ≤ (2 * n : ℝ) / (n + 1) := by
    rw [hB_inv_norm]
    calc
      m * ‖A⁻¹‖ ≤ m * ((2 * n : ℝ) / (n + 1) * m⁻¹) :=
        mul_le_mul_of_nonneg_left hA_inv_le hm_pos.le
      _ = (2 * n : ℝ) / (n + 1) := by
        rw [mul_comm m, mul_assoc, inv_mul_cancel₀ hm_pos.ne', mul_one]
  obtain ⟨C_hat, y, hbin, hCC, hy_norm, hhead, hlast⟩ :=
    exists_binary_submatrix_and_vec_of_even_ge_four_mul n 50 (by omega) (by omega) hn_even B
      hB_nn hB_unit hmB.le hB_inv_le
  have hcontra :
      ∃ (C_hat : Matrix (Fin 51) (Fin n) ℝ) (y : Fin n → ℝ),
        (∀ i j, C_hat i j = 0 ∨ C_hat i j = 1) ∧
        C_hat * C_hatᵀ = (⌈(n : ℝ) / 4⌉ : ℝ) • (1 : Matrix (Fin 51) (Fin 51) ℝ) +
          (⌊(n : ℝ) / 4⌋ : ℝ) • Matrix.vecMulVec (1 : Fin 51 → ℝ) 1 ∧
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (4 * ((n : ℝ) - 50))⁻¹ ∧
        (∀ j : Fin 50,
          |(C_hat *ᵥ y) j.castSucc - 1 / 4| <
            (n - 1 : ℝ) / (4 * ((n : ℝ) - 2) * n) + 5 / (4 * ((n : ℝ) - 50)) +
              1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50))) ∧
        |(C_hat *ᵥ y) (Fin.last 50)| <
          (2 * (n : ℝ) ^ 2 - 4 * n + 1) / (4 * ((n : ℝ) - 2) * (n - 1) * n) +
            5 / (4 * ((n : ℝ) - 50)) +
            1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50)) := by
    refine ⟨C_hat, y, hbin, hCC, ?_, ?_, ?_⟩ <;> simpa only [Nat.cast_ofNat]
  exact not_exists_binary_submatrix_and_vec_of_even_ge n hn hn_even hcontra

/-- For $n \ge 1000$ and any nonnegative nonsingular $n \times n$ real matrix $A$,
$\|A^{-1}\|_F \ge \frac{2n}{n+1}\|A\|_{\max}^{-1}$, with equality if and only if $A$ is a positive
scalar multiple of a combinatorial $S$-matrix
(source Theorem 1.2, lines 170--173 and line 334). -/
theorem frobenius_norm_inv_nonneg_le_and_eq_iff
    (n : ℕ) (hn : 1000 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_unit : IsUnit A) :
    (2 * n : ℝ) / (n + 1) * (Matrix.maxNorm A)⁻¹ ≤ ‖A⁻¹‖ ∧
      (‖A⁻¹‖ = (2 * n : ℝ) / (n + 1) * (Matrix.maxNorm A)⁻¹ ↔
        ∃ c : ℝ, 0 < c ∧ ∃ S : Matrix (Fin n) (Fin n) ℝ, IsSMatrix S ∧ A = c • S) := by
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hlt : (2 * n : ℝ) / (n + 1) * (Matrix.maxNorm A)⁻¹ < ‖A⁻¹‖ :=
      even_strict_inv_maxNorm_lt_frobenius_norm_inv n hn hn_even A hA_nn hA_unit
    refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', ?_⟩⟩
    rintro ⟨_, _, S, hS, _⟩
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hodd : Odd n := by simpa only [Fintype.card_fin] using hS.odd_card
    exact absurd hodd (Nat.not_odd_iff_even.mpr hn_even)
  · exact cheng_odd_inv_maxNorm_le_frobenius_norm_inv n hn_odd A hA_nn hA_unit

end MainTheorem

/-! ### Intended-domain joint non-vacuity witnesses (`n = 1000` and `n = 1001`) -/

section Witnesses

private def upperOne (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then (1 : ℝ) else 0

private lemma upperOne_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ upperOne n i j := by
  dsimp only [upperOne, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma upperOne_ne_one {n : ℕ} (hn : 2 ≤ n) : upperOne n ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  have hle : (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩ := by simp [Fin.le_def]
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simp only [upperOne, Matrix.of_apply, hle, ↓reduceIte, Matrix.one_apply_ne hne] at h01
  norm_num at h01

private lemma upperOne_maxNorm_eq_one {n : ℕ} (hn : 0 < n) :
    Matrix.maxNorm (upperOne n) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.maxNorm_le_iff zero_le_one]
    intro i j
    dsimp only [upperOne, Matrix.of_apply]
    split_ifs <;> norm_num
  · let i0 : Fin n := ⟨0, hn⟩
    calc
      (1 : ℝ) = |upperOne n i0 i0| := by simp [upperOne]
      _ ≤ Matrix.maxNorm (upperOne n) := Matrix.abs_apply_le_maxNorm (upperOne n) i0 i0

private lemma upperOne_isUnit (n : ℕ) : IsUnit (upperOne n) := by
  let R : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k : Fin n ↦
      if j = k then (1 : ℝ) else if (j : ℕ) + 1 = (k : ℕ) then (-1 : ℝ) else 0
  have hmul : upperOne n * R = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    have hsplit : ∀ j : Fin n,
        upperOne n i j * R j k =
          (if i ≤ j then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) -
            (if i ≤ j then (1 : ℝ) else 0) * (if (j : ℕ) + 1 = (k : ℕ) then (1 : ℝ) else 0) := by
      intro j
      dsimp only [upperOne, R, Matrix.of_apply]
      by_cases hjk : j = k
      · subst hjk
        simp
      · by_cases hsucc : (j : ℕ) + 1 = (k : ℕ)
        · simp [hjk, hsucc]
        · simp [hjk, hsucc]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ j : Fin n, (if i ≤ j then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) =
          if i ≤ k then (1 : ℝ) else 0 := by
      have hterm : ∀ j : Fin n,
          (if i ≤ j then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) =
            if j = k then (if i ≤ k then (1 : ℝ) else 0) else 0 := fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum1]
    by_cases hk0 : (k : ℕ) = 0
    · have hsum2 :
          ∑ j : Fin n,
            (if i ≤ j then (1 : ℝ) else 0) * (if (j : ℕ) + 1 = (k : ℕ) then (1 : ℝ) else 0) =
            0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
        simp [hne]
      rw [hsum2, sub_zero]
      by_cases hik : i = k
      · subst hik; simp
      · have hnot : ¬ (i ≤ k) := by
          intro hle
          apply hik
          exact Fin.ext (by have hle' := Fin.le_def.mp hle; omega)
        simp [hik, hnot]
    · have hk_lt := k.isLt
      let j₀ : Fin n := ⟨(k : ℕ) - 1, by omega⟩
      have hsum2 :
          ∑ j : Fin n,
            (if i ≤ j then (1 : ℝ) else 0) * (if (j : ℕ) + 1 = (k : ℕ) then (1 : ℝ) else 0) =
            if i ≤ j₀ then (1 : ℝ) else 0 := by
        have hterm : ∀ j : Fin n,
            (if i ≤ j then (1 : ℝ) else 0) * (if (j : ℕ) + 1 = (k : ℕ) then (1 : ℝ) else 0) =
              if j = j₀ then (if i ≤ j₀ then (1 : ℝ) else 0) else 0 := fun j ↦ by
          by_cases hjj₀ : j = j₀
          · rw [hjj₀]
            have hsucc : (j₀ : ℕ) + 1 = (k : ℕ) := by dsimp [j₀]; omega
            simp [hsucc]
          · have hne : (j : ℕ) + 1 ≠ (k : ℕ) := by
              intro h
              apply hjj₀
              exact Fin.ext (by dsimp [j₀]; omega)
            simp [hjj₀, hne]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum2]
      by_cases hik : i = k
      · subst hik
        have hnot : ¬ (i ≤ j₀) := by
          intro hle
          have hle' := Fin.le_def.mp hle
          dsimp [j₀] at hle'
          omega
        simp [hnot]
      · by_cases hle : i ≤ k
        · have hle' : i ≤ j₀ := by
            rw [Fin.le_def] at hle ⊢
            have hne_val : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
            dsimp [j₀]
            omega
          simp [hik, hle, hle']
        · have hnot : ¬ (i ≤ j₀) := by
            intro hle'
            apply hle
            rw [Fin.le_def] at hle' ⊢
            dsimp [j₀] at hle'
            omega
          simp [hik, hle, hnot]
  exact (Matrix.isUnit_iff_isUnit_det (upperOne n)).mpr (Matrix.isUnit_det_of_right_inverse hmul)

/-- Joint intended-domain non-vacuity and strict-inequality witness for even dimension `n = 1000`
using the non-diagonal upper-triangular all-ones matrix $(1_{i \le j})$. -/
theorem main_theorem_witness_fin1000 :
    let A : Matrix (Fin 1000) (Fin 1000) ℝ :=
      Matrix.of fun i j ↦ if i ≤ j then (1 : ℝ) else 0
    (∀ i j, 0 ≤ A i j) ∧ IsUnit A ∧ A ≠ 1 ∧ Matrix.maxNorm A = 1 ∧
      (2 * 1000 : ℝ) / (1000 + 1) * (Matrix.maxNorm A)⁻¹ < ‖A⁻¹‖ := by
  intro A
  have hA_nn : ∀ i j, 0 ≤ A i j := upperOne_nonneg 1000
  have hA_unit : IsUnit A := upperOne_isUnit 1000
  have hA_ne : A ≠ 1 := upperOne_ne_one (by omega)
  have hA_max : Matrix.maxNorm A = 1 := upperOne_maxNorm_eq_one (by omega)
  have hlt := even_strict_inv_maxNorm_lt_frobenius_norm_inv 1000 le_rfl ⟨500, rfl⟩ A hA_nn hA_unit
  exact ⟨hA_nn, hA_unit, hA_ne, hA_max, by simpa only [Nat.cast_ofNat] using hlt⟩

/-- Joint intended-domain non-vacuity witness for odd dimension `n = 1001` using the non-diagonal
upper-triangular all-ones matrix $(1_{i \le j})$. -/
theorem main_theorem_witness_fin1001 :
    let A : Matrix (Fin 1001) (Fin 1001) ℝ :=
      Matrix.of fun i j ↦ if i ≤ j then (1 : ℝ) else 0
    (∀ i j, 0 ≤ A i j) ∧ IsUnit A ∧ A ≠ 1 ∧ Matrix.maxNorm A = 1 ∧
      (2 * 1001 : ℝ) / (1001 + 1) * (Matrix.maxNorm A)⁻¹ ≤ ‖A⁻¹‖ := by
  intro A
  have hA_nn : ∀ i j, 0 ≤ A i j := upperOne_nonneg 1001
  have hA_unit : IsUnit A := upperOne_isUnit 1001
  have hA_ne : A ≠ 1 := upperOne_ne_one (by omega)
  have hA_max : Matrix.maxNorm A = 1 := upperOne_maxNorm_eq_one (by omega)
  have hle := (frobenius_norm_inv_nonneg_le_and_eq_iff 1001 (by omega) A hA_nn hA_unit).1
  exact ⟨hA_nn, hA_unit, hA_ne, hA_max, by simpa only [Nat.cast_ofNat] using hle⟩

end Witnesses

end Papers.arxiv_2409_04354
