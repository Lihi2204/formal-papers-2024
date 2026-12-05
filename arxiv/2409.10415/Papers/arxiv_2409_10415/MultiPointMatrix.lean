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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-Index Covariance Matrix and Tridiagonal Inverse

Linear-algebraic infrastructure for the multi-point local central limit theorem of Mallows
permutations (`arXiv:2409.10415v1`, Section 4.4): the Brownian-bridge / Markov minimum matrix
$\tilde C(i, j) = z_{\min(i, j)}$, its explicit symmetric tridiagonal inverse, its exact
$LDL^{\top}$ factorization and determinant formula, and its quadratic-form decomposition.

## Main declarations

- `Papers.arxiv_2409_10415.minMatrix`, `Papers.arxiv_2409_10415.minMatrixInv`:
  the symmetric matrix $(z_{\min(i, j)})_{i, j}$ and its explicit tridiagonal inverse.
- `Papers.arxiv_2409_10415.minMatrix_mul_minMatrixInv`,
  `Papers.arxiv_2409_10415.minMatrixInv_mul_minMatrix`,
  `Papers.arxiv_2409_10415.inv_minMatrix`, `Papers.arxiv_2409_10415.det_minMatrix`,
  `Papers.arxiv_2409_10415.det_minMatrix_pos`, `Papers.arxiv_2409_10415.isUnit_det_minMatrix`,
  `Papers.arxiv_2409_10415.quadForm_minMatrixInv`:
  invertibility, determinant, and quadratic-form identity for `minMatrix`.

## Source correspondence

- `arXiv:2409.10415v1`, Section 4.4, proof of `\label{th:CLT-multi}`:
  the tridiagonal inverse of $\tilde C = (z_{\min(i, j)})$ (`minMatrixInv`, `inv_minMatrix`).

## Formalization Notes

None in this module (see `MultiPointMatrixScale` for the Section 4.4 off-diagonal and
determinant errata).
-/

@[expose] public section

namespace Papers.arxiv_2409_10415

open Matrix Finset

section MinMatrix

/-- The symmetric Markov / Brownian-bridge minimum matrix $\tilde C(i, j) = z_{\min(i, j)}$. -/
def minMatrix {r : ℕ} (z : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ z (min i j)

/-- Definitional unfolding lemma for `minMatrix`. -/
theorem minMatrix_def {r : ℕ} (z : Fin r → ℝ) :
    minMatrix z = Matrix.of fun i j ↦ z (min i j) :=
  rfl

@[simp, grind =]
theorem minMatrix_apply {r : ℕ} (z : Fin r → ℝ) (i j : Fin r) :
    minMatrix z i j = z (min i j) :=
  rfl

/-- `minMatrix z` is symmetric. -/
theorem minMatrix_isSymm {r : ℕ} (z : Fin r → ℝ) : (minMatrix z).IsSymm := by
  ext i j
  simp [min_comm]

/-- Helper for the predecessor value $z_{i - 1}$ with $z_{-1} := 0$. -/
private def prevVal {r : ℕ} (z : Fin r → ℝ) (i : Fin r) : ℝ :=
  if h : i.val = 0 then 0 else z ⟨i.val - 1, by omega⟩

/-- The explicit symmetric tridiagonal inverse of `minMatrix z` for positive strictly increasing
`z`, with diagonal entries $(z_i - z_{i-1})^{-1} + (z_{i+1} - z_i)^{-1}$ (setting $z_0 = 0$ and
omitting the second term at the last index) and adjacent off-diagonal entries
$-(z_{i+1} - z_i)^{-1}$. -/
noncomputable def minMatrixInv {r : ℕ} (z : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 / (z i - (if h : i.val = 0 then 0 else z ⟨i.val - 1, by omega⟩)) +
        if h : i.val + 1 < r then 1 / (z ⟨i.val + 1, h⟩ - z i) else 0
    else if i.val + 1 = j.val then
      -(1 / (z j - z i))
    else if j.val + 1 = i.val then
      -(1 / (z i - z j))
    else
      0

/-- Definitional unfolding lemma for `minMatrixInv`. -/
theorem minMatrixInv_def {r : ℕ} (z : Fin r → ℝ) :
    minMatrixInv z = Matrix.of fun i j ↦
      if i = j then
        1 / (z i - (if h : i.val = 0 then 0 else z ⟨i.val - 1, by omega⟩)) +
          if h : i.val + 1 < r then 1 / (z ⟨i.val + 1, h⟩ - z i) else 0
      else if i.val + 1 = j.val then
        -(1 / (z j - z i))
      else if j.val + 1 = i.val then
        -(1 / (z i - z j))
      else
        0 :=
  rfl

@[simp]
theorem minMatrixInv_diag {r : ℕ} (z : Fin r → ℝ) (i : Fin r) :
    minMatrixInv z i i =
      1 / (z i - (if h : i.val = 0 then 0 else z ⟨i.val - 1, by omega⟩)) +
        if h : i.val + 1 < r then 1 / (z ⟨i.val + 1, h⟩ - z i) else 0 := by
  simp [minMatrixInv]

theorem minMatrixInv_apply_succ_right {r : ℕ} (z : Fin r → ℝ) {i j : Fin r}
    (h : i.val + 1 = j.val) :
    minMatrixInv z i j = -(1 / (z j - z i)) := by
  have hne : i ≠ j := by
    intro heq
    subst heq
    omega
  simp [minMatrixInv, hne, h]

theorem minMatrixInv_apply_succ_left {r : ℕ} (z : Fin r → ℝ) {i j : Fin r}
    (h : j.val + 1 = i.val) :
    minMatrixInv z i j = -(1 / (z i - z j)) := by
  have hne : i ≠ j := by
    intro heq
    subst heq
    omega
  have hne' : i.val + 1 ≠ j.val := by omega
  simp [minMatrixInv, hne, hne', h]

theorem minMatrixInv_apply_of_dist_gt_one {r : ℕ} (z : Fin r → ℝ) {i j : Fin r}
    (h0 : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    minMatrixInv z i j = 0 := by
  simp [minMatrixInv, h0, h1, h2]

/-- `minMatrixInv z` is symmetric. -/
theorem minMatrixInv_isSymm {r : ℕ} (z : Fin r → ℝ) : (minMatrixInv z).IsSymm := by
  ext i j
  simp only [transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases h1 : i.val + 1 = j.val
    · rw [minMatrixInv_apply_succ_right z h1, minMatrixInv_apply_succ_left z h1]
    · by_cases h2 : j.val + 1 = i.val
      · rw [minMatrixInv_apply_succ_left z h2, minMatrixInv_apply_succ_right z h2]
      · rw [minMatrixInv_apply_of_dist_gt_one z hij h1 h2,
          minMatrixInv_apply_of_dist_gt_one z (Ne.symm hij) h2 h1]

/-! ### $LDL^{\top}$ factorization helpers -/

/-- Unit lower-triangular all-ones matrix $L_{i, j} = \mathbf{1}_{j \le i}$. -/
private def lowerOnes (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Bidiagonal first-difference matrix $(B v)_i = v_i - v_{i - 1}$ (with $v_{-1} = 0$). -/
private def diffMat (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if j.val + 1 = i.val then -1 else 0

/-- Increment vector $d_i = z_i - z_{i - 1}$ with $z_{-1} = 0$. -/
private def diffVec {r : ℕ} (z : Fin r → ℝ) (i : Fin r) : ℝ :=
  z i - prevVal z i

private lemma diffVec_pos {r : ℕ} {z : Fin r → ℝ} (hz_pos : ∀ i, 0 < z i)
    (hz_mono : StrictMono z) (i : Fin r) : 0 < diffVec z i := by
  unfold diffVec prevVal
  split_ifs with h
  · simpa using hz_pos i
  · apply sub_pos.mpr
    apply hz_mono
    change i.val - 1 < i.val
    omega

private lemma sum_diffVec_le {r : ℕ} (z : Fin r → ℝ) (m : Fin r) :
    ∑ k : Fin r, (if k ≤ m then diffVec z k else 0) = z m := by
  obtain ⟨m_val, hm⟩ := m
  induction m_val with
  | zero =>
    have hEq : (∑ k : Fin r, if k ≤ (⟨0, hm⟩ : Fin r) then diffVec z k else 0) =
        diffVec z ⟨0, hm⟩ := by
      refine Finset.sum_eq_single (⟨0, hm⟩ : Fin r) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro b _ hne
      have hnot : ¬ b ≤ (⟨0, hm⟩ : Fin r) := by
        intro hle
        exact hne (Fin.ext (Nat.le_zero.mp hle))
      simp [hnot]
    rw [hEq]
    simp [diffVec, prevVal]
  | succ n ih =>
    have hn : n < r := by omega
    have hsplit : ∀ k : Fin r,
        (if k ≤ (⟨n + 1, hm⟩ : Fin r) then diffVec z k else 0) =
          (if k ≤ (⟨n, hn⟩ : Fin r) then diffVec z k else 0) +
          (if k = (⟨n + 1, hm⟩ : Fin r) then diffVec z k else 0) := by
      intro k
      by_cases hkn : k ≤ (⟨n, hn⟩ : Fin r)
      · have hle : k ≤ (⟨n + 1, hm⟩ : Fin r) :=
          le_trans hkn (show (⟨n, hn⟩ : Fin r) ≤ ⟨n + 1, hm⟩ from Nat.le_succ n)
        have hne : k ≠ ⟨n + 1, hm⟩ := by
          intro heq
          have h1 : k.val ≤ n := hkn
          have h2 : k.val = n + 1 := congrArg Fin.val heq
          exact absurd h1 (by rw [h2]; exact Nat.not_succ_le_self n)
        simp [hkn, hle, hne]
      · by_cases hke : k = ⟨n + 1, hm⟩
        · subst hke
          simp [hkn]
        · have hnot : ¬ k ≤ (⟨n + 1, hm⟩ : Fin r) := by
            intro hle
            have h1 : k.val ≤ n + 1 := hle
            have h2 : ¬ k.val ≤ n := hkn
            exact hke (Fin.ext (Nat.le_antisymm h1 (Nat.lt_of_not_le h2)))
          simp [hkn, hke, hnot]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih hn, Finset.sum_ite_eq']
    simp [diffVec, prevVal]

private lemma lowerOnes_mul_diagonal_mul_transpose {r : ℕ} (z : Fin r → ℝ) :
    lowerOnes r * Matrix.diagonal (diffVec z) * (lowerOnes r)ᵀ = minMatrix z := by
  ext i j
  simp only [Matrix.mul_apply]
  simp only [diagonal_apply, transpose_apply, lowerOnes, of_apply, minMatrix_apply]
  have hterm : ∀ k : Fin r,
      (∑ x : Fin r, (if x ≤ i then (1 : ℝ) else 0) * if x = k then diffVec z x else 0) *
          (if k ≤ j then 1 else 0) =
        if k ≤ min i j then diffVec z k else 0 := by
    intro k
    have hinner :
        (∑ x : Fin r, (if x ≤ i then (1 : ℝ) else 0) * if x = k then diffVec z x else 0) =
          if k ≤ i then diffVec z k else 0 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        simp [hbk]
      · simp
    rw [hinner]
    by_cases hki : k ≤ i <;> by_cases hkj : k ≤ j <;> simp [hki, hkj]
  simp_rw [hterm]
  exact sum_diffVec_le z (min i j)

private lemma diffMat_mul_lowerOnes (r : ℕ) : diffMat r * lowerOnes r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [diffMat, lowerOnes, of_apply]
  by_cases hi0 : i.val = 0
  · have hsum : (∑ k : Fin r,
        (if i = k then (1 : ℝ) else if k.val + 1 = i.val then -1 else 0) *
          if j ≤ k then 1 else 0) = if j ≤ i then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : i ≠ k := Ne.symm hki
        have hne2 : k.val + 1 ≠ i.val := by omega
        simp [hne, hne2]
      · simp
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp
    · have hnot : ¬ j ≤ i := by
        intro hle
        exact hij (Fin.ext (by
          have : j.val ≤ i.val := hle
          omega))
      simp [hij, hnot]
  · let iPrev : Fin r := ⟨i.val - 1, by omega⟩
    have hiPrev_ne : iPrev ≠ i := by
      intro h
      have := congrArg Fin.val h
      dsimp [iPrev] at this
      omega
    have hsum : (∑ k : Fin r,
        (if i = k then (1 : ℝ) else if k.val + 1 = i.val then -1 else 0) *
          if j ≤ k then 1 else 0) =
        (if j ≤ i then (1 : ℝ) else 0) - (if j ≤ iPrev then 1 else 0) := by
      have hpair : (∑ k ∈ ({i, iPrev} : Finset (Fin r)),
          (if i = k then (1 : ℝ) else if k.val + 1 = i.val then -1 else 0) *
            if j ≤ k then 1 else 0) =
          (if j ≤ i then (1 : ℝ) else 0) - (if j ≤ iPrev then 1 else 0) := by
        rw [Finset.sum_pair hiPrev_ne.symm]
        have h1 : iPrev.val + 1 = i.val := by
          dsimp [iPrev]
          omega
        simp [hiPrev_ne.symm, h1]
        split_ifs <;> ring
      rw [← hpair]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne1 : i ≠ k := Ne.symm hk.1
      have hne2 : k.val + 1 ≠ i.val := by
        intro heq
        apply hk.2
        exact Fin.ext (by dsimp [iPrev]; omega)
      simp [hne1, hne2]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ i ≤ iPrev := by
        intro hle
        have : i.val ≤ i.val - 1 := hle
        omega
      simp [hnot]
    · by_cases hji : j ≤ i
      · have hjiPrev : j ≤ iPrev := by
          change j.val ≤ i.val - 1
          have h1 : j.val ≤ i.val := hji
          have h2 : j.val ≠ i.val := fun heq ↦ hij (Fin.ext heq.symm)
          omega
        simp [hij, hji, hjiPrev]
      · have hnot : ¬ j ≤ iPrev := by
          intro hle
          exact hji (le_trans hle (show iPrev ≤ i from Nat.sub_le _ _))
        simp [hij, hji, hnot]

private lemma lowerOnes_mul_diffMat (r : ℕ) : lowerOnes r * diffMat r = 1 :=
  _root_.mul_eq_one_comm.mp (diffMat_mul_lowerOnes r)

private lemma diffMat_transpose_mul_diagonal_mul_diffMat {r : ℕ} (z : Fin r → ℝ) :
    (diffMat r)ᵀ * Matrix.diagonal (fun k ↦ (diffVec z k)⁻¹) * diffMat r = minMatrixInv z := by
  ext i j
  simp only [Matrix.mul_apply]
  simp only [diagonal_apply, transpose_apply, diffMat, of_apply]
  have hinner : ∀ k : Fin r,
      (∑ x : Fin r, (if x = i then (1 : ℝ) else if i.val + 1 = x.val then -1 else 0) *
          if x = k then (diffVec z x)⁻¹ else 0) =
        (if k = i then (1 : ℝ) else if i.val + 1 = k.val then -1 else 0) * (diffVec z k)⁻¹ := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk]
    · simp
  simp_rw [hinner]
  by_cases hij : i = j
  · subst hij
    rw [minMatrixInv_diag]
    by_cases hi1 : i.val + 1 < r
    · let iNext : Fin r := ⟨i.val + 1, hi1⟩
      have hiNext_ne : iNext ≠ i := by
        intro h
        have := congrArg Fin.val h
        dsimp [iNext] at this
        omega
      have hpair : ∑ k ∈ ({i, iNext} : Finset (Fin r)),
          (if k = i then (1 : ℝ) else if i.val + 1 = k.val then -1 else 0) *
            (diffVec z k)⁻¹ *
            (if k = i then 1 else if i.val + 1 = k.val then -1 else 0) =
          1 / (z i - (if h : i.val = 0 then 0 else z ⟨i.val - 1, by omega⟩)) +
            1 / (z ⟨i.val + 1, hi1⟩ - z i) := by
        rw [Finset.sum_pair hiNext_ne.symm]
        have h1 : i.val + 1 = iNext.val := rfl
        have hdiffNext : diffVec z iNext = z ⟨i.val + 1, hi1⟩ - z i := by
          simp [diffVec, prevVal, iNext]
        simp only [↓reduceIte, hiNext_ne, h1, hdiffNext, one_mul, mul_one, neg_mul, mul_neg,
          neg_neg, one_div]
        rfl
      simp only [hi1, ↓reduceDIte]
      rw [← hpair]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne2 : i.val + 1 ≠ k.val := fun heq ↦ hk.2 (Fin.ext heq.symm)
      simp [hk.1, hne2]
    · simp only [hi1, ↓reduceDIte, add_zero]
      rw [Finset.sum_eq_single i]
      · simp [diffVec, prevVal]
      · intro k _ hki
        have hne2 : i.val + 1 ≠ k.val := by omega
        simp [hki, hne2]
      · simp
  · by_cases h1 : i.val + 1 = j.val
    · rw [minMatrixInv_apply_succ_right z h1]
      rw [Finset.sum_eq_single j]
      · have hji : j ≠ i := Ne.symm hij
        have hdiffj : diffVec z j = z j - z i := by
          have hj0 : j.val ≠ 0 := by omega
          have hprev : (⟨j.val - 1, by omega⟩ : Fin r) = i :=
            Fin.ext (Nat.sub_eq_of_eq_add h1.symm)
          simp [diffVec, prevVal, hj0, hprev]
        simp [hji, h1, hdiffj]
      · intro k _ hkj
        by_cases hki : k = i
        · subst hki
          have hne : j.val + 1 ≠ k.val := by omega
          simp [hij, hne]
        · have hne : i.val + 1 ≠ k.val := fun heq ↦ hkj (Fin.ext (by omega))
          simp [hki, hne]
      · simp
    · by_cases h2 : j.val + 1 = i.val
      · rw [minMatrixInv_apply_succ_left z h2]
        rw [Finset.sum_eq_single i]
        · have hdiffi : diffVec z i = z i - z j := by
            have hi0 : i.val ≠ 0 := by omega
            have hprev : (⟨i.val - 1, by omega⟩ : Fin r) = j :=
              Fin.ext (Nat.sub_eq_of_eq_add h2.symm)
            simp [diffVec, prevVal, hi0, hprev]
          simp [hij, h2, hdiffi]
        · intro k _ hki
          by_cases hkj : k = j
          · subst hkj
            simp [hki, h1]
          · have hne : j.val + 1 ≠ k.val := fun heq ↦ hki (Fin.ext (by omega))
            simp [hkj, hne]
        · simp
      · rw [minMatrixInv_apply_of_dist_gt_one z hij h1 h2]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp [hij, h2]
        · by_cases hki1 : i.val + 1 = k.val
          · have hkj : k ≠ j := fun heq ↦ h1 (by rw [← heq]; exact hki1)
            have hkj1 : j.val + 1 ≠ k.val := by
              intro heq
              exact hij (Fin.ext (by omega))
            simp [hkj, hkj1]
          · simp [hki, hki1]

private lemma lowerOnes_isLowerTriangular (r : ℕ) : (lowerOnes r).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  have hnot : ¬ j ≤ i := not_le.mpr hij'
  simp [lowerOnes, hnot]

private lemma det_lowerOnes (r : ℕ) : (lowerOnes r).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (lowerOnes_isLowerTriangular r)]
  simp [lowerOnes]

/-- Right-inverse identity `minMatrix z * minMatrixInv z = 1` for positive strictly increasing
`z`. -/
theorem minMatrix_mul_minMatrixInv {r : ℕ} {z : Fin r → ℝ}
    (hz_pos : ∀ i, 0 < z i) (hz_mono : StrictMono z) :
    minMatrix z * minMatrixInv z = 1 := by
  rw [← lowerOnes_mul_diagonal_mul_transpose z,
    ← diffMat_transpose_mul_diagonal_mul_diffMat z]
  have hLT : (lowerOnes r)ᵀ * (diffMat r)ᵀ = 1 := by
    rw [← transpose_mul, diffMat_mul_lowerOnes, transpose_one]
  have hD : Matrix.diagonal (diffVec z) * Matrix.diagonal (fun k ↦ (diffVec z k)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd : diffVec z i ≠ 0 := ne_of_gt (diffVec_pos hz_pos hz_mono i)
      simp [hd]
    · simp [hij]
  calc
    lowerOnes r * Matrix.diagonal (diffVec z) * (lowerOnes r)ᵀ *
        ((diffMat r)ᵀ * Matrix.diagonal (fun k ↦ (diffVec z k)⁻¹) * diffMat r)
      = lowerOnes r * (Matrix.diagonal (diffVec z) * ((lowerOnes r)ᵀ * (diffMat r)ᵀ) *
          Matrix.diagonal (fun k ↦ (diffVec z k)⁻¹)) * diffMat r := by
        simp only [Matrix.mul_assoc]
    _ = lowerOnes r * diffMat r := by
        rw [hLT, Matrix.mul_one, hD, Matrix.mul_one]
    _ = 1 := lowerOnes_mul_diffMat r

/-- Left-inverse identity `minMatrixInv z * minMatrix z = 1` for positive strictly increasing
`z`. -/
theorem minMatrixInv_mul_minMatrix {r : ℕ} {z : Fin r → ℝ}
    (hz_pos : ∀ i, 0 < z i) (hz_mono : StrictMono z) :
    minMatrixInv z * minMatrix z = 1 :=
  _root_.mul_eq_one_comm.mp (minMatrix_mul_minMatrixInv hz_pos hz_mono)

/-- Exact determinant of `minMatrix z` for `r = 0`. -/
theorem det_minMatrix_zero (z : Fin 0 → ℝ) : (minMatrix z).det = 1 :=
  Matrix.det_isEmpty

/-- Exact determinant of `minMatrix z` for `r ≥ 1`:
$\det \tilde C = z_0 \prod_{i = 0}^{r - 2} (z_{i + 1} - z_i)$. -/
theorem det_minMatrix {r : ℕ} (hr : 0 < r) (z : Fin r → ℝ) :
    (minMatrix z).det =
      z ⟨0, hr⟩ * ∏ i : Fin (r - 1), (z ⟨i.val + 1, by omega⟩ - z ⟨i.val, by omega⟩) := by
  rw [← lowerOnes_mul_diagonal_mul_transpose z, det_mul, det_mul, det_transpose,
    det_lowerOnes, det_diagonal, one_mul, mul_one]
  cases r with
  | zero => exact absurd hr (Nat.lt_irrefl 0)
  | succ m =>
    rw [Fin.prod_univ_succ]
    congr 1
    simp [diffVec, prevVal]

/-- The determinant of `minMatrix z` is strictly positive for positive strictly increasing `z`. -/
theorem det_minMatrix_pos {r : ℕ} {z : Fin r → ℝ}
    (hz_pos : ∀ i, 0 < z i) (hz_mono : StrictMono z) :
    0 < (minMatrix z).det := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [det_minMatrix_zero]
    norm_num
  · rw [det_minMatrix hr]
    refine mul_pos (hz_pos ⟨0, hr⟩) (Finset.prod_pos fun i _ ↦ sub_pos.mpr ?_)
    exact hz_mono (show (⟨i.val, by omega⟩ : Fin r) < ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self _)

/-- `minMatrix z` has unit determinant for positive strictly increasing `z`. -/
theorem isUnit_det_minMatrix {r : ℕ} {z : Fin r → ℝ}
    (hz_pos : ∀ i, 0 < z i) (hz_mono : StrictMono z) :
    IsUnit (minMatrix z).det :=
  (ne_of_gt (det_minMatrix_pos hz_pos hz_mono)).isUnit

/-- The matrix inverse of `minMatrix z` equals `minMatrixInv z`. -/
theorem inv_minMatrix {r : ℕ} {z : Fin r → ℝ}
    (hz_pos : ∀ i, 0 < z i) (hz_mono : StrictMono z) :
    (minMatrix z)⁻¹ = minMatrixInv z :=
  Matrix.inv_eq_right_inv (minMatrix_mul_minMatrixInv hz_pos hz_mono)

private lemma diffMat_mulVec_apply {r : ℕ} (v : Fin r → ℝ) (i : Fin r) :
    (diffMat r).mulVec v i = v i - prevVal v i := by
  simp only [mulVec, dotProduct, diffMat, of_apply, prevVal]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : i ≠ k := Ne.symm hki
      simp [hne]
    · simp
  · simp only [hi0, ↓reduceDIte]
    let iPrev : Fin r := ⟨i.val - 1, by omega⟩
    have hiPrev_ne : iPrev ≠ i := by
      intro h
      have := congrArg Fin.val h
      dsimp [iPrev] at this
      omega
    have hpair : ∑ k ∈ ({i, iPrev} : Finset (Fin r)),
        (if i = k then (1 : ℝ) else if k.val + 1 = i.val then -1 else 0) * v k =
        v i - v iPrev := by
      rw [Finset.sum_pair hiPrev_ne.symm]
      have h1 : iPrev.val + 1 = i.val := by dsimp [iPrev]; omega
      simp [hiPrev_ne.symm, h1]
      ring
    rw [← hpair]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne1 : i ≠ k := Ne.symm hk.1
    have hne2 : k.val + 1 ≠ i.val := fun heq ↦ hk.2 (Fin.ext (by dsimp [iPrev]; omega))
    simp [hne1, hne2]

/-- Quadratic-form decomposition for `(minMatrix z)⁻¹`:
$$v^{\top} \tilde C^{-1} v = \frac{v_0^2}{z_0} + \sum_{i = 0}^{r - 2}
\frac{(v_{i + 1} - v_i)^2}{z_{i + 1} - z_i}.$$ -/
theorem quadForm_minMatrixInv {r : ℕ} (hr : 0 < r) {z : Fin r → ℝ}
    (hz_pos : ∀ i, 0 < z i) (hz_mono : StrictMono z) (v : Fin r → ℝ) :
    v ⬝ᵥ (minMatrix z)⁻¹.mulVec v =
      (v ⟨0, hr⟩) ^ 2 / z ⟨0, hr⟩ +
        ∑ i : Fin (r - 1),
          (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 /
            (z ⟨i.val + 1, by omega⟩ - z ⟨i.val, by omega⟩) := by
  rw [inv_minMatrix hz_pos hz_mono, ← diffMat_transpose_mul_diagonal_mul_diffMat z]
  have hquad : v ⬝ᵥ ((diffMat r)ᵀ * Matrix.diagonal (fun k ↦ (diffVec z k)⁻¹) *
        diffMat r).mulVec v =
      ∑ k : Fin r, ((diffMat r).mulVec v k) ^ 2 / diffVec z k := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hquad]
  cases r with
  | zero => exact absurd hr (Nat.lt_irrefl 0)
  | succ m =>
    rw [Fin.sum_univ_succ]
    congr 1
    · simp [diffMat_mulVec_apply, diffVec, prevVal]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [diffMat_mulVec_apply, diffVec, prevVal, Fin.succ]

end MinMatrix

end Papers.arxiv_2409_10415
