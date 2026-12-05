module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvadip Sana, "A scalar matching factor on
   the Birkhoff polytope characterizing permutation and uniform matrices", arXiv:2406.16284,
   https://arxiv.org/abs/2406.16284. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16284.Defs
public import Papers.arxiv_2406_16284.VectorInequalities

import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of Permutation and Uniform Matrices via Scalar Matching Factors

This module formalizes the main characterization theorems for the scalar matching factor on
bistochastic matrices (`matchingFactor`) and its normalized extension to `*`-positive matrices
(`starMatchingFactor`), together with concrete evaluations on extremal and interior matrices,
from Suvadip Sana, "A scalar matching factor on the Birkhoff polytope characterizing permutation
and uniform matrices" (`arXiv:2406.16284`).

## Main declarations

- **Bistochastic `k`-th matching factor bounds and rigidity**:
  `rowColMatchingFactor_le_one`, `rowColMatchingFactor_eq_one_iff`,
  `inv_sq_le_rowColMatchingFactor`, `rowColMatchingFactor_eq_inv_sq_iff`.
- **Birkhoff polytope matching factor characterization**:
  `inv_pow_two_mul_le_matchingFactor`, `matchingFactor_le_one`, `matchingFactor_bounds`,
  `matchingFactor_eq_one_iff`, `matchingFactor_of_isPermMatrix`, `argmax_matchingFactor_eq`,
  `isGreatest_matchingFactor`, `sSup_matchingFactor`, `matchingFactor_eq_inv_pow_two_mul_iff`,
  `matchingFactor_uniformMatrix`, `argmin_matchingFactor_eq`, `isLeast_matchingFactor`,
  `sInf_matchingFactor`.
- **`*`-positive `k`-th matching factor bounds and rigidity**:
  `starRowColMatchingFactor_eq_vecSqRatio_mul`, `starRowColMatchingFactor_le_one`,
  `starRowColMatchingFactor_eq_one_iff`, `inv_sq_le_starRowColMatchingFactor`,
  `starRowColMatchingFactor_eq_inv_sq_iff`.
- **`*`-positive matching factor characterization**:
  `inv_pow_two_mul_le_starMatchingFactor`, `starMatchingFactor_le_one`,
  `starMatchingFactor_bounds`, `starMatchingFactor_eq_one_iff`,
  `starMatchingFactor_of_isStarPermMatrix`, `argmax_starMatchingFactor_eq`,
  `isGreatest_starMatchingFactor`, `sSup_starMatchingFactor`,
  `starMatchingFactor_eq_inv_pow_two_mul_iff`, `starMatchingFactor_of_isStarUniformMatrix`,
  `argmin_starMatchingFactor_eq`, `isLeast_starMatchingFactor`, `sInf_starMatchingFactor`.
- **Concrete evaluations and strict interior bounds**:
  `matchingFactor_exPermTwo`, `matchingFactor_exUniformTwo`, `matchingFactor_exBistochasticThree`,
  `matchingFactor_exBistochasticThree_strict_bounds`, `starMatchingFactor_exStarPermTwo`,
  `starMatchingFactor_exStarUniformTwo`, `starMatchingFactor_exStarPosTwo`,
  `starMatchingFactor_exStarPosTwo_strict_bounds`.

## Source correspondence

- Suvadip Sana, "A scalar matching factor on the Birkhoff polytope characterizing permutation and
  uniform matrices" (`arXiv:2406.16284`, Section 3):
  - Bistochastic `k`-th matching factor inequalities and equality cases:
    `rowColMatchingFactor_le_one`, `rowColMatchingFactor_eq_one_iff`,
    `inv_sq_le_rowColMatchingFactor`, `rowColMatchingFactor_eq_inv_sq_iff`.
  - First characterization theorem:
    `inv_pow_two_mul_le_matchingFactor`, `matchingFactor_le_one`, `matchingFactor_bounds`,
    `matchingFactor_eq_one_iff`, `matchingFactor_of_isPermMatrix`, `argmax_matchingFactor_eq`,
    `isGreatest_matchingFactor`, `sSup_matchingFactor`, `matchingFactor_eq_inv_pow_two_mul_iff`,
    `matchingFactor_uniformMatrix`, `argmin_matchingFactor_eq`, `isLeast_matchingFactor`,
    `sInf_matchingFactor`.
  - Second characterization theorem:
    `starRowColMatchingFactor_eq_vecSqRatio_mul`, `starRowColMatchingFactor_le_one`,
    `starRowColMatchingFactor_eq_one_iff`, `inv_sq_le_starRowColMatchingFactor`,
    `starRowColMatchingFactor_eq_inv_sq_iff`, `inv_pow_two_mul_le_starMatchingFactor`,
    `starMatchingFactor_le_one`, `starMatchingFactor_bounds`, `starMatchingFactor_eq_one_iff`,
    `starMatchingFactor_of_isStarPermMatrix`, `argmax_starMatchingFactor_eq`,
    `isGreatest_starMatchingFactor`, `sSup_starMatchingFactor`,
    `starMatchingFactor_eq_inv_pow_two_mul_iff`, `starMatchingFactor_of_isStarUniformMatrix`,
    `argmin_starMatchingFactor_eq`, `isLeast_starMatchingFactor`, `sInf_starMatchingFactor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16284

open Finset Matrix

/-! ### Bistochastic `k`-th matching factor bounds and equalities -/

private lemma rowNormSq_le_one_of_mem_doublyStochastic {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    rowNormSq B k ≤ 1 := by
  rw [rowNormSq_def]
  calc ∑ j, B k j ^ 2 ≤ (∑ j, B k j) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ nonneg_of_mem_doublyStochastic hB
    _ = 1 := by rw [sum_row_of_mem_doublyStochastic hB k, one_pow]

private lemma colNormSq_le_one_of_mem_doublyStochastic {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    colNormSq B k ≤ 1 := by
  rw [colNormSq_def]
  calc ∑ i, B i k ^ 2 ≤ (∑ i, B i k) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ nonneg_of_mem_doublyStochastic hB
    _ = 1 := by rw [sum_col_of_mem_doublyStochastic hB k, one_pow]

private lemma rowNormSq_eq_one_iff_of_mem_doublyStochastic {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    rowNormSq B k = 1 ↔ ∃ j, B k j = 1 ∧ ∀ j', j' ≠ j → B k j' = 0 := by
  rw [rowNormSq_def, exists_eq_one_iff_sum_sq_eq_sq_sum_eq_one
    fun j ↦ nonneg_of_mem_doublyStochastic hB, sum_row_of_mem_doublyStochastic hB k, one_pow]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

private lemma colNormSq_eq_one_iff_of_mem_doublyStochastic {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    colNormSq B k = 1 ↔ ∃ i, B i k = 1 ∧ ∀ i', i' ≠ i → B i' k = 0 := by
  rw [colNormSq_def, exists_eq_one_iff_sum_sq_eq_sq_sum_eq_one
    fun i ↦ nonneg_of_mem_doublyStochastic hB, sum_col_of_mem_doublyStochastic hB k, one_pow]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

private lemma inv_le_rowNormSq_of_mem_doublyStochastic {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    1 / (n : ℝ) ≤ rowNormSq B k := by
  rw [rowNormSq_def]
  exact inv_card_le_sum_sq_of_sum_eq_one hn (sum_row_of_mem_doublyStochastic hB k)

private lemma inv_le_colNormSq_of_mem_doublyStochastic {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    1 / (n : ℝ) ≤ colNormSq B k := by
  rw [colNormSq_def]
  exact inv_card_le_sum_sq_of_sum_eq_one hn (sum_col_of_mem_doublyStochastic hB k)

/-- For any doubly stochastic matrix `B` of order `n`, the `k`-th matching factor
`rowColMatchingFactor B k` is at most `1`. -/
theorem rowColMatchingFactor_le_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    rowColMatchingFactor B k ≤ 1 := by
  rw [rowColMatchingFactor_def]
  exact (mul_le_mul (rowNormSq_le_one_of_mem_doublyStochastic hB k)
    (colNormSq_le_one_of_mem_doublyStochastic hB k) (colNormSq_nonneg B k)
    zero_le_one).trans_eq (one_mul 1)

/-- For a doubly stochastic matrix `B`, `rowColMatchingFactor B k = 1` if and only if row `k` and
column `k` each contain a single entry equal to `1` and all other entries equal to `0`. -/
theorem rowColMatchingFactor_eq_one_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    rowColMatchingFactor B k = 1 ↔
      (∃ j, B k j = 1 ∧ ∀ j', j' ≠ j → B k j' = 0) ∧
      (∃ i, B i k = 1 ∧ ∀ i', i' ≠ i → B i' k = 0) := by
  rw [rowColMatchingFactor_def,
    mul_eq_one_iff_of_nonneg_le_one (rowNormSq_nonneg B k)
      (rowNormSq_le_one_of_mem_doublyStochastic hB k) (colNormSq_nonneg B k)
      (colNormSq_le_one_of_mem_doublyStochastic hB k),
    rowNormSq_eq_one_iff_of_mem_doublyStochastic hB k,
    colNormSq_eq_one_iff_of_mem_doublyStochastic hB k]

/-- For `0 < n` and any doubly stochastic matrix `B` of order `n`, the `k`-th matching factor is at
least `(1 / n) ^ 2`. -/
theorem inv_sq_le_rowColMatchingFactor {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    (1 / (n : ℝ)) ^ 2 ≤ rowColMatchingFactor B k := by
  rw [rowColMatchingFactor_def, sq]
  exact mul_le_mul (inv_le_rowNormSq_of_mem_doublyStochastic hn hB k)
    (inv_le_colNormSq_of_mem_doublyStochastic hn hB k) (by positivity) (rowNormSq_nonneg B k)

/-- For `0 < n` and any doubly stochastic matrix `B`, `rowColMatchingFactor B k = (1 / n) ^ 2` if
and only if every entry in row `k` and column `k` equals `1 / n`. -/
theorem rowColMatchingFactor_eq_inv_sq_iff {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) (k : Fin n) :
    rowColMatchingFactor B k = (1 / (n : ℝ)) ^ 2 ↔
      (∀ j, B k j = 1 / (n : ℝ)) ∧ (∀ i, B i k = 1 / (n : ℝ)) := by
  rw [rowColMatchingFactor_def,
    mul_eq_sq_iff_of_pos_le (by positivity : (0 : ℝ) < 1 / n)
      (inv_le_rowNormSq_of_mem_doublyStochastic hn hB k)
      (inv_le_colNormSq_of_mem_doublyStochastic hn hB k),
    rowNormSq_def, colNormSq_def,
    sum_sq_eq_inv_card_iff_of_sum_eq_one hn (sum_row_of_mem_doublyStochastic hB k),
    sum_sq_eq_inv_card_iff_of_sum_eq_one hn (sum_col_of_mem_doublyStochastic hB k)]

/-! ### Characterization of permutation and uniform matrices on the Birkhoff polytope -/

private lemma inv_sq_pow_card_eq_inv_pow_two_mul (n : ℕ) :
    ((1 / (n : ℝ)) ^ 2) ^ (Finset.univ : Finset (Fin n)).card = 1 / (n : ℝ) ^ (2 * n) := by
  rw [Finset.card_fin, _root_.one_div_pow, _root_.one_div_pow, ← pow_mul]

private lemma eq_zero_of_sum_eq_one_of_entry_eq_one' {n : ℕ} {f : Fin n → ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k) (hf_sum : ∑ k, f k = 1) {k₀ k : Fin n}
    (hk₀ : f k₀ = 1) (hk : k ≠ k₀) : f k = 0 := by
  have h_erase : ∑ j ∈ Finset.univ.erase k₀, f j = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf_nonneg j).mp h_erase k
    (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

private lemma exists_eq_one_iff_existsUnique_ne_zero_eq_one {n : ℕ} {f : Fin n → ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k) (hf_sum : ∑ k, f k = 1) :
    (∃ k, f k = 1 ∧ ∀ j, j ≠ k → f j = 0) ↔ (∃! k, f k ≠ 0 ∧ f k = 1) := by
  constructor
  · rintro ⟨k, hk1, hkj⟩
    refine ⟨k, ⟨by linarith, hk1⟩, fun j ⟨hj0, _⟩ ↦ ?_⟩
    by_contra hjk
    exact hj0 (hkj j hjk)
  · rintro ⟨k, ⟨_, hk1⟩, _⟩
    exact ⟨k, hk1, fun j hjk ↦ eq_zero_of_sum_eq_one_of_entry_eq_one' hf_nonneg hf_sum hk1 hjk⟩

/-- For `0 < n`, the scalar matching factor of any doubly stochastic matrix `B` of order `n` is
at least `1 / n ^ (2 * n)`. -/
theorem inv_pow_two_mul_le_matchingFactor {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) :
    1 / (n : ℝ) ^ (2 * n) ≤ matchingFactor B := by
  rw [matchingFactor_def, ← inv_sq_pow_card_eq_inv_pow_two_mul n]
  exact pow_card_le_prod_of_le Finset.univ (by positivity)
    fun k _ ↦ inv_sq_le_rowColMatchingFactor hn hB k

/-- The scalar matching factor of any doubly stochastic matrix `B` is at most `1`. -/
theorem matchingFactor_le_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) :
    matchingFactor B ≤ 1 := by
  rw [matchingFactor_def]
  exact prod_le_one_of_nonneg_le_one Finset.univ (fun k _ ↦ rowColMatchingFactor_nonneg B k)
    (fun k _ ↦ rowColMatchingFactor_le_one hB k)

/-- For `0 < n`, the scalar matching factor of any doubly stochastic matrix `B` of order `n` lies in
`[1 / n ^ (2 * n), 1]`. -/
theorem matchingFactor_bounds {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) :
    1 / (n : ℝ) ^ (2 * n) ≤ matchingFactor B ∧ matchingFactor B ≤ 1 :=
  ⟨inv_pow_two_mul_le_matchingFactor hn hB, matchingFactor_le_one hB⟩

/-- A doubly stochastic matrix `B` has matching factor `1` if and only if `B` is a permutation
matrix. -/
theorem matchingFactor_eq_one_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) :
    matchingFactor B = 1 ↔ IsPermMatrix B := by
  rw [matchingFactor_def,
    prod_eq_one_iff_of_nonneg_le_one Finset.univ (fun k _ ↦ rowColMatchingFactor_nonneg B k)
      (fun k _ ↦ rowColMatchingFactor_le_one hB k),
    isPermMatrix_iff_bistochastic_unique_one B]
  simp only [Finset.mem_univ, forall_true_left, rowColMatchingFactor_eq_one_iff hB, forall_and]
  have hrow :
      (∀ k, ∃ j, B k j = 1 ∧ ∀ j', j' ≠ j → B k j' = 0) ↔
        (∀ i, ∃! j, B i j ≠ 0 ∧ B i j = 1) :=
    forall_congr' fun k ↦ exists_eq_one_iff_existsUnique_ne_zero_eq_one
      (fun j ↦ nonneg_of_mem_doublyStochastic hB) (sum_row_of_mem_doublyStochastic hB k)
  have hcol :
      (∀ k, ∃ i, B i k = 1 ∧ ∀ i', i' ≠ i → B i' k = 0) ↔
        (∀ j, ∃! i, B i j ≠ 0 ∧ B i j = 1) :=
    forall_congr' fun k ↦ exists_eq_one_iff_existsUnique_ne_zero_eq_one
      (fun i ↦ nonneg_of_mem_doublyStochastic hB) (sum_col_of_mem_doublyStochastic hB k)
  rw [hrow, hcol]
  exact ⟨fun h ↦ ⟨hB, h⟩, fun h ↦ h.2⟩

/-- Every permutation matrix has scalar matching factor equal to `1`. -/
theorem matchingFactor_of_isPermMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsPermMatrix P) :
    matchingFactor P = 1 :=
  (matchingFactor_eq_one_iff hP.mem_doublyStochastic).mpr hP

/-- The set of doubly stochastic matrices of order `n` attaining matching factor `1` equals
`permMatrixSet n`. -/
theorem argmax_matchingFactor_eq {n : ℕ} :
    {B : Matrix (Fin n) (Fin n) ℝ | B ∈ doublyStochastic ℝ (Fin n) ∧ matchingFactor B = 1} =
      permMatrixSet n := by
  ext B
  rw [Set.mem_ofPred_eq, mem_permMatrixSet_iff]
  exact ⟨fun ⟨hB, hM⟩ ↦ (matchingFactor_eq_one_iff hB).mp hM,
    fun hP ↦ ⟨hP.mem_doublyStochastic, matchingFactor_of_isPermMatrix hP⟩⟩

/-- `1` is the greatest value of `matchingFactor` on the Birkhoff polytope of order `n`. -/
theorem isGreatest_matchingFactor {n : ℕ} :
    IsGreatest
      (matchingFactor '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) 1 := by
  refine ⟨⟨(1 : Equiv.Perm (Fin n)).permMatrix ℝ, ?_, ?_⟩, ?_⟩
  · exact (permMatrix_isPermMatrix (1 : Equiv.Perm (Fin n))).mem_doublyStochastic
  · exact matchingFactor_of_isPermMatrix (permMatrix_isPermMatrix (1 : Equiv.Perm (Fin n)))
  · rintro _ ⟨B, hB, rfl⟩
    exact matchingFactor_le_one hB

/-- The supremum of `matchingFactor` over the Birkhoff polytope of order `n` equals `1`. -/
theorem sSup_matchingFactor {n : ℕ} :
    sSup (matchingFactor '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) = 1 :=
  isGreatest_matchingFactor.csSup_eq

/-- For `0 < n`, a doubly stochastic matrix `B` of order `n` has matching factor `1 / n ^ (2 * n)`
if and only if `B = uniformMatrix n`. -/
theorem matchingFactor_eq_inv_pow_two_mul_iff {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) :
    matchingFactor B = 1 / (n : ℝ) ^ (2 * n) ↔ B = uniformMatrix n := by
  rw [matchingFactor_def, ← inv_sq_pow_card_eq_inv_pow_two_mul n,
    prod_eq_pow_card_iff_of_pos_le Finset.univ (by positivity : (0 : ℝ) < (1 / (n : ℝ)) ^ 2)
      fun k _ ↦ inv_sq_le_rowColMatchingFactor hn hB k]
  simp only [Finset.mem_univ, forall_true_left, rowColMatchingFactor_eq_inv_sq_iff hn hB]
  constructor
  · intro h
    ext i j
    rw [uniformMatrix_apply]
    exact (h i).1 j
  · rintro rfl k
    exact ⟨fun j ↦ uniformMatrix_apply k j, fun i ↦ uniformMatrix_apply i k⟩

/-- For `0 < n`, the uniform matrix of order `n` has matching factor `1 / n ^ (2 * n)`. -/
theorem matchingFactor_uniformMatrix {n : ℕ} (hn : 0 < n) :
    matchingFactor (uniformMatrix n) = 1 / (n : ℝ) ^ (2 * n) :=
  (matchingFactor_eq_inv_pow_two_mul_iff hn (uniformMatrix_mem_doublyStochastic hn)).mpr rfl

/-- For `0 < n`, the set of doubly stochastic matrices of order `n` attaining matching factor
`1 / n ^ (2 * n)` is the singleton `{uniformMatrix n}`. -/
theorem argmin_matchingFactor_eq {n : ℕ} (hn : 0 < n) :
    {B : Matrix (Fin n) (Fin n) ℝ |
      B ∈ doublyStochastic ℝ (Fin n) ∧ matchingFactor B = 1 / (n : ℝ) ^ (2 * n)} =
      {uniformMatrix n} := by
  ext B
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hB, hM⟩ ↦ (matchingFactor_eq_inv_pow_two_mul_iff hn hB).mp hM, ?_⟩
  rintro rfl
  exact ⟨uniformMatrix_mem_doublyStochastic hn, matchingFactor_uniformMatrix hn⟩

/-- For `0 < n`, `1 / n ^ (2 * n)` is the least value of `matchingFactor` on the Birkhoff polytope
of order `n`. -/
theorem isLeast_matchingFactor {n : ℕ} (hn : 0 < n) :
    IsLeast
      (matchingFactor '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
      (1 / (n : ℝ) ^ (2 * n)) := by
  refine ⟨⟨uniformMatrix n, uniformMatrix_mem_doublyStochastic hn,
    matchingFactor_uniformMatrix hn⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  exact inv_pow_two_mul_le_matchingFactor hn hB

/-- For `0 < n`, the infimum of `matchingFactor` over the Birkhoff polytope of order `n` equals
`1 / n ^ (2 * n)`. -/
theorem sInf_matchingFactor {n : ℕ} (hn : 0 < n) :
    sInf (matchingFactor '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) =
      1 / (n : ℝ) ^ (2 * n) :=
  (isLeast_matchingFactor hn).csInf_eq

/-! ### `*`-positive `k`-th matching factor bounds and equalities -/

/-- Expresses `starRowColMatchingFactor A k` as the product of the normalized quadratic ratios of
row `k` and column `k`. -/
theorem starRowColMatchingFactor_eq_vecSqRatio_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) :
    starRowColMatchingFactor A k = vecSqRatio (A k) * vecSqRatio (fun j ↦ A j k) := by
  rw [starRowColMatchingFactor_def, rowNormSq_def, colNormSq_def, vecSqRatio_def, vecSqRatio_def]
  ring

/-- For any `*`-positive matrix `A` of order `n`, the normalized `k`-th matching factor
`starRowColMatchingFactor A k` is at most `1`. -/
theorem starRowColMatchingFactor_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) (k : Fin n) :
    starRowColMatchingFactor A k ≤ 1 := by
  rw [starRowColMatchingFactor_eq_vecSqRatio_mul]
  exact (mul_le_mul (vecSqRatio_le_one fun j ↦ hA.nonneg k j)
    (vecSqRatio_le_one fun i ↦ hA.nonneg i k) (vecSqRatio_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- For a `*`-positive matrix `A`, `starRowColMatchingFactor A k = 1` if and only if row `k` and
column `k` each contain a unique strictly positive entry. -/
theorem starRowColMatchingFactor_eq_one_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) (k : Fin n) :
    starRowColMatchingFactor A k = 1 ↔ (∃! j, 0 < A k j) ∧ (∃! i, 0 < A i k) := by
  rw [starRowColMatchingFactor_eq_vecSqRatio_mul,
    mul_eq_one_iff_of_nonneg_le_one (vecSqRatio_nonneg _)
      (vecSqRatio_le_one fun j ↦ hA.nonneg k j) (vecSqRatio_nonneg _)
      (vecSqRatio_le_one fun i ↦ hA.nonneg i k),
    vecSqRatio_eq_one_iff (fun j ↦ hA.nonneg k j) (hA.rowSum_pos k),
    vecSqRatio_eq_one_iff (fun i ↦ hA.nonneg i k) (hA.colSum_pos k)]

/-- For `0 < n` and any `*`-positive matrix `A` of order `n`, `starRowColMatchingFactor A k` is at
least `(1 / n) ^ 2`. -/
theorem inv_sq_le_starRowColMatchingFactor {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStarPositive A) (k : Fin n) :
    (1 / (n : ℝ)) ^ 2 ≤ starRowColMatchingFactor A k := by
  rw [starRowColMatchingFactor_eq_vecSqRatio_mul, sq]
  exact mul_le_mul (inv_card_le_vecSqRatio hn (hA.rowSum_pos k))
    (inv_card_le_vecSqRatio hn (hA.colSum_pos k)) (by positivity) (vecSqRatio_nonneg _)

/-- For `0 < n` and any `*`-positive matrix `A`, `starRowColMatchingFactor A k = (1 / n) ^ 2` if
and only if all entries in row `k` are equal and all entries in column `k` are equal. -/
theorem starRowColMatchingFactor_eq_inv_sq_iff {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStarPositive A) (k : Fin n) :
    starRowColMatchingFactor A k = (1 / (n : ℝ)) ^ 2 ↔
      (∀ j₁ j₂, A k j₁ = A k j₂) ∧ (∀ i₁ i₂, A i₁ k = A i₂ k) := by
  rw [starRowColMatchingFactor_eq_vecSqRatio_mul,
    mul_eq_sq_iff_of_pos_le (by positivity : (0 : ℝ) < 1 / n)
      (inv_card_le_vecSqRatio hn (hA.rowSum_pos k))
      (inv_card_le_vecSqRatio hn (hA.colSum_pos k)),
    vecSqRatio_eq_inv_card_iff hn (hA.rowSum_pos k),
    vecSqRatio_eq_inv_card_iff hn (hA.colSum_pos k)]

/-! ### Characterization of `*`-permutation and `*`-uniform matrices -/

/-- For `0 < n`, the normalized scalar matching factor of any `*`-positive matrix `A` of order `n`
is at least `1 / n ^ (2 * n)`. -/
theorem inv_pow_two_mul_le_starMatchingFactor {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStarPositive A) :
    1 / (n : ℝ) ^ (2 * n) ≤ starMatchingFactor A := by
  rw [starMatchingFactor_def, ← inv_sq_pow_card_eq_inv_pow_two_mul n]
  exact pow_card_le_prod_of_le Finset.univ (by positivity)
    fun k _ ↦ inv_sq_le_starRowColMatchingFactor hn hA k

/-- The normalized scalar matching factor of any `*`-positive matrix `A` is at most `1`. -/
theorem starMatchingFactor_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) :
    starMatchingFactor A ≤ 1 := by
  rw [starMatchingFactor_def]
  exact prod_le_one_of_nonneg_le_one Finset.univ (fun k _ ↦ starRowColMatchingFactor_nonneg A k)
    (fun k _ ↦ starRowColMatchingFactor_le_one hA k)

/-- For `0 < n`, the normalized scalar matching factor of any `*`-positive matrix `A` of order `n`
lies in `[1 / n ^ (2 * n), 1]`. -/
theorem starMatchingFactor_bounds {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStarPositive A) :
    1 / (n : ℝ) ^ (2 * n) ≤ starMatchingFactor A ∧ starMatchingFactor A ≤ 1 :=
  ⟨inv_pow_two_mul_le_starMatchingFactor hn hA, starMatchingFactor_le_one hA⟩

/-- A `*`-positive matrix `A` has normalized matching factor `1` if and only if `A` is a
`*`-permutation matrix. -/
theorem starMatchingFactor_eq_one_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) :
    starMatchingFactor A = 1 ↔ IsStarPermMatrix A := by
  rw [starMatchingFactor_def,
    prod_eq_one_iff_of_nonneg_le_one Finset.univ (fun k _ ↦ starRowColMatchingFactor_nonneg A k)
      (fun k _ ↦ starRowColMatchingFactor_le_one hA k),
    isStarPermMatrix_iff]
  simp only [Finset.mem_univ, forall_true_left, starRowColMatchingFactor_eq_one_iff hA, forall_and]
  exact ⟨fun h ↦ ⟨hA.nonneg, h⟩, fun h ↦ h.2⟩

/-- Every `*`-permutation matrix has normalized scalar matching factor equal to `1`. -/
theorem starMatchingFactor_of_isStarPermMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPermMatrix A) :
    starMatchingFactor A = 1 :=
  (starMatchingFactor_eq_one_iff hA.isStarPositive).mpr hA

/-- The set of `*`-positive matrices of order `n` attaining normalized matching factor `1` equals
`starPermMatrixSet n`. -/
theorem argmax_starMatchingFactor_eq {n : ℕ} :
    {A : Matrix (Fin n) (Fin n) ℝ | IsStarPositive A ∧ starMatchingFactor A = 1} =
      starPermMatrixSet n := by
  ext A
  rw [Set.mem_ofPred_eq, mem_starPermMatrixSet_iff]
  exact ⟨fun ⟨hA, hM⟩ ↦ (starMatchingFactor_eq_one_iff hA).mp hM,
    fun hA ↦ ⟨hA.isStarPositive, starMatchingFactor_of_isStarPermMatrix hA⟩⟩

/-- `1` is the greatest value of `starMatchingFactor` on `starPositiveSet n`. -/
theorem isGreatest_starMatchingFactor {n : ℕ} :
    IsGreatest (starMatchingFactor '' starPositiveSet n) 1 := by
  have hSP : IsStarPermMatrix ((1 : Equiv.Perm (Fin n)).permMatrix ℝ) :=
    IsStarPermMatrix.of_isPermMatrix (permMatrix_isPermMatrix (1 : Equiv.Perm (Fin n)))
  refine ⟨⟨(1 : Equiv.Perm (Fin n)).permMatrix ℝ,
    (mem_starPositiveSet_iff _).mpr hSP.isStarPositive,
    starMatchingFactor_of_isStarPermMatrix hSP⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact starMatchingFactor_le_one ((mem_starPositiveSet_iff A).mp hA)

/-- The supremum of `starMatchingFactor` over `starPositiveSet n` equals `1`. -/
theorem sSup_starMatchingFactor {n : ℕ} :
    sSup (starMatchingFactor '' starPositiveSet n) = 1 :=
  isGreatest_starMatchingFactor.csSup_eq

/-- For `0 < n`, a `*`-positive matrix `A` of order `n` has normalized matching factor
`1 / n ^ (2 * n)` if and only if `A` is a `*`-uniform matrix. -/
theorem starMatchingFactor_eq_inv_pow_two_mul_iff {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStarPositive A) :
    starMatchingFactor A = 1 / (n : ℝ) ^ (2 * n) ↔ IsStarUniformMatrix A := by
  rw [starMatchingFactor_def, ← inv_sq_pow_card_eq_inv_pow_two_mul n,
    prod_eq_pow_card_iff_of_pos_le Finset.univ (by positivity : (0 : ℝ) < (1 / (n : ℝ)) ^ 2)
      fun k _ ↦ inv_sq_le_starRowColMatchingFactor hn hA k,
    isStarUniformMatrix_iff]
  simp only [Finset.mem_univ, forall_true_left, starRowColMatchingFactor_eq_inv_sq_iff hn hA]
  constructor
  · intro h
    exact ⟨hA, fun i₁ j₁ i₂ j₂ ↦ ((h i₁).1 j₁ j₂).trans ((h j₂).2 i₁ i₂)⟩
  · rintro ⟨_, hall⟩ k
    exact ⟨fun j₁ j₂ ↦ hall k j₁ k j₂, fun i₁ i₂ ↦ hall i₁ k i₂ k⟩

/-- For `0 < n`, every `*`-uniform matrix of order `n` has normalized scalar matching factor equal
to `1 / n ^ (2 * n)`. -/
theorem starMatchingFactor_of_isStarUniformMatrix {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStarUniformMatrix A) :
    starMatchingFactor A = 1 / (n : ℝ) ^ (2 * n) :=
  (starMatchingFactor_eq_inv_pow_two_mul_iff hn hA.isStarPositive).mpr hA

/-- For `0 < n`, the set of `*`-positive matrices of order `n` attaining normalized matching factor
`1 / n ^ (2 * n)` equals `starUniformMatrixSet n`. -/
theorem argmin_starMatchingFactor_eq {n : ℕ} (hn : 0 < n) :
    {A : Matrix (Fin n) (Fin n) ℝ |
      IsStarPositive A ∧ starMatchingFactor A = 1 / (n : ℝ) ^ (2 * n)} =
      starUniformMatrixSet n := by
  ext A
  rw [Set.mem_ofPred_eq, mem_starUniformMatrixSet_iff]
  exact ⟨fun ⟨hA, hM⟩ ↦ (starMatchingFactor_eq_inv_pow_two_mul_iff hn hA).mp hM,
    fun hA ↦ ⟨hA.isStarPositive, starMatchingFactor_of_isStarUniformMatrix hn hA⟩⟩

/-- For `0 < n`, `1 / n ^ (2 * n)` is the least value of `starMatchingFactor` on
`starPositiveSet n`. -/
theorem isLeast_starMatchingFactor {n : ℕ} (hn : 0 < n) :
    IsLeast (starMatchingFactor '' starPositiveSet n) (1 / (n : ℝ) ^ (2 * n)) := by
  have hU := uniformMatrix_isStarUniformMatrix hn
  refine ⟨⟨uniformMatrix n, (mem_starPositiveSet_iff _).mpr hU.isStarPositive,
    starMatchingFactor_of_isStarUniformMatrix hn hU⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact inv_pow_two_mul_le_starMatchingFactor hn ((mem_starPositiveSet_iff A).mp hA)

/-- For `0 < n`, the infimum of `starMatchingFactor` over `starPositiveSet n` equals
`1 / n ^ (2 * n)`. -/
theorem sInf_starMatchingFactor {n : ℕ} (hn : 0 < n) :
    sInf (starMatchingFactor '' starPositiveSet n) = 1 / (n : ℝ) ^ (2 * n) :=
  (isLeast_starMatchingFactor hn).csInf_eq

/-! ### Concrete matrix evaluations and strict interior bounds -/

/-- Evaluates the scalar matching factor on `exPermTwo` to `1`. -/
theorem matchingFactor_exPermTwo : matchingFactor exPermTwo = 1 :=
  matchingFactor_of_isPermMatrix exPermTwo_isPermMatrix

/-- Evaluates the scalar matching factor on `exUniformTwo` to `1 / 16`. -/
theorem matchingFactor_exUniformTwo : matchingFactor exUniformTwo = 1 / 16 := by
  rw [exUniformTwo_eq_uniformMatrix, matchingFactor_uniformMatrix (by decide)]
  norm_num

/-- Evaluates the scalar matching factor on the non-extremal `3 × 3` bistochastic matrix
`exBistochasticThree` to `625 / 59049`. -/
theorem matchingFactor_exBistochasticThree : matchingFactor exBistochasticThree = 625 / 59049 := by
  rw [matchingFactor_def]
  simp only [Fin.prod_univ_three, rowColMatchingFactor_def, rowNormSq_def, colNormSq_def,
    Fin.sum_univ_three, exBistochasticThree_apply]
  norm_num

/-- Verifies that `matchingFactor exBistochasticThree` lies strictly between `1 / 3 ^ 6` and
`1`. -/
theorem matchingFactor_exBistochasticThree_strict_bounds :
    1 / (3 : ℝ) ^ (2 * 3) < matchingFactor exBistochasticThree ∧
      matchingFactor exBistochasticThree < 1 := by
  rw [matchingFactor_exBistochasticThree]
  norm_num

/-- Evaluates the normalized scalar matching factor on `exStarPermTwo` to `1`. -/
theorem starMatchingFactor_exStarPermTwo : starMatchingFactor exStarPermTwo = 1 :=
  starMatchingFactor_of_isStarPermMatrix exStarPermTwo_isStarPermMatrix

/-- Evaluates the normalized scalar matching factor on `exStarUniformTwo` to `1 / 16`. -/
theorem starMatchingFactor_exStarUniformTwo : starMatchingFactor exStarUniformTwo = 1 / 16 := by
  rw [starMatchingFactor_of_isStarUniformMatrix (by decide) exStarUniformTwo_isStarUniformMatrix]
  norm_num

/-- Evaluates the normalized scalar matching factor on the non-extremal `2 × 2` `*`-positive
matrix `exStarPosTwo` to `1 / 4`. -/
theorem starMatchingFactor_exStarPosTwo : starMatchingFactor exStarPosTwo = 1 / 4 := by
  rw [starMatchingFactor_def]
  simp only [Fin.prod_univ_two, starRowColMatchingFactor_def, rowNormSq_def, colNormSq_def,
    Fin.sum_univ_two, exStarPosTwo_apply]
  norm_num

/-- Verifies that `starMatchingFactor exStarPosTwo` lies strictly between `1 / 2 ^ 4` and `1`. -/
theorem starMatchingFactor_exStarPosTwo_strict_bounds :
    1 / (2 : ℝ) ^ (2 * 2) < starMatchingFactor exStarPosTwo ∧
      starMatchingFactor exStarPosTwo < 1 := by
  rw [starMatchingFactor_exStarPosTwo]
  norm_num

end Papers.arxiv_2406_16284
