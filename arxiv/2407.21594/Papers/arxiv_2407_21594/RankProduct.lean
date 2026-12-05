module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilse C. F. Ipsen, Arvind K. Saibaba,
   "Stable Rank and Intrinsic Dimension of Real and Complex Matrices", arXiv:2407.21594 (v2),
   https://arxiv.org/abs/2407.21594, DOI: https://doi.org/10.1137/24m1681537. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21594.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Papers.arxiv_2407_21594.BasicProperties
import Papers.arxiv_2407_21594.SchattenAux

/-!
# Rank of a Product for Stable Rank and Intrinsic Dimension

This module formalizes Section 3.3 of Ipsen and Saibaba (`arXiv:2407.21594v2`), showing that
neither the stable rank `Papers.«arxiv-2407.21594».stableRank` nor the intrinsic dimension
`Papers.«arxiv-2407.21594».intrinsicDimension` satisfies the classical rank-product inequality in
general, while establishing exact invariance and product-rank bounds in the special cases of
unitary/orthogonal factors (for `stableRank`) and positive scalar multiples of the identity (for
`intrinsicDimension`).

## Main declarations

- **Counterexamples to the rank-product inequality (Section 3.3)**:
  - `Papers.«arxiv-2407.21594».stableRank_mul_counterexample`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_mul_counterexample`: concrete `n × n` (`n ≥ 2`)
    real diagonal counterexamples showing `stableRank (A * B)` and `intrinsicDimension (A * B)`
    can exceed both factors and their maximum.
  - `Papers.«arxiv-2407.21594».exists_stableRank_mul_gt_max`,
    `Papers.«arxiv-2407.21594».exists_posSemidef_intrinsicDimension_mul_gt_max`: existential
    corollaries.
- **Special-case product-rank bounds (Section 3.3)**:
  - `Papers.«arxiv-2407.21594».stableRank_mul_eq_of_unitary_left`,
    `Papers.«arxiv-2407.21594».stableRank_mul_le_min_of_unitary_left`,
    `Papers.«arxiv-2407.21594».stableRank_mul_eq_of_unitary_right`,
    `Papers.«arxiv-2407.21594».stableRank_mul_le_min_of_unitary_right`: invariance and
    rank-product inequality for `stableRank` when one factor is unitary or real orthogonal.
  - `Papers.«arxiv-2407.21594».intrinsicDimension_smul_one_mul`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_mul_smul_one`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_smul_one_mul_le_min`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_mul_smul_one_le_min`: invariance and
    rank-product inequality for `intrinsicDimension` when one factor is a positive scalar multiple
    of the identity.

## Source correspondence

Corresponds to Section 3.3 (`\label{s_rankprod}`) of `arXiv:2407.21594v2`:
- `\label{ex_sr1}`: `stableRank_mul_counterexample`, `intrinsicDimension_mul_counterexample`,
  `exists_stableRank_mul_gt_max`, `exists_posSemidef_intrinsicDimension_mul_gt_max`.
- Unitary/orthogonal and scaled-identity remarks following `\label{ex_sr1}`:
  `stableRank_mul_eq_of_unitary_left` through `intrinsicDimension_mul_smul_one_le_min`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Matrix
open scoped ComplexOrder Matrix

/-! ### Private Helpers for Diagonal Product Counterexamples -/

section Helpers

private lemma real_l2_opNorm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hle : ∀ i, |d i| ≤ r) (hatt : ∃ i, |d i| = r) :
    @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (diagonal d) = r := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using hle i
  · obtain ⟨i, hi⟩ := hatt
    simpa only [Real.norm_eq_abs, hi] using norm_le_pi_norm d i

private lemma stableRank_diagonal_of_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hle : ∀ i, |d i| ≤ r) (hatt : ∃ i, |d i| = r) :
    stableRank (diagonal d) = (∑ i : ι, d i ^ 2) / r ^ 2 := by
  rw [stableRank_def, frobenius_norm_sq_diagonal, real_l2_opNorm_diagonal d hr hle hatt]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma intrinsicDimension_diagonal_of_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (hle : ∀ i, |d i| ≤ r) (hatt : ∃ i, |d i| = r) :
    intrinsicDimension (diagonal d) = (∑ i : ι, d i) / r := by
  rw [intrinsicDimension_def, RCLike.re_to_real, trace_diagonal,
    real_l2_opNorm_diagonal d hr hle hatt]

private lemma sum_fin_lt_sub_one {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (a b : ℝ) :
    (∑ i : Fin n, f (if i.val < n - 1 then a else b)) = f b + ((n - 1 : ℕ) : ℝ) * f a := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
  have hlast : ¬ last.val < n - 1 := by simp [last]
  have hrest :
      ∑ i ∈ Finset.univ.erase last, f (if i.val < n - 1 then a else b) =
        ∑ _i ∈ Finset.univ.erase last, f a := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hlt : i.val < n - 1 := by
      have hval : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      omega
    simp [hlt]
  simp [hlast, hrest, Finset.card_erase_of_mem (Finset.mem_univ last)]

private lemma sum_fin_lt_sub_one_id {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (∑ i : Fin n, if i.val < n - 1 then a else b) = b + ((n - 1 : ℕ) : ℝ) * a :=
  sum_fin_lt_sub_one hn id a b

private lemma diag_trailing_stableRank {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    stableRank (diagonal fun i : Fin n ↦ if i.val < n - 1 then (1 : ℝ) else α) =
      1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 := by
  let d : Fin n → ℝ := fun i ↦ if i.val < n - 1 then 1 else α
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hle (i : Fin n) : |d i| ≤ α := by
    dsimp [d]
    split_ifs
    · simpa using hα.le
    · rw [abs_of_pos hα0]
  have hatt : ∃ i : Fin n, |d i| = α :=
    ⟨⟨n - 1, Nat.sub_lt (by omega) one_pos⟩, by simp [d, abs_of_pos hα0]⟩
  rw [stableRank_diagonal_of_opNorm d hα0.le hle hatt,
    sum_fin_lt_sub_one (by omega) (fun x ↦ x ^ 2) 1 α]
  have hα_ne : α ≠ 0 := hα0.ne'
  field_simp

private lemma diag_trailing_intrinsicDimension {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    intrinsicDimension (diagonal fun i : Fin n ↦ if i.val < n - 1 then (1 : ℝ) else α) =
      1 + ((n - 1 : ℕ) : ℝ) / α := by
  let d : Fin n → ℝ := fun i ↦ if i.val < n - 1 then 1 else α
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hle (i : Fin n) : |d i| ≤ α := by
    dsimp [d]
    split_ifs
    · simpa using hα.le
    · rw [abs_of_pos hα0]
  have hatt : ∃ i : Fin n, |d i| = α :=
    ⟨⟨n - 1, Nat.sub_lt (by omega) one_pos⟩, by simp [d, abs_of_pos hα0]⟩
  rw [intrinsicDimension_diagonal_of_opNorm d hα0.le hle hatt]
  dsimp only [d]
  rw [sum_fin_lt_sub_one_id (by omega) 1 α]
  have hα_ne : α ≠ 0 := hα0.ne'
  field_simp

private lemma diag_trailing_posSemidef (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (diagonal fun i : Fin n ↦ if i.val < n - 1 then (1 : ℝ) else α).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun i ↦ by split_ifs <;> linarith

private lemma mul_diag_trailing_eq_one (n : ℕ) {α : ℝ} (hα : α ≠ 0) :
    diagonal (fun i : Fin n ↦ if i.val < n - 1 then (1 : ℝ) else α) *
      diagonal (fun i : Fin n ↦ if i.val < n - 1 then (1 : ℝ) else 1 / α) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  split_ifs
  · exact mul_one 1
  · exact mul_one_div_cancel hα

private lemma diag_inv_trailing_stableRank {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    stableRank (diagonal fun i : Fin n ↦ if i.val < n - 1 then (1 : ℝ) else 1 / α) =
      ((n - 1 : ℕ) : ℝ) + 1 / α ^ 2 := by
  let d : Fin n → ℝ := fun i ↦ if i.val < n - 1 then 1 else 1 / α
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hle (i : Fin n) : |d i| ≤ 1 := by
    dsimp [d]
    split_ifs
    · norm_num
    · rw [abs_of_pos (one_div_pos.mpr hα0)]
      exact (one_div_le hα0 zero_lt_one).mpr (by linarith)
  have hatt : ∃ i : Fin n, |d i| = 1 := ⟨⟨0, by omega⟩, by simp [d, show 0 < n - 1 by omega]⟩
  rw [stableRank_diagonal_of_opNorm d zero_le_one hle hatt,
    sum_fin_lt_sub_one (by omega) (fun x ↦ x ^ 2) 1 (1 / α)]
  ring

private lemma diag_inv_trailing_intrinsicDimension {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    intrinsicDimension (diagonal fun i : Fin n ↦ if i.val < n - 1 then (1 : ℝ) else 1 / α) =
      ((n - 1 : ℕ) : ℝ) + 1 / α := by
  let d : Fin n → ℝ := fun i ↦ if i.val < n - 1 then 1 else 1 / α
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hle (i : Fin n) : |d i| ≤ 1 := by
    dsimp [d]
    split_ifs
    · norm_num
    · rw [abs_of_pos (one_div_pos.mpr hα0)]
      exact (one_div_le hα0 zero_lt_one).mpr (by linarith)
  have hatt : ∃ i : Fin n, |d i| = 1 := ⟨⟨0, by omega⟩, by simp [d, show 0 < n - 1 by omega]⟩
  rw [intrinsicDimension_diagonal_of_opNorm d zero_le_one hle hatt]
  dsimp only [d]
  rw [sum_fin_lt_sub_one_id (n := n) (by omega) 1 (1 / α)]
  ring

end Helpers

/-! ### Section 3.3: Rank of a Product -/

section RankProduct

/-- Concrete `n × n` (`n ≥ 2`) real diagonal counterexample showing that the stable rank does not
satisfy the rank-product inequality. -/
theorem stableRank_mul_counterexample (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 1 < α) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α
    let B : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else 1 / α
    A * B = 1 ∧
      stableRank A = 1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 ∧
      stableRank B = ((n - 1 : ℕ) : ℝ) + 1 / α ^ 2 ∧
      stableRank (A * B) = (n : ℝ) ∧
      ¬ stableRank (A * B) ≤ stableRank A ∧
      ¬ stableRank (A * B) ≤ stableRank B ∧
      ¬ stableRank (A * B) ≤ min (stableRank A) (stableRank B) ∧
      ¬ stableRank (A * B) ≤ max (stableRank A) (stableRank B) := by
  intro A B
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmul : A * B = 1 := mul_diag_trailing_eq_one n hα0.ne'
  have hA_sr : stableRank A = 1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 := diag_trailing_stableRank hn hα
  have hB_sr : stableRank B = ((n - 1 : ℕ) : ℝ) + 1 / α ^ 2 :=
    diag_inv_trailing_stableRank hn hα
  have hAB_sr : stableRank (A * B) = (n : ℝ) := by
    have h1 := (stableRank_smul_unitary (𝕜 := ℝ) one_ne_zero (1 : unitaryGroup (Fin n) ℝ)).1
    rw [one_smul, Fintype.card_fin] at h1
    exact hmul ▸ h1
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hα2 : 1 < α ^ 2 := by nlinarith
  have hA_lt : stableRank A < stableRank (A * B) := by
    rw [hA_sr, hAB_sr, ← hn1]
    have h1 : ((n - 1 : ℕ) : ℝ) / α ^ 2 < ((n - 1 : ℕ) : ℝ) := by
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_lt_self hn1_pos hα2
    linarith
  have hB_lt : stableRank B < stableRank (A * B) := by
    rw [hB_sr, hAB_sr, ← hn1]
    have h1 : 1 / α ^ 2 < 1 := (one_div_lt (zero_lt_one.trans hα2) zero_lt_one).mpr (by linarith)
    linarith
  refine ⟨hmul, hA_sr, hB_sr, hAB_sr, not_le_of_gt hA_lt, not_le_of_gt hB_lt, ?_, ?_⟩
  · exact not_le_of_gt (lt_of_le_of_lt (min_le_left _ _) hA_lt)
  · exact not_le_of_gt (max_lt hA_lt hB_lt)

/-- Concrete `n × n` (`n ≥ 2`) real positive semidefinite diagonal counterexample showing that the
intrinsic dimension does not satisfy the rank-product inequality. -/
theorem intrinsicDimension_mul_counterexample (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα : 1 < α) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α
    let B : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else 1 / α
    A * B = 1 ∧
      A.PosSemidef ∧
      B.PosSemidef ∧
      intrinsicDimension A = 1 + ((n - 1 : ℕ) : ℝ) / α ∧
      intrinsicDimension B = ((n - 1 : ℕ) : ℝ) + 1 / α ∧
      intrinsicDimension (A * B) = (n : ℝ) ∧
      ¬ intrinsicDimension (A * B) ≤ intrinsicDimension A ∧
      ¬ intrinsicDimension (A * B) ≤ intrinsicDimension B ∧
      ¬ intrinsicDimension (A * B) ≤ min (intrinsicDimension A) (intrinsicDimension B) ∧
      ¬ intrinsicDimension (A * B) ≤ max (intrinsicDimension A) (intrinsicDimension B) := by
  intro A B
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmul : A * B = 1 := mul_diag_trailing_eq_one n hα0.ne'
  have hA_psd : A.PosSemidef := diag_trailing_posSemidef n hα0.le
  have hB_psd : B.PosSemidef := diag_trailing_posSemidef n (one_div_nonneg.mpr hα0.le)
  have hA_id : intrinsicDimension A = 1 + ((n - 1 : ℕ) : ℝ) / α :=
    diag_trailing_intrinsicDimension hn hα
  have hB_id : intrinsicDimension B = ((n - 1 : ℕ) : ℝ) + 1 / α :=
    diag_inv_trailing_intrinsicDimension hn hα
  have hAB_id : intrinsicDimension (A * B) = (n : ℝ) := by
    have h1 := (intrinsicDimension_smul_one (𝕜 := ℝ) (n := Fin n) zero_lt_one).1
    rw [RCLike.ofReal_one, one_smul, Fintype.card_fin] at h1
    rw [hmul, h1]
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hA_lt : intrinsicDimension A < intrinsicDimension (A * B) := by
    rw [hA_id, hAB_id, ← hn1]
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((n - 1 : ℕ) : ℝ) / α < ((n - 1 : ℕ) : ℝ) := div_lt_self hn1_pos hα
    linarith
  have hB_lt : intrinsicDimension B < intrinsicDimension (A * B) := by
    rw [hB_id, hAB_id, ← hn1]
    have h1 : 1 / α < 1 := (one_div_lt hα0 zero_lt_one).mpr (by linarith)
    linarith
  refine ⟨hmul, hA_psd, hB_psd, hA_id, hB_id, hAB_id, not_le_of_gt hA_lt, not_le_of_gt hB_lt,
    ?_, ?_⟩
  · exact not_le_of_gt (lt_of_le_of_lt (min_le_left _ _) hA_lt)
  · exact not_le_of_gt (max_lt hA_lt hB_lt)

/-- For every `n ≥ 2`, there exist `n × n` real matrices `A, B` such that
`max (stableRank A) (stableRank B) < stableRank (A * B)`. -/
theorem exists_stableRank_mul_gt_max (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ,
      max (stableRank A) (stableRank B) < stableRank (A * B) := by
  have hex := stableRank_mul_counterexample n hn 2 one_lt_two
  exact ⟨_, _, lt_of_not_ge hex.2.2.2.2.2.2.2⟩

/-- For every `n ≥ 2`, there exist `n × n` real positive semidefinite matrices `A, B` such that
`max (intrinsicDimension A) (intrinsicDimension B) < intrinsicDimension (A * B)`. -/
theorem exists_posSemidef_intrinsicDimension_mul_gt_max (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧
        max (intrinsicDimension A) (intrinsicDimension B) < intrinsicDimension (A * B) := by
  have hex := intrinsicDimension_mul_counterexample n hn 2 one_lt_two
  exact ⟨_, _, hex.2.1, hex.2.2.1, lt_of_not_ge hex.2.2.2.2.2.2.2.2.2⟩

/-- Left multiplication by a unitary (or real orthogonal) matrix preserves `stableRank`. -/
theorem stableRank_mul_eq_of_unitary_left {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : unitaryGroup m 𝕜) (B : Matrix m n 𝕜) :
    stableRank ((U : Matrix m m 𝕜) * B) = stableRank B := by
  rw [stableRank_def, stableRank_def, frobenius_norm_unitary_mul U B, l2_opNorm_unitary_mul U B]

/-- Left multiplication by a unitary (or real orthogonal) matrix satisfies the rank-product
inequality for `stableRank`. -/
theorem stableRank_mul_le_min_of_unitary_left {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : unitaryGroup m 𝕜) (B : Matrix m n 𝕜) :
    stableRank ((U : Matrix m m 𝕜) * B) ≤ min (stableRank (U : Matrix m m 𝕜)) (stableRank B) := by
  rw [stableRank_mul_eq_of_unitary_left U B]
  refine le_min ?_ le_rfl
  have hU : stableRank (U : Matrix m m 𝕜) = (Fintype.card m : ℝ) := by
    have h1 := (stableRank_smul_unitary (𝕜 := 𝕜) one_ne_zero U).1
    rwa [one_smul] at h1
  calc stableRank B
      ≤ (B.rank : ℝ) := stableRank_le_rank B
    _ ≤ (Fintype.card m : ℝ) := Nat.cast_le.mpr B.rank_le_card_height
    _ = stableRank (U : Matrix m m 𝕜) := hU.symm

/-- Right multiplication by a unitary (or real orthogonal) matrix preserves `stableRank`. -/
theorem stableRank_mul_eq_of_unitary_right {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    stableRank (A * (V : Matrix n n 𝕜)) = stableRank A := by
  rw [stableRank_def, stableRank_def, frobenius_norm_mul_unitary A V, l2_opNorm_mul_unitary A V]

/-- Right multiplication by a unitary (or real orthogonal) matrix satisfies the rank-product
inequality for `stableRank`. -/
theorem stableRank_mul_le_min_of_unitary_right {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (V : unitaryGroup n 𝕜) :
    stableRank (A * (V : Matrix n n 𝕜)) ≤ min (stableRank A) (stableRank (V : Matrix n n 𝕜)) := by
  rw [stableRank_mul_eq_of_unitary_right A V]
  refine le_min le_rfl ?_
  have hV : stableRank (V : Matrix n n 𝕜) = (Fintype.card n : ℝ) := by
    have h1 := (stableRank_smul_unitary (𝕜 := 𝕜) one_ne_zero V).1
    rwa [one_smul] at h1
  calc stableRank A
      ≤ (A.rank : ℝ) := stableRank_le_rank A
    _ ≤ (Fintype.card n : ℝ) := Nat.cast_le.mpr A.rank_le_card_width
    _ = stableRank (V : Matrix n n 𝕜) := hV.symm

/-- Left multiplication by `(α : 𝕜) • 1` (`0 < α`) preserves `intrinsicDimension` for any square
matrix `B : Matrix n n 𝕜`. -/
theorem intrinsicDimension_smul_one_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (B : Matrix n n 𝕜) :
    intrinsicDimension (((α : 𝕜) • (1 : Matrix n n 𝕜)) * B) = intrinsicDimension B := by
  rw [Matrix.smul_mul, Matrix.one_mul, intrinsicDimension_smul_of_pos hα]

/-- Right multiplication by `(α : 𝕜) • 1` (`0 < α`) preserves `intrinsicDimension` for any square
matrix `A : Matrix n n 𝕜`. -/
theorem intrinsicDimension_mul_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) {α : ℝ} (hα : 0 < α) :
    intrinsicDimension (A * ((α : 𝕜) • (1 : Matrix n n 𝕜))) = intrinsicDimension A := by
  rw [Matrix.mul_smul, Matrix.mul_one, intrinsicDimension_smul_of_pos hα]

/-- Left multiplication by `(α : 𝕜) • 1` (`0 < α`) satisfies the rank-product inequality for
`intrinsicDimension` on positive semidefinite matrices. -/
theorem intrinsicDimension_smul_one_mul_le_min {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.PosSemidef) {α : ℝ} (hα : 0 < α) :
    intrinsicDimension (((α : 𝕜) • (1 : Matrix n n 𝕜)) * B) ≤
      min (intrinsicDimension ((α : 𝕜) • (1 : Matrix n n 𝕜))) (intrinsicDimension B) := by
  rw [intrinsicDimension_smul_one_mul hα B]
  refine le_min ?_ le_rfl
  calc intrinsicDimension B
      ≤ (B.rank : ℝ) := intrinsicDimension_le_rank_of_posSemidef hB
    _ ≤ (Fintype.card n : ℝ) := Nat.cast_le.mpr B.rank_le_card_width
    _ = intrinsicDimension ((α : 𝕜) • (1 : Matrix n n 𝕜)) :=
        (intrinsicDimension_smul_one hα).1.symm

/-- Right multiplication by `(α : 𝕜) • 1` (`0 < α`) satisfies the rank-product inequality for
`intrinsicDimension` on positive semidefinite matrices. -/
theorem intrinsicDimension_mul_smul_one_le_min {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {α : ℝ} (hα : 0 < α) :
    intrinsicDimension (A * ((α : 𝕜) • (1 : Matrix n n 𝕜))) ≤
      min (intrinsicDimension A) (intrinsicDimension ((α : 𝕜) • (1 : Matrix n n 𝕜))) := by
  rw [intrinsicDimension_mul_smul_one A hα]
  refine le_min le_rfl ?_
  calc intrinsicDimension A
      ≤ (A.rank : ℝ) := intrinsicDimension_le_rank_of_posSemidef hA
    _ ≤ (Fintype.card n : ℝ) := Nat.cast_le.mpr A.rank_le_card_width
    _ = intrinsicDimension ((α : 𝕜) • (1 : Matrix n n 𝕜)) :=
        (intrinsicDimension_smul_one hα).1.symm

end RankProduct

end Papers.arxiv_2407_21594
