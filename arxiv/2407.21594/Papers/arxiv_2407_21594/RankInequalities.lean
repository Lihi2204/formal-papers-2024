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
# Rank Inequalities for Submatrix Deletion, Matrix Sums, and Rank-One Updates

This module formalizes Sections 3.1 and 3.2 of Ipsen and Saibaba (`arXiv:2407.21594v2`), comparing
the stable rank `Papers.«arxiv-2407.21594».stableRank` and intrinsic dimension
`Papers.«arxiv-2407.21594».intrinsicDimension` against classical matrix rank inequalities for
deleting rows or columns, matrix addition, and rank-one positive semidefinite updates.

## Main declarations

- **Section 3.1 (Deleting rows or columns)**:
  - `Papers.«arxiv-2407.21594».stableRank_deleteTrailingCol_example`,
    `Papers.«arxiv-2407.21594».stableRank_deleteTrailingRow_example`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_deleteTrailingPrincipal_example`: concrete
    `n × n` (`n ≥ 3`) real diagonal counterexamples showing that deleting a trailing column or
    row can strictly increase `stableRank` and deleting the trailing row and column can strictly
    increase `intrinsicDimension`.
  - `Papers.«arxiv-2407.21594».exists_submatrix_stableRank_gt`,
    `Papers.«arxiv-2407.21594».exists_rowSubmatrix_stableRank_gt`,
    `Papers.«arxiv-2407.21594».exists_principalSubmatrix_intrinsicDimension_gt`: existential
    corollaries.
- **Section 3.2.1 (Rank-sum inequality)**:
  - `Papers.«arxiv-2407.21594».stableRank_add_counterexample`,
    `Papers.«arxiv-2407.21594».exists_stableRank_add_gt`: concrete `n × n` (`n ≥ 4`)
    counterexample showing `stableRank` violates subadditivity.
  - `Papers.«arxiv-2407.21594».intrinsicDimension_add_le`: subadditivity of `intrinsicDimension`
    for all positive semidefinite matrices over `[RCLike 𝕜]`.
- **Section 3.2.2 (Adding a matrix of rank 1)**:
  - `Papers.«arxiv-2407.21594».one_le_intrinsicDimension_add_of_posSemidef_rank_one`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_add_sub_le_one`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_add_sub_le_one_of_eq_one`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_add_bounds_of_eq_one`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_add_bounds_of_rank_one`,
    `Papers.«arxiv-2407.21594».intrinsicDimension_zero_add_eq_one`: two-sided bounds
    `1 ≤ intrinsicDimension (A + B) ≤ intrinsicDimension A + 1` for rank-one (or
    intrinsic-dimension-one) positive semidefinite perturbations and the `A = 0` equality case.
  - `Papers.«arxiv-2407.21594».intrinsicDimension_add_rank_one_counterexample`,
    `Papers.«arxiv-2407.21594».exists_posSemidef_intrinsicDimension_add_sub_lt_neg_one`,
    `Papers.«arxiv-2407.21594».tendsto_intrinsicDimension_add_rank_one_counterexample`: concrete
    `n × n` (`n ≥ 4`) counterexample showing adding a rank-one positive semidefinite matrix can
    decrease `intrinsicDimension` by strictly more than `1` and approach `1` as `β → ∞`.

## Source correspondence

Corresponds to Sections 3.1 and 3.2 (`\label{s_rankineq}`) of `arXiv:2407.21594v2` (`sec3.tex`):
- Section 3.1 (`\label{s_delete}`): `\label{ex_sr3}`.
- Section 3.2.1 (`\label{s_ranksumin}`): rank-sum counterexample (`sec3.tex:100–104`, proving
  strict violation `sr(A) + sr(B) < sr(A + B)`) and `\label{thm:intdimsubadditive}`.
- Section 3.2.2 (`sec3.tex:191–266`): Theorem `\label{t_intdim9}`, the `A = 0` equality remark
  (`sec3.tex:232–233`), and the rank-one lowering and `β → ∞` limit example (`sec3.tex:242–266`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Matrix
open scoped ComplexOrder Matrix

/-! ### Private Helpers for Diagonal Calculations -/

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

private lemma sum_fin_eq_zero {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (a b : ℝ) :
    (∑ i : Fin n, f (if i.val = 0 then a else b)) = f a + ((n - 1 : ℕ) : ℝ) * f b := by
  let zeroIdx : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ zeroIdx)]
  have hzero : zeroIdx.val = 0 := rfl
  have hrest :
      ∑ i ∈ Finset.univ.erase zeroIdx, f (if i.val = 0 then a else b) =
        ∑ _i ∈ Finset.univ.erase zeroIdx, f b := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ zeroIdx := (Finset.mem_erase.mp hi).1
    have hval : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp [hval]
  simp [hzero, hrest, Finset.card_erase_of_mem (Finset.mem_univ zeroIdx)]

private lemma sum_fin_eq_zero_id {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    (∑ i : Fin n, if i.val = 0 then a else b) = a + ((n - 1 : ℕ) : ℝ) * b :=
  sum_fin_eq_zero hn id a b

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

end Helpers

/-! ### Section 3.1: Deleting Rows or Columns -/

section DeleteRowsOrCols

/-- Concrete `n × n` (`n ≥ 3`) real diagonal counterexample showing that deleting the trailing
column can strictly increase the stable rank. -/
theorem stableRank_deleteTrailingCol_example (n : ℕ) (hn : 3 ≤ n) (α : ℝ) (hα : 1 < α) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α
    let A_col : Matrix (Fin n) (Fin (n - 1)) ℝ :=
      A.submatrix id (Fin.castLE (Nat.sub_le n 1))
    stableRank A = 1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 ∧
      stableRank A_col = ((n - 1 : ℕ) : ℝ) ∧
      (√(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) < α → stableRank A < stableRank A_col) := by
  intro A A_col
  have hA_sr : stableRank A = 1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 :=
    diag_trailing_stableRank (by omega) hα
  have hcol_gram : A_colᴴ * A_col = 1 := by
    ext j k
    rw [Matrix.mul_apply]
    have hj_lt : j.val < n - 1 := j.isLt
    have hterm (i : Fin n) : A_colᴴ j i * A_col i k =
        if i = Fin.castLE (Nat.sub_le n 1) j ∧ i = Fin.castLE (Nat.sub_le n 1) k
          then (1 : ℝ) else 0 := by
      simp only [conjTranspose_apply, star_trivial, A_col, submatrix_apply, id_eq, A,
        diagonal_apply]
      by_cases hij : i = Fin.castLE (Nat.sub_le n 1) j <;>
        by_cases hik : i = Fin.castLE (Nat.sub_le n 1) k
      · subst hij
        have hjk : j = k := Fin.castLE_injective (Nat.sub_le n 1) hik
        subst hjk
        simp [hj_lt]
      · simp [hij]
      · simp [hik]
      · simp [hik]
    simp_rw [hterm]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : Fin.castLE (Nat.sub_le n 1) j ≠ Fin.castLE (Nat.sub_le n 1) k :=
        fun h ↦ hjk (Fin.castLE_injective (Nat.sub_le n 1) h)
      have h0 :
          ∀ i : Fin n,
            (if i = Fin.castLE (Nat.sub_le n 1) j ∧ i = Fin.castLE (Nat.sub_le n 1) k
              then (1 : ℝ) else 0) = 0 := fun i ↦ by
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hne
        · rfl
      simp [h0, Matrix.one_apply_ne hjk]
  have hcol_eq : A_col = A_col * (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
    rw [Matrix.mul_one]
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hfrob_sq :
      @Norm.norm (Matrix (Fin n) (Fin (n - 1)) ℝ) frobeniusSeminormedAddCommGroup.toNorm A_col ^ 2 =
        ((n - 1 : ℕ) : ℝ) := by
    open scoped Matrix.Norms.Frobenius in
    rw [hcol_eq, frobenius_norm_mul_left_of_conjTranspose_mul_self hcol_gram 1,
      frobenius_norm_one, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hop_sq :
      @Norm.norm (Matrix (Fin n) (Fin (n - 1)) ℝ) instL2OpNormedAddCommGroup.toNorm A_col ^ 2 =
        1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [hcol_eq, l2_opNorm_mul_left_of_conjTranspose_mul_self hcol_gram 1, l2_opNorm_one, one_pow]
  have hcol_sr : stableRank A_col = ((n - 1 : ℕ) : ℝ) := by
    rw [stableRank_def, hfrob_sq, hop_sq, div_one]
  refine ⟨hA_sr, hcol_sr, fun hgt ↦ ?_⟩
  rw [hA_sr, hcol_sr]
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) - 1 = ((n - 2 : ℕ) : ℝ) := by
    have hnat : n - 1 = (n - 2) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
    ring
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsq_lt : ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) < α ^ 2 := by
    calc ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)
        = (√(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ))) ^ 2 :=
          (Real.sq_sqrt (div_nonneg hn1.le hn2.le)).symm
      _ < α ^ 2 := by
          exact pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
  have hdiv_lt : ((n - 1 : ℕ) : ℝ) / α ^ 2 < ((n - 2 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ (sq_pos_of_pos hα_pos)]
    have h1 := (div_lt_iff₀ hn2).mp hsq_lt
    linarith
  linarith

/-- Concrete `n × n` (`n ≥ 3`) real diagonal counterexample showing that deleting the trailing row
and column can strictly increase the intrinsic dimension. -/
theorem intrinsicDimension_deleteTrailingPrincipal_example (n : ℕ) (hn : 3 ≤ n) (α : ℝ)
    (hα : 1 < α) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α
    let A_sub : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
      A.submatrix (Fin.castLE (Nat.sub_le n 1)) (Fin.castLE (Nat.sub_le n 1))
    A_sub = 1 ∧
      A.PosSemidef ∧
      A_sub.PosSemidef ∧
      intrinsicDimension A = 1 + ((n - 1 : ℕ) : ℝ) / α ∧
      intrinsicDimension A_sub = ((n - 1 : ℕ) : ℝ) ∧
      (((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) < α →
        intrinsicDimension A < intrinsicDimension A_sub) := by
  intro A A_sub
  have hsub_eq : A_sub = 1 := by
    ext i j
    simp only [A_sub, submatrix_apply, A, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [i.isLt]
    · have hne : Fin.castLE (Nat.sub_le n 1) i ≠ Fin.castLE (Nat.sub_le n 1) j :=
        fun h ↦ hij (Fin.castLE_injective (Nat.sub_le n 1) h)
      simp [hne, Matrix.one_apply_ne hij]
  have hA_psd : A.PosSemidef := diag_trailing_posSemidef n (zero_le_one.trans hα.le)
  have hsub_psd : A_sub.PosSemidef := by
    rw [hsub_eq]
    exact PosSemidef.one
  have hA_id : intrinsicDimension A = 1 + ((n - 1 : ℕ) : ℝ) / α :=
    diag_trailing_intrinsicDimension (by omega) hα
  have hsub_id : intrinsicDimension A_sub = ((n - 1 : ℕ) : ℝ) := by
    have h1 := (intrinsicDimension_smul_one (𝕜 := ℝ) (n := Fin (n - 1)) zero_lt_one).1
    rw [RCLike.ofReal_one, one_smul, Fintype.card_fin] at h1
    rw [hsub_eq, h1]
  refine ⟨hsub_eq, hA_psd, hsub_psd, hA_id, hsub_id, fun hgt ↦ ?_⟩
  rw [hA_id, hsub_id]
  have hn2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) - 1 = ((n - 2 : ℕ) : ℝ) := by
    have hnat : n - 1 = (n - 2) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
    ring
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hdiv_lt : ((n - 1 : ℕ) : ℝ) / α < ((n - 2 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hα_pos]
    have h1 := (div_lt_iff₀ hn2).mp hgt
    linarith
  linarith

/-- For every `n ≥ 3`, there exist an `n × n` real matrix `A` and a column-deletion embedding
`c : Fin (n - 1) ↪ Fin n` such that `stableRank A < stableRank (A.submatrix id c)`. -/
theorem exists_submatrix_stableRank_gt (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin (n - 1) ↪ Fin n),
      stableRank A < stableRank (A.submatrix id c) := by
  let α : ℝ := √(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) + 1
  have hα : 1 < α := by
    have hsqrt : 0 < √(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) := by
      refine Real.sqrt_pos.mpr
        (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    linarith
  have hgt : √(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) < α := by dsimp [α]; linarith
  have hex := (stableRank_deleteTrailingCol_example n hn α hα).2.2 hgt
  exact ⟨diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α,
    Fin.castLEEmb (Nat.sub_le n 1), hex⟩

/-- For every `n ≥ 3`, there exist an `n × n` real positive semidefinite matrix `A` and a
principal submatrix embedding `e : Fin (n - 1) ↪ Fin n` such that
`intrinsicDimension A < intrinsicDimension (A.submatrix e e)`. -/
theorem exists_principalSubmatrix_intrinsicDimension_gt (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin (n - 1) ↪ Fin n),
      A.PosSemidef ∧ (A.submatrix e e).PosSemidef ∧
        intrinsicDimension A < intrinsicDimension (A.submatrix e e) := by
  let α : ℝ := ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) + 1
  have hα : 1 < α := by
    have hpos : 0 < ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    linarith
  have hgt : ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) < α := by dsimp [α]; linarith
  have hex := intrinsicDimension_deleteTrailingPrincipal_example n hn α hα
  exact ⟨diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α,
    Fin.castLEEmb (Nat.sub_le n 1), hex.2.1, hex.2.2.1, hex.2.2.2.2.2 hgt⟩

/-- Concrete `n × n` (`n ≥ 3`) real diagonal counterexample showing that deleting the trailing row
can strictly increase the stable rank. -/
theorem stableRank_deleteTrailingRow_example (n : ℕ) (hn : 3 ≤ n) (α : ℝ) (hα : 1 < α) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α
    let A_row : Matrix (Fin (n - 1)) (Fin n) ℝ :=
      A.submatrix (Fin.castLE (Nat.sub_le n 1)) id
    stableRank A = 1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 ∧
      stableRank A_row = ((n - 1 : ℕ) : ℝ) ∧
      (√(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) < α → stableRank A < stableRank A_row) := by
  intro A A_row
  have hcol := stableRank_deleteTrailingCol_example n hn α hα
  have hrow_eq : A_row = (A.submatrix id (Fin.castLE (Nat.sub_le n 1)))ᴴ := by
    ext i j
    simp only [A_row, conjTranspose_apply, star_trivial, submatrix_apply, id_eq, A, diagonal_apply]
    by_cases hij : j = Fin.castLE (Nat.sub_le n 1) i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hrow_eq, stableRank_conjTranspose]
  exact hcol

/-- For every `n ≥ 3`, there exist an `n × n` real matrix `A` and a row-deletion embedding
`r : Fin (n - 1) ↪ Fin n` such that `stableRank A < stableRank (A.submatrix r id)`. -/
theorem exists_rowSubmatrix_stableRank_gt (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin (n - 1) ↪ Fin n),
      stableRank A < stableRank (A.submatrix r id) := by
  let α : ℝ := √(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) + 1
  have hα : 1 < α := by
    have hsqrt : 0 < √(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) := by
      refine Real.sqrt_pos.mpr
        (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    linarith
  have hgt : √(((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) < α := by dsimp [α]; linarith
  have hex := (stableRank_deleteTrailingRow_example n hn α hα).2.2 hgt
  exact ⟨diagonal fun i : Fin n ↦ if i.val < n - 1 then 1 else α,
    Fin.castLEEmb (Nat.sub_le n 1), hex⟩

end DeleteRowsOrCols

/-! ### Section 3.2.1: Rank-Sum Inequality -/

section RankSum

/-- Concrete `n × n` (`n ≥ 4`) real diagonal counterexample showing that the stable rank does not
satisfy the rank-sum inequality. -/
theorem stableRank_add_counterexample (n : ℕ) (hn : 4 ≤ n) (α : ℝ) (hα : 2 < |α|) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val = 0 then α else 2
    let B : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val = 0 then -α else -1
    stableRank A = 1 + 4 * ((n - 1 : ℕ) : ℝ) / α ^ 2 ∧
      stableRank B = 1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 ∧
      stableRank (A + B) = ((n - 1 : ℕ) : ℝ) ∧
      (5 * ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) < α ^ 2 →
        ¬ stableRank (A + B) ≤ stableRank A + stableRank B) := by
  intro A B
  have hα_abs_nonneg : 0 ≤ |α| := abs_nonneg α
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hα; linarith
  have hA_sr : stableRank A = 1 + 4 * ((n - 1 : ℕ) : ℝ) / α ^ 2 := by
    let dA : Fin n → ℝ := fun i ↦ if i.val = 0 then α else 2
    have hle (i : Fin n) : |dA i| ≤ |α| := by
      dsimp [dA]
      split_ifs
      · exact le_rfl
      · simpa using hα.le
    have hatt : ∃ i : Fin n, |dA i| = |α| := ⟨⟨0, by omega⟩, by simp [dA]⟩
    rw [show A = diagonal dA from rfl,
      stableRank_diagonal_of_opNorm dA hα_abs_nonneg hle hatt,
      sum_fin_eq_zero (by omega) (fun x ↦ x ^ 2) α 2, sq_abs]
    field_simp
    ring
  have hB_sr : stableRank B = 1 + ((n - 1 : ℕ) : ℝ) / α ^ 2 := by
    let dB : Fin n → ℝ := fun i ↦ if i.val = 0 then -α else -1
    have hle (i : Fin n) : |dB i| ≤ |α| := by
      dsimp [dB]
      split_ifs
      · simp
      · norm_num; linarith
    have hatt : ∃ i : Fin n, |dB i| = |α| := ⟨⟨0, by omega⟩, by simp [dB]⟩
    rw [show B = diagonal dB from rfl,
      stableRank_diagonal_of_opNorm dB hα_abs_nonneg hle hatt,
      sum_fin_eq_zero (by omega) (fun x ↦ x ^ 2) (-α) (-1), sq_abs]
    field_simp
  have hAB_diag : A + B = diagonal fun i : Fin n ↦ if i.val = 0 then (0 : ℝ) else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val = 0 <;> simp [A, B, hi]
      norm_num
    · simp [A, B, hij]
  have hAB_sr : stableRank (A + B) = ((n - 1 : ℕ) : ℝ) := by
    let dAB : Fin n → ℝ := fun i ↦ if i.val = 0 then 0 else 1
    have hle (i : Fin n) : |dAB i| ≤ 1 := by
      dsimp [dAB]
      split_ifs <;> norm_num
    have hatt : ∃ i : Fin n, |dAB i| = 1 := ⟨⟨1, by omega⟩, by simp [dAB]⟩
    rw [hAB_diag, show (fun i : Fin n ↦ if i.val = 0 then (0 : ℝ) else 1) = dAB from rfl,
      stableRank_diagonal_of_opNorm dAB zero_le_one hle hatt,
      sum_fin_eq_zero (by omega) (fun x ↦ x ^ 2) 0 1]
    norm_num
  refine ⟨hA_sr, hB_sr, hAB_sr, fun hgt ↦ ?_⟩
  rw [hA_sr, hB_sr, hAB_sr, not_le]
  have hn3 : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) - 2 = ((n - 3 : ℕ) : ℝ) := by
    have hnat : n - 1 = (n - 3) + 2 := by omega
    rw [hnat, Nat.cast_add]
    norm_num
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα_ne
  have hdiv_lt : 5 * ((n - 1 : ℕ) : ℝ) / α ^ 2 < ((n - 3 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hα2]
    have h1 := (div_lt_iff₀ hn3).mp hgt
    linarith
  have hsum :
      1 + 4 * ((n - 1 : ℕ) : ℝ) / α ^ 2 + (1 + ((n - 1 : ℕ) : ℝ) / α ^ 2) =
        2 + 5 * ((n - 1 : ℕ) : ℝ) / α ^ 2 := by
    ring
  linarith

/-- For every `n ≥ 4`, there exist `n × n` real matrices `A, B` violating the rank-sum inequality
for stable rank: `stableRank A + stableRank B < stableRank (A + B)`. -/
theorem exists_stableRank_add_gt (n : ℕ) (hn : 4 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, stableRank A + stableRank B < stableRank (A + B) := by
  let α : ℝ := 5 * ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) + 4
  have hfrac_pos : 0 < 5 * ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) := by
    refine div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
      (Nat.cast_pos.mpr (by omega))
  have hα_pos : 4 < α := by dsimp [α]; linarith
  have hα : 2 < |α| := by rw [abs_of_pos (by linarith)]; linarith
  have hsq : 5 * ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) < α ^ 2 := by
    have h1 : α < α ^ 2 := by nlinarith
    have h2 : 5 * ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) < α := by dsimp [α]; linarith
    exact h2.trans h1
  have hex := stableRank_add_counterexample n hn α hα
  exact ⟨_, _, lt_of_not_ge (hex.2.2.2 hsq)⟩

/-- **Subadditivity of intrinsic dimension**: for all positive semidefinite matrices
`A, B : Matrix n n 𝕜` over `[RCLike 𝕜]`,
`intrinsicDimension (A + B) ≤ intrinsicDimension A + intrinsicDimension B`. -/
theorem intrinsicDimension_add_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    intrinsicDimension (A + B) ≤ intrinsicDimension A + intrinsicDimension B := by
  open scoped Matrix.Norms.L2Operator in
  by_cases hA0 : A = 0
  · subst hA0
    rw [zero_add, intrinsicDimension_zero, zero_add]
  · by_cases hB0 : B = 0
    · subst hB0
      rw [add_zero, intrinsicDimension_zero, add_zero]
    · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
      have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
      have hleA : ‖A‖ ≤ ‖A + B‖ := l2_opNorm_le_add_right_of_posSemidef hA hB
      have hleB : ‖B‖ ≤ ‖A + B‖ := l2_opNorm_le_add_left_of_posSemidef hA hB
      have htermA : RCLike.re A.trace / ‖A + B‖ ≤ RCLike.re A.trace / ‖A‖ :=
        div_le_div_of_nonneg_left (re_trace_nonneg_of_posSemidef hA) hA_pos hleA
      have htermB : RCLike.re B.trace / ‖A + B‖ ≤ RCLike.re B.trace / ‖B‖ :=
        div_le_div_of_nonneg_left (re_trace_nonneg_of_posSemidef hB) hB_pos hleB
      rw [intrinsicDimension_def, intrinsicDimension_def, intrinsicDimension_def, trace_add,
        map_add, add_div]
      exact add_le_add htermA htermB

end RankSum

/-! ### Section 3.2.2: Adding a Matrix of Rank 1 -/

section RankOnePerturbation

open Filter Topology

private lemma one_le_intrinsicDimension_add_of_posSemidef_ne_zero {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hB_ne : B ≠ 0) :
    1 ≤ intrinsicDimension (A + B) := by
  have hAB_ne : A + B ≠ 0 := by
    intro h0
    have htr : RCLike.re A.trace + RCLike.re B.trace = 0 := by
      have := congrArg (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) h0
      simpa only [trace_add, map_add, trace_zero, map_zero] using this
    have hAtr : 0 ≤ RCLike.re A.trace := re_trace_nonneg_of_posSemidef hA
    have hBtr : 0 ≤ RCLike.re B.trace := re_trace_nonneg_of_posSemidef hB
    have hB0 : B = 0 := (re_trace_eq_zero_iff_of_posSemidef hB).mp (by linarith)
    exact hB_ne hB0
  exact one_le_intrinsicDimension_of_posSemidef (hA.add hB) hAB_ne

/-- Adding a rank-one positive semidefinite matrix `B` to a positive semidefinite matrix `A`
produces a nonzero positive semidefinite sum with intrinsic dimension at least `1`. -/
theorem one_le_intrinsicDimension_add_of_posSemidef_rank_one {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hB_rank : B.rank = 1) :
    1 ≤ intrinsicDimension (A + B) :=
  one_le_intrinsicDimension_add_of_posSemidef_ne_zero hA hB fun h0 ↦ by simp [h0] at hB_rank

/-- Adding a positive semidefinite matrix `B` of intrinsic dimension `1` increases the intrinsic
dimension by at most `1`. -/
theorem intrinsicDimension_add_sub_le_one_of_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hB_id : intrinsicDimension B = 1) :
    intrinsicDimension (A + B) - intrinsicDimension A ≤ 1 := by
  have hadd := intrinsicDimension_add_le hA hB
  rw [hB_id] at hadd
  linarith

/-- Adding a rank-one positive semidefinite matrix `B` increases the intrinsic dimension by at most
`1`, using that every rank-one positive semidefinite matrix has intrinsic dimension `1`. -/
theorem intrinsicDimension_add_sub_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (hB_rank : B.rank = 1) :
    intrinsicDimension (A + B) - intrinsicDimension A ≤ 1 :=
  intrinsicDimension_add_sub_le_one_of_eq_one hA hB
    (intrinsicDimension_eq_one_of_rank_eq_one_of_posSemidef hB hB_rank)

/-- **Two-sided bounds for intrinsic-dimension-one positive semidefinite perturbations**:
if `A` and `B` are positive semidefinite and `intrinsicDimension B = 1`, then
`1 ≤ intrinsicDimension (A + B) ≤ intrinsicDimension A + 1`. -/
theorem intrinsicDimension_add_bounds_of_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hB_id : intrinsicDimension B = 1) :
    1 ≤ intrinsicDimension (A + B) ∧ intrinsicDimension (A + B) ≤ intrinsicDimension A + 1 := by
  have hB_ne : B ≠ 0 := fun h0 ↦ by simp [h0] at hB_id
  exact ⟨one_le_intrinsicDimension_add_of_posSemidef_ne_zero hA hB hB_ne,
    by linarith [intrinsicDimension_add_sub_le_one_of_eq_one hA hB hB_id]⟩

/-- **Two-sided rank-one positive semidefinite bounds for the intrinsic dimension**:
if `A` and `B` are positive semidefinite and `B.rank = 1`, then
`1 ≤ intrinsicDimension (A + B) ≤ intrinsicDimension A + 1`. -/
theorem intrinsicDimension_add_bounds_of_rank_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hB_rank : B.rank = 1) :
    1 ≤ intrinsicDimension (A + B) ∧ intrinsicDimension (A + B) ≤ intrinsicDimension A + 1 :=
  ⟨one_le_intrinsicDimension_add_of_posSemidef_rank_one hA hB hB_rank,
    by linarith [intrinsicDimension_add_sub_le_one hA hB hB_rank]⟩

/-- When `A = 0` and `B` is positive semidefinite of rank `1`, both the lower and upper bounds
in the rank-one perturbation inequality hold with equality. -/
theorem intrinsicDimension_zero_add_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix n n 𝕜} (hB : B.PosSemidef) (hB_rank : B.rank = 1) :
    intrinsicDimension (0 + B) = 1 ∧
      intrinsicDimension (0 + B) = intrinsicDimension (0 : Matrix n n 𝕜) + 1 := by
  rw [zero_add, intrinsicDimension_eq_one_of_rank_eq_one_of_posSemidef hB hB_rank,
    intrinsicDimension_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- Concrete `n × n` (`n ≥ 4`) real diagonal counterexample showing that adding a rank-one
positive semidefinite matrix can lower the intrinsic dimension by strictly more than `1`. -/
theorem intrinsicDimension_add_rank_one_counterexample (n : ℕ) (hn : 4 ≤ n) (β : ℝ) (hβ : 1 < β) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val = 0 then (0 : ℝ) else 1
    let B : Matrix (Fin n) (Fin n) ℝ :=
      diagonal fun i : Fin n ↦ if i.val = 0 then β else 0
    A.PosSemidef ∧
      B.PosSemidef ∧
      B.rank = 1 ∧
      intrinsicDimension B = 1 ∧
      intrinsicDimension A = ((n - 1 : ℕ) : ℝ) ∧
      intrinsicDimension (A + B) = 1 + ((n - 1 : ℕ) : ℝ) / β ∧
      (((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) < β →
        intrinsicDimension (A + B) - intrinsicDimension A < -1) := by
  intro A B
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hA_psd : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by split_ifs <;> norm_num
  have hB_psd : B.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by split_ifs <;> linarith
  have hB_rank : B.rank = 1 := by
    rw [show B = diagonal (fun i : Fin n ↦ if i.val = 0 then β else 0) from rfl,
      Matrix.rank_diagonal]
    have hcard :
        Fintype.card {i : Fin n // (if i.val = 0 then β else 0) ≠ 0} = 1 := by
      rw [Fintype.card_subtype]
      have hfilt :
          Finset.univ.filter (fun i : Fin n ↦ (if i.val = 0 then β else 0) ≠ 0) =
            {(⟨0, by omega⟩ : Fin n)} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi
          by_contra hne
          have hval : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hval] at hi
        · rintro rfl
          simp [hβ0.ne']
      rw [hfilt, Finset.card_singleton]
    exact hcard
  have hB_id : intrinsicDimension B = 1 :=
    intrinsicDimension_eq_one_of_rank_eq_one_of_posSemidef hB_psd hB_rank
  have hA_id : intrinsicDimension A = ((n - 1 : ℕ) : ℝ) := by
    let dA : Fin n → ℝ := fun i ↦ if i.val = 0 then 0 else 1
    have hle (i : Fin n) : |dA i| ≤ 1 := by dsimp [dA]; split_ifs <;> norm_num
    have hatt : ∃ i : Fin n, |dA i| = 1 := ⟨⟨1, by omega⟩, by simp [dA]⟩
    rw [show A = diagonal dA from rfl,
      intrinsicDimension_diagonal_of_opNorm dA zero_le_one hle hatt]
    dsimp only [dA]
    rw [sum_fin_eq_zero_id (n := n) (by omega) 0 1]
    simp
  have hAB_diag : A + B = diagonal fun i : Fin n ↦ if i.val = 0 then β else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val = 0 <;> simp [A, B, hi]
    · simp [A, B, hij]
  have hAB_id : intrinsicDimension (A + B) = 1 + ((n - 1 : ℕ) : ℝ) / β := by
    let dAB : Fin n → ℝ := fun i ↦ if i.val = 0 then β else 1
    have hle (i : Fin n) : |dAB i| ≤ β := by
      dsimp [dAB]
      split_ifs
      · rw [abs_of_pos hβ0]
      · simpa using hβ.le
    have hatt : ∃ i : Fin n, |dAB i| = β := ⟨⟨0, by omega⟩, by simp [dAB, abs_of_pos hβ0]⟩
    rw [hAB_diag, show (fun i : Fin n ↦ if i.val = 0 then β else 1) = dAB from rfl,
      intrinsicDimension_diagonal_of_opNorm dAB hβ0.le hle hatt]
    dsimp only [dAB]
    rw [sum_fin_eq_zero_id (n := n) (by omega) β 1]
    have hβ_ne : β ≠ 0 := hβ0.ne'
    field_simp
  refine ⟨hA_psd, hB_psd, hB_rank, hB_id, hA_id, hAB_id, fun hgt ↦ ?_⟩
  rw [hAB_id, hA_id]
  have hn3 : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) - 2 = ((n - 3 : ℕ) : ℝ) := by
    have hnat : n - 1 = (n - 3) + 2 := by omega
    rw [hnat, Nat.cast_add]
    norm_num
  have hdiv_lt : ((n - 1 : ℕ) : ℝ) / β < ((n - 3 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hβ0]
    have h1 := (div_lt_iff₀ hn3).mp hgt
    linarith
  linarith

/-- For every `n ≥ 4`, there exist `n × n` real positive semidefinite matrices `A, B` with
`B.rank = 1` such that `intrinsicDimension (A + B) - intrinsicDimension A < -1`. -/
theorem exists_posSemidef_intrinsicDimension_add_sub_lt_neg_one (n : ℕ) (hn : 4 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ B.rank = 1 ∧
        intrinsicDimension (A + B) - intrinsicDimension A < -1 := by
  let β : ℝ := ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) + 1
  have hβ : 1 < β := by
    have hpos : 0 < ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    linarith
  have hgt : ((n - 1 : ℕ) : ℝ) / ((n - 3 : ℕ) : ℝ) < β := by dsimp [β]; linarith
  have hex := intrinsicDimension_add_rank_one_counterexample n hn β hβ
  exact ⟨_, _, hex.1, hex.2.1, hex.2.2.1, hex.2.2.2.2.2.2 hgt⟩

/-- In the rank-one perturbation counterexample, `intrinsicDimension (A + B) → 1` as `β → ∞`. -/
theorem tendsto_intrinsicDimension_add_rank_one_counterexample (n : ℕ) (hn : 4 ≤ n) :
    Tendsto
      (fun β : ℝ ↦
        intrinsicDimension
          ((diagonal fun i : Fin n ↦ if i.val = 0 then (0 : ℝ) else 1) +
            (diagonal fun i : Fin n ↦ if i.val = 0 then β else 0)))
      atTop (𝓝 1) := by
  have hdiv : Tendsto (fun β : ℝ ↦ ((n - 1 : ℕ) : ℝ) / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun β : ℝ ↦ (1 : ℝ) + ((n - 1 : ℕ) : ℝ) / β) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with β hβ
  have hβ1 : 1 < β := by linarith
  exact (intrinsicDimension_add_rank_one_counterexample n hn β hβ1).2.2.2.2.2.1.symm

end RankOnePerturbation

end Papers.arxiv_2407_21594
