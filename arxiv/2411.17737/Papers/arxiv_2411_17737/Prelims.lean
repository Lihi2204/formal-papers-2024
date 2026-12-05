module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia yaning, Shengyong Pan, "The Smith
   normal form of the Q-walk matrix of the Dynkin graph $A_n$", arXiv:2411.17737,
   https://arxiv.org/abs/2411.17737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2411_17737.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Section 2 Preliminaries: Equitable Partitions, Equivalence, and Walk Determinant

Formalization of Section 2 of Yaning Jia and Shengyong Pan,
*The Smith normal form of the $Q$-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`):

- **Example 2.1**: concrete evaluations of `W_Q(A_3)`, `overline{W_Q(A_3)}`, `W_Q(A_{10})`,
  and `overline{W_Q(A_{10})}`, together with `errata_ex2_1_entry_ne` witnessing that the `(5, 6)`
  entry of `W_Q(A_{10})` equals `1022` (printed as `1002` in the source).
- **Equitable partitions and Lemma 2.2**: intertwining identities `Q(A_n) * C_i = C_i * (B_i +
  overline{D(A_n)})` and the walk matrix reductions `leadingQWalkMatrixEven r R =
  walkMatrix (divisorMatrix1 r R + leadingDegMatrixEven r R)` and `leadingQWalkMatrixOdd
  hr R = walkMatrix (divisorMatrix2 r R + leadingDegMatrixOdd hr R)`.
- **Path reversal symmetry and Lemma 2.1**: unimodular `GL_n(ℤ)` equivalence between `W_Q(A_n)`
  and `overline{W_Q(A_n)} ⊕ O_{n - r}`, preserving rank and Smith normal form.
- **Lemma 2.3**: determinant and rank formulas for `walkMatrix M` in terms of eigenvectors of `Mᵀ`.
- **Two-divisibility and SNF reduction**: evenness of columns `j ≥ 1` of `Q(G)`-walk matrices and
  reduction of an `r × r` integer matrix with `(0, 0)` entry `1`, even columns `j ≥ 1`, and
  determinant `2^(r - 1)` to `Matrix.diagonal (snfDiagOneTwos r r)`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17737

open SimpleGraph Matrix

/-! ### 1. Example 2.1 -/

section Example21

/-- Source Example 2.1 matrix `W_Q(A_3)`. -/
def ex2_1_W3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 6
    | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 12
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 6
    | _, _ => 0

/-- Source Example 2.1 leading submatrix `overline{W_Q(A_3)}`. -/
def ex2_1_W3_bar : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 2
    | 1, 0 => 1 | 1, 1 => 4
    | _, _ => 0

/-- Verification of `W_Q(A_3)` in Example 2.1. -/
theorem qWalkMatrix_pathGraph_three : qWalkMatrix (pathGraph 3) ℤ = ex2_1_W3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Verification of `overline{W_Q(A_3)}` in Example 2.1. -/
theorem leadingQWalkMatrix_three : leadingQWalkMatrix 3 ℤ = ex2_1_W3_bar := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Entries of the leading `5 × 10` rows of `W_Q(A_{10})`. -/
def ex2_1_row10 (r : Fin 5) (c : Fin 10) : ℤ :=
  match r.val, c.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 6 | 0, 3 => 20 | 0, 4 => 70
  | 0, 5 => 252 | 0, 6 => 924 | 0, 7 => 3432 | 0, 8 => 12870 | 0, 9 => 48620
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 14 | 1, 3 => 50 | 1, 4 => 182
  | 1, 5 => 672 | 1, 6 => 2508 | 1, 7 => 9438 | 1, 8 => 35750 | 1, 9 => 136134
  | 2, 0 => 1 | 2, 1 => 4 | 2, 2 => 16 | 2, 3 => 62 | 2, 4 => 238
  | 2, 5 => 912 | 2, 6 => 3498 | 2, 7 => 13442 | 2, 8 => 51764 | 2, 9 => 199746
  | 3, 0 => 1 | 3, 1 => 4 | 3, 2 => 16 | 3, 3 => 64 | 3, 4 => 254
  | 3, 5 => 1002 | 3, 6 => 3938 | 3, 7 => 15442 | 3, 8 => 60468 | 3, 9 => 236568
  | 4, 0 => 1 | 4, 1 => 4 | 4, 2 => 16 | 4, 3 => 64 | 4, 4 => 256
  | 4, 5 => 1022 | 4, 6 => 4068 | 4, 7 => 16142 | 4, 8 => 63868 | 4, 9 => 252072
  | _, _ => 0

/-- Exact `10 × 10` `Q`-walk matrix `W_Q(A_{10})` (correcting the `(5, 6)` and `(6, 6)` entries from
`1002` to `1022`). -/
def ex2_1_W10 : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j ↦ ex2_1_row10 (evenPartition 5 i) j

/-- Source Example 2.1 leading submatrix `overline{W_Q(A_{10})}`. -/
def ex2_1_W10_bar : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ ex2_1_row10 i (Fin.castLE (by omega) j)

private lemma qWalkMatrix_pathGraph_ten_col (k : Fin 10) :
    (((pathGraph 10).signlessLapMatrix ℤ) ^ (k : ℕ)) *ᵥ (1 : Fin 10 → ℤ) =
      fun i ↦ ex2_1_W10 i k := by
  fin_cases k
  all_goals
    ext i
    fin_cases i <;> decide

/-- Verification of `W_Q(A_{10})` in Example 2.1. -/
theorem qWalkMatrix_pathGraph_ten : qWalkMatrix (pathGraph 10) ℤ = ex2_1_W10 := by
  ext i j
  exact congrFun (qWalkMatrix_pathGraph_ten_col j) i

/-- Verification of `overline{W_Q(A_{10})}` in Example 2.1. -/
theorem leadingQWalkMatrix_ten : leadingQWalkMatrix 10 ℤ = ex2_1_W10_bar := by
  ext i j
  rw [leadingQWalkMatrix_apply, qWalkMatrix_pathGraph_ten]
  fin_cases i <;> fin_cases j <;> decide

/-- Errata witness for Example 2.1: the `(5, 6)` entry (0-indexed `(4, 5)`) of `W_Q(A_{10})` is
`1022`, not `1002`. -/
theorem errata_ex2_1_entry_ne :
    qWalkMatrix (pathGraph 10) ℤ ⟨4, by decide⟩ ⟨5, by decide⟩ ≠ 1002 ∧
      qWalkMatrix (pathGraph 10) ℤ ⟨4, by decide⟩ ⟨5, by decide⟩ = 1022 := by
  rw [qWalkMatrix_pathGraph_ten]
  decide

end Example21

/-! ### 2. Equitable Partitions and Lemma 2.2 -/

section EquitableAndLemma22

/-- Leading `r × r` degree matrix `overline{D(A_{2r})}` reindexed by `Fin r`. -/
def leadingDegMatrixEven (r : ℕ) (R : Type*) [AddMonoidWithOne R] :
    Matrix (Fin r) (Fin r) R :=
  (leadingDegMatrix (2 * r) R).reindex
    (finCongr (halfCeil_two_mul r)) (finCongr (halfCeil_two_mul r))

/-- Definitional expansion of `leadingDegMatrixEven`. -/
theorem leadingDegMatrixEven_def (r : ℕ) (R : Type*) [AddMonoidWithOne R] :
    leadingDegMatrixEven r R =
      (leadingDegMatrix (2 * r) R).reindex
        (finCongr (halfCeil_two_mul r)) (finCongr (halfCeil_two_mul r)) :=
  rfl

/-- Leading `r × r` degree matrix `overline{D(A_{2r-1})}` (`1 ≤ r`) reindexed by `Fin r`. -/
def leadingDegMatrixOdd {r : ℕ} (hr : 1 ≤ r) (R : Type*) [AddMonoidWithOne R] :
    Matrix (Fin r) (Fin r) R :=
  (leadingDegMatrix (2 * r - 1) R).reindex
    (finCongr (halfCeil_two_mul_sub_one hr)) (finCongr (halfCeil_two_mul_sub_one hr))

/-- Definitional expansion of `leadingDegMatrixOdd`. -/
theorem leadingDegMatrixOdd_def {r : ℕ} (hr : 1 ≤ r) (R : Type*) [AddMonoidWithOne R] :
    leadingDegMatrixOdd hr R =
      (leadingDegMatrix (2 * r - 1) R).reindex
        (finCongr (halfCeil_two_mul_sub_one hr)) (finCongr (halfCeil_two_mul_sub_one hr)) :=
  rfl

/-- Leading `r × r` `Q`-walk matrix `overline{W_Q(A_{2r})}` reindexed by `Fin r`. -/
def leadingQWalkMatrixEven (r : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin r) (Fin r) R :=
  (leadingQWalkMatrix (2 * r) R).reindex
    (finCongr (halfCeil_two_mul r)) (finCongr (halfCeil_two_mul r))

/-- Definitional expansion of `leadingQWalkMatrixEven`. -/
theorem leadingQWalkMatrixEven_def (r : ℕ) (R : Type*) [Semiring R] :
    leadingQWalkMatrixEven r R =
      (leadingQWalkMatrix (2 * r) R).reindex
        (finCongr (halfCeil_two_mul r)) (finCongr (halfCeil_two_mul r)) :=
  rfl

/-- Leading `r × r` `Q`-walk matrix `overline{W_Q(A_{2r-1})}` (`1 ≤ r`) reindexed by `Fin r`. -/
def leadingQWalkMatrixOdd {r : ℕ} (hr : 1 ≤ r) (R : Type*) [Semiring R] :
    Matrix (Fin r) (Fin r) R :=
  (leadingQWalkMatrix (2 * r - 1) R).reindex
    (finCongr (halfCeil_two_mul_sub_one hr)) (finCongr (halfCeil_two_mul_sub_one hr))

/-- Definitional expansion of `leadingQWalkMatrixOdd`. -/
theorem leadingQWalkMatrixOdd_def {r : ℕ} (hr : 1 ≤ r) (R : Type*) [Semiring R] :
    leadingQWalkMatrixOdd hr R =
      (leadingQWalkMatrix (2 * r - 1) R).reindex
        (finCongr (halfCeil_two_mul_sub_one hr)) (finCongr (halfCeil_two_mul_sub_one hr)) :=
  rfl

private lemma neighborFinset_pathGraph (n : ℕ) (i : Fin n) :
    (pathGraph n).neighborFinset i =
      (if h1 : 0 < (i : ℕ) then ({⟨(i : ℕ) - 1, by omega⟩} : Finset (Fin n)) else ∅) ∪
        (if h2 : (i : ℕ) + 1 < n then ({⟨(i : ℕ) + 1, h2⟩} : Finset (Fin n)) else ∅) := by
  ext j
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union]
  split_ifs with h1 h2 h2 <;> simp only [Finset.notMem_empty, Finset.mem_singleton, or_false,
    false_or, Fin.ext_iff, iff_false, not_or] <;> omega

private lemma degree_pathGraph (n : ℕ) (i : Fin n) :
    (pathGraph n).degree i =
      (if 0 < (i : ℕ) then 1 else 0) + (if (i : ℕ) + 1 < n then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_pathGraph]
  split_ifs with h1 h2 h2
  · rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton]
      simp only [ne_eq, Fin.ext_iff]
      omega
  · simp
  · simp
  · simp

private lemma degree_pathGraph_rev (n : ℕ) (i : Fin n) :
    (pathGraph n).degree i.rev = (pathGraph n).degree i := by
  simp only [degree_pathGraph, Fin.val_rev]
  split_ifs <;> omega

private lemma degree_pathGraph_evenPartition (r : ℕ) (i : Fin (2 * r)) :
    (pathGraph (2 * r)).degree i =
      (pathGraph (2 * r)).degree
        (Fin.castLE (halfCeil_le (2 * r))
          (Fin.cast (halfCeil_two_mul r).symm (evenPartition r i))) := by
  by_cases hi : (i : ℕ) < r
  · rw [evenPartition_lt hi]
    rfl
  · have hi' : r ≤ (i : ℕ) := Nat.not_lt.mp hi
    rw [evenPartition_ge hi']
    have hrev : (⟨2 * r - 1 - (i : ℕ), by omega⟩ : Fin (2 * r)) = i.rev := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    change (pathGraph (2 * r)).degree i =
      (pathGraph (2 * r)).degree (⟨2 * r - 1 - (i : ℕ), by omega⟩ : Fin (2 * r))
    rw [hrev, degree_pathGraph_rev]

private lemma degree_pathGraph_oddPartition {r : ℕ} (hr : 1 ≤ r) (i : Fin (2 * r - 1)) :
    (pathGraph (2 * r - 1)).degree i =
      (pathGraph (2 * r - 1)).degree
        (Fin.castLE (halfCeil_le (2 * r - 1))
          (Fin.cast (halfCeil_two_mul_sub_one hr).symm (oddPartition r i))) := by
  by_cases hi : (i : ℕ) < r
  · rw [oddPartition_lt hi]
    rfl
  · have hi' : r ≤ (i : ℕ) := Nat.not_lt.mp hi
    rw [oddPartition_ge hi']
    have hrev : (⟨2 * r - 2 - (i : ℕ), by omega⟩ : Fin (2 * r - 1)) = i.rev := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    change (pathGraph (2 * r - 1)).degree i =
      (pathGraph (2 * r - 1)).degree (⟨2 * r - 2 - (i : ℕ), by omega⟩ : Fin (2 * r - 1))
    rw [hrev, degree_pathGraph_rev]

/-- Intertwining of the degree matrix `D(A_{2r})` with the characteristic matrix `C₁`:
`D(A_{2r}) * C₁ = C₁ * overline{D(A_{2r})}`. -/
theorem degMatrix_pathGraph_mul_charMatrix1 (r : ℕ) (R : Type*) [Semiring R] :
    (pathGraph (2 * r)).degMatrix R * charMatrix1 r R =
      charMatrix1 r R * leadingDegMatrixEven r R := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [SimpleGraph.degMatrix, Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (evenPartition r i)
      (fun l _ hl ↦ by simp [Ne.symm hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [SimpleGraph.degMatrix, diagonal_apply, ↓reduceIte, charMatrix1_apply,
    leadingDegMatrixEven, Matrix.reindex_apply, finCongr_symm]
  split_ifs with hik
  · subst hik
    rw [degree_pathGraph_evenPartition]
    simp [SimpleGraph.degMatrix]
  · have hne : Fin.castLE (halfCeil_le (2 * r))
        (Fin.cast (halfCeil_two_mul r).symm (evenPartition r i)) ≠
        Fin.castLE (halfCeil_le (2 * r)) (Fin.cast (halfCeil_two_mul r).symm k) := by
      intro h
      exact hik (Fin.ext (congrArg (Fin.val : Fin (2 * r) → ℕ) h))
    simp [SimpleGraph.degMatrix, hne]

/-- Intertwining of the degree matrix `D(A_{2r-1})` with the characteristic matrix `C₂`:
`D(A_{2r-1}) * C₂ = C₂ * overline{D(A_{2r-1})}`. -/
theorem degMatrix_pathGraph_mul_charMatrix2 {r : ℕ} (hr : 1 ≤ r) (R : Type*) [Semiring R] :
    (pathGraph (2 * r - 1)).degMatrix R * charMatrix2 r R =
      charMatrix2 r R * leadingDegMatrixOdd hr R := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [SimpleGraph.degMatrix, Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (oddPartition r i)
      (fun l _ hl ↦ by simp [Ne.symm hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [SimpleGraph.degMatrix, diagonal_apply, ↓reduceIte, charMatrix2_apply,
    leadingDegMatrixOdd, Matrix.reindex_apply, finCongr_symm]
  split_ifs with hik
  · subst hik
    rw [degree_pathGraph_oddPartition hr]
    simp [SimpleGraph.degMatrix]
  · have hne : Fin.castLE (halfCeil_le (2 * r - 1))
        (Fin.cast (halfCeil_two_mul_sub_one hr).symm (oddPartition r i)) ≠
        Fin.castLE (halfCeil_le (2 * r - 1)) (Fin.cast (halfCeil_two_mul_sub_one hr).symm k) := by
      intro h
      exact hik (Fin.ext (congrArg (Fin.val : Fin (2 * r - 1) → ℕ) h))
    simp [SimpleGraph.degMatrix, hne]

private lemma adjMatrix_mul_char_entry {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin n → Fin r) (R : Type*) [Semiring R] (i : Fin n) (k : Fin r) :
    (G.adjMatrix R * Matrix.of fun j l ↦ if π j = l then (1 : R) else 0) i k =
      ∑ j ∈ G.neighborFinset i, if π j = k then (1 : R) else 0 := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_neighborFinset] at hj
    simp [SimpleGraph.adjMatrix_apply, hj]
  · intro j _ hj
    rw [mem_neighborFinset] at hj
    simp [SimpleGraph.adjMatrix_apply, hj]

private lemma evenPartition_mk_lt {r x : ℕ} (hx : x < 2 * r) (hxr : x < r) :
    evenPartition r ⟨x, hx⟩ = ⟨x, hxr⟩ :=
  evenPartition_lt (i := ⟨x, hx⟩) hxr

private lemma evenPartition_mk_ge {r x y : ℕ} (hx : x < 2 * r) (hxr : r ≤ x)
    (hy : y = 2 * r - 1 - x) (hyr : y < r) :
    evenPartition r ⟨x, hx⟩ = ⟨y, hyr⟩ := by
  rw [evenPartition_ge (i := ⟨x, hx⟩) hxr]
  exact Fin.ext hy.symm

private lemma oddPartition_mk_lt {r x : ℕ} (hx : x < 2 * r - 1) (hxr : x < r) :
    oddPartition r ⟨x, hx⟩ = ⟨x, hxr⟩ :=
  oddPartition_lt (i := ⟨x, hx⟩) hxr

private lemma oddPartition_mk_ge {r x y : ℕ} (hx : x < 2 * r - 1) (hxr : r ≤ x)
    (hy : y = 2 * r - 2 - x) (hyr : y < r) :
    oddPartition r ⟨x, hx⟩ = ⟨y, hyr⟩ := by
  rw [oddPartition_ge (i := ⟨x, hx⟩) hxr]
  exact Fin.ext hy.symm

private lemma divisorMatrix1_apply_ifs (r : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin r) :
    divisorMatrix1 r R i j =
      if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) + 1 = i then 1
      else if (i : ℕ) + 1 = r ∧ i = j then 1
      else 0 := by
  by_cases h1 : (i : ℕ) + 1 = j
  · simp [divisorMatrix1_apply, h1]
  · by_cases h2 : (j : ℕ) + 1 = i
    · simp [divisorMatrix1_apply, h1, h2]
    · by_cases h3 : (i : ℕ) + 1 = r ∧ i = j
      · simp [divisorMatrix1_apply, h3]
      · simp [divisorMatrix1_apply, h1, h2, h3]

/-- Intertwining of the adjacency matrix `A(A_{2r})` with `C₁`: `A(A_{2r}) * C₁ = C₁ * B₁`. -/
theorem adjMatrix_pathGraph_mul_charMatrix1 (r : ℕ) (R : Type*) [Semiring R] :
    (pathGraph (2 * r)).adjMatrix R * charMatrix1 r R =
      charMatrix1 r R * divisorMatrix1 r R := by
  ext i k
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 i
  rcases i with ⟨iv, hiv⟩
  rcases k with ⟨kv, hkv⟩
  have hlhs : ((pathGraph (2 * r)).adjMatrix R * charMatrix1 r R) ⟨iv, hiv⟩ ⟨kv, hkv⟩ =
      ∑ j ∈ (pathGraph (2 * r)).neighborFinset ⟨iv, hiv⟩,
        if evenPartition r j = ⟨kv, hkv⟩ then (1 : R) else 0 :=
    adjMatrix_mul_char_entry (pathGraph (2 * r)) (evenPartition r) R ⟨iv, hiv⟩ ⟨kv, hkv⟩
  have hrhs : (charMatrix1 r R * divisorMatrix1 r R) ⟨iv, hiv⟩ ⟨kv, hkv⟩ =
      divisorMatrix1 r R (evenPartition r ⟨iv, hiv⟩) ⟨kv, hkv⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (evenPartition r ⟨iv, hiv⟩)]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs, neighborFinset_pathGraph]
  dsimp only
  rcases Nat.eq_zero_or_pos iv with rfl | h1
  · have h2 : 1 < 2 * r := by omega
    simp only [lt_self_iff_false, h2, ↓reduceDIte, Finset.empty_union, Finset.sum_singleton]
    by_cases h1r : 1 < r
    · rw [evenPartition_mk_lt hiv hr, evenPartition_mk_lt h2 h1r]
      simp only [divisorMatrix1_apply_ifs, Fin.ext_iff]
      split_ifs <;> first | simp | (exfalso; omega)
    · have hr1 : r = 1 := by omega
      subst hr1
      have hkv0 : kv = 0 := by omega
      subst hkv0
      simp [divisorMatrix1_apply]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : iv + 1 < 2 * r
    · simp only [h2, ↓reduceDIte]
      rw [Finset.sum_union]
      · simp only [Finset.sum_singleton]
        by_cases hlt : iv + 1 < r
        · rw [evenPartition_mk_lt hiv (by omega), evenPartition_mk_lt _ (by omega),
            evenPartition_mk_lt h2 hlt]
          simp only [divisorMatrix1_apply_ifs, Fin.ext_iff]
          split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
        · by_cases heq : iv + 1 = r
          · rw [evenPartition_mk_lt hiv (by omega), evenPartition_mk_lt _ (by omega),
              evenPartition_mk_ge h2 (by omega) (y := iv) (by omega) (by omega)]
            simp only [divisorMatrix1_apply_ifs, Fin.ext_iff]
            split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
          · by_cases heq2 : iv = r
            · obtain rfl : iv = r := heq2
              have hr2 : 2 ≤ iv := by omega
              rw [evenPartition_mk_ge hiv le_rfl (y := iv - 1) (by omega) (by omega),
                evenPartition_mk_ge h2 (by omega) (y := iv - 2) (by omega) (by omega),
                evenPartition_mk_lt _ (by omega)]
              simp only [divisorMatrix1_apply_ifs, Fin.ext_iff]
              split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
            · rw [evenPartition_mk_ge hiv (by omega) (y := 2 * r - 1 - iv) rfl (by omega),
                evenPartition_mk_ge _ (by omega) (y := 2 * r - 1 - iv + 1) (by omega) (by omega),
                evenPartition_mk_ge h2 (by omega) (y := 2 * r - 1 - iv - 1) (by omega) (by omega)]
              simp only [divisorMatrix1_apply_ifs, Fin.ext_iff]
              split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
      · rw [Finset.disjoint_singleton]
        simp only [ne_eq, Fin.ext_iff]
        omega
    · simp only [h2, ↓reduceDIte, Finset.union_empty, Finset.sum_singleton]
      have hiv_end : iv = 2 * r - 1 := by omega
      subst iv
      by_cases hr1 : r = 1
      · subst hr1
        have hkv0 : kv = 0 := by omega
        subst hkv0
        simp [divisorMatrix1_apply]
      · have hr2 : 2 ≤ r := by omega
        rw [evenPartition_mk_ge hiv (by omega) (y := 0) (by omega) hr,
          evenPartition_mk_ge _ (by omega) (y := 1) (by omega) (by omega)]
        simp only [divisorMatrix1_apply_ifs, Fin.ext_iff]
        split_ifs <;> first | simp | (exfalso; omega)

/-- Intertwining of the adjacency matrix `A(A_{2r-1})` with `C₂`: `A(A_{2r-1}) * C₂ = C₂ * B₂`. -/
theorem adjMatrix_pathGraph_mul_charMatrix2 (r : ℕ) (R : Type*) [Semiring R] :
    (pathGraph (2 * r - 1)).adjMatrix R * charMatrix2 r R =
      charMatrix2 r R * divisorMatrix2 r R := by
  ext i k
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 k
  rcases i with ⟨iv, hiv⟩
  rcases k with ⟨kv, hkv⟩
  have hlhs : ((pathGraph (2 * r - 1)).adjMatrix R * charMatrix2 r R) ⟨iv, hiv⟩ ⟨kv, hkv⟩ =
      ∑ j ∈ (pathGraph (2 * r - 1)).neighborFinset ⟨iv, hiv⟩,
        if oddPartition r j = ⟨kv, hkv⟩ then (1 : R) else 0 :=
    adjMatrix_mul_char_entry (pathGraph (2 * r - 1)) (oddPartition r) R ⟨iv, hiv⟩ ⟨kv, hkv⟩
  have hrhs : (charMatrix2 r R * divisorMatrix2 r R) ⟨iv, hiv⟩ ⟨kv, hkv⟩ =
      divisorMatrix2 r R (oddPartition r ⟨iv, hiv⟩) ⟨kv, hkv⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (oddPartition r ⟨iv, hiv⟩)]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs, neighborFinset_pathGraph]
  dsimp only
  rcases Nat.eq_zero_or_pos iv with rfl | h1
  · simp only [lt_self_iff_false, ↓reduceDIte, Finset.empty_union]
    by_cases h2 : 1 < 2 * r - 1
    · simp only [h2, ↓reduceDIte, Finset.sum_singleton]
      rw [oddPartition_mk_lt hiv hr, oddPartition_mk_lt h2 (by omega)]
      simp only [divisorMatrix2_apply, Fin.ext_iff]
      split_ifs <;> first | simp | (exfalso; omega)
    · have hr1 : r = 1 := by omega
      subst hr1
      have hkv0 : kv = 0 := by omega
      subst hkv0
      simp [divisorMatrix2_apply]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : iv + 1 < 2 * r - 1
    · simp only [h2, ↓reduceDIte]
      rw [Finset.sum_union]
      · simp only [Finset.sum_singleton]
        by_cases hlt : iv + 1 < r
        · rw [oddPartition_mk_lt hiv (by omega), oddPartition_mk_lt _ (by omega),
            oddPartition_mk_lt h2 hlt]
          simp only [divisorMatrix2_apply, Fin.ext_iff]
          split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
        · by_cases heq : iv + 1 = r
          · rw [oddPartition_mk_lt hiv (by omega), oddPartition_mk_lt _ (by omega),
              oddPartition_mk_ge h2 (by omega) (y := iv - 1) (by omega) (by omega)]
            simp only [divisorMatrix2_apply, Fin.ext_iff]
            split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
          · by_cases heq2 : iv = r
            · obtain rfl : iv = r := heq2
              have hr2 : 2 ≤ iv := by omega
              rw [oddPartition_mk_ge hiv le_rfl (y := iv - 2) (by omega) (by omega),
                oddPartition_mk_ge h2 (by omega) (y := iv - 3) (by omega) (by omega),
                oddPartition_mk_lt _ (by omega)]
              simp only [divisorMatrix2_apply, Fin.ext_iff]
              split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
            · rw [oddPartition_mk_ge hiv (by omega) (y := 2 * r - 2 - iv) rfl (by omega),
                oddPartition_mk_ge _ (by omega) (y := 2 * r - 2 - iv + 1) (by omega) (by omega),
                oddPartition_mk_ge h2 (by omega) (y := 2 * r - 2 - iv - 1) (by omega) (by omega)]
              simp only [divisorMatrix2_apply, Fin.ext_iff]
              split_ifs <;> first | (simp [one_add_one_eq_two]; done) | (exfalso; omega)
      · rw [Finset.disjoint_singleton]
        simp only [ne_eq, Fin.ext_iff]
        omega
    · simp only [h2, ↓reduceDIte, Finset.union_empty, Finset.sum_singleton]
      have hiv_end : iv = 2 * r - 2 := by omega
      subst iv
      by_cases hr2 : r = 2
      · subst hr2
        interval_cases kv <;> simp [divisorMatrix2_apply]
      · have hr3 : 3 ≤ r := by omega
        rw [oddPartition_mk_ge hiv (by omega) (y := 0) (by omega) hr,
          oddPartition_mk_ge _ (by omega) (y := 1) (by omega) (by omega)]
        simp only [divisorMatrix2_apply, Fin.ext_iff]
        split_ifs <;> first | simp | (exfalso; omega)

/-- Intertwining of `Q(A_{2r})` with `C₁`: `Q(A_{2r}) * C₁ = C₁ * (B₁ + overline{D(A_{2r})})`. -/
theorem signlessLapMatrix_pathGraph_mul_charMatrix1 (r : ℕ) (R : Type*) [Semiring R] :
    (pathGraph (2 * r)).signlessLapMatrix R * charMatrix1 r R =
      charMatrix1 r R * (divisorMatrix1 r R + leadingDegMatrixEven r R) := by
  rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mul, Matrix.mul_add,
    degMatrix_pathGraph_mul_charMatrix1, adjMatrix_pathGraph_mul_charMatrix1, add_comm]

/-- Intertwining of `Q(A_{2r-1})` with `C₂`:
`Q(A_{2r-1}) * C₂ = C₂ * (B₂ + overline{D(A_{2r-1})})`. -/
theorem signlessLapMatrix_pathGraph_mul_charMatrix2 {r : ℕ} (hr : 1 ≤ r) (R : Type*) [Semiring R] :
    (pathGraph (2 * r - 1)).signlessLapMatrix R * charMatrix2 r R =
      charMatrix2 r R * (divisorMatrix2 r R + leadingDegMatrixOdd hr R) := by
  rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mul, Matrix.mul_add,
    degMatrix_pathGraph_mul_charMatrix2 hr, adjMatrix_pathGraph_mul_charMatrix2, add_comm]

/-- Power intertwining for `Q(A_{2r})`:
`Q(A_{2r})^k * C₁ = C₁ * (B₁ + overline{D(A_{2r})})^k`. -/
theorem signlessLapMatrix_pathGraph_pow_mul_charMatrix1 (r : ℕ) (R : Type*) [Semiring R] (k : ℕ) :
    ((pathGraph (2 * r)).signlessLapMatrix R ^ k) * charMatrix1 r R =
      charMatrix1 r R * ((divisorMatrix1 r R + leadingDegMatrixEven r R) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      signlessLapMatrix_pathGraph_mul_charMatrix1, Matrix.mul_assoc, ← pow_succ']

/-- Power intertwining for `Q(A_{2r-1})`:
`Q(A_{2r-1})^k * C₂ = C₂ * (B₂ + overline{D(A_{2r-1})})^k`. -/
theorem signlessLapMatrix_pathGraph_pow_mul_charMatrix2 {r : ℕ} (hr : 1 ≤ r) (R : Type*)
    [Semiring R] (k : ℕ) :
    ((pathGraph (2 * r - 1)).signlessLapMatrix R ^ k) * charMatrix2 r R =
      charMatrix2 r R * ((divisorMatrix2 r R + leadingDegMatrixOdd hr R) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      signlessLapMatrix_pathGraph_mul_charMatrix2 hr, Matrix.mul_assoc, ← pow_succ']

/-- `C₁ *ᵥ e_r = e_{2r}`. -/
theorem charMatrix1_mulVec_one (r : ℕ) (R : Type*) [Semiring R] :
    charMatrix1 r R *ᵥ (1 : Fin r → R) = (1 : Fin (2 * r) → R) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (evenPartition r i)]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `C₂ *ᵥ e_r = e_{2r - 1}`. -/
theorem charMatrix2_mulVec_one (r : ℕ) (R : Type*) [Semiring R] :
    charMatrix2 r R *ᵥ (1 : Fin r → R) = (1 : Fin (2 * r - 1) → R) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (oddPartition r i)]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Column action identity for `Q(A_{2r})^k *ᵥ e_{2r}`:
`Q(A_{2r})^k *ᵥ e_{2r} = C₁ *ᵥ ((B₁ + overline{D(A_{2r})})^k *ᵥ e_r)`. -/
theorem signlessLapMatrix_pathGraph_even_pow_mulVec_one (r : ℕ) (R : Type*) [Semiring R] (k : ℕ) :
    ((pathGraph (2 * r)).signlessLapMatrix R ^ k) *ᵥ (1 : Fin (2 * r) → R) =
      charMatrix1 r R *ᵥ
        (((divisorMatrix1 r R + leadingDegMatrixEven r R) ^ k) *ᵥ (1 : Fin r → R)) := by
  rw [← charMatrix1_mulVec_one r R, Matrix.mulVec_mulVec,
    signlessLapMatrix_pathGraph_pow_mul_charMatrix1, ← Matrix.mulVec_mulVec]

/-- Column action identity for `Q(A_{2r-1})^k *ᵥ e_{2r-1}`:
`Q(A_{2r-1})^k *ᵥ e_{2r-1} = C₂ *ᵥ ((B₂ + overline{D(A_{2r-1})})^k *ᵥ e_r)`. -/
theorem signlessLapMatrix_pathGraph_odd_pow_mulVec_one {r : ℕ} (hr : 1 ≤ r) (R : Type*)
    [Semiring R] (k : ℕ) :
    ((pathGraph (2 * r - 1)).signlessLapMatrix R ^ k) *ᵥ (1 : Fin (2 * r - 1) → R) =
      charMatrix2 r R *ᵥ
        (((divisorMatrix2 r R + leadingDegMatrixOdd hr R) ^ k) *ᵥ (1 : Fin r → R)) := by
  rw [← charMatrix2_mulVec_one r R, Matrix.mulVec_mulVec,
    signlessLapMatrix_pathGraph_pow_mul_charMatrix2 hr, ← Matrix.mulVec_mulVec]

/-- **Lemma 2.2 (a)** (`arXiv:2411.17737`): for `n = 2 * r`,
`overline{W_Q(A_{2r})} = W(B₁ + overline{D(A_{2r})})`. -/
theorem leadingQWalkMatrix_even_eq (r : ℕ) (R : Type*) [Semiring R] :
    leadingQWalkMatrixEven r R =
      walkMatrix (divisorMatrix1 r R + leadingDegMatrixEven r R) := by
  ext i j
  simp only [leadingQWalkMatrixEven, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm]
  rw [leadingQWalkMatrix_apply, qWalkMatrix_apply,
    signlessLapMatrix_pathGraph_even_pow_mulVec_one, walkMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Lemma 2.2 (b)** (`arXiv:2411.17737`): for `n = 2 * r - 1` (`1 ≤ r`),
`overline{W_Q(A_{2r-1})} = W(B₂ + overline{D(A_{2r-1})})`. -/
theorem leadingQWalkMatrix_odd_eq {r : ℕ} (hr : 1 ≤ r) (R : Type*) [Semiring R] :
    leadingQWalkMatrixOdd hr R =
      walkMatrix (divisorMatrix2 r R + leadingDegMatrixOdd hr R) := by
  ext i j
  simp only [leadingQWalkMatrixOdd, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm]
  rw [leadingQWalkMatrix_apply, qWalkMatrix_apply,
    signlessLapMatrix_pathGraph_odd_pow_mulVec_one hr, walkMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (Finset.mem_univ _) h

end EquitableAndLemma22

/-! ### 3. Path Reversal Symmetry and Lemma 2.1 -/

section ReversalAndLemma21

/-- The signless Laplacian `Q(A_n)` is invariant under vertex reversal `Fin.revPerm`. -/
theorem reindex_revPerm_signlessLapMatrix_pathGraph (n : ℕ) (R : Type*) [AddMonoidWithOne R] :
    ((pathGraph n).signlessLapMatrix R).reindex Fin.revPerm Fin.revPerm =
      (pathGraph n).signlessLapMatrix R := by
  ext i j
  have h := congrFun (congrFun ((TauCeti.pathGraphRevIso n).reindex_signlessLapMatrix R) i) j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h ⊢
  have hsymm : ∀ x : Fin n, (↑(TauCeti.pathGraphRevIso n) : Fin n ≃ Fin n).symm x = x.rev :=
    fun x ↦ (Equiv.symm_apply_eq _).mpr (by simp [TauCeti.pathGraphRevIso_apply])
  rw [hsymm i, hsymm j] at h
  exact h

/-- Every power `Q(A_n)^k` is invariant under vertex reversal `Fin.revPerm`. -/
theorem reindex_revPerm_signlessLapMatrix_pathGraph_pow (n : ℕ) (R : Type*) [Semiring R] (k : ℕ) :
    (((pathGraph n).signlessLapMatrix R) ^ k).reindex Fin.revPerm Fin.revPerm =
      ((pathGraph n).signlessLapMatrix R) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
  | succ k ih =>
    rw [pow_succ]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    have hstep : ∑ l : Fin n,
        ((pathGraph n).signlessLapMatrix R ^ k) (Fin.revPerm.symm i) (Fin.revPerm.symm l) *
          (pathGraph n).signlessLapMatrix R (Fin.revPerm.symm l) (Fin.revPerm.symm j) =
        ∑ l : Fin n,
          ((pathGraph n).signlessLapMatrix R ^ k) i l * (pathGraph n).signlessLapMatrix R l j := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 := congrFun (congrFun ih i) l
      have h2 := congrFun (congrFun (reindex_revPerm_signlessLapMatrix_pathGraph n R) l) j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h1 h2
      rw [h1, h2]
    rw [← hstep]
    exact (Equiv.sum_comp Fin.revPerm.symm
      (fun l ↦ ((pathGraph n).signlessLapMatrix R ^ k) (Fin.revPerm.symm i) l *
        (pathGraph n).signlessLapMatrix R l (Fin.revPerm.symm j))).symm

/-- Row symmetry of `W_Q(A_n)`: the `i.rev`-th row and `i`-th row of `W_Q(A_n)` are identical. -/
theorem qWalkMatrix_pathGraph_rev (n : ℕ) (R : Type*) [Semiring R] (i j : Fin n) :
    qWalkMatrix (pathGraph n) R i.rev j = qWalkMatrix (pathGraph n) R i j := by
  simp only [qWalkMatrix_apply]
  have hpow := reindex_revPerm_signlessLapMatrix_pathGraph_pow n R (j : ℕ)
  have hent : ∀ l : Fin n, ((pathGraph n).signlessLapMatrix R ^ (j : ℕ)) i.rev l.rev =
      ((pathGraph n).signlessLapMatrix R ^ (j : ℕ)) i l := by
    intro l
    have h1 := congrFun (congrFun hpow i.rev) l.rev
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h1
    simpa using h1.symm
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [hent l]

private lemma cayley_hamilton_pow_span {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) :
    ∃ c : Fin r → ℤ, M ^ k = ∑ j : Fin r, c j • M ^ (j : ℕ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
  · have : NeZero r := ⟨hr.ne'⟩
    let p : Polynomial ℤ := M.charpoly
    have hp_monic : p.Monic := Matrix.charpoly_monic M
    have hp_deg : p.natDegree = r := by
      simp [p]
    have hp_eval : Polynomial.aeval M p = 0 := Matrix.aeval_self_charpoly M
    have hp_sum : p = Polynomial.X ^ r +
        ∑ j : Fin r, Polynomial.C (p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      have h1 := Polynomial.as_sum_range' p (r + 1) (by omega)
      rw [Finset.sum_range_succ, ← hp_deg, Polynomial.coeff_natDegree, hp_monic.leadingCoeff] at h1
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, hp_deg, add_comm,
        ← Fin.sum_univ_eq_sum_range] at h1
      exact h1
    have hMr : M ^ r = ∑ j : Fin r, (-p.coeff (j : ℕ)) • M ^ (j : ℕ) := by
      have h2 := congrArg (Polynomial.aeval M) hp_sum
      rw [hp_eval, map_add, map_pow, Polynomial.aeval_X, map_sum] at h2
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Matrix.algebraMap_eq_diagonal] at h2
      have h3 : ∑ x : Fin r, p.coeff (x : ℕ) • M ^ (x : ℕ) =
          ∑ x : Fin r, diagonal (algebraMap ℤ (Fin r → ℤ) (p.coeff (x : ℕ))) * M ^ (x : ℕ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ext a b
        simp [Matrix.mul_apply, diagonal_apply]
      rw [← h3] at h2
      calc
        M ^ r = M ^ r + ∑ x : Fin r, p.coeff (x : ℕ) • M ^ (x : ℕ) -
            ∑ x : Fin r, p.coeff (x : ℕ) • M ^ (x : ℕ) := by abel
        _ = 0 - ∑ x : Fin r, p.coeff (x : ℕ) • M ^ (x : ℕ) := by rw [← h2]
        _ = ∑ j : Fin r, (-p.coeff (j : ℕ)) • M ^ (j : ℕ) := by
            rw [zero_sub, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul]
    induction k with
    | zero =>
      refine ⟨Pi.single ⟨0, hr⟩ 1, ?_⟩
      rw [Finset.sum_eq_single ⟨0, hr⟩]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      have hstep : M ^ (k + 1) =
          ∑ j : Fin r, c j • (if hj : (j : ℕ) + 1 < r then M ^ ((j : ℕ) + 1) else M ^ r) := by
        rw [pow_succ, hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, ← pow_succ]
        by_cases hj : (j : ℕ) + 1 < r
        · simp [hj]
        · have heq : (j : ℕ) + 1 = r := by omega
          simp [heq]
      refine ⟨fun t ↦
        (if ht : 0 < (t : ℕ) then c ⟨(t : ℕ) - 1, by omega⟩ else 0) +
          c ⟨r - 1, by omega⟩ * (-p.coeff (t : ℕ)), ?_⟩
      rw [hstep]
      simp_rw [add_smul, Finset.sum_add_distrib, mul_smul]
      rw [← Finset.smul_sum, ← hMr]
      have hsplit : (∑ j : Fin r,
          c j • if hj : (j : ℕ) + 1 < r then M ^ ((j : ℕ) + 1) else M ^ r) =
          (∑ t : Fin r,
            (if ht : 0 < (t : ℕ) then c ⟨(t : ℕ) - 1, by omega⟩ else 0) • M ^ (t : ℕ)) +
            c ⟨r - 1, by omega⟩ • M ^ r := by
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hhead : (if ht : 0 < ((0 : Fin (m + 1)) : ℕ) then
            c ⟨((0 : Fin (m + 1)) : ℕ) - 1, by omega⟩ else 0) •
            M ^ ((0 : Fin (m + 1)) : ℕ) = 0 := by
          simp
        rw [hhead, zero_add]
        have hbody : (∑ i : Fin m,
            c i.castSucc • if hj : (i.castSucc : ℕ) + 1 < m + 1 then
              M ^ ((i.castSucc : ℕ) + 1) else M ^ (m + 1)) =
            ∑ i : Fin m,
              (if ht : 0 < (i.succ : ℕ) then c ⟨(i.succ : ℕ) - 1, by omega⟩ else 0) •
                M ^ (i.succ : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_castSucc, Nat.succ_lt_succ i.isLt, ↓reduceDIte, Fin.val_succ,
            Nat.succ_pos, Nat.add_sub_cancel]
          rfl
        have htail : c (Fin.last m) •
            (if hj : (Fin.last m : ℕ) + 1 < m + 1 then
              M ^ ((Fin.last m : ℕ) + 1) else M ^ (m + 1)) =
            c ⟨m + 1 - 1, by omega⟩ • M ^ (m + 1) := by
          have hnot : ¬ (Fin.last m : ℕ) + 1 < m + 1 := by simp
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]
          rfl
        rw [hbody, htail]
      exact hsplit

/-- Every column of `W_Q(A_n)` over `ℤ` is an integer linear combination of the first
`r = halfCeil n` columns. -/
theorem exists_qWalkMatrix_col_combination (n : ℕ) (k : Fin n) :
    ∃ c : Fin (halfCeil n) → ℤ,
      ∀ i : Fin n,
        qWalkMatrix (pathGraph n) ℤ i k =
          ∑ j : Fin (halfCeil n),
            qWalkMatrix (pathGraph n) ℤ i (Fin.castLE (halfCeil_le n) j) * c j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 k
  · rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hn2r : n = 2 * r := by omega
      subst hn2r
      let B : Matrix (Fin r) (Fin r) ℤ := divisorMatrix1 r ℤ + leadingDegMatrixEven r ℤ
      obtain ⟨c0, hc0⟩ := cayley_hamilton_pow_span B (k : ℕ)
      have hvec : ((pathGraph (2 * r)).signlessLapMatrix ℤ ^ (k : ℕ)) *ᵥ (1 : Fin (2 * r) → ℤ) =
          ∑ j : Fin r, c0 j • (((pathGraph (2 * r)).signlessLapMatrix ℤ ^ (j : ℕ)) *ᵥ
            (1 : Fin (2 * r) → ℤ)) := by
        conv_lhs => rw [signlessLapMatrix_pathGraph_even_pow_mulVec_one, hc0, Matrix.sum_mulVec,
          Matrix.mulVec_sum]
        ext i
        rw [Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congrFun (signlessLapMatrix_pathGraph_even_pow_mulVec_one r ℤ (j : ℕ)) i
        simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hj]
      refine ⟨fun j ↦ c0 (j.cast (halfCeil_two_mul r)), fun i ↦ ?_⟩
      simp only [qWalkMatrix_apply]
      rw [hvec, Finset.sum_apply]
      rw [← Equiv.sum_comp (finCongr (halfCeil_two_mul r))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    · have hr1 : 1 ≤ r + 1 := by omega
      have hn2r : n = 2 * (r + 1) - 1 := by omega
      subst hn2r
      let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
        divisorMatrix2 (r + 1) ℤ + leadingDegMatrixOdd hr1 ℤ
      obtain ⟨c0, hc0⟩ := cayley_hamilton_pow_span B (k : ℕ)
      have hvec : ((pathGraph (2 * (r + 1) - 1)).signlessLapMatrix ℤ ^ (k : ℕ)) *ᵥ
          (1 : Fin (2 * (r + 1) - 1) → ℤ) =
          ∑ j : Fin (r + 1), c0 j •
            (((pathGraph (2 * (r + 1) - 1)).signlessLapMatrix ℤ ^ (j : ℕ)) *ᵥ
              (1 : Fin (2 * (r + 1) - 1) → ℤ)) := by
        conv_lhs => rw [signlessLapMatrix_pathGraph_odd_pow_mulVec_one hr1, hc0, Matrix.sum_mulVec,
          Matrix.mulVec_sum]
        ext i
        rw [Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congrFun (signlessLapMatrix_pathGraph_odd_pow_mulVec_one hr1 ℤ (j : ℕ)) i
        simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hj]
      refine ⟨fun j ↦ c0 (j.cast (halfCeil_two_mul_sub_one hr1)), fun i ↦ ?_⟩
      simp only [qWalkMatrix_apply]
      rw [hvec, Finset.sum_apply]
      rw [← Equiv.sum_comp (finCongr (halfCeil_two_mul_sub_one hr1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]

/-- **Lemma 2.1** (`arXiv:2411.17737`): `W_Q(A_n)` and `overline{W_Q(A_n)} ⊕ O_{n - r}` are
unimodularly equivalent over `ℤ` (`U * W_Q(A_n) * V = overline{W_Q(A_n)} ⊕ O_{n - r}` with
`U.det = 1` and `V.det = 1`), hence share the same rank and Smith normal form. -/
theorem exists_gl_equiv_qWalkMatrix_pathGraph_blockPadZero (n : ℕ) :
    ∃ U V : Matrix (Fin n) (Fin n) ℤ,
      U.det = 1 ∧ V.det = 1 ∧
        U * qWalkMatrix (pathGraph n) ℤ * V =
          (blockPadZero (leadingQWalkMatrix n ℤ) (n - halfCeil n)).reindex
            (finCongr (Nat.add_sub_of_le (halfCeil_le n)))
            (finCongr (Nat.add_sub_of_le (halfCeil_le n))) := by
  let r := halfCeil n
  have hr : r ≤ n := halfCeil_le n
  have h2r : n ≤ 2 * r := two_mul_halfCeil_ge n
  let W := qWalkMatrix (pathGraph n) ℤ
  choose c hc using exists_qWalkMatrix_col_combination n
  let V : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j k ↦
    (if j = k then 1 else 0) - if h : (j : ℕ) < r ∧ r ≤ (k : ℕ) then c k ⟨j, h.1⟩ else 0
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i l ↦
    (if i = l then 1 else 0) - if r ≤ (i : ℕ) ∧ l = i.rev then 1 else 0
  have hV_det : V.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      have hnot : ¬ ((i : ℕ) < r ∧ r ≤ (i : ℕ)) := by omega
      simp [V, hnot]
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : ¬ ((i : ℕ) < r ∧ r ≤ (j : ℕ)) := by
        intro ⟨h1, h2⟩
        have : (j : ℕ) < (i : ℕ) := hij
        omega
      simp [V, hne, hnot]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      have hnot : ¬ (r ≤ (i : ℕ) ∧ i = i.rev) := by
        intro ⟨h1, h2⟩
        have hrev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
        have : (i : ℕ) = (i.rev : ℕ) := congrArg Fin.val h2
        omega
      simp [U, hnot]
    · intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hnot : ¬ (r ≤ (i : ℕ) ∧ j = i.rev) := by
        intro ⟨h1, h2⟩
        have hrev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
        have : (j : ℕ) = (i.rev : ℕ) := congrArg Fin.val h2
        have : (i : ℕ) < (j : ℕ) := hij
        omega
      simp [U, hne, hnot]
  have hWV : ∀ i k : Fin n, (W * V) i k = if (k : ℕ) < r then W i k else 0 := by
    intro i k
    rw [Matrix.mul_apply]
    by_cases hk : (k : ℕ) < r
    · simp [hk, V, not_le.mpr hk]
    · simp only [hk, ↓reduceIte]
      have hk' : r ≤ (k : ℕ) := Nat.not_lt.mp hk
      have hterm : ∀ x : Fin n,
          W i x * V x k =
            (if x = k then W i x else 0) -
              (if hx : (x : ℕ) < r then W i x * c k ⟨x, hx⟩ else 0) := by
        intro x
        dsimp only [V, of_apply]
        rw [mul_sub]
        congr 1
        · split_ifs <;> simp
        · by_cases hx : (x : ℕ) < r
          · simp [hx, hk']
          · simp [hx]
      have hsum_eq : (∑ x : Fin n, W i x * V x k) =
          W i k - ∑ x : Fin n, if hx : (x : ℕ) < r then W i x * c k ⟨x, hx⟩ else 0 := by
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum_eq]
      let s : Finset (Fin n) := Finset.univ.map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
      have hsum : (∑ x : Fin n, if hx : (x : ℕ) < r then W i x * c k ⟨x, hx⟩ else 0) =
          ∑ j : Fin r, W i (Fin.castLE hr j) * c k j := by
        have hsub : (∑ x : Fin n, if hx : (x : ℕ) < r then W i x * c k ⟨x, hx⟩ else 0) =
            ∑ x ∈ s, if hx : (x : ℕ) < r then W i x * c k ⟨x, hx⟩ else 0 := by
          refine (Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦ ?_).symm
          have hnot : ¬ (x : ℕ) < r := by
            intro hx
            apply hxs
            refine Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, ?_⟩
            ext
            rfl
          simp [hnot]
        rw [hsub, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.isLt]
      rw [hsum, ← hc k i, sub_self]
  refine ⟨U, V, hU_det, hV_det, ?_⟩
  rw [Matrix.mul_assoc]
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    blockPadZero_def, of_apply, Fin.val_cast]
  by_cases hi : (i : ℕ) < r
  · have hnot_i : ¬ r ≤ (i : ℕ) := not_le.mpr hi
    have hrow : ∑ l : Fin n, U i l * (W * V) l k = (W * V) i k := by
      rw [Finset.sum_eq_single i]
      · simp [U, hnot_i]
      · intro l _ hl
        simp [U, Ne.symm hl, hnot_i]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hrow, hWV]
    by_cases hk : (k : ℕ) < r
    · split_ifs with h
      · simp [W, leadingQWalkMatrix_apply]
      · exact absurd ⟨hi, hk⟩ h
    · split_ifs with h
      · exact absurd h.2 hk
      · simp
  · have hi' : r ≤ (i : ℕ) := Nat.not_lt.mp hi
    split_ifs with h
    · exact absurd h.1 hi
    · have hrev_ne : i ≠ i.rev := by
        intro h
        have hrev : (i.rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
        have : (i : ℕ) = (i.rev : ℕ) := congrArg Fin.val h
        omega
      have hrow : ∑ l : Fin n, U i l * (W * V) l k = (W * V) i k - (W * V) i.rev k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrev_ne.symm, Finset.mem_univ i.rev⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase i.rev, U i l * (W * V) l k = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          simp only [Finset.mem_erase] at hl
          simp [U, Ne.symm hl.2.1, hl.1]
        rw [hrest, add_zero]
        simp only [U, of_apply, ↓reduceIte, hi', true_and, hrev_ne, ↓reduceIte, sub_zero,
          zero_sub, one_mul, neg_one_mul]
        ring
      rw [hrow, hWV, hWV]
      by_cases hk : (k : ℕ) < r
      · simp only [hk, ↓reduceIte, W]
        rw [qWalkMatrix_pathGraph_rev, sub_self]
      · simp [hk]

/-- Rank equality from Lemma 2.1: over any field `K`,
`rank W_Q(A_n) = rank overline{W_Q(A_n)}`. -/
theorem rank_qWalkMatrix_pathGraph_eq_leading (n : ℕ) (K : Type*) [Field K] :
    (qWalkMatrix (pathGraph n) K).rank = (leadingQWalkMatrix n K).rank := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl_equiv_qWalkMatrix_pathGraph_blockPadZero n
  let φ : ℤ →+* K := Int.castRingHom K
  have hUVK : U.map φ * qWalkMatrix (pathGraph n) K * V.map φ =
      ((blockPadZero (leadingQWalkMatrix n ℤ) (n - halfCeil n)).reindex
        (finCongr (Nat.add_sub_of_le (halfCeil_le n)))
        (finCongr (Nat.add_sub_of_le (halfCeil_le n)))).map φ := by
    have h1 := congrArg (Matrix.map · φ) hUV
    simp only [Matrix.map_mul, qWalkMatrix_map] at h1
    exact h1
  have hU_unit : IsUnit (U.map φ).det := by
    have hd : (U.map φ).det = φ U.det := (RingHom.map_det φ U).symm
    rw [hd, hU, map_one]
    exact isUnit_one
  have hV_unit : IsUnit (V.map φ).det := by
    have hd : (V.map φ).det = φ V.det := (RingHom.map_det φ V).symm
    rw [hd, hV, map_one]
    exact isUnit_one
  have hrank1 : (qWalkMatrix (pathGraph n) K).rank =
      (U.map φ * qWalkMatrix (pathGraph n) K * V.map φ).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV_unit,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU_unit]
  rw [hrank1, hUVK]
  have hreindex : (((blockPadZero (leadingQWalkMatrix n ℤ) (n - halfCeil n)).reindex
      (finCongr (Nat.add_sub_of_le (halfCeil_le n)))
      (finCongr (Nat.add_sub_of_le (halfCeil_le n)))).map φ).rank =
      ((blockPadZero (leadingQWalkMatrix n ℤ) (n - halfCeil n)).map φ).rank := by
    have hmap_re : ((blockPadZero (leadingQWalkMatrix n ℤ) (n - halfCeil n)).reindex
        (finCongr (Nat.add_sub_of_le (halfCeil_le n)))
        (finCongr (Nat.add_sub_of_le (halfCeil_le n)))).map φ =
        ((blockPadZero (leadingQWalkMatrix n ℤ) (n - halfCeil n)).map φ).reindex
          (finCongr (Nat.add_sub_of_le (halfCeil_le n)))
          (finCongr (Nat.add_sub_of_le (halfCeil_le n))) := by
      ext i j; rfl
    rw [hmap_re, Matrix.rank_reindex]
  rw [hreindex]
  have hmap_blk : ((blockPadZero (leadingQWalkMatrix n ℤ) (n - halfCeil n)).map φ) =
      blockPadZero (leadingQWalkMatrix n K) (n - halfCeil n) := by
    ext i j
    simp only [Matrix.map_apply, blockPadZero_def, of_apply]
    split_ifs with h
    · have h1 := congrFun (congrFun (leadingQWalkMatrix_map n φ) ⟨i, h.1⟩) ⟨j, h.2⟩
      simpa [Matrix.map_apply] using h1
    · exact map_zero φ
  rw [hmap_blk]
  let r := halfCeil n
  let m := n - r
  let M := leadingQWalkMatrix n K
  let f : (Fin r → K) →ₗ[K] (Fin (r + m) → K) :=
    { toFun := fun v i ↦ if hi : (i : ℕ) < r then v ⟨i, hi⟩ else 0
      map_add' := fun v w ↦ by
        ext i
        by_cases hi : (i : ℕ) < r <;> simp [hi]
      map_smul' := fun c v ↦ by
        ext i
        by_cases hi : (i : ℕ) < r <;> simp [hi] }
  let g : (Fin (r + m) → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun x j ↦ x (Fin.castAdd m j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hgf : ∀ v : Fin r → K, g (f v) = v := by
    intro v
    ext j
    simp [f, g, j.isLt]
  have hf_inj : Function.Injective f := fun v w h ↦ by
    have := congrArg g h
    simpa [hgf] using this
  have hg_top : LinearMap.range g = ⊤ :=
    LinearMap.range_eq_top.mpr fun v ↦ ⟨f v, hgf v⟩
  have hmul_eq : (blockPadZero M m).mulVecLin = f.comp (M.mulVecLin.comp g) := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simp only [Matrix.mulVecLin_apply, LinearMap.coe_comp, Function.comp_apply, f, g,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, blockPadZero_def, of_apply]
    by_cases hi : (i : ℕ) < r
    · simp only [hi, ↓reduceDIte]
      let s : Finset (Fin (r + m)) :=
        Finset.univ.map ⟨Fin.castAdd m, Fin.castAdd_injective r m⟩
      have hsub : (∑ l : Fin (r + m),
          (if h : (i : ℕ) < halfCeil n ∧ (l : ℕ) < halfCeil n then
            M ⟨i, h.1⟩ ⟨l, h.2⟩ else 0) * x l) =
          ∑ l ∈ s,
            (if h : (i : ℕ) < halfCeil n ∧ (l : ℕ) < halfCeil n then
              M ⟨i, h.1⟩ ⟨l, h.2⟩ else 0) * x l := by
        refine (Finset.sum_subset (Finset.subset_univ s) fun l _ hls ↦ ?_).symm
        have hnot : ¬ (l : ℕ) < r := by
          intro hl
          apply hls
          refine Finset.mem_map.mpr ⟨⟨l, hl⟩, Finset.mem_univ _, ?_⟩
          ext
          rfl
        have hnot2 : ¬ ((i : ℕ) < halfCeil n ∧ (l : ℕ) < halfCeil n) := fun h ↦ hnot h.2
        simp only [hnot2, ↓reduceDIte, zero_mul]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j : ℕ) < halfCeil n := j.isLt
      simp only [Function.Embedding.coeFn_mk, Fin.val_castAdd]
      split_ifs with h2
      · rfl
      · exact absurd ⟨hi, hj⟩ h2
    · split_ifs with h
      · exact absurd h hi
      · refine Finset.sum_eq_zero fun l _ ↦ ?_
        split_ifs with h2
        · exact absurd h2.1 hi
        · exact zero_mul _
  change Module.finrank K (LinearMap.range (blockPadZero M m).mulVecLin) =
    Module.finrank K (LinearMap.range M.mulVecLin)
  rw [hmul_eq, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hg_top]
  exact (Submodule.equivMapOfInjective f hf_inj _).symm.finrank_eq

/-- Transfer of Smith normal form diagonalization from `overline{W_Q(A_n)}` to `W_Q(A_n)` via
Lemma 2.1. -/
theorem exists_gl_equiv_qWalkMatrix_pathGraph_snf_of_leading (n : ℕ)
    (hlead : ∃ U₀ V₀ : Matrix (Fin (halfCeil n)) (Fin (halfCeil n)) ℤ,
      U₀.det = 1 ∧ V₀.det = 1 ∧
        U₀ * leadingQWalkMatrix n ℤ * V₀ =
          Matrix.diagonal (snfDiagOneTwos (halfCeil n) (halfCeil n))) :
    ∃ U V : Matrix (Fin n) (Fin n) ℤ,
      U.det = 1 ∧ V.det = 1 ∧
        U * qWalkMatrix (pathGraph n) ℤ * V =
          Matrix.diagonal (snfDiagOneTwos n (halfCeil n)) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl_equiv_qWalkMatrix_pathGraph_blockPadZero n
  obtain ⟨U₀, V₀, hU₀, hV₀, hU₀V₀⟩ := hlead
  let r := halfCeil n
  let m := n - r
  let eSum : Fin r ⊕ Fin m ≃ Fin (r + m) := finSumFinEquiv
  let e : Fin r ⊕ Fin m ≃ Fin n := eSum.trans (finCongr (Nat.add_sub_of_le (halfCeil_le n)))
  let U₁ : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℤ := Matrix.fromBlocks U₀ 0 0 1
  let V₁ : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℤ := Matrix.fromBlocks V₀ 0 0 1
  have hU₁_det : (U₁.reindex e e).det = 1 := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, hU₀, Matrix.det_one, mul_one]
  have hV₁_det : (V₁.reindex e e).det = 1 := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, hV₀, Matrix.det_one, mul_one]
  refine ⟨U₁.reindex e e * U, V * V₁.reindex e e, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, hU₁_det, hU, mul_one]
  · rw [Matrix.det_mul, hV, hV₁_det, mul_one]
  · have hblk : (blockPadZero (leadingQWalkMatrix n ℤ) m).reindex
        (finCongr (Nat.add_sub_of_le (halfCeil_le n)))
        (finCongr (Nat.add_sub_of_le (halfCeil_le n))) =
        (Matrix.fromBlocks (leadingQWalkMatrix n ℤ) 0 0 0).reindex e e := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases h_i : e.symm i with i₁ | i₂ <;> rcases h_j : e.symm j with j₁ | j₂
      · have hi_eq : (finCongr (Nat.add_sub_of_le (halfCeil_le n))).symm i = Fin.castAdd m i₁ := by
          have := congrArg eSum h_i
          simpa [e, eSum] using this
        have hj_eq : (finCongr (Nat.add_sub_of_le (halfCeil_le n))).symm j = Fin.castAdd m j₁ := by
          have := congrArg eSum h_j
          simpa [e, eSum] using this
        rw [hi_eq, hj_eq]
        simp
      · have hj_eq : (finCongr (Nat.add_sub_of_le (halfCeil_le n))).symm j = Fin.natAdd r j₂ := by
          have := congrArg eSum h_j
          simpa [e, eSum] using this
        rw [hj_eq]
        have hj : r ≤ ((Fin.natAdd r j₂ : Fin (r + m)) : ℕ) := by simp
        simp [blockPadZero_apply_ge_right _ _ hj]
      · have hi_eq : (finCongr (Nat.add_sub_of_le (halfCeil_le n))).symm i = Fin.natAdd r i₂ := by
          have := congrArg eSum h_i
          simpa [e, eSum] using this
        rw [hi_eq]
        have hi : r ≤ ((Fin.natAdd r i₂ : Fin (r + m)) : ℕ) := by simp
        simp [blockPadZero_apply_ge_left _ _ hi]
      · have hi_eq : (finCongr (Nat.add_sub_of_le (halfCeil_le n))).symm i = Fin.natAdd r i₂ := by
          have := congrArg eSum h_i
          simpa [e, eSum] using this
        rw [hi_eq]
        have hi : r ≤ ((Fin.natAdd r i₂ : Fin (r + m)) : ℕ) := by simp
        simp [blockPadZero_apply_ge_left _ _ hi]
    have hprod : U₁ * Matrix.fromBlocks (leadingQWalkMatrix n ℤ) 0 0 0 * V₁ =
        Matrix.fromBlocks (Matrix.diagonal (snfDiagOneTwos r r)) 0 0 0 := by
      simp only [U₁, V₁, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      dsimp only [r]
      rw [hU₀V₀]
    calc
      (U₁.reindex e e * U) * qWalkMatrix (pathGraph n) ℤ * (V * V₁.reindex e e)
          = U₁.reindex e e * (U * qWalkMatrix (pathGraph n) ℤ * V) * V₁.reindex e e := by
              simp only [Matrix.mul_assoc]
      _ = (U₁ * Matrix.fromBlocks (leadingQWalkMatrix n ℤ) 0 0 0 * V₁).reindex e e := by
            rw [hUV, hblk]
            ext i j
            simp only [Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply]
            rw [← Equiv.sum_comp e.symm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Equiv.sum_comp e.symm]
      _ = Matrix.diagonal (snfDiagOneTwos n r) := by
            rw [hprod]
            ext i j
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, diagonal_apply]
            rcases h_i : e.symm i with i₁ | i₂ <;> rcases h_j : e.symm j with j₁ | j₂
            · have hij : i = j ↔ i₁ = j₁ := by
                constructor
                · intro h
                  have : e.symm i = e.symm j := congrArg e.symm h
                  rw [h_i, h_j] at this
                  exact Sum.inl.inj this
                · intro h
                  subst h
                  exact e.symm.injective (h_i.trans h_j.symm)
              simp only [fromBlocks_apply₁₁, diagonal_apply, hij, snfDiagOneTwos_def]
              have hval_i : (i : ℕ) = (i₁ : ℕ) := by
                have := congrArg (fun x : Fin r ⊕ Fin m ↦ (e x : ℕ)) h_i
                simpa [e, eSum] using this
              rw [hval_i]
            · have hij : i ≠ j := by
                intro h
                have : e.symm i = e.symm j := congrArg e.symm h
                rw [h_i, h_j] at this
                cases this
              simp [hij]
            · have hij : i ≠ j := by
                intro h
                have : e.symm i = e.symm j := congrArg e.symm h
                rw [h_i, h_j] at this
                cases this
              simp [hij]
            · by_cases hij : i = j
              · subst hij
                have hval : (i : ℕ) = r + (i₂ : ℕ) := by
                  have := congrArg (fun x : Fin r ⊕ Fin m ↦ (e x : ℕ)) h_i
                  simpa [e, eSum] using this
                have hr_pos : 0 < r := halfCeil_pos (by omega)
                have hn_eq : n = r + m := (Nat.add_sub_of_le (halfCeil_le n)).symm
                have hm_lt : (i₂ : ℕ) < m := i₂.isLt
                have hi_ge : r ≤ (i : ℕ) := by omega
                have hi0 : (i : ℕ) ≠ 0 := by omega
                have hir : ¬ (i : ℕ) < r := Nat.not_lt.mpr hi_ge
                simp [snfDiagOneTwos_def, hi0, hir]
              · simp [hij]

end ReversalAndLemma21

/-! ### 4. Lemma 2.3: Determinant and Rank of a Walk Matrix from Eigenvectors of `Mᵀ` -/

section Lemma23

private lemma dotProduct_eigenvector_pow_mulVec_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (lam : ℝ) (hv : Mᵀ *ᵥ v = lam • v) (k : ℕ) :
    dotProduct v ((M ^ k) *ᵥ (1 : Fin n → ℝ)) = lam ^ k * dotProduct v (1 : Fin n → ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hv, smul_dotProduct, ih, smul_eq_mul, pow_succ', mul_assoc]

/-- Fundamental factorization for Lemma 2.3: if `ξ j` (`j : Fin n`) is an eigenvector of `Mᵀ`
with eigenvalue `lam j`, then `Ξᵀ * W(M) = diag(e_nᵀ ξ j) * V(lam)` where `Ξ` has columns `ξ j`. -/
theorem transpose_eigenvectorMatrix_mul_walkMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → (Fin n → ℝ)) (lam : Fin n → ℝ)
    (heig : ∀ j : Fin n, Mᵀ *ᵥ ξ j = lam j • ξ j) :
    (Matrix.of fun i j ↦ ξ j i)ᵀ * walkMatrix M =
      diagonal (fun j ↦ dotProduct (1 : Fin n → ℝ) (ξ j)) * vandermonde lam := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, of_apply, walkMatrix_apply,
    diagonal_apply, vandermonde_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  change dotProduct (ξ j) ((M ^ (k : ℕ)) *ᵥ (1 : Fin n → ℝ)) = _
  rw [dotProduct_eigenvector_pow_mulVec_one M (ξ j) (lam j) (heig j) (k : ℕ), dotProduct_comm]
  ring

/-- **Lemma 2.3 (determinant formula)** (`arXiv:2411.17737`, citing Wang–Wang–Guo 2022): if
`ξ 0, ..., ξ (n-1)` are linearly independent eigenvectors of `Mᵀ` corresponding to eigenvalues
`lam 0, ..., lam (n-1)`, then
`det W(M) = (∏_{k < j} (lam j - lam k) * ∏_j e_nᵀ ξ j) / det [ξ 0, ..., ξ (n-1)]`. -/
theorem det_walkMatrix_of_eigenvectors {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → (Fin n → ℝ)) (lam : Fin n → ℝ)
    (heig : ∀ j : Fin n, Mᵀ *ᵥ ξ j = lam j • ξ j)
    (hdet : (Matrix.of fun i j ↦ ξ j i).det ≠ 0) :
    (walkMatrix M).det =
      ((∏ k : Fin n, ∏ j ∈ Finset.Ioi k, (lam j - lam k)) *
        ∏ j : Fin n, dotProduct (1 : Fin n → ℝ) (ξ j)) /
        (Matrix.of fun i j ↦ ξ j i).det := by
  have hfac := congrArg Matrix.det (transpose_eigenvectorMatrix_mul_walkMatrix M ξ lam heig)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal,
    det_vandermonde] at hfac
  rw [eq_div_iff hdet]
  linarith

/-- **Lemma 2.3 (rank formula)** (`arXiv:2411.17737`, citing Wang–Wang–Guo 2022): if
`ξ 0, ..., ξ (n-1)` are linearly independent eigenvectors of `Mᵀ` with pairwise distinct
eigenvalues `lam 0, ..., lam (n-1)`, then
`rank W(M) = |{j | e_nᵀ ξ j ≠ 0}|`. -/
theorem rank_walkMatrix_of_eigenvectors {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → (Fin n → ℝ)) (lam : Fin n → ℝ)
    (heig : ∀ j : Fin n, Mᵀ *ᵥ ξ j = lam j • ξ j)
    (hdet : (Matrix.of fun i j ↦ ξ j i).det ≠ 0)
    (hinj : Function.Injective lam) :
    (walkMatrix M).rank =
      (Finset.univ.filter fun j : Fin n ↦ dotProduct (1 : Fin n → ℝ) (ξ j) ≠ 0).card := by
  have hfac := transpose_eigenvectorMatrix_mul_walkMatrix M ξ lam heig
  have hΞ_unit : IsUnit ((Matrix.of fun i j ↦ ξ j i)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact Ne.isUnit hdet
  have hV_unit : IsUnit (vandermonde lam).det := by
    rw [det_vandermonde]
    refine Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr fun h ↦ hij (hinj h).symm
  have hrank : (walkMatrix M).rank =
      (diagonal (fun j ↦ dotProduct (1 : Fin n → ℝ) (ξ j))).rank := by
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ _ hΞ_unit, hfac,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV_unit]
  rw [hrank, Matrix.rank_diagonal, Fintype.card_subtype]

end Lemma23

/-! ### 5. Two-Divisibility of `Q`-Walk Columns and Smith Normal Form Deduction -/

section TwoDivisibilityAndSnf

/-- For any simple graph `G` and `k ≥ 1`, every entry of `Q(G)^k *ᵥ e_n` over `ℤ` is even. -/
theorem even_dvd_signlessLapMatrix_pow_mulVec_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    (2 : ℤ) ∣ (((G.signlessLapMatrix ℤ) ^ k) *ᵥ (1 : Fin n → ℤ)) i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right ?_ _
  have h1 : ((G.signlessLapMatrix ℤ) *ᵥ (1 : Fin n → ℤ)) l = 2 * (G.degree l : ℤ) := by
    rw [SimpleGraph.signlessLapMatrix_mulVec_apply]
    simp only [Pi.one_apply, mul_one, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    ring
  rw [h1]
  exact dvd_mul_right 2 _

/-- Any `r × r` (`1 ≤ r`) integer matrix `M` with `M 0 0 = 1`, even columns `j ≥ 1`, and
`M.det = 2 ^ (r - 1)` is unimodularly equivalent over `ℤ` to `diag(1, 2, ..., 2)`. -/
theorem exists_gl_equiv_snfDiagOneTwos_of_det_eq_two_pow {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) ℤ) (h00 : M ⟨0, hr⟩ ⟨0, hr⟩ = 1)
    (heven : ∀ (i j : Fin r), 0 < (j : ℕ) → (2 : ℤ) ∣ M i j)
    (hdet : M.det = (2 : ℤ) ^ (r - 1)) :
    ∃ U V : Matrix (Fin r) (Fin r) ℤ,
      U.det = 1 ∧ V.det = 1 ∧ U * M * V = Matrix.diagonal (snfDiagOneTwos r r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  let U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i l ↦
    (if i = l then 1 else 0) - if 0 < (i : ℕ) ∧ l = 0 then M i 0 else 0
  have hU₀_det : U₀.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [U₀, of_apply, ↓reduceIte]
      split_ifs with h
      · obtain ⟨hi0, h0⟩ := h
        subst h0
        exact absurd hi0 (Nat.not_lt_zero _)
      · ring
    · intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      simp only [U₀, of_apply, hne, ↓reduceIte]
      split_ifs with h
      · obtain ⟨_, hj0⟩ := h
        subst hj0
        exact absurd hij (Nat.not_lt_zero _)
      · ring
  let M₁ := U₀ * M
  have hM₁_zero : ∀ j : Fin (m + 1), M₁ 0 j = M 0 j := by
    intro j
    simp [M₁, U₀, Matrix.mul_apply]
  have hM₁_col0 : ∀ i : Fin m, M₁ i.succ 0 = 0 := by
    intro i
    dsimp only [M₁]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ i.succ⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase 0).erase i.succ, U₀ i.succ l * M l 0 = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp only [Finset.mem_erase] at hl
      simp [U₀, Ne.symm hl.1, hl.2.1]
    have h00' : M 0 0 = 1 := h00
    rw [hrest, add_zero]
    simp only [U₀, of_apply, Fin.val_succ, Nat.succ_pos, true_and, Fin.succ_ne_zero i,
      ↓reduceIte, zero_sub, sub_zero, one_mul, h00', mul_one]
    ring
  have hM₁_even : ∀ i j : Fin m, (2 : ℤ) ∣ M₁ i.succ j.succ := by
    intro i j
    dsimp only [M₁]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ i.succ⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase 0).erase i.succ, U₀ i.succ l * M l j.succ = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp only [Finset.mem_erase] at hl
      simp [U₀, Ne.symm hl.1, hl.2.1]
    rw [hrest, add_zero]
    simp only [U₀, of_apply, Fin.val_succ, Nat.succ_pos, true_and, Fin.succ_ne_zero i,
      ↓reduceIte, zero_sub, neg_mul, sub_zero, one_mul]
    exact dvd_add
      (dvd_neg.mpr (dvd_mul_of_dvd_right (heven 0 j.succ (Nat.succ_pos _)) _))
      (heven i.succ j.succ (Nat.succ_pos _))
  let V₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun l j ↦
    (if l = j then 1 else 0) - if l = 0 ∧ 0 < (j : ℕ) then M₁ 0 j else 0
  have hV₀_det : V₀.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [V₀]
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp only [V₀, of_apply, hne, ↓reduceIte]
      split_ifs with h
      · obtain ⟨hi0, _⟩ := h
        subst hi0
        exact absurd hij (Nat.not_lt_zero _)
      · ring
  let M₂ := M₁ * V₀
  have hM₂_00 : M₂ 0 0 = 1 := by
    simp only [M₂, V₀, Matrix.mul_apply, of_apply, Fin.val_zero, lt_self_iff_false, and_false,
      ↓reduceIte, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      hM₁_zero]
    exact h00
  have hM₂_col0 : ∀ i : Fin m, M₂ i.succ 0 = 0 := by
    intro i
    simp only [M₂, V₀, Matrix.mul_apply, of_apply, Fin.val_zero, lt_self_iff_false, and_false,
      ↓reduceIte, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    exact hM₁_col0 i
  have hM₂_row0 : ∀ j : Fin m, M₂ 0 j.succ = 0 := by
    intro j
    simp only [M₂, V₀, Matrix.mul_apply, of_apply, Fin.val_succ, Nat.succ_pos, and_true, mul_sub,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    have h00' : M₁ 0 0 = 1 := by rw [hM₁_zero]; exact h00
    rw [h00', one_mul, sub_self]
  have hM₂_sub : ∀ i j : Fin m, M₂ i.succ j.succ = M₁ i.succ j.succ := by
    intro i j
    simp only [M₂, V₀, Matrix.mul_apply, of_apply, Fin.val_succ, Nat.succ_pos, and_true, mul_sub,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hM₁_col0 i, zero_mul, sub_zero]
  let N : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ M₁ i.succ j.succ / 2
  have hN_mul : ∀ i j : Fin m, 2 * N i j = M₂ i.succ j.succ := by
    intro i j
    rw [hM₂_sub]
    exact Int.mul_ediv_cancel' (hM₁_even i j)
  have hM₂_submat : M₂.submatrix Fin.succ Fin.succ = (2 : ℤ) • N := by
    ext i j
    simp [Matrix.submatrix_apply, hN_mul]
  have hM₂_det : M₂.det = (2 : ℤ) ^ m * N.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, hM₂_00, Fin.succAbove_zero, hM₂_submat,
      Matrix.det_smul, Fintype.card_fin, hM₂_row0, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hM₂_det' : M₂.det = (2 : ℤ) ^ m := by
    simp only [M₂, M₁, Matrix.det_mul, hU₀_det, hV₀_det, hdet, Nat.add_sub_cancel, one_mul, mul_one]
  have hN_det : N.det = 1 := by
    have h2m : (2 : ℤ) ^ m ≠ 0 := by positivity
    apply mul_left_cancel₀ h2m
    rw [← hM₂_det, hM₂_det', mul_one]
  have hN_unit : IsUnit N.det := by
    rw [hN_det]
    exact isUnit_one
  let U₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i l ↦ Fin.cases
      (Fin.cases 1 (fun _ ↦ 0) l)
      (fun i' ↦ Fin.cases 0 (fun l' ↦ N⁻¹ i' l') l) i
  have hU₁_det : U₁.det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsub : U₁.submatrix Fin.succ Fin.succ = N⁻¹ := by
      ext i j
      simp [U₁, Matrix.submatrix_apply]
    have hrow : ∀ j : Fin m, U₁ 0 j.succ = 0 := by
      intro j
      simp [U₁]
    have h00_u1 : U₁ 0 0 = 1 := by simp [U₁]
    simp only [Fin.val_zero, pow_zero, one_mul, h00_u1, Fin.succAbove_zero, hsub, hrow, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
    have hinv_det := Matrix.det_nonsing_inv_mul_det N hN_unit
    rw [hN_det, mul_one] at hinv_det
    exact hinv_det
  refine ⟨U₁ * U₀, V₀, ?_, hV₀_det, ?_⟩
  · rw [Matrix.det_mul, hU₁_det, hU₀_det, mul_one]
  · have hprod : U₁ * U₀ * M * V₀ = U₁ * M₂ := by
      simp only [M₂, M₁, Matrix.mul_assoc]
    rw [hprod]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [U₁, Matrix.mul_apply, Fin.sum_univ_succ, hM₂_00, hM₂_col0, snfDiagOneTwos_def]
    · simp [U₁, Matrix.mul_apply, Fin.sum_univ_succ, hM₂_row0, hM₂_sub, snfDiagOneTwos_def,
        (Fin.succ_ne_zero j').symm]
    · simp [U₁, Matrix.mul_apply, Fin.sum_univ_succ, hM₂_00, hM₂_col0, snfDiagOneTwos_def]
    · simp only [U₁, Matrix.mul_apply, Fin.sum_univ_succ, of_apply, Fin.cases_succ, Fin.cases_zero,
        zero_mul, zero_add, diagonal_apply, snfDiagOneTwos_def, Fin.val_succ, Nat.succ_ne_zero,
        ↓reduceIte, Fin.succ_inj]
      have hmul : ∑ x : Fin m, N⁻¹ i' x * M₂ x.succ j'.succ = 2 * (N⁻¹ * N) i' j' := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← hN_mul]
        ring
      rw [hmul, Matrix.nonsing_inv_mul N hN_unit, Matrix.one_apply]
      by_cases hij : i' = j'
      · subst hij
        simp [i'.isLt]
      · simp [hij]

/-- Combination of Lemma 2.1 and `exists_gl_equiv_snfDiagOneTwos_of_det_eq_two_pow`: if
`det overline{W_Q(A_n)} = 2 ^ (r - 1)` for `n ≥ 1` (`r = halfCeil n`), then `W_Q(A_n)` is
unimodularly equivalent over `ℤ` to `diag(1, 2, ..., 2, 0, ..., 0)`. -/
theorem exists_gl_equiv_qWalkMatrix_snfDiagOneTwos_of_leading_det {n : ℕ} (hn : 1 ≤ n)
    (hdet : (leadingQWalkMatrix n ℤ).det = (2 : ℤ) ^ (halfCeil n - 1)) :
    ∃ U V : Matrix (Fin n) (Fin n) ℤ,
      U.det = 1 ∧ V.det = 1 ∧
        U * qWalkMatrix (pathGraph n) ℤ * V =
          Matrix.diagonal (snfDiagOneTwos n (halfCeil n)) := by
  refine exists_gl_equiv_qWalkMatrix_pathGraph_snf_of_leading n ?_
  refine exists_gl_equiv_snfDiagOneTwos_of_det_eq_two_pow (halfCeil_pos hn)
    (leadingQWalkMatrix n ℤ) ?_ ?_ hdet
  · simp [leadingQWalkMatrix_apply, qWalkMatrix_apply]
  · intro i j hj
    simp only [leadingQWalkMatrix_apply, qWalkMatrix_apply, Fin.val_castLE]
    exact even_dvd_signlessLapMatrix_pow_mulVec_one (pathGraph n) hj _

end TwoDivisibilityAndSnf

end Papers.arxiv_2411_17737
