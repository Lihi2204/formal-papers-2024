module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brigt Håvardstun, Jan Kratochvíl, Joakim
   Sunde, Jan Arne Telle, "On a Combinatorial Problem Arising in Machine Teaching",
   arXiv:2402.04907, https://arxiv.org/abs/2402.04907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
public import Mathlib.Data.Matrix.Basic

/-!
# Binary Matrices, Column Projections, and Canonical Binary-Representation Matrices

This module formalizes the foundational objects of Section 2 of *On a Combinatorial Problem
Arising in Machine Teaching* (`arXiv:2402.04907`): the class $\mathcal{M}_{n,k}$ of $k \times n$
binary matrices with pairwise distinct rows, the unique-row count $\mathrm{dif}(A)$ of a binary
matrix $A$, the column-projected submatrix $M(Q)$, the projection sum $m_q(M)$, the extremal
minimum $m_q(n, k)$, the recursively defined canonical matrix $H_{n,k}$, and $h_q(n, k)$.

## Main declarations

* `Papers.arxiv_2402_04907.distinctRowMatrices`: the set $\mathcal{M}_{n,k}$ of $k \times n$
  binary matrices with distinct rows.
* `Papers.arxiv_2402_04907.uniqueRowCount`, `Papers.arxiv_2402_04907.colSubmatrix`:
  $\mathrm{dif}(A)$ and the column-projected submatrix $M(Q)$.
* `Papers.arxiv_2402_04907.projUniqueRowSum`, `Papers.arxiv_2402_04907.minProjUniqueRowSum`:
  $m_q(M)$ and $m_q(n, k) = \min_{M \in \mathcal{M}_{n,k}} m_q(M)$.
* `Papers.arxiv_2402_04907.canonicalMatrix`, `Papers.arxiv_2402_04907.canonicalProjSum`:
  the recursive matrix $H_{n,k}$ and $h_q(n, k) = m_q(H_{n,k})$.
* `Papers.arxiv_2402_04907.bigBinVec`, `Papers.arxiv_2402_04907.intChoose`:
  big-endian $n$-bit binary representation and signed-index binomial coefficients.

## Source correspondence

* `main.tex`:
  * `distinctRowMatrices`, `uniqueRowCount`, `colSubmatrix`, `projUniqueRowSum`,
    `minProjUniqueRowSum`, `canonicalMatrix`, `canonicalProjSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_04907

open PaperLib

section Definitions

/-- The set $\mathcal{M}_{n,k}$ of $k \times n$ binary matrices whose $k$ rows are pairwise
distinct. -/
def distinctRowMatrices (n k : ℕ) : Set (Matrix (Fin k) (Fin n) Bool) :=
  {M | Function.Injective M}

theorem distinctRowMatrices_def (n k : ℕ) :
    distinctRowMatrices n k = {M : Matrix (Fin k) (Fin n) Bool | Function.Injective M} := rfl

@[simp, grind =]
theorem mem_distinctRowMatrices_iff {n k : ℕ} {M : Matrix (Fin k) (Fin n) Bool} :
    M ∈ distinctRowMatrices n k ↔ Function.Injective M := Iff.rfl

/-- The number $\mathrm{dif}(A)$ of distinct rows of a matrix `A : Matrix (Fin k) α Bool`. -/
noncomputable def uniqueRowCount {k : ℕ} {α : Type*} (A : Matrix (Fin k) α Bool) : ℕ :=
  (Set.range (fun i : Fin k ↦ A i)).ncard

theorem uniqueRowCount_def {k : ℕ} {α : Type*} (A : Matrix (Fin k) α Bool) :
    uniqueRowCount A = (Set.range (fun i : Fin k ↦ A i)).ncard := rfl

/-- The submatrix $M(Q)$ of $M$ formed by restricting to the columns in $Q$. -/
def colSubmatrix {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (Q : Finset (Fin n)) :
    Matrix (Fin k) Q Bool :=
  M.submatrix id Subtype.val

theorem colSubmatrix_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (Q : Finset (Fin n)) :
    colSubmatrix M Q = M.submatrix id Subtype.val := rfl

@[simp, grind =]
theorem colSubmatrix_apply {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) (Q : Finset (Fin n))
    (i : Fin k) (j : Q) : colSubmatrix M Q i j = M i j.1 := rfl

/-- The projection sum $m_q(M) = \sum_{Q \in \binom{[1,n]}{q}} \mathrm{dif}(M(Q))$. -/
noncomputable def projUniqueRowSum {k n : ℕ} (q : ℕ) (M : Matrix (Fin k) (Fin n) Bool) : ℕ :=
  ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q, uniqueRowCount (colSubmatrix M Q)

theorem projUniqueRowSum_def {k n : ℕ} (q : ℕ) (M : Matrix (Fin k) (Fin n) Bool) :
    projUniqueRowSum q M =
      ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
        uniqueRowCount (colSubmatrix M Q) := rfl

/-- The minimum projection sum $m_q(n, k) = \min_{M \in \mathcal{M}_{n,k}} m_q(M)$. -/
noncomputable def minProjUniqueRowSum (q n k : ℕ) : ℕ :=
  sInf (projUniqueRowSum q '' distinctRowMatrices n k)

theorem minProjUniqueRowSum_def (q n k : ℕ) :
    minProjUniqueRowSum q n k = sInf (projUniqueRowSum q '' distinctRowMatrices n k) := rfl

/-- The recursive canonical $k \times n$ binary matrix $H_{n,k}$. -/
def canonicalMatrix (n k : ℕ) : Matrix (Fin k) (Fin n) Bool :=
  if hk0 : k = 0 then fun i _ ↦ Fin.elim0 (hk0 ▸ i)
  else if hk1 : k = 1 then fun _ _ ↦ false
  else
    match n with
    | 0 => fun _ j ↦ Fin.elim0 j
    | m + 1 => fun i j ↦
      if hi : i.1 < (k + 1) / 2 then
        if hj : j.1 < m then
          canonicalMatrix m ((k + 1) / 2) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else
          false
      else
        if hj : j.1 < m then
          canonicalMatrix m (k / 2) ⟨i.1 - (k + 1) / 2, by omega⟩ ⟨j.1, hj⟩
        else
          true
termination_by k
decreasing_by all_goals omega

/-- The canonical projection sum $h_q(n, k) = m_q(H_{n,k})$. -/
noncomputable def canonicalProjSum (q n k : ℕ) : ℕ :=
  projUniqueRowSum q (canonicalMatrix n k)

theorem canonicalProjSum_def (q n k : ℕ) :
    canonicalProjSum q n k = projUniqueRowSum q (canonicalMatrix n k) := rfl

/-- Big-endian $n$-bit binary representation of a natural number `x`, sending column `j : Fin n`
to bit `n - 1 - j` of `x`. -/
def bigBinVec (n x : ℕ) : Fin n → Bool :=
  fun j ↦ x.testBit (n - 1 - j.1)

theorem bigBinVec_def (n x : ℕ) :
    bigBinVec n x = fun j : Fin n ↦ x.testBit (n - 1 - j.1) := rfl

@[simp, grind =]
theorem bigBinVec_apply (n x : ℕ) (j : Fin n) :
    bigBinVec n x j = x.testBit (n - 1 - j.1) := rfl

/-- Integer-indexed binomial coefficient $\binom{a}{b}$, evaluating to `0` when `a < 0`, `b < 0`,
or `b > a`. -/
def intChoose (a b : ℤ) : ℕ :=
  if 0 ≤ a ∧ 0 ≤ b then a.toNat.choose b.toNat else 0

theorem intChoose_def (a b : ℤ) :
    intChoose a b = if 0 ≤ a ∧ 0 ≤ b then a.toNat.choose b.toNat else 0 := rfl

@[simp]
theorem intChoose_ofNat (a b : ℕ) : intChoose (a : ℤ) (b : ℤ) = a.choose b := by
  simp [intChoose_def]

theorem intChoose_eq_zero_of_lt_zero_left {a b : ℤ} (ha : a < 0) : intChoose a b = 0 := by
  simp [intChoose_def, not_le_of_gt ha]

theorem intChoose_eq_zero_of_lt_zero_right {a b : ℤ} (hb : b < 0) : intChoose a b = 0 := by
  simp [intChoose_def, not_le_of_gt hb]

theorem intChoose_eq_zero_of_lt {a b : ℤ} (hab : a < b) : intChoose a b = 0 := by
  rw [intChoose_def]
  split_ifs with h
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

end Definitions

section UniqueRowCountAndProjAPI

theorem uniqueRowCount_eq_card_image {k : ℕ} {α : Type*} [DecidableEq (α → Bool)]
    (A : Matrix (Fin k) α Bool) :
    uniqueRowCount A = (Finset.univ.image (fun i : Fin k ↦ A i)).card := by
  rw [uniqueRowCount_def]
  have heq : Set.range (fun i : Fin k ↦ A i) = ↑(Finset.univ.image (fun i : Fin k ↦ A i)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [heq, Set.ncard_coe_finset]

@[simp]
theorem uniqueRowCount_zero_rows {α : Type*} (A : Matrix (Fin 0) α Bool) :
    uniqueRowCount A = 0 := by
  rw [uniqueRowCount_def, Set.range_eq_empty, Set.ncard_empty]

@[simp]
theorem uniqueRowCount_one_row {α : Type*} (A : Matrix (Fin 1) α Bool) :
    uniqueRowCount A = 1 := by
  rw [uniqueRowCount_def]
  have hrange : Set.range (fun i : Fin 1 ↦ A i) = {A 0} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.fin_one_eq_zero i] at hi; exact hi.symm,
      fun h ↦ ⟨0, h.symm⟩⟩
  rw [hrange, Set.ncard_singleton]

theorem uniqueRowCount_le_rows {k : ℕ} {α : Type*} (A : Matrix (Fin k) α Bool) :
    uniqueRowCount A ≤ k := by
  classical
  rw [uniqueRowCount_eq_card_image]
  exact (Finset.card_image_le).trans (by simp)

theorem uniqueRowCount_eq_rows_iff_injective {k : ℕ} {α : Type*}
    (A : Matrix (Fin k) α Bool) :
    uniqueRowCount A = k ↔ Function.Injective A := by
  classical
  rw [uniqueRowCount_eq_card_image]
  have hle : (Finset.univ : Finset (Fin k)).card = k := Finset.card_fin k
  constructor
  · intro hcard
    have hinj : Set.InjOn (fun i : Fin k ↦ A i) (Finset.univ : Finset (Fin k)) :=
      Finset.injOn_of_card_image_eq (hcard.trans hle.symm)
    intro i j hij
    exact hinj (Finset.mem_univ i) (Finset.mem_univ j) hij
  · intro hinj
    rw [Finset.card_image_of_injective _ hinj, hle]

theorem uniqueRowCount_eq_of_range_eq {k₁ k₂ : ℕ} {α : Type*}
    {A : Matrix (Fin k₁) α Bool} {B : Matrix (Fin k₂) α Bool}
    (h : Set.range (fun i : Fin k₁ ↦ A i) = Set.range (fun i : Fin k₂ ↦ B i)) :
    uniqueRowCount A = uniqueRowCount B := by
  simp only [uniqueRowCount_def, h]

theorem uniqueRowCount_submatrix_row_equiv {k₁ k₂ : ℕ} {α : Type*}
    (A : Matrix (Fin k₂) α Bool) (e : Fin k₁ ≃ Fin k₂) :
    uniqueRowCount (A.submatrix e id) = uniqueRowCount A := by
  refine uniqueRowCount_eq_of_range_eq ?_
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨e.symm j, ?_⟩
    change A (e (e.symm j)) = r
    simpa using hj

theorem uniqueRowCount_submatrix_col_equiv {k : ℕ} {α β : Type*}
    (A : Matrix (Fin k) α Bool) (e : β ≃ α) :
    uniqueRowCount (A.submatrix id e) = uniqueRowCount A := by
  rw [uniqueRowCount_def, uniqueRowCount_def]
  have himg : Set.range (fun i : Fin k ↦ (A.submatrix id e) i) =
      (fun r : α → Bool ↦ r ∘ e) '' Set.range (fun i : Fin k ↦ A i) := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨A i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨r₀, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [himg, Set.ncard_image_of_injective]
  intro r₁ r₂ h
  ext a
  have := congr_fun h (e.symm a)
  simpa using this

theorem uniqueRowCount_colSubmatrix_univ {k n : ℕ} (M : Matrix (Fin k) (Fin n) Bool) :
    uniqueRowCount (colSubmatrix M Finset.univ) = uniqueRowCount M := by
  let e : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun j ↦ ⟨j, Finset.mem_univ j⟩
      left_inv := fun j ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  exact uniqueRowCount_submatrix_col_equiv M e

@[simp]
theorem uniqueRowCount_colSubmatrix_empty {k n : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin n) Bool) :
    uniqueRowCount (colSubmatrix M ∅) = 1 := by
  rw [uniqueRowCount_def]
  have hrange : Set.range (fun i : Fin k ↦ colSubmatrix M ∅ i) =
      {fun _ : (∅ : Finset (Fin n)) ↦ false} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl⟩
      ext j
      exact absurd j.2 (Finset.notMem_empty _)
    · rintro rfl
      refine ⟨⟨0, hk⟩, funext fun j ↦ ?_⟩
      exact absurd j.2 (Finset.notMem_empty _)
  rw [hrange, Set.ncard_singleton]

@[simp]
theorem projUniqueRowSum_zero_rows {n : ℕ} (q : ℕ) (M : Matrix (Fin 0) (Fin n) Bool) :
    projUniqueRowSum q M = 0 := by
  simp [projUniqueRowSum_def]

@[simp]
theorem projUniqueRowSum_zero_left {k n : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin k) (Fin n) Bool) :
    projUniqueRowSum 0 M = 1 := by
  rw [projUniqueRowSum_def, Finset.powersetCard_zero, Finset.sum_singleton,
    uniqueRowCount_colSubmatrix_empty hk]

@[simp]
theorem projUniqueRowSum_one_row {n : ℕ} (q : ℕ) (M : Matrix (Fin 1) (Fin n) Bool) :
    projUniqueRowSum q M = n.choose q := by
  simp [projUniqueRowSum_def, Finset.card_powersetCard, Fintype.card_fin]

theorem projUniqueRowSum_eq_of_row_range_eq {k₁ k₂ n : ℕ} (q : ℕ)
    {M₁ : Matrix (Fin k₁) (Fin n) Bool} {M₂ : Matrix (Fin k₂) (Fin n) Bool}
    (h : Set.range (fun i : Fin k₁ ↦ M₁ i) = Set.range (fun i : Fin k₂ ↦ M₂ i)) :
    projUniqueRowSum q M₁ = projUniqueRowSum q M₂ := by
  rw [projUniqueRowSum_def, projUniqueRowSum_def]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  refine uniqueRowCount_eq_of_range_eq ?_
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : M₁ i ∈ Set.range (fun i' : Fin k₂ ↦ M₂ i') := h ▸ ⟨i, rfl⟩
    obtain ⟨i', hi'⟩ := hi
    exact ⟨i', funext fun j ↦ congr_fun hi' j.1⟩
  · rintro ⟨i', rfl⟩
    have hi' : M₂ i' ∈ Set.range (fun i : Fin k₁ ↦ M₁ i) := h.symm ▸ ⟨i', rfl⟩
    obtain ⟨i, hi⟩ := hi'
    exact ⟨i, funext fun j ↦ congr_fun hi j.1⟩

theorem projUniqueRowSum_submatrix_row_equiv {k₁ k₂ n : ℕ} (q : ℕ)
    (M : Matrix (Fin k₂) (Fin n) Bool) (e : Fin k₁ ≃ Fin k₂) :
    projUniqueRowSum q (M.submatrix e id) = projUniqueRowSum q M := by
  rw [projUniqueRowSum_def, projUniqueRowSum_def]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hsub : colSubmatrix (M.submatrix e id) Q = (colSubmatrix M Q).submatrix e id := rfl
  rw [hsub, uniqueRowCount_submatrix_row_equiv]

theorem projUniqueRowSum_submatrix_col_equiv {k n : ℕ} (q : ℕ)
    (M : Matrix (Fin k) (Fin n) Bool) (σ : Equiv.Perm (Fin n)) :
    projUniqueRowSum q (M.submatrix id σ) = projUniqueRowSum q M := by
  rw [projUniqueRowSum_def, projUniqueRowSum_def]
  refine Finset.sum_bij (fun Q _ ↦ Q.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_powersetCard] at hQ ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hQ.2]⟩
  · intro Q₁ _ Q₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro Q' hQ'
    rw [Finset.mem_powersetCard] at hQ'
    refine ⟨Q'.map σ.symm.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, hQ'.2]⟩, ?_⟩
    ext j
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      simpa using hb
    · intro hj
      refine ⟨σ.symm j, ⟨j, hj, rfl⟩, σ.apply_symm_apply j⟩
  · intro Q _
    let e : Q ≃ (Q.map σ.toEmbedding) :=
      { toFun := fun j ↦ ⟨σ j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
        invFun := fun j' ↦ ⟨σ.symm j'.1, by
          obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp j'.2
          rw [← hae]
          simpa using ha⟩
        left_inv := fun j ↦ Subtype.ext (σ.symm_apply_apply j.1)
        right_inv := fun j' ↦ Subtype.ext (σ.apply_symm_apply j'.1) }
    have hsub : colSubmatrix (M.submatrix id σ) Q =
        (colSubmatrix M (Q.map σ.toEmbedding)).submatrix id e := by
      ext i j
      simp [e]
    rw [hsub, uniqueRowCount_submatrix_col_equiv]

end UniqueRowCountAndProjAPI

section CanonicalMatrixProperties

/-- The canonical matrix with zero rows is the vacuous row-indexed matrix. -/
theorem canonicalMatrix_zero_rows (n : ℕ) :
    canonicalMatrix n 0 = fun i _ ↦ Fin.elim0 i := by
  ext i
  exact Fin.elim0 i

/-- The canonical single-row matrix `H_{n, 1}` is the all-`false` row vector. -/
theorem canonicalMatrix_one_row (n : ℕ) :
    canonicalMatrix n 1 = fun _ _ ↦ false := by
  rw [canonicalMatrix.eq_def]
  simp only [one_ne_zero, ↓reduceDIte]
  rfl

/-- Unfolding equation for `canonicalMatrix (m + 1) k` when `2 ≤ k`: top `⌈k / 2⌉` rows pair
`canonicalMatrix m ⌈k / 2⌉` with a trailing `false`, and bottom `⌊k / 2⌋` rows pair
`canonicalMatrix m ⌊k / 2⌋` with a trailing `true`. -/
theorem canonicalMatrix_succ_of_gt_one {m k : ℕ} (hk : 2 ≤ k) :
    canonicalMatrix (m + 1) k = fun i j ↦
      if hi : i.1 < (k + 1) / 2 then
        if hj : j.1 < m then
          canonicalMatrix m ((k + 1) / 2) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else
          false
      else
        if hj : j.1 < m then
          canonicalMatrix m (k / 2) ⟨i.1 - (k + 1) / 2, by omega⟩ ⟨j.1, hj⟩
        else
          true := by
  ext i j
  conv_lhs => rw [canonicalMatrix.eq_def]
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp only [hk0, ↓reduceDIte, hk1]

@[simp]
theorem canonicalProjSum_zero_rows (q n : ℕ) : canonicalProjSum q n 0 = 0 := by
  rw [canonicalProjSum_def, canonicalMatrix_zero_rows]
  exact projUniqueRowSum_zero_rows q _

/-- For `1 ≤ k`, the `0`-column projection sum `h_0(n, k)` equals `1`. -/
theorem canonicalProjSum_zero_left {n k : ℕ} (hk : 1 ≤ k) : canonicalProjSum 0 n k = 1 := by
  simp [canonicalProjSum_def, projUniqueRowSum_zero_left hk]

/-- Base value `h_q(n, 1) = n.choose q` for the single-row canonical matrix. -/
theorem canonicalProjSum_one (q n : ℕ) : canonicalProjSum q n 1 = n.choose q := by
  rw [canonicalProjSum_def, canonicalMatrix_one_row]
  exact projUniqueRowSum_one_row q _

/-- Reversing coordinates identifies `bigBinVec n x` with `Nat.binVec n x`. -/
theorem bigBinVec_eq_binVec_rev (n x : ℕ) (j : Fin n) :
    bigBinVec n x j = Nat.binVec n x j.rev := by
  simp only [bigBinVec_apply, Nat.binVec_apply, Fin.val_rev]
  have hj : n - 1 - j.1 = n - (j.1 + 1) := by omega
  rw [hj]

/-- `bigBinVec n` is injective on `{0, ..., 2 ^ n - 1}`. -/
theorem bigBinVec_injOn (n : ℕ) : Set.InjOn (bigBinVec n) (Set.Iio (2 ^ n)) := by
  intro x hx y hy hxy
  refine Nat.binVec_injOn n hx hy ?_
  ext j
  have := congr_fun hxy j.rev
  rwa [bigBinVec_eq_binVec_rev, bigBinVec_eq_binVec_rev, Fin.rev_rev] at this

private lemma bigBinVec_succ_two_mul {m x : ℕ} (j : Fin (m + 1)) :
    bigBinVec (m + 1) (2 * x) j =
      if hj : j.1 < m then bigBinVec m x ⟨j.1, hj⟩ else false := by
  simp only [bigBinVec_apply]
  split_ifs with hj
  · have hsub : m + 1 - 1 - j.1 = (m - 1 - j.1) + 1 := by omega
    rw [hsub, Nat.testBit_succ, Nat.mul_div_right x (by omega)]
  · have hj_eq : j.1 = m := by omega
    rw [hj_eq, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
    simp

private lemma bigBinVec_succ_two_mul_add_one {m x : ℕ} (j : Fin (m + 1)) :
    bigBinVec (m + 1) (2 * x + 1) j =
      if hj : j.1 < m then bigBinVec m x ⟨j.1, hj⟩ else true := by
  simp only [bigBinVec_apply]
  split_ifs with hj
  · have hsub : m + 1 - 1 - j.1 = (m - 1 - j.1) + 1 := by omega
    rw [hsub, Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega]
  · have hj_eq : j.1 = m := by omega
    rw [hj_eq, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
    simp

/-- The set of rows of `canonicalMatrix n k` coincides with `{bigBinVec n x | x < k}` whenever
`k ≤ 2 ^ n`. -/
theorem range_canonicalMatrix_eq_image_bigBinVec :
    ∀ k n : ℕ, k ≤ 2 ^ n →
      Set.range (fun i : Fin k ↦ canonicalMatrix n k i) =
        bigBinVec n '' {x : ℕ | x < k} := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hk
    by_cases hk0 : k = 0
    · subst hk0
      ext r
      simp
    · by_cases hk1 : k = 1
      · subst hk1
        ext r
        rw [canonicalMatrix_one_row]
        simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Nat.lt_one_iff]
        constructor
        · rintro ⟨_, rfl⟩
          exact ⟨0, rfl, funext fun j ↦ by simp⟩
        · rintro ⟨x, rfl, rfl⟩
          exact ⟨0, funext fun j ↦ by simp⟩
      · have hk2 : 2 ≤ k := by omega
        rcases n with _ | m
        · simp at hk; omega
        · have hceil_le : (k + 1) / 2 ≤ 2 ^ m := by
            rw [pow_succ'] at hk; omega
          have hfloor_le : k / 2 ≤ 2 ^ m := by
            rw [pow_succ'] at hk; omega
          have ih_ceil := ih ((k + 1) / 2) (by omega) m hceil_le
          have ih_floor := ih (k / 2) (by omega) m hfloor_le
          ext r
          simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨i, rfl⟩
            rw [canonicalMatrix_succ_of_gt_one hk2]
            dsimp only
            split_ifs with hi
            · have hrow : canonicalMatrix m ((k + 1) / 2) ⟨i.1, hi⟩ ∈
                  bigBinVec m '' {x : ℕ | x < (k + 1) / 2} := by
                rw [← ih_ceil]
                exact ⟨⟨i.1, hi⟩, rfl⟩
              obtain ⟨x, hx, hxrow⟩ := hrow
              have hx_lt : x < (k + 1) / 2 := hx
              refine ⟨2 * x, by omega, funext fun j ↦ ?_⟩
              rw [bigBinVec_succ_two_mul]
              split_ifs with hj
              · exact congr_fun hxrow ⟨j.1, hj⟩
              · rfl
            · have hrow : canonicalMatrix m (k / 2)
                  ⟨i.1 - (k + 1) / 2, by omega⟩ ∈
                  bigBinVec m '' {x : ℕ | x < k / 2} := by
                rw [← ih_floor]
                exact ⟨⟨i.1 - (k + 1) / 2, by omega⟩, rfl⟩
              obtain ⟨x, hx, hxrow⟩ := hrow
              have hx_lt : x < k / 2 := hx
              refine ⟨2 * x + 1, by omega, funext fun j ↦ ?_⟩
              rw [bigBinVec_succ_two_mul_add_one]
              split_ifs with hj
              · exact congr_fun hxrow ⟨j.1, hj⟩
              · rfl
          · rintro ⟨x, hx, rfl⟩
            change x < k at hx
            rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
            · have hy : bigBinVec m y ∈
                  Set.range (fun i : Fin ((k + 1) / 2) ↦
                    canonicalMatrix m ((k + 1) / 2) i) := by
                rw [ih_ceil]
                exact ⟨y, show y < (k + 1) / 2 by omega, rfl⟩
              obtain ⟨i₀, hi₀⟩ := hy
              have hi₀_lt : i₀.1 < (k + 1) / 2 := i₀.2
              have hle_k : (k + 1) / 2 ≤ k := by omega
              refine ⟨⟨i₀.1, lt_of_lt_of_le hi₀_lt hle_k⟩, ?_⟩
              rw [canonicalMatrix_succ_of_gt_one hk2]
              ext j
              dsimp only
              simp only [hi₀_lt, ↓reduceDIte, bigBinVec_succ_two_mul]
              split_ifs with hj
              · exact congr_fun hi₀ ⟨j.1, hj⟩
              · rfl
            · have hy : bigBinVec m y ∈
                  Set.range (fun i : Fin (k / 2) ↦
                    canonicalMatrix m (k / 2) i) := by
                rw [ih_floor]
                exact ⟨y, show y < k / 2 by omega, rfl⟩
              obtain ⟨i₀, hi₀⟩ := hy
              have hi₀_lt : i₀.1 < k / 2 := i₀.2
              have hsum_lt : (k + 1) / 2 + i₀.1 < k := by omega
              refine ⟨⟨(k + 1) / 2 + i₀.1, hsum_lt⟩, ?_⟩
              rw [canonicalMatrix_succ_of_gt_one hk2]
              ext j
              dsimp only
              have hnot : ¬ ((k + 1) / 2 + i₀.1 < (k + 1) / 2) := by omega
              simp only [hnot, ↓reduceDIte, bigBinVec_succ_two_mul_add_one]
              split_ifs with hj
              · have hsub : (⟨(k + 1) / 2 + i₀.1 - (k + 1) / 2, by omega⟩ :
                    Fin (k / 2)) = i₀ := Fin.ext (Nat.add_sub_cancel_left _ _)
                rw [hsub]
                exact congr_fun hi₀ ⟨j.1, hj⟩
              · rfl

/-- When `k ≤ 2 ^ n`, all `k` rows of `canonicalMatrix n k` are pairwise distinct, so
`canonicalMatrix n k ∈ distinctRowMatrices n k`. -/
theorem canonicalMatrix_mem_distinctRowMatrices {n k : ℕ} (hk : k ≤ 2 ^ n) :
    canonicalMatrix n k ∈ distinctRowMatrices n k := by
  classical
  rw [mem_distinctRowMatrices_iff, ← uniqueRowCount_eq_rows_iff_injective, uniqueRowCount_def,
    range_canonicalMatrix_eq_image_bigBinVec k n hk]
  have hset : bigBinVec n '' {x : ℕ | x < k} = ↑((Finset.range k).image (bigBinVec n)) := by
    ext r
    simp
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  refine (bigBinVec_injOn n).mono fun x hx ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_range, Set.mem_Iio] at hx ⊢
  omega

/-- Whenever `k ≤ 2 ^ n`, `distinctRowMatrices n k` is nonempty (witnessed by `H_{n, k}`). -/
theorem distinctRowMatrices_nonempty {n k : ℕ} (hk : k ≤ 2 ^ n) :
    (distinctRowMatrices n k).Nonempty :=
  ⟨canonicalMatrix n k, canonicalMatrix_mem_distinctRowMatrices hk⟩

/-- The minimum projection sum `m_q(n, k)` is bounded above by `projUniqueRowSum q M` for any
matrix `M ∈ distinctRowMatrices n k`. -/
theorem minProjUniqueRowSum_le_of_mem {q n k : ℕ} {M : Matrix (Fin k) (Fin n) Bool}
    (hM : M ∈ distinctRowMatrices n k) :
    minProjUniqueRowSum q n k ≤ projUniqueRowSum q M :=
  Nat.sInf_le ⟨M, hM, rfl⟩

/-- Whenever `k ≤ 2 ^ n`, `minProjUniqueRowSum q n k ≤ canonicalProjSum q n k`. -/
theorem minProjUniqueRowSum_le_canonicalProjSum {q n k : ℕ} (hk : k ≤ 2 ^ n) :
    minProjUniqueRowSum q n k ≤ canonicalProjSum q n k :=
  minProjUniqueRowSum_le_of_mem (canonicalMatrix_mem_distinctRowMatrices hk)

/-- Whenever `k ≤ 2 ^ n`, some matrix `M ∈ distinctRowMatrices n k` attains
`projUniqueRowSum q M = minProjUniqueRowSum q n k`. -/
theorem exists_eq_minProjUniqueRowSum {q n k : ℕ} (hk : k ≤ 2 ^ n) :
    ∃ M ∈ distinctRowMatrices n k, projUniqueRowSum q M = minProjUniqueRowSum q n k := by
  have hne : (projUniqueRowSum q '' distinctRowMatrices n k).Nonempty :=
    ⟨canonicalProjSum q n k, canonicalMatrix n k, canonicalMatrix_mem_distinctRowMatrices hk, rfl⟩
  obtain ⟨M, hM, hMeq⟩ := Nat.sInf_mem hne
  exact ⟨M, hM, hMeq⟩

@[simp]
theorem minProjUniqueRowSum_zero_left {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    minProjUniqueRowSum 0 n k = 1 := by
  apply le_antisymm
  · exact (minProjUniqueRowSum_le_canonicalProjSum hk2).trans
      (by rw [canonicalProjSum_zero_left hk1])
  · obtain ⟨M, _, hMeq⟩ := exists_eq_minProjUniqueRowSum (q := 0) hk2
    rw [← hMeq, projUniqueRowSum_zero_left hk1]

@[simp]
theorem minProjUniqueRowSum_one_row (q n : ℕ) :
    minProjUniqueRowSum q n 1 = n.choose q := by
  have hk : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  apply le_antisymm
  · exact (minProjUniqueRowSum_le_canonicalProjSum hk).trans (by rw [canonicalProjSum_one])
  · obtain ⟨M, _, hMeq⟩ := exists_eq_minProjUniqueRowSum (q := q) hk
    rw [← hMeq, projUniqueRowSum_one_row]

/-- Positive intended-domain witness: `H_{3,5}` belongs to `\mathcal{M}_{3,5}` with
`5 ≤ 2 ^ 3`. -/
theorem canonicalMatrix_three_five_mem :
    canonicalMatrix 3 5 ∈ distinctRowMatrices 3 5 :=
  canonicalMatrix_mem_distinctRowMatrices (by decide)

end CanonicalMatrixProperties

end Papers.arxiv_2402_04907
