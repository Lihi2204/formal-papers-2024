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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Matrix Classes and Matching Factors on the Birkhoff Polytope

This module formalizes the foundational matrix classes, scalar matching factors, and concrete
low-dimensional examples from Suvadip Sana, "A scalar matching factor on the Birkhoff polytope
characterizing permutation and uniform matrices" (`arXiv:2406.16284`).

## Main declarations

* `birkhoffPolytope`: the submonoid of `n × n` real doubly stochastic (bistochastic) matrices.
* `permMatrixSet`, `IsPermMatrix`: the set and predicate of `n × n` real permutation matrices,
  together with `isPermMatrix_iff_bistochastic_unique_one`.
* `uniformMatrix`, `IsUniformMatrix`: the unique `n × n` uniform bistochastic matrix with entries
  `1 / n` and its characterizing predicate.
* `IsStarPositive`, `starPositiveSet`: nonnegative `n × n` matrices with at least one positive
  entry in every row and every column.
* `IsStarPermMatrix`, `starPermMatrixSet`: nonnegative `n × n` matrices with a unique positive
  entry in every row and every column, characterized via `isStarPermMatrix_iff_exists_perm_pos`.
* `IsStarUniformMatrix`, `starUniformMatrixSet`: `*`-positive matrices with all entries equal,
  characterized via `isStarUniformMatrix_iff_exists_const`.
* `rowNormSq`, `colNormSq`: squared Euclidean norms of rows and columns.
* `rowColMatchingFactor`, `matchingFactor`: the `k`-th matching factor
  `\lambda(k) = \|B_{k \cdot}\|_2^2 \|B_{\cdot k}\|_2^2` and the total matching factor
  `M(B) = \prod_{k=1}^n \lambda(k)`.
* `starRowColMatchingFactor`, `starMatchingFactor`: the normalized `k`-th matching factor
  `\lambda^*(k)` and total matching factor `M^*(A)` for `*`-positive matrices, agreeing with
  `matchingFactor` on `birkhoffPolytope n`.
* Concrete `2 × 2` and `3 × 3` matrix examples (`exBistochasticTwo`, `exBistochasticThree`,
  `exPermTwo`, `exPermThree`, `exUniformTwo`, `exUniformThree`, `exStarPosTwo`, `exStarPosThree`,
  `exStarPermTwo`, `exStarPermThree`, `exStarUniformTwo`, `exStarUniformThree`) and their
  membership and strict separation theorems.

## Source correspondence

* Section 2 (Definitions and Notations): defines bistochastic matrices (`birkhoffPolytope`),
  permutation matrices (`permMatrixSet`, `IsPermMatrix`), uniform matrices (`uniformMatrix`,
  `IsUniformMatrix`), `*`-positive matrices (`IsStarPositive`, `starPositiveSet`),
  `*`-permutation matrices (`IsStarPermMatrix`, `starPermMatrixSet`), `*`-uniform matrices
  (`IsStarUniformMatrix`, `starUniformMatrixSet`), and the twelve illustrative examples.
* Section 3 (Main result, definitions): defines `\lambda(k)` (`rowColMatchingFactor`), `M(B)`
  (`matchingFactor`), `\lambda^*(k)` (`starRowColMatchingFactor`), and `M^*(A)`
  (`starMatchingFactor`), and notes that `M^*(B) = M(B)` for bistochastic `B`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16284

open Finset Matrix

/-! ### Bistochastic, Permutation, and Uniform Matrices -/

/-- The Birkhoff polytope of order `n`, consisting of all `n × n` real doubly stochastic
(bistochastic) matrices. -/
def birkhoffPolytope (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
  doublyStochastic ℝ (Fin n)

@[simp]
theorem mem_birkhoffPolytope_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    B ∈ birkhoffPolytope n ↔ B ∈ doublyStochastic ℝ (Fin n) :=
  Iff.rfl

/-- The set of all `n × n` real permutation matrices. -/
def permMatrixSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ

/-- A real `n × n` matrix is a permutation matrix if it lies in `permMatrixSet n`. -/
def IsPermMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P ∈ permMatrixSet n

@[simp]
theorem mem_permMatrixSet_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    P ∈ permMatrixSet n ↔ IsPermMatrix P :=
  Iff.rfl

theorem isPermMatrix_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsPermMatrix P ↔ ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ = P :=
  Set.mem_range

theorem permMatrix_isPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsPermMatrix (σ.permMatrix ℝ) :=
  Set.mem_range_self σ

theorem IsPermMatrix.mem_doublyStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsPermMatrix P) : P ∈ doublyStochastic ℝ (Fin n) := by
  rcases (isPermMatrix_iff P).mp hP with ⟨σ, rfl⟩
  exact permMatrix_mem_doublyStochastic

theorem IsPermMatrix.transpose {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsPermMatrix P) :
    IsPermMatrix Pᵀ := by
  rcases (isPermMatrix_iff P).mp hP with ⟨σ, rfl⟩
  rw [Matrix.transpose_permMatrix]
  exact permMatrix_isPermMatrix σ⁻¹

private lemma permMatrix_apply_eq_ite {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (σ.permMatrix ℝ) i j = if σ i = j then 1 else 0 := by
  have hrow : (σ.permMatrix ℝ) i = Pi.single (σ i) (1 : ℝ) :=
    PEquiv.toMatrix_toPEquiv_apply σ i
  rw [hrow, Pi.single_apply]
  simp only [eq_comm]

private lemma eq_zero_of_sum_eq_one_of_entry_eq_one {n : ℕ} {f : Fin n → ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k) (hf_sum : ∑ k, f k = 1) {k₀ k : Fin n}
    (hk₀ : f k₀ = 1) (hk : k ≠ k₀) : f k = 0 := by
  have h_erase : ∑ j ∈ Finset.univ.erase k₀, f j = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf_nonneg j).mp h_erase k
    (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

/-- A real `n × n` matrix is a permutation matrix if and only if it is doubly stochastic and each
row and column contains a unique nonzero entry, which equals `1`. -/
theorem isPermMatrix_iff_bistochastic_unique_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsPermMatrix P ↔
      P ∈ doublyStochastic ℝ (Fin n) ∧
        (∀ i, ∃! j, P i j ≠ 0 ∧ P i j = 1) ∧
        (∀ j, ∃! i, P i j ≠ 0 ∧ P i j = 1) := by
  constructor
  · intro hP
    rcases (isPermMatrix_iff P).mp hP with ⟨σ, rfl⟩
    refine ⟨permMatrix_mem_doublyStochastic, ?_, ?_⟩
    · intro i
      refine ⟨σ i, ⟨by simp, by simp⟩, ?_⟩
      rintro j ⟨hj0, _⟩
      by_contra hij
      exact hj0 (by simp [Ne.symm hij])
    · intro j
      refine ⟨σ.symm j, ⟨by simp, by simp⟩, ?_⟩
      rintro i ⟨hi0, _⟩
      by_contra hij
      have hne : σ i ≠ j := fun h ↦ hij (σ.symm_apply_eq.mpr h.symm).symm
      exact hi0 (by simp [hne])
  · rintro ⟨hB, hrow, hcol⟩
    let f : Fin n → Fin n := fun i ↦ Classical.choose (hrow i).exists
    have hf_spec : ∀ i, P i (f i) ≠ 0 ∧ P i (f i) = 1 :=
      fun i ↦ Classical.choose_spec (hrow i).exists
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfi
      have h₁ := hf_spec i₁
      have h₂ := hf_spec i₂
      rw [hfi] at h₁
      exact (hcol (f i₂)).unique h₁ h₂
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
    refine (isPermMatrix_iff P).mpr ⟨σ, ?_⟩
    ext i j
    rw [permMatrix_apply_eq_ite]
    have hσi : σ i = f i := rfl
    rw [hσi]
    split_ifs with hij
    · rw [← hij, (hf_spec i).2]
    · exact (eq_zero_of_sum_eq_one_of_entry_eq_one
        (fun k ↦ nonneg_of_mem_doublyStochastic hB)
        (sum_row_of_mem_doublyStochastic hB i)
        (hf_spec i).2 (Ne.symm hij)).symm

/-- The uniform matrix of order `n`, with every entry equal to `1 / n`. -/
noncomputable def uniformMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1 / (n : ℝ)

@[simp]
theorem uniformMatrix_apply {n : ℕ} (i j : Fin n) :
    uniformMatrix n i j = 1 / (n : ℝ) :=
  rfl

/-- A real `n × n` matrix is uniform if it is doubly stochastic and every entry equals `1 / n`. -/
def IsUniformMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  U ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j, U i j = 1 / (n : ℝ)

theorem isUniformMatrix_iff {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    IsUniformMatrix U ↔ U ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j, U i j = 1 / (n : ℝ) :=
  Iff.rfl

theorem uniformMatrix_mem_doublyStochastic {n : ℕ} (hn : 0 < n) :
    uniformMatrix n ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  simp only [uniformMatrix_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun _ _ ↦ by positivity, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [hn0]
  · simp [hn0]

theorem isUniformMatrix_iff_eq_uniformMatrix {n : ℕ} (hn : 0 < n)
    (U : Matrix (Fin n) (Fin n) ℝ) : IsUniformMatrix U ↔ U = uniformMatrix n := by
  constructor
  · intro hU
    ext i j
    exact hU.2 i j
  · rintro rfl
    exact ⟨uniformMatrix_mem_doublyStochastic hn, fun _ _ ↦ rfl⟩

theorem existsUnique_uniformMatrix {n : ℕ} (hn : 0 < n) :
    ∃! U : Matrix (Fin n) (Fin n) ℝ, IsUniformMatrix U :=
  ⟨uniformMatrix n,
    (isUniformMatrix_iff_eq_uniformMatrix hn (uniformMatrix n)).mpr rfl,
    fun U hU ↦ (isUniformMatrix_iff_eq_uniformMatrix hn U).mp hU⟩

/-! ### Star-Positive, Star-Permutation, and Star-Uniform Matrices -/

/-- A real `n × n` matrix is `*`-positive if all entries are nonnegative and every row and column
contains at least one strictly positive entry. -/
def IsStarPositive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∃ j, 0 < A i j) ∧ (∀ j, ∃ i, 0 < A i j)

theorem isStarPositive_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStarPositive A ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∃ j, 0 < A i j) ∧ (∀ j, ∃ i, 0 < A i j) :=
  Iff.rfl

/-- The set of all `n × n` real `*`-positive matrices. -/
def starPositiveSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | IsStarPositive A}

@[simp]
theorem mem_starPositiveSet_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ starPositiveSet n ↔ IsStarPositive A :=
  Iff.rfl

theorem IsStarPositive.nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) (i j : Fin n) : 0 ≤ A i j :=
  hA.1 i j

theorem IsStarPositive.rowSum_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) (i : Fin n) : 0 < ∑ j, A i j := by
  obtain ⟨j, hj⟩ := hA.2.1 i
  exact Finset.sum_pos' (fun k _ ↦ hA.1 i k) ⟨j, Finset.mem_univ j, hj⟩

theorem IsStarPositive.colSum_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) (j : Fin n) : 0 < ∑ i, A i j := by
  obtain ⟨i, hi⟩ := hA.2.2 j
  exact Finset.sum_pos' (fun k _ ↦ hA.1 k j) ⟨i, Finset.mem_univ i, hi⟩

theorem IsStarPositive.of_mem_doublyStochastic {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) : IsStarPositive B := by
  refine ⟨fun i j ↦ nonneg_of_mem_doublyStochastic hB, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_contra! h
    have hzero : ∑ j, B i j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (h j) (nonneg_of_mem_doublyStochastic hB)
    linarith [sum_row_of_mem_doublyStochastic hB i]
  · by_contra! h
    have hzero : ∑ i, B i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (nonneg_of_mem_doublyStochastic hB)
    linarith [sum_col_of_mem_doublyStochastic hB j]

theorem IsStarPositive.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPositive A) : IsStarPositive Aᵀ :=
  ⟨fun i j ↦ hA.1 j i, fun i ↦ hA.2.2 i, fun j ↦ hA.2.1 j⟩

/-- A real `n × n` matrix is a `*`-permutation matrix if all entries are nonnegative and each row
and column contains a unique strictly positive entry. -/
def IsStarPermMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∃! j, 0 < A i j) ∧ (∀ j, ∃! i, 0 < A i j)

theorem isStarPermMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStarPermMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∃! j, 0 < A i j) ∧ (∀ j, ∃! i, 0 < A i j) :=
  Iff.rfl

/-- The set of all `n × n` real `*`-permutation matrices. -/
def starPermMatrixSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | IsStarPermMatrix A}

@[simp]
theorem mem_starPermMatrixSet_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ starPermMatrixSet n ↔ IsStarPermMatrix A :=
  Iff.rfl

theorem IsStarPermMatrix.isStarPositive {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPermMatrix A) : IsStarPositive A :=
  ⟨hA.1, fun i ↦ (hA.2.1 i).exists, fun j ↦ (hA.2.2 j).exists⟩

theorem IsStarPermMatrix.of_isPermMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsPermMatrix P) : IsStarPermMatrix P := by
  obtain ⟨hB, hrow, hcol⟩ := (isPermMatrix_iff_bistochastic_unique_one P).mp hP
  refine ⟨fun i j ↦ nonneg_of_mem_doublyStochastic hB, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j₀, ⟨_, hj₀⟩, _⟩ := hrow i
    refine ⟨j₀, by linarith, fun j hj ↦ ?_⟩
    by_contra hne
    have hzero := eq_zero_of_sum_eq_one_of_entry_eq_one
      (fun k ↦ nonneg_of_mem_doublyStochastic hB)
      (sum_row_of_mem_doublyStochastic hB i) hj₀ hne
    linarith
  · obtain ⟨i₀, ⟨_, hi₀⟩, _⟩ := hcol j
    refine ⟨i₀, by linarith, fun i hi ↦ ?_⟩
    by_contra hne
    have hzero := eq_zero_of_sum_eq_one_of_entry_eq_one
      (fun k ↦ nonneg_of_mem_doublyStochastic hB)
      (sum_col_of_mem_doublyStochastic hB j) hi₀ hne
    linarith

theorem IsStarPermMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarPermMatrix A) : IsStarPermMatrix Aᵀ :=
  ⟨fun i j ↦ hA.1 j i, fun i ↦ hA.2.2 i, fun j ↦ hA.2.1 j⟩

private lemma diagonal_mul_permMatrix_apply {n : ℕ} (d : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (Matrix.diagonal d * σ.permMatrix ℝ) i j = if σ i = j then d i else 0 := by
  rw [Matrix.diagonal_mul, permMatrix_apply_eq_ite]
  split_ifs <;> simp

/-- A real `n × n` matrix is a `*`-permutation matrix if and only if it is the product of a
diagonal matrix with strictly positive diagonal entries and a permutation matrix. -/
theorem isStarPermMatrix_iff_exists_perm_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStarPermMatrix A ↔
      ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ),
        (∀ i, 0 < d i) ∧ A = Matrix.diagonal d * σ.permMatrix ℝ := by
  constructor
  · intro hA
    let f : Fin n → Fin n := fun i ↦ Classical.choose (hA.2.1 i).exists
    have hf_pos : ∀ i, 0 < A i (f i) := fun i ↦ Classical.choose_spec (hA.2.1 i).exists
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfi
      have h₁ := hf_pos i₁
      have h₂ := hf_pos i₂
      rw [hfi] at h₁
      exact (hA.2.2 (f i₂)).unique h₁ h₂
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
    refine ⟨σ, fun i ↦ A i (σ i), fun i ↦ hf_pos i, ?_⟩
    ext i j
    rw [diagonal_mul_permMatrix_apply]
    have hσi : σ i = f i := rfl
    rw [hσi]
    split_ifs with hij
    · rw [hij]
    · by_contra hne
      have hpos : 0 < A i j := lt_of_le_of_ne (hA.1 i j) (Ne.symm hne)
      exact hij ((hA.2.1 i).unique hpos (hf_pos i)).symm
  · rintro ⟨σ, d, hd, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [diagonal_mul_permMatrix_apply]
      split_ifs
      · exact le_of_lt (hd i)
      · exact le_rfl
    · refine ⟨σ i, ?_, fun j hj ↦ ?_⟩
      · dsimp only
        rw [diagonal_mul_permMatrix_apply]
        simp [hd i]
      · dsimp only at hj
        rw [diagonal_mul_permMatrix_apply] at hj
        split_ifs at hj with h
        · exact h.symm
        · exact False.elim (lt_irrefl 0 hj)
    · refine ⟨σ.symm j, ?_, fun i hi ↦ ?_⟩
      · dsimp only
        rw [diagonal_mul_permMatrix_apply]
        simp [hd (σ.symm j)]
      · dsimp only at hi
        rw [diagonal_mul_permMatrix_apply] at hi
        split_ifs at hi with h
        · exact (σ.symm_apply_eq.mpr h.symm).symm
        · exact False.elim (lt_irrefl 0 hi)

/-- A real `n × n` matrix is `*`-uniform if it is `*`-positive and all of its entries are
equal. -/
def IsStarUniformMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsStarPositive A ∧ ∀ i₁ j₁ i₂ j₂, A i₁ j₁ = A i₂ j₂

theorem isStarUniformMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStarUniformMatrix A ↔ IsStarPositive A ∧ ∀ i₁ j₁ i₂ j₂, A i₁ j₁ = A i₂ j₂ :=
  Iff.rfl

/-- The set of all `n × n` real `*`-uniform matrices. -/
def starUniformMatrixSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | IsStarUniformMatrix A}

@[simp]
theorem mem_starUniformMatrixSet_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ starUniformMatrixSet n ↔ IsStarUniformMatrix A :=
  Iff.rfl

theorem IsStarUniformMatrix.isStarPositive {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarUniformMatrix A) : IsStarPositive A :=
  hA.1

theorem IsStarUniformMatrix.of_isUniformMatrix {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUniformMatrix U) : IsStarUniformMatrix U :=
  ⟨IsStarPositive.of_mem_doublyStochastic hU.1, fun i₁ j₁ i₂ j₂ ↦ by rw [hU.2 i₁ j₁, hU.2 i₂ j₂]⟩

theorem uniformMatrix_isStarUniformMatrix {n : ℕ} (hn : 0 < n) :
    IsStarUniformMatrix (uniformMatrix n) :=
  IsStarUniformMatrix.of_isUniformMatrix ⟨uniformMatrix_mem_doublyStochastic hn, fun _ _ ↦ rfl⟩

theorem IsStarUniformMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStarUniformMatrix A) : IsStarUniformMatrix Aᵀ :=
  ⟨hA.1.transpose, fun i₁ j₁ i₂ j₂ ↦ hA.2 j₁ i₁ j₂ i₂⟩

theorem isStarUniformMatrix_iff_exists_const {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStarUniformMatrix A ↔ ∃ c : ℝ, 0 < c ∧ A = Matrix.of fun _ _ ↦ c := by
  constructor
  · intro hA
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨j₀, hj₀⟩ := hA.1.2.1 i₀
    refine ⟨A i₀ i₀, ?_, ?_⟩
    · rw [hA.2 i₀ i₀ i₀ j₀]
      exact hj₀
    · ext i j
      exact hA.2 i j i₀ i₀
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨fun _ _ ↦ le_of_lt hc, fun i ↦ ⟨i, hc⟩, fun j ↦ ⟨j, hc⟩⟩,
      fun _ _ _ _ ↦ rfl⟩

/-! ### Row and Column Squared Norms and Scalar Matching Factors -/

/-- Squared Euclidean norm `\|A_{k \cdot}\|_2^2` of the `k`-th row of `A`. -/
def rowNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  ∑ i, A k i ^ 2

/-- Squared Euclidean norm `\|A_{\cdot k}\|_2^2` of the `k`-th column of `A`. -/
def colNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  ∑ j, A j k ^ 2

theorem rowNormSq_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    rowNormSq A k = ∑ i, A k i ^ 2 :=
  rfl

theorem rowNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    0 ≤ rowNormSq A k :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (A k i)

theorem rowNormSq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    rowNormSq Aᵀ k = colNormSq A k :=
  rfl

theorem rowNormSq_eq_euclidean_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    rowNormSq A k = ‖WithLp.toLp 2 (A k)‖ ^ 2 := by
  rw [rowNormSq_def, EuclideanSpace.real_norm_sq_eq]

theorem colNormSq_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    colNormSq A k = ∑ j, A j k ^ 2 :=
  rfl

theorem colNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    0 ≤ colNormSq A k :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (A j k)

theorem colNormSq_eq_rowNormSq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    colNormSq A k = rowNormSq Aᵀ k :=
  rfl

private lemma colNormSq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    colNormSq Aᵀ k = rowNormSq A k :=
  rfl

theorem colNormSq_eq_euclidean_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    colNormSq A k = ‖WithLp.toLp 2 (fun j ↦ A j k)‖ ^ 2 := by
  rw [colNormSq_def, EuclideanSpace.real_norm_sq_eq]

/-- The `k`-th matching factor `\lambda(k) = \|B_{k \cdot}\|_2^2 \|B_{\cdot k}\|_2^2` of `B`. -/
def rowColMatchingFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  rowNormSq B k * colNormSq B k

theorem rowColMatchingFactor_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    rowColMatchingFactor B k = rowNormSq B k * colNormSq B k :=
  rfl

theorem rowColMatchingFactor_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    0 ≤ rowColMatchingFactor B k :=
  mul_nonneg (rowNormSq_nonneg B k) (colNormSq_nonneg B k)

theorem rowColMatchingFactor_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    rowColMatchingFactor Bᵀ k = rowColMatchingFactor B k := by
  rw [rowColMatchingFactor_def, rowNormSq_transpose, colNormSq_transpose, mul_comm,
    ← rowColMatchingFactor_def]

/-- The scalar matching factor `M(B) = \prod_{k=1}^n \lambda(k)` of `B`. -/
def matchingFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ k, rowColMatchingFactor B k

theorem matchingFactor_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    matchingFactor B = ∏ k, rowColMatchingFactor B k :=
  rfl

theorem matchingFactor_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matchingFactor B :=
  Finset.prod_nonneg fun k _ ↦ rowColMatchingFactor_nonneg B k

theorem matchingFactor_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    matchingFactor Bᵀ = matchingFactor B := by
  simp_rw [matchingFactor_def, rowColMatchingFactor_transpose]

/-- The normalized `k`-th matching factor `\lambda^*(k)` for `*`-positive matrices. -/
noncomputable def starRowColMatchingFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : ℝ :=
  (rowNormSq A k * colNormSq A k) / ((∑ i, A k i) ^ 2 * (∑ j, A j k) ^ 2)

theorem starRowColMatchingFactor_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    starRowColMatchingFactor A k =
      (rowNormSq A k * colNormSq A k) / ((∑ i, A k i) ^ 2 * (∑ j, A j k) ^ 2) :=
  rfl

theorem starRowColMatchingFactor_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    0 ≤ starRowColMatchingFactor A k :=
  div_nonneg (mul_nonneg (rowNormSq_nonneg A k) (colNormSq_nonneg A k))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem starRowColMatchingFactor_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    starRowColMatchingFactor Aᵀ k = starRowColMatchingFactor A k := by
  rw [starRowColMatchingFactor_def, starRowColMatchingFactor_def,
    rowNormSq_transpose, colNormSq_transpose]
  change (colNormSq A k * rowNormSq A k) / ((∑ i, A i k) ^ 2 * (∑ j, A k j) ^ 2) =
    (rowNormSq A k * colNormSq A k) / ((∑ i, A k i) ^ 2 * (∑ j, A j k) ^ 2)
  ring

/-- The normalized scalar matching factor `M^*(A) = \prod_{k=1}^n \lambda^*(k)`. -/
noncomputable def starMatchingFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ k, starRowColMatchingFactor A k

theorem starMatchingFactor_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    starMatchingFactor A = ∏ k, starRowColMatchingFactor A k :=
  rfl

theorem starMatchingFactor_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ starMatchingFactor A :=
  Finset.prod_nonneg fun k _ ↦ starRowColMatchingFactor_nonneg A k

theorem starMatchingFactor_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    starMatchingFactor Aᵀ = starMatchingFactor A := by
  simp_rw [starMatchingFactor_def, starRowColMatchingFactor_transpose]

theorem starMatchingFactor_eq_matchingFactor_of_mem_doublyStochastic {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ doublyStochastic ℝ (Fin n)) :
    starMatchingFactor B = matchingFactor B := by
  rw [starMatchingFactor_def, matchingFactor_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [starRowColMatchingFactor_def, rowColMatchingFactor_def,
    sum_row_of_mem_doublyStochastic hB k, sum_col_of_mem_doublyStochastic hB k]
  norm_num

/-! ### Concrete Matrix Examples -/

private lemma not_mem_doublyStochastic_of_rowSum_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (i : Fin n) (h : ∑ j, M i j ≠ 1) : M ∉ doublyStochastic ℝ (Fin n) :=
  fun hM ↦ h (sum_row_of_mem_doublyStochastic hM i)

private lemma not_isPermMatrix_of_not_mem_doublyStochastic {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (h : P ∉ doublyStochastic ℝ (Fin n)) :
    ¬ IsPermMatrix P :=
  fun hP ↦ h hP.mem_doublyStochastic

private lemma not_isUniformMatrix_of_not_mem_doublyStochastic {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (h : U ∉ doublyStochastic ℝ (Fin n)) :
    ¬ IsUniformMatrix U :=
  fun hU ↦ h hU.1

/-- First `2 × 2` bistochastic matrix example with all entries `1 / 2`. -/
noncomputable def exBistochasticTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 2

theorem exBistochasticTwo_mem_doublyStochastic :
    exBistochasticTwo ∈ doublyStochastic ℝ (Fin 2) :=
  uniformMatrix_mem_doublyStochastic (by decide)

theorem exBistochasticTwo_mem_birkhoffPolytope :
    exBistochasticTwo ∈ birkhoffPolytope 2 :=
  exBistochasticTwo_mem_doublyStochastic

/-- First `3 × 3` bistochastic matrix example with rows `(1/3, 1/3, 1/3)`, `(0, 2/3, 1/3)`,
and `(2/3, 0, 1/3)`. -/
noncomputable def exBistochasticThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then 1 / 3
    else if i = 1 then (if j = 0 then 0 else if j = 1 then 2 / 3 else 1 / 3)
    else (if j = 0 then 2 / 3 else if j = 1 then 0 else 1 / 3)

theorem exBistochasticThree_mem_doublyStochastic :
    exBistochasticThree ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exBistochasticThree] <;> norm_num
  · fin_cases i <;> simp only [exBistochasticThree, Fin.sum_univ_three, Matrix.of_apply] <;>
      norm_num
  · fin_cases j <;> simp only [exBistochasticThree, Fin.sum_univ_three, Matrix.of_apply] <;>
      norm_num

theorem exBistochasticThree_mem_birkhoffPolytope :
    exBistochasticThree ∈ birkhoffPolytope 3 :=
  exBistochasticThree_mem_doublyStochastic

/-- `2 × 2` anti-diagonal permutation matrix example. -/
def exPermTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem exPermTwo_isPermMatrix : IsPermMatrix exPermTwo := by
  refine (isPermMatrix_iff exPermTwo).mpr ⟨Equiv.swap 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exPermTwo]

theorem exPermTwo_mem_doublyStochastic : exPermTwo ∈ doublyStochastic ℝ (Fin 2) :=
  exPermTwo_isPermMatrix.mem_doublyStochastic

/-- `3 × 3` cyclic permutation matrix example mapping `(0, 1, 2) ↦ (1, 2, 0)`. -/
def exPermThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

theorem exPermThree_isPermMatrix : IsPermMatrix exPermThree := by
  refine (isPermMatrix_iff exPermThree).mpr ⟨Equiv.addRight (1 : Fin 3), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exPermThree]

theorem exPermThree_mem_doublyStochastic : exPermThree ∈ doublyStochastic ℝ (Fin 3) :=
  exPermThree_isPermMatrix.mem_doublyStochastic

/-- `2 × 2` uniform matrix example. -/
noncomputable def exUniformTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 2

theorem exUniformTwo_isUniformMatrix : IsUniformMatrix exUniformTwo :=
  ⟨uniformMatrix_mem_doublyStochastic (by decide), fun _ _ ↦ by norm_num [exUniformTwo]⟩

/-- `3 × 3` uniform matrix example. -/
noncomputable def exUniformThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 3

theorem exUniformThree_isUniformMatrix : IsUniformMatrix exUniformThree :=
  ⟨uniformMatrix_mem_doublyStochastic (by decide), fun _ _ ↦ by norm_num [exUniformThree]⟩

/-- `2 × 2` `*`-positive matrix example with rows `(1/2, 0)` and `(1/2, 1/2)`. -/
noncomputable def exStarPosTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1 / 2

theorem exStarPosTwo_isStarPositive : IsStarPositive exStarPosTwo := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exStarPosTwo]
  · fin_cases i
    · exact ⟨0, by norm_num [exStarPosTwo]⟩
    · exact ⟨0, by norm_num [exStarPosTwo]⟩
  · fin_cases j
    · exact ⟨0, by norm_num [exStarPosTwo]⟩
    · exact ⟨1, by norm_num [exStarPosTwo]⟩

theorem exStarPosTwo_not_mem_doublyStochastic :
    exStarPosTwo ∉ doublyStochastic ℝ (Fin 2) := by
  refine not_mem_doublyStochastic_of_rowSum_ne 0 ?_
  simp [exStarPosTwo]

/-- `3 × 3` `*`-positive matrix example with rows `(1/3, 0, 0)`, `(1/3, 7/8, 0)`, and
`(1/2, 0, 1/3)`. -/
noncomputable def exStarPosThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / 3 else 0)
    else if i = 1 then (if j = 0 then 1 / 3 else if j = 1 then 7 / 8 else 0)
    else (if j = 0 then 1 / 2 else if j = 1 then 0 else 1 / 3)

theorem exStarPosThree_isStarPositive : IsStarPositive exStarPosThree := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exStarPosThree]
    norm_num
  · fin_cases i
    · exact ⟨0, by norm_num [exStarPosThree]⟩
    · exact ⟨1, by norm_num [exStarPosThree]⟩
    · exact ⟨2, by norm_num [exStarPosThree]⟩
  · fin_cases j
    · exact ⟨0, by norm_num [exStarPosThree]⟩
    · exact ⟨1, by norm_num [exStarPosThree]⟩
    · exact ⟨2, by norm_num [exStarPosThree]⟩

theorem exStarPosThree_not_mem_doublyStochastic :
    exStarPosThree ∉ doublyStochastic ℝ (Fin 3) := by
  refine not_mem_doublyStochastic_of_rowSum_ne 0 ?_
  simp [exStarPosThree]

/-- `2 × 2` `*`-permutation matrix example with diagonal `(1/2, 1/32)`. -/
noncomputable def exStarPermTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 1 then 1 / 32 else 0

theorem exStarPermTwo_isStarPermMatrix : IsStarPermMatrix exStarPermTwo := by
  rw [isStarPermMatrix_iff_exists_perm_pos]
  refine ⟨1, fun i ↦ if i = 0 then 1 / 2 else 1 / 32,
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exStarPermTwo]

theorem exStarPermTwo_not_isPermMatrix : ¬ IsPermMatrix exStarPermTwo := by
  refine not_isPermMatrix_of_not_mem_doublyStochastic (not_mem_doublyStochastic_of_rowSum_ne 0 ?_)
  simp [exStarPermTwo]

/-- `3 × 3` `*`-permutation matrix example with positive entries `(0, 0) ↦ 1/7`, `(1, 2) ↦ 5`,
and `(2, 1) ↦ 1/5`. -/
noncomputable def exStarPermThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 7
    else if i = 1 ∧ j = 2 then 5
    else if i = 2 ∧ j = 1 then 1 / 5
    else 0

theorem exStarPermThree_isStarPermMatrix : IsStarPermMatrix exStarPermThree := by
  rw [isStarPermMatrix_iff_exists_perm_pos]
  refine ⟨Equiv.swap 1 2, fun i ↦ if i = 0 then 1 / 7 else if i = 1 then 5 else 1 / 5,
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exStarPermThree, Equiv.swap_apply_def]

theorem exStarPermThree_not_isPermMatrix : ¬ IsPermMatrix exStarPermThree := by
  refine not_isPermMatrix_of_not_mem_doublyStochastic (not_mem_doublyStochastic_of_rowSum_ne 0 ?_)
  simp [exStarPermThree]

/-- `2 × 2` `*`-uniform matrix example with all entries `1 / 6`. -/
noncomputable def exStarUniformTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 6

theorem exStarUniformTwo_isStarUniformMatrix : IsStarUniformMatrix exStarUniformTwo :=
  (isStarUniformMatrix_iff_exists_const (by decide) exStarUniformTwo).mpr
    ⟨1 / 6, by norm_num, rfl⟩

theorem exStarUniformTwo_not_isUniformMatrix : ¬ IsUniformMatrix exStarUniformTwo := by
  refine not_isUniformMatrix_of_not_mem_doublyStochastic
    (not_mem_doublyStochastic_of_rowSum_ne 0 ?_)
  simp [exStarUniformTwo]
  norm_num

/-- `3 × 3` `*`-uniform matrix example with all entries `1`. -/
def exStarUniformThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem exStarUniformThree_isStarUniformMatrix : IsStarUniformMatrix exStarUniformThree :=
  (isStarUniformMatrix_iff_exists_const (by decide) exStarUniformThree).mpr
    ⟨1, by norm_num, rfl⟩

theorem exStarUniformThree_not_isUniformMatrix : ¬ IsUniformMatrix exStarUniformThree := by
  refine not_isUniformMatrix_of_not_mem_doublyStochastic
    (not_mem_doublyStochastic_of_rowSum_ne 0 ?_)
  simp [exStarUniformThree]

@[simp]
theorem exBistochasticThree_apply (i j : Fin 3) :
    exBistochasticThree i j =
      if i = 0 then 1 / 3
      else if i = 1 then (if j = 0 then 0 else if j = 1 then 2 / 3 else 1 / 3)
      else (if j = 0 then 2 / 3 else if j = 1 then 0 else 1 / 3) :=
  rfl

@[simp]
theorem exUniformTwo_eq_uniformMatrix : exUniformTwo = uniformMatrix 2 := by
  ext i j
  rfl

@[simp]
theorem exStarPosTwo_apply (i j : Fin 2) :
    exStarPosTwo i j = if i = 0 ∧ j = 1 then 0 else 1 / 2 :=
  rfl

end Papers.arxiv_2406_16284
