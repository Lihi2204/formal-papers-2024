module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Keita Ishizuka, Hadi
   Kharaghani, Sho Suda, Andrea Švob, "Constructions of self-orthogonal and LCD subspace codes",
   arXiv:2407.05695v1, https://arxiv.org/abs/2407.05695v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115066. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05695.EquitableQuotients
public import PaperLib.Combinatorics.AssociationScheme.Defs
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Association Schemes, Bush-Type Hadamard Matrices, and Self-Orthogonal Subspace Codes

This module formalizes Corollary 1 and Examples 10–12 from Section 3 of Dean Crnković, Keita
Ishizuka, Hadi Kharaghani, Sho Suda, and Andrea Švob, *Constructions of self-orthogonal and
LCD subspace codes* (`arXiv:2407.05695`), building on the canonical
`PaperLib.Combinatorics.AssociationScheme.Defs` and
`Mathlib.LinearAlgebra.Matrix.HadamardMatrix` APIs.

## Main Definitions

- `assocIntAdj`: the integer `(0, 1)`-adjacency matrix lifted from a complex association scheme
  adjacency matrix `A i : Matrix X X ℂ`.
- `IsBushTypeHadamard`: block-regular Bush-type Hadamard matrices over a square block index
  type `b × b` (Example 10).
- `bush5ClassEntry`, `bush8ClassEntry`, `hadamard4ClassEntry`: intersection-number tables for
  the 5-class, 8-class, and 4-class association schemes in Examples 10, 11, and 12.

## Main Results

- **Corollary 1** (`corollary_1_assocScheme_selfOrthogonal`,
  `corollary_1_adjMatrix_selfOrthogonal`): self-orthogonal subspace codes from quotient matrices
  of an equal-cell-size equitable partition of a commutative association scheme, together with
  the unpartitioned adjacency-matrix special case.
- **Example 10** (`IsBushTypeHadamard.row_sum_eq`, `IsBushTypeHadamard.col_sum_eq`,
  `example_10_bush_5class_selfOrthogonal`): regularity of Bush-type Hadamard matrices and
  self-orthogonal subspace codes from the 5-class symmetric association scheme with `p ∣ (n / 2)`.
- **Example 11** (`example_11_bush_8class_selfOrthogonal`): self-orthogonal subspace codes
  from the 8-class symmetric association scheme on `{A₃, A₄, A₅, A₆, A₇}` with `p ∣ n`.
- **Example 12** (`example_12_hadamard_4class_selfOrthogonal`): self-orthogonal subspace codes
  from the 4-class commutative (non-symmetric, `1' = 2`, `2' = 1`) Hadamard association scheme
  on `{A₁, A₂}` with `p ∣ (n / 4)`.
-/

namespace Papers.arxiv_2407_05695

open scoped Matrix

public section

/-! ### Section 1: Integer Adjacency Lifting and Corollary 1 -/

/-- Integer `(0, 1)`-adjacency matrix lifted entrywise from a complex association scheme
adjacency matrix `A i : Matrix X X ℂ`. -/
noncomputable def assocIntAdj {X I : Type*} (A : I → Matrix X X ℂ) (i : I) : Matrix X X ℤ :=
  Matrix.of fun x y ↦ @ite ℤ (A i x y = 1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `assocIntAdj`. -/
lemma assocIntAdj_def {X I : Type*} (A : I → Matrix X X ℂ) (i : I) :
    assocIntAdj A i =
      Matrix.of fun x y ↦ @ite ℤ (A i x y = 1) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Entry evaluation of `assocIntAdj`. -/
@[simp]
lemma assocIntAdj_apply {X I : Type*} (A : I → Matrix X X ℂ) (i : I) (x y : X) :
    assocIntAdj A i x y = @ite ℤ (A i x y = 1) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Casting `assocIntAdj A i` back to `ℂ` recovers `A i` for any association scheme. -/
lemma assocIntAdj_map_complex {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I}
    {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) (i : I) :
    (assocIntAdj A i).map (Int.cast : ℤ → ℂ) = A i := by
  ext x y
  simp only [Matrix.map_apply, assocIntAdj_apply]
  rcases hA.isZeroOneMatrix i x y with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The transpose of `assocIntAdj A i` equals `assocIntAdj A (hA.transposeIndex i)`. -/
lemma assocIntAdj_transpose {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I}
    {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) (i : I) :
    (assocIntAdj A i)ᵀ = assocIntAdj A (hA.transposeIndex i) := by
  ext x y
  apply Int.cast_injective (α := ℂ)
  have h1 : ((assocIntAdj A i)ᵀ x y : ℂ) = (A i)ᵀ x y := by
    have hm := congr_fun (congr_fun (assocIntAdj_map_complex hA i) y) x
    simpa [Matrix.map_apply, Matrix.transpose_apply] using hm
  have h2 : (assocIntAdj A (hA.transposeIndex i) x y : ℂ) = A (hA.transposeIndex i) x y := by
    have hm := congr_fun (congr_fun (assocIntAdj_map_complex hA (hA.transposeIndex i)) x) y
    simpa [Matrix.map_apply] using hm
  rw [h1, h2, hA.transpose_eq i]

/-- Integer Gram-product identity
`assocIntAdj A i * (assocIntAdj A j)ᵀ = ∑ k, p_{i, j'}^k • assocIntAdj A k` in any
association scheme. -/
lemma assocIntAdj_mul_transpose_eq_sum {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A) (i j : I) :
    assocIntAdj A i * (assocIntAdj A j)ᵀ =
      ∑ k : I,
        (AssociationScheme.intersectionNumber A i (hA.transposeIndex j) k : ℤ) •
          assocIntAdj A k := by
  ext x y
  apply Int.cast_injective (α := ℂ)
  have hmulC :
      (((assocIntAdj A i * (assocIntAdj A j)ᵀ) x y : ℤ) : ℂ) =
        (A i * A (hA.transposeIndex j)) x y := by
    rw [assocIntAdj_transpose hA j]
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hi := congr_fun (congr_fun (assocIntAdj_map_complex hA i) x) z
    have hj := congr_fun (congr_fun (assocIntAdj_map_complex hA (hA.transposeIndex j)) z) y
    simp only [Matrix.map_apply] at hi hj
    rw [hi, hj]
  have hsumC :
      (((∑ k : I,
          (AssociationScheme.intersectionNumber A i (hA.transposeIndex j) k : ℤ) •
            assocIntAdj A k) x y : ℤ) : ℂ) =
        (∑ k : I,
          (AssociationScheme.intersectionNumber A i (hA.transposeIndex j) k : ℂ) • A k) x y := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congr_fun (congr_fun (assocIntAdj_map_complex hA k) x) y
    simp only [Matrix.map_apply] at hk
    rw [hk]
  rw [hmulC, hsumC, hA.mul_eq_sum_intersectionNumber i (hA.transposeIndex j)]

/-- Self-orthogonal subspace code from quotient matrices of an equal-cell-size equitable
partition of a commutative association scheme whose intersection numbers `p_{x, y'}^k` are
divisible by `p` for all `x, y ∈ S` and all `k`. -/
theorem corollary_1_assocScheme_selfOrthogonal {F X I ι : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype ι] [DecidableEq ι]
    {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsCommAssociationScheme i₀ A)
    {π : X → ι} (M : I → Matrix ι ι ℤ) {d : ℕ}
    (heq : ∀ i : I, Matrix.IsEquitablePartition π (M i) (assocIntAdj A i))
    (hcell : ∀ r : ι, (Finset.univ.filter fun x : X ↦ π x = r).card = d) (hd : 0 < d)
    (S : Set I)
    (hdvd : ∀ x ∈ S, ∀ y ∈ S, ∀ k : I,
      p ∣ AssociationScheme.intersectionNumber A x (hA.isAssociationScheme.transposeIndex y) k) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F fun i : S ↦ M i.1) := by
  have hgramDvd : ∀ (x y : S) (u v : X),
      (p : ℤ) ∣ (assocIntAdj A x.1 * (assocIntAdj A y.1)ᵀ) u v := by
    intro x y u v
    rw [assocIntAdj_mul_transpose_eq_sum hA.isAssociationScheme x.1 y.1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.dvd_sum fun k _ ↦
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hdvd x.1 x.2 y.1 y.2 k)) _
  have hcomm : ∀ x : S,
      charMat π * (charMat π)ᵀ * (assocIntAdj A x.1)ᵀ =
        (assocIntAdj A x.1)ᵀ * (charMat π * (charMat π)ᵀ) := by
    intro x
    have heqT : Matrix.IsEquitablePartition π (M (hA.isAssociationScheme.transposeIndex x.1))
        (assocIntAdj A x.1)ᵀ := by
      rw [assocIntAdj_transpose hA.isAssociationScheme x.1]
      exact heq (hA.isAssociationScheme.transposeIndex x.1)
    exact (charMat_mul_transpose_comm_of_exists_equitable_transpose
      (heq x.1) heqT hcell hd).2
  exact theorem_2_selfOrthogonal (fun i : S ↦ assocIntAdj A i.1) (fun i : S ↦ M i.1)
    hgramDvd (fun i ↦ heq i.1) hcell hd hcomm

/-- Unpartitioned special case of the association-scheme construction (trivial partition
`π = id`): if `p ∣ p_{x, y'}^k` for all `x, y ∈ S` and all `k`, then the adjacency matrices
`{assocIntAdj A i | i ∈ S}` generate a self-orthogonal subspace code over any field `F` of
characteristic `p`. -/
theorem corollary_1_adjMatrix_selfOrthogonal {F X I : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fintype X] [DecidableEq X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsCommAssociationScheme i₀ A)
    (S : Set I)
    (hdvd : ∀ x ∈ S, ∀ y ∈ S, ∀ k : I,
      p ∣ AssociationScheme.intersectionNumber A x (hA.isAssociationScheme.transposeIndex y) k) :
    IsSelfOrthogonalSubspaceCode (rowSpaceCode F fun i : S ↦ assocIntAdj A i.1) := by
  have heq : ∀ i : I, Matrix.IsEquitablePartition (id : X → X) (assocIntAdj A i)
      (assocIntAdj A i) := by
    intro i
    rw [Matrix.isEquitablePartition_iff]
    intro x b
    simp only [id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  have hcell : ∀ r : X, (Finset.univ.filter fun x : X ↦ (id : X → X) x = r).card = 1 := by
    intro r
    simp [Finset.filter_eq']
  exact corollary_1_assocScheme_selfOrthogonal hA (assocIntAdj A) heq hcell Nat.one_pos S hdvd

/-! ### Section 2: Example 10 — Bush-Type Hadamard Matrices and 5-Class Scheme -/

/-- A Bush-type Hadamard matrix indexed by `b × b`: an integer Hadamard matrix whose diagonal
blocks equal the all-ones matrix `J` and whose off-diagonal blocks `H_{ij}` (`i ≠ j`) satisfy
`H_{ij} * J = 0` and `J * H_{ij} = 0`. -/
def IsBushTypeHadamard {b : Type*} [Fintype b] [DecidableEq b]
    (H : Matrix (b × b) (b × b) ℤ) : Prop :=
  H.IsHadamard ∧
  (∀ i x y : b, H (i, x) (i, y) = 1) ∧
  (∀ i j : b, i ≠ j → (Matrix.of fun x y : b ↦ H (i, x) (j, y)) * allOnesMat b = 0) ∧
  (∀ i j : b, i ≠ j → allOnesMat b * (Matrix.of fun x y : b ↦ H (i, x) (j, y)) = 0)

/-- Definitional unfolding of `IsBushTypeHadamard`. -/
lemma isBushTypeHadamard_def {b : Type*} [Fintype b] [DecidableEq b]
    (H : Matrix (b × b) (b × b) ℤ) :
    IsBushTypeHadamard H =
      (H.IsHadamard ∧
       (∀ i x y : b, H (i, x) (i, y) = 1) ∧
       (∀ i j : b, i ≠ j → (Matrix.of fun x y : b ↦ H (i, x) (j, y)) * allOnesMat b = 0) ∧
       (∀ i j : b, i ≠ j → allOnesMat b * (Matrix.of fun x y : b ↦ H (i, x) (j, y)) = 0)) := by
  rfl

/-- Characterization of `IsBushTypeHadamard`. -/
@[simp]
lemma isBushTypeHadamard_iff {b : Type*} [Fintype b] [DecidableEq b]
    {H : Matrix (b × b) (b × b) ℤ} :
    IsBushTypeHadamard H ↔
      H.IsHadamard ∧
      (∀ i x y : b, H (i, x) (i, y) = 1) ∧
      (∀ i j : b, i ≠ j → (Matrix.of fun x y : b ↦ H (i, x) (j, y)) * allOnesMat b = 0) ∧
      (∀ i j : b, i ≠ j → allOnesMat b * (Matrix.of fun x y : b ↦ H (i, x) (j, y)) = 0) := by
  rfl

/-- Every Bush-type Hadamard matrix has constant row sums equal to the block size
`Fintype.card b`. -/
theorem IsBushTypeHadamard.row_sum_eq {b : Type*} [Fintype b] [DecidableEq b]
    {H : Matrix (b × b) (b × b) ℤ} (hH : IsBushTypeHadamard H) (p : b × b) :
    ∑ q : b × b, H p q = (Fintype.card b : ℤ) := by
  rcases p with ⟨i, x⟩
  rw [isBushTypeHadamard_iff] at hH
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [hH.2.1 i x]
  · intro j _ hji
    have hmul := congr_fun (congr_fun (hH.2.2.1 i j (Ne.symm hji)) x) x
    simpa [Matrix.mul_apply, allOnesMat_apply] using hmul
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- Every Bush-type Hadamard matrix has constant column sums equal to the block size
`Fintype.card b`. -/
theorem IsBushTypeHadamard.col_sum_eq {b : Type*} [Fintype b] [DecidableEq b]
    {H : Matrix (b × b) (b × b) ℤ} (hH : IsBushTypeHadamard H) (q : b × b) :
    ∑ p : b × b, H p q = (Fintype.card b : ℤ) := by
  rcases q with ⟨j, y⟩
  rw [isBushTypeHadamard_iff] at hH
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp [hH.2.1 j]
  · intro i _ hij
    have hmul := congr_fun (congr_fun (hH.2.2.2 i j hij) y) y
    simpa [Matrix.mul_apply, allOnesMat_apply] using hmul
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

/-- Intersection-number entries `p_{x, y}^k` (`x, y ∈ {2, 3, 4, 5}`, `k ∈ Fin 6`) of the
5-class symmetric association scheme arising from `m` mutually unbiased Bush-type Hadamard
matrices of parameter `n`. -/
def bush5ClassEntry (m n : ℕ) (x y k : Fin 6) : ℕ :=
  match x.val, y.val with
  | 2, 2 => (![2 * n * (2 * n - 1), 2 * n * (2 * n - 1), 4 * (n - 1) * n, 0, 0, 0] : Fin 6 → ℕ) k
  | 2, 3 | 3, 2 => (![0, 0, 0, 0, 2 * n, 2 * n] : Fin 6 → ℕ) k
  | 2, 4 | 2, 5 | 4, 2 | 5, 2 =>
      (![0, 0, 0, n * (2 * n - 1), 2 * (n - 1) * n, 2 * (n - 1) * n] : Fin 6 → ℕ) k
  | 3, 3 => (![2 * m * n, 2 * m * n, 0, 2 * (m - 1) * n, 0, 0] : Fin 6 → ℕ) k
  | 3, 4 | 3, 5 | 4, 3 | 5, 3 =>
      (![0, 0, m * n, 0, (m - 1) * n, (m - 1) * n] : Fin 6 → ℕ) k
  | 4, 4 | 5, 5 =>
      (![m * n * (2 * n - 1), m * (n - 1) * n, m * (n - 1) * n,
         ((m - 1) * n * (2 * n - 1)) / 2, ((m - 1) * n * (2 * n - 1)) / 2,
         ((m - 1) * n * (2 * n - 3)) / 2] : Fin 6 → ℕ) k
  | 4, 5 | 5, 4 =>
      (![0, m * n ^ 2, m * (n - 1) * n,
         ((m - 1) * n * (2 * n - 1)) / 2, ((m - 1) * n * (2 * n - 3)) / 2,
         ((m - 1) * n * (2 * n - 1)) / 2] : Fin 6 → ℕ) k
  | _, _ => 0

/-- Definitional unfolding of `bush5ClassEntry`. -/
lemma bush5ClassEntry_def (m n : ℕ) (x y k : Fin 6) :
    bush5ClassEntry m n x y k =
      match x.val, y.val with
      | 2, 2 =>
          (![2 * n * (2 * n - 1), 2 * n * (2 * n - 1), 4 * (n - 1) * n, 0, 0, 0] : Fin 6 → ℕ) k
      | 2, 3 | 3, 2 => (![0, 0, 0, 0, 2 * n, 2 * n] : Fin 6 → ℕ) k
      | 2, 4 | 2, 5 | 4, 2 | 5, 2 =>
          (![0, 0, 0, n * (2 * n - 1), 2 * (n - 1) * n, 2 * (n - 1) * n] : Fin 6 → ℕ) k
      | 3, 3 => (![2 * m * n, 2 * m * n, 0, 2 * (m - 1) * n, 0, 0] : Fin 6 → ℕ) k
      | 3, 4 | 3, 5 | 4, 3 | 5, 3 =>
          (![0, 0, m * n, 0, (m - 1) * n, (m - 1) * n] : Fin 6 → ℕ) k
      | 4, 4 | 5, 5 =>
          (![m * n * (2 * n - 1), m * (n - 1) * n, m * (n - 1) * n,
             ((m - 1) * n * (2 * n - 1)) / 2, ((m - 1) * n * (2 * n - 1)) / 2,
             ((m - 1) * n * (2 * n - 3)) / 2] : Fin 6 → ℕ) k
      | 4, 5 | 5, 4 =>
          (![0, m * n ^ 2, m * (n - 1) * n,
             ((m - 1) * n * (2 * n - 1)) / 2, ((m - 1) * n * (2 * n - 3)) / 2,
             ((m - 1) * n * (2 * n - 1)) / 2] : Fin 6 → ℕ) k
      | _, _ => 0 := by
  rfl

private lemma dvd_vecCons {d a : ℕ} {n : ℕ} {v : Fin n → ℕ}
    (hv : ∀ k, d ∣ v k) (ha : d ∣ a) : ∀ k : Fin (n + 1), d ∣ Matrix.vecCons a v k :=
  Fin.cases ha hv

private lemma dvd_vecEmpty {d : ℕ} : ∀ k : Fin 0, d ∣ Matrix.vecEmpty k :=
  fun k ↦ Fin.elim0 k

private lemma half_dvd_bush5ClassEntry {m n : ℕ} (hn : 2 ∣ n) (x y k : Fin 6) :
    n / 2 ∣ bush5ClassEntry m n x y k := by
  rcases hn with ⟨t, rfl⟩
  have ht : (2 * t) / 2 = t := Nat.mul_div_right t (by decide)
  rw [ht, bush5ClassEntry_def]
  have h2t : t ∣ 2 * t := dvd_mul_left t 2
  have hhalf : ∀ a b : ℕ, t ∣ (a * (2 * t) * b) / 2 := by
    intro a b
    have heq : a * (2 * t) * b = 2 * (a * b * t) := by ring
    rw [heq, Nat.mul_div_right _ (by decide)]
    exact dvd_mul_left t (a * b)
  revert k
  split
  all_goals first
    | (intro k; exact dvd_zero t)
    | (repeat refine dvd_vecCons ?_ ?_)
  all_goals first
    | exact dvd_vecEmpty
    | exact dvd_zero t
    | exact hhalf _ _
    | exact dvd_mul_of_dvd_right h2t _
    | exact dvd_mul_of_dvd_left h2t _
    | exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2t _) _
    | exact dvd_mul_of_dvd_right (dvd_pow h2t (by decide)) _

/-- For the 5-class symmetric association scheme from mutually unbiased Bush-type Hadamard
matrices with `2 ∣ n` and `p ∣ (n / 2)`, the adjacency matrices `{A₂, A₃, A₄, A₅}` generate a
self-orthogonal subspace code over any field `F` of characteristic `p`. -/
theorem example_10_bush_5class_selfOrthogonal {F X : Type*} [Field F] {p m n : ℕ} [CharP F p]
    [Fintype X] [DecidableEq X]
    {A : Fin 6 → Matrix X X ℂ} (hA : IsSymmAssociationScheme (0 : Fin 6) A)
    (hB : ∀ x ∈ ({2, 3, 4, 5} : Set (Fin 6)), ∀ y ∈ ({2, 3, 4, 5} : Set (Fin 6)), ∀ k : Fin 6,
      AssociationScheme.intersectionNumber A x y k = bush5ClassEntry m n x y k)
    (hn : 2 ∣ n) (hp : p ∣ n / 2) :
    IsSelfOrthogonalSubspaceCode
      (rowSpaceCode F fun i : ({2, 3, 4, 5} : Set (Fin 6)) ↦ assocIntAdj A i.1) := by
  refine corollary_1_adjMatrix_selfOrthogonal hA.isCommAssociationScheme {2, 3, 4, 5} ?_
  intro x hx y hy k
  rw [hA.isAssociationScheme.transposeIndex_eq_self_of_isSymm (hA.isSymm y), hB x hx y hy k]
  exact dvd_trans hp (half_dvd_bush5ClassEntry hn x y k)

/-! ### Section 3: Example 11 — 8-Class Bush-Type Association Scheme -/

/-- Intersection-number entries `p_{x, y}^k` (`x, y ∈ {3, 4, 5, 6, 7}`, `k ∈ Fin 9`) of the
8-class symmetric association scheme arising from `m` mutually unbiased Bush-type Hadamard
matrices of parameter `n`. Note that in the source typesetting, the matrix printed as `B₁` is
the first eigenmatrix `P`, the matrix printed as `B₄` is a `6 × 6` copy from the 5-class
scheme, and the matrices printed as `B₂, B₃, B₅, B₆, B₇, B₈` correspond to `B₁, B₂, B₃, B₄,
B₅, B₆` respectively, while `A₇ = A₆ A₈` (with `A₈² = I`) satisfies `A₇² = A₆²`. -/
def bush8ClassEntry (m n : ℕ) (x y k : Fin 9) : ℕ :=
  match x.val, y.val with
  | 3, 3 =>
      (![4 * n * (2 * n - 1), 4 * n * (2 * n - 1), 4 * n * (2 * n - 1), 8 * (n - 1) * n,
         0, 0, 0, 0, 4 * n * (2 * n - 1)] : Fin 9 → ℕ) k
  | 3, 4 | 3, 5 | 4, 3 | 5, 3 =>
      (![0, 0, 0, 0, 0, 0, 2 * n, 2 * n, 0] : Fin 9 → ℕ) k
  | 3, 6 | 3, 7 | 6, 3 | 7, 3 =>
      (![0, 0, 0, 0, 2 * n * (2 * n - 1), 2 * n * (2 * n - 1),
         4 * (n - 1) * n, 4 * (n - 1) * n, 0] : Fin 9 → ℕ) k
  | 4, 4 | 5, 5 =>
      (![2 * m * n, 2 * m * n, 0, 0, 2 * (m - 1) * n, 0, 0, 0, 0] : Fin 9 → ℕ) k
  | 4, 5 | 5, 4 =>
      (![0, 0, 2 * m * n, 0, 0, 2 * (m - 1) * n, 0, 0, 2 * m * n] : Fin 9 → ℕ) k
  | 4, 6 | 4, 7 | 5, 6 | 5, 7 | 6, 4 | 6, 5 | 7, 4 | 7, 5 =>
      (![0, 0, 0, m * n, 0, 0, (m - 1) * n, (m - 1) * n, 0] : Fin 9 → ℕ) k
  | 6, 6 | 7, 7 =>
      (![2 * m * n * (2 * n - 1), 2 * m * (n - 1) * n, 2 * m * n ^ 2, 2 * m * (n - 1) * n,
         (m - 1) * n * (2 * n - 1), (m - 1) * n * (2 * n - 1),
         (m - 1) * n * (2 * n - 1), (m - 1) * n * (2 * n - 3), 0] : Fin 9 → ℕ) k
  | 6, 7 | 7, 6 =>
      (![0, 2 * m * n ^ 2, 2 * m * (n - 1) * n, 2 * m * (n - 1) * n,
         (m - 1) * n * (2 * n - 1), (m - 1) * n * (2 * n - 1),
         (m - 1) * n * (2 * n - 3), (m - 1) * n * (2 * n - 1),
         2 * m * n * (2 * n - 1)] : Fin 9 → ℕ) k
  | _, _ => 0

/-- Definitional unfolding of `bush8ClassEntry`. -/
lemma bush8ClassEntry_def (m n : ℕ) (x y k : Fin 9) :
    bush8ClassEntry m n x y k =
      match x.val, y.val with
      | 3, 3 =>
          (![4 * n * (2 * n - 1), 4 * n * (2 * n - 1), 4 * n * (2 * n - 1), 8 * (n - 1) * n,
             0, 0, 0, 0, 4 * n * (2 * n - 1)] : Fin 9 → ℕ) k
      | 3, 4 | 3, 5 | 4, 3 | 5, 3 =>
          (![0, 0, 0, 0, 0, 0, 2 * n, 2 * n, 0] : Fin 9 → ℕ) k
      | 3, 6 | 3, 7 | 6, 3 | 7, 3 =>
          (![0, 0, 0, 0, 2 * n * (2 * n - 1), 2 * n * (2 * n - 1),
             4 * (n - 1) * n, 4 * (n - 1) * n, 0] : Fin 9 → ℕ) k
      | 4, 4 | 5, 5 =>
          (![2 * m * n, 2 * m * n, 0, 0, 2 * (m - 1) * n, 0, 0, 0, 0] : Fin 9 → ℕ) k
      | 4, 5 | 5, 4 =>
          (![0, 0, 2 * m * n, 0, 0, 2 * (m - 1) * n, 0, 0, 2 * m * n] : Fin 9 → ℕ) k
      | 4, 6 | 4, 7 | 5, 6 | 5, 7 | 6, 4 | 6, 5 | 7, 4 | 7, 5 =>
          (![0, 0, 0, m * n, 0, 0, (m - 1) * n, (m - 1) * n, 0] : Fin 9 → ℕ) k
      | 6, 6 | 7, 7 =>
          (![2 * m * n * (2 * n - 1), 2 * m * (n - 1) * n, 2 * m * n ^ 2, 2 * m * (n - 1) * n,
             (m - 1) * n * (2 * n - 1), (m - 1) * n * (2 * n - 1),
             (m - 1) * n * (2 * n - 1), (m - 1) * n * (2 * n - 3), 0] : Fin 9 → ℕ) k
      | 6, 7 | 7, 6 =>
          (![0, 2 * m * n ^ 2, 2 * m * (n - 1) * n, 2 * m * (n - 1) * n,
             (m - 1) * n * (2 * n - 1), (m - 1) * n * (2 * n - 1),
             (m - 1) * n * (2 * n - 3), (m - 1) * n * (2 * n - 1),
             2 * m * n * (2 * n - 1)] : Fin 9 → ℕ) k
      | _, _ => 0 := by
  rfl

private lemma dvd_bush8ClassEntry (m n : ℕ) (x y k : Fin 9) :
    n ∣ bush8ClassEntry m n x y k := by
  rw [bush8ClassEntry_def]
  revert k
  split
  all_goals first
    | (intro k; exact dvd_zero n)
    | (repeat refine dvd_vecCons ?_ ?_)
  all_goals first
    | exact dvd_vecEmpty
    | exact dvd_zero n
    | exact dvd_mul_left n _
    | exact dvd_mul_of_dvd_left (dvd_mul_left n _) _
    | exact dvd_mul_of_dvd_right (dvd_pow_self n (by decide)) _

/-- For the 8-class symmetric association scheme from mutually unbiased Bush-type Hadamard
matrices with `p ∣ n`, the adjacency matrices `{A₃, A₄, A₅, A₆, A₇}` generate a
self-orthogonal subspace code over any field `F` of characteristic `p`. -/
theorem example_11_bush_8class_selfOrthogonal {F X : Type*} [Field F] {p m n : ℕ} [CharP F p]
    [Fintype X] [DecidableEq X]
    {A : Fin 9 → Matrix X X ℂ} (hA : IsSymmAssociationScheme (0 : Fin 9) A)
    (hB : ∀ x ∈ ({3, 4, 5, 6, 7} : Set (Fin 9)), ∀ y ∈ ({3, 4, 5, 6, 7} : Set (Fin 9)),
      ∀ k : Fin 9, AssociationScheme.intersectionNumber A x y k = bush8ClassEntry m n x y k)
    (hp : p ∣ n) :
    IsSelfOrthogonalSubspaceCode
      (rowSpaceCode F fun i : ({3, 4, 5, 6, 7} : Set (Fin 9)) ↦ assocIntAdj A i.1) := by
  refine corollary_1_adjMatrix_selfOrthogonal hA.isCommAssociationScheme {3, 4, 5, 6, 7} ?_
  intro x hx y hy k
  rw [hA.isAssociationScheme.transposeIndex_eq_self_of_isSymm (hA.isSymm y), hB x hx y hy k]
  exact dvd_trans hp (dvd_bush8ClassEntry m n x y k)

/-! ### Section 4: Example 12 — 4-Class Commutative Non-Symmetric Hadamard Scheme -/

/-- Intersection-number entries `p_{x, y}^k` (`x, y ∈ {1, 2}`, `k ∈ Fin 5`) of the 4-class
commutative (non-symmetric, `1' = 2`, `2' = 1`) association scheme obtained from a Hadamard
matrix of order `n ≥ 4`. -/
def hadamard4ClassEntry (n : ℕ) (x y k : Fin 5) : ℕ :=
  match x.val, y.val with
  | 1, 1 | 2, 2 =>
      (![0, ((n - 3) * n) / 4, ((n - 3) * n) / 4, n ^ 2 / 4, ((n - 2) * n) / 4] : Fin 5 → ℕ) k
  | 1, 2 | 2, 1 =>
      (![((n - 2) * n) / 2, ((n - 3) * n) / 4, ((n - 3) * n) / 4,
         ((n - 4) * n) / 4, ((n - 2) * n) / 4] : Fin 5 → ℕ) k
  | _, _ => 0

/-- Definitional unfolding of `hadamard4ClassEntry`. -/
lemma hadamard4ClassEntry_def (n : ℕ) (x y k : Fin 5) :
    hadamard4ClassEntry n x y k =
      match x.val, y.val with
      | 1, 1 | 2, 2 =>
          (![0, ((n - 3) * n) / 4, ((n - 3) * n) / 4, n ^ 2 / 4,
             ((n - 2) * n) / 4] : Fin 5 → ℕ) k
      | 1, 2 | 2, 1 =>
          (![((n - 2) * n) / 2, ((n - 3) * n) / 4, ((n - 3) * n) / 4,
             ((n - 4) * n) / 4, ((n - 2) * n) / 4] : Fin 5 → ℕ) k
      | _, _ => 0 := by
  rfl

private lemma quarter_dvd_hadamard4ClassEntry {n : ℕ} (hn : 4 ∣ n) (x y k : Fin 5) :
    n / 4 ∣ hadamard4ClassEntry n x y k := by
  rcases hn with ⟨t, rfl⟩
  have ht : (4 * t) / 4 = t := Nat.mul_div_right t (by decide)
  rw [ht, hadamard4ClassEntry_def]
  have hdiv4 : ∀ a : ℕ, t ∣ (a * (4 * t)) / 4 := by
    intro a
    have heq : a * (4 * t) = 4 * (a * t) := by ring
    rw [heq, Nat.mul_div_right _ (by decide)]
    exact dvd_mul_left t a
  have hdiv2 : ∀ a : ℕ, t ∣ (a * (4 * t)) / 2 := by
    intro a
    have heq : a * (4 * t) = 2 * (2 * a * t) := by ring
    rw [heq, Nat.mul_div_right _ (by decide)]
    exact dvd_mul_left t (2 * a)
  revert k
  split
  all_goals first
    | (intro k; exact dvd_zero t)
    | (repeat refine dvd_vecCons ?_ ?_)
  all_goals first
    | exact dvd_vecEmpty
    | exact dvd_zero t
    | exact hdiv4 _
    | exact hdiv2 _

/-- For the 4-class commutative (non-symmetric) association scheme from a Hadamard matrix of
order `n ≥ 4` (`4 ∣ n`) with `p ∣ (n / 4)`, the transpose involution swaps `1 ↔ 2` and the
adjacency matrices `{A₁, A₂}` generate a self-orthogonal subspace code over any field `F` of
characteristic `p`. -/
theorem example_12_hadamard_4class_selfOrthogonal {F X : Type*} [Field F] {p n : ℕ} [CharP F p]
    [Fintype X] [DecidableEq X]
    {A : Fin 5 → Matrix X X ℂ} (hA : IsCommAssociationScheme (0 : Fin 5) A)
    (hB : ∀ x ∈ ({1, 2} : Set (Fin 5)), ∀ y ∈ ({1, 2} : Set (Fin 5)), ∀ k : Fin 5,
      AssociationScheme.intersectionNumber A x y k = hadamard4ClassEntry n x y k)
    (hn4 : 4 ≤ n) (hn : 4 ∣ n) (hp : p ∣ n / 4) :
    IsSelfOrthogonalSubspaceCode
      (rowSpaceCode F fun i : ({1, 2} : Set (Fin 5)) ↦ assocIntAdj A i.1) := by
  have htr1 : hA.isAssociationScheme.transposeIndex (1 : Fin 5) = 2 := by
    have h12 : AssociationScheme.intersectionNumber A 1 2 0 = ((n - 2) * n) / 2 := by
      rw [hB 1 (by simp) 2 (by simp) 0]
      simp [hadamard4ClassEntry_def]
    have hpos : 0 < AssociationScheme.intersectionNumber A 1 2 0 := by
      rw [h12]
      have hge : 2 ≤ (n - 2) * n := by
        have h2 : 2 ≤ n - 2 := by omega
        exact le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
      exact Nat.div_pos hge (by decide)
    have hup := hA.isAssociationScheme.intersectionNumber_i₀_upper (1 : Fin 5) (2 : Fin 5)
    by_contra hne
    have hneq : (2 : Fin 5) ≠ hA.isAssociationScheme.transposeIndex 1 := Ne.symm hne
    rw [hup] at hpos
    simp [hneq] at hpos
  have htr2 : hA.isAssociationScheme.transposeIndex (2 : Fin 5) = 1 := by
    rw [← htr1, hA.isAssociationScheme.transposeIndex_involutive]
  refine corollary_1_adjMatrix_selfOrthogonal hA {1, 2} ?_
  intro x hx y hy k
  have hy' : hA.isAssociationScheme.transposeIndex y ∈ ({1, 2} : Set (Fin 5)) := by
    rcases hy with rfl | rfl
    · rw [htr1]; simp
    · rw [htr2]; simp
  rw [hB x hx _ hy' k]
  exact dvd_trans hp (quarter_dvd_hadamard4ClassEntry hn x _ k)

end

end Papers.arxiv_2407_05695
