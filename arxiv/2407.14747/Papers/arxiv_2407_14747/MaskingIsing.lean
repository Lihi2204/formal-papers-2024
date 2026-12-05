module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Nakano, Shigeyasu Uno, "Quadratic
   Formulation of Mutual Information for Sensor Placement Optimization using Ising and Quantum
   Annealing Machines", arXiv:2407.14747, https://arxiv.org/abs/2407.14747. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Masking Matrix and Ising Formulation of the Determinant Objective

Formalizes Section 3 (Equations (7)–(14) and Figure 1) of Yuta Nakano and Shigeyasu Uno,
*Quadratic Formulation of Mutual Information for Sensor Placement Optimization using Ising and
Quantum Annealing Machines* (`arXiv:2407.14747`).

## Main definitions

- `Papers.arxiv_2407_14747.principalSubmatrix`: principal submatrix `Σ_{SS}` indexed by a
  subset `S : Finset ι`.
- `Papers.arxiv_2407_14747.objectiveFun`: determinant objective
  `f(S, T) = det(Σ_{SS}) det(Σ_{TT})` for `T = Sᶜ`.
- `Papers.arxiv_2407_14747.maskingMatrix`: the binary masking matrix `K` (Eq. (7)).
- `Papers.arxiv_2407_14747.maskedMatrix`: the Hadamard-masked matrix `A = Σ ⊙ K` (Eq. (8)).
- `Papers.arxiv_2407_14747.blockDiagMatrix`: the permuted block-diagonal matrix `B` (Eq. (9)).
- `Papers.arxiv_2407_14747.isingSpinOfSubset` and `Papers.arxiv_2407_14747.IsIsingSpin`:
  Ising spin encoding `s_i ∈ {+1, -1}` of a sensor subset `S` (Eq. (12)).
- `Papers.arxiv_2407_14747.isingObjective`: the Ising polynomial objective `f(s_1, …, s_n)`
  (Eq. (14)).

## Main results

- `Papers.arxiv_2407_14747.maskedMatrix_submatrix_partitionEquiv`: simultaneous row/column
  permutation transforms `A` into `B` (Eq. (9)).
- `Papers.arxiv_2407_14747.det_maskedMatrix_eq_objectiveFun`: `det(A) = det(B) = det(Σ_{SS})
  det(Σ_{TT})` (Eq. (10)).
- `Papers.arxiv_2407_14747.det_maskedMatrix_eq_leibniz`: Leibniz expansion of `det(A)` (Eq. (11)).
- `Papers.arxiv_2407_14747.maskingMatrix_eq_isingSpin`: `k_{ij} = (s_i s_j + 1) / 2` (Eq. (13)).
- `Papers.arxiv_2407_14747.objectiveFun_eq_isingObjective`: exact identity `f(S, Sᶜ) = f(s)`
  (Eq. (14)).
- `Papers.arxiv_2407_14747.det_le_objectiveFun`: Fischer's inequality `det(Σ) ≤ f(S, Sᶜ)` for
  positive semidefinite real matrices.
- `Papers.arxiv_2407_14747.maskedMatrix_posDef`: positive definiteness of `A = Σ ⊙ K` when `Σ`
  is positive definite.
-/

public section

namespace Papers.arxiv_2407_14747

open Matrix
open scoped BigOperators

section Definitions

variable {ι R : Type*}

/-- Principal submatrix `Σ_{SS}` of `M` restricted to the sensor subset `S : Finset ι`. -/
def principalSubmatrix (M : Matrix ι ι R) (S : Finset ι) : Matrix S S R :=
  M.submatrix Subtype.val Subtype.val

/-- Entry evaluation of `principalSubmatrix`. -/
@[simp]
theorem principalSubmatrix_apply (M : Matrix ι ι R) (S : Finset ι) (i j : S) :
    principalSubmatrix M S i j = M i.1 j.1 := by rfl

/-- Submatrix characterization of `principalSubmatrix`. -/
theorem principalSubmatrix_eq_submatrix (M : Matrix ι ι R) (S : Finset ι) :
    principalSubmatrix M S = M.submatrix Subtype.val Subtype.val := by rfl

/-- The sensor-placement objective function `f(S, Sᶜ) = det(Σ_{SS}) * det(Σ_{TT})`
(Section 3, `paper.md:75`). -/
def objectiveFun [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) : R :=
  (principalSubmatrix M S).det * (principalSubmatrix M Sᶜ).det

/-- Product-of-principal-determinants formula for `objectiveFun`. -/
theorem objectiveFun_eq_det_mul_det [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) :
    objectiveFun M S = (principalSubmatrix M S).det * (principalSubmatrix M Sᶜ).det := by rfl

/-- The masking matrix `K` of Equation (7): `k_{ij} = 1` if `i, j ∈ S` or `i, j ∈ Sᶜ`,
and `0` otherwise. -/
def maskingMatrix [DecidableEq ι] [Zero R] [One R] (S : Finset ι) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if (i ∈ S ↔ j ∈ S) then 1 else 0

/-- The masked covariance matrix `A` of Equation (8), obtained via the entrywise (Hadamard)
product `a_{ij} = Σ_{ij} k_{ij}`. -/
def maskedMatrix [DecidableEq ι] [Mul R] [Zero R] [One R]
    (M : Matrix ι ι R) (S : Finset ι) : Matrix ι ι R :=
  M ⊙ maskingMatrix S

/-- The canonical bijection `S ⊕ Sᶜ ≃ ι` grouping selected sensors `S` before unselected
sensors `T = Sᶜ`. -/
def partitionEquiv [Fintype ι] [DecidableEq ι] (S : Finset ι) : S ⊕ (Sᶜ : Finset ι) ≃ ι :=
  ((Equiv.refl S).sumCongr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
    (Equiv.sumCompl (· ∈ S))

/-- The block-diagonal matrix `B = diag(Σ_{SS}, Σ_{TT})` of Equation (9). -/
def blockDiagMatrix [Fintype ι] [DecidableEq ι] [Zero R]
    (M : Matrix ι ι R) (S : Finset ι) : Matrix (S ⊕ (Sᶜ : Finset ι)) (S ⊕ (Sᶜ : Finset ι)) R :=
  Matrix.fromBlocks (principalSubmatrix M S) 0 0 (principalSubmatrix M Sᶜ)

/-- Block-matrix characterization of `blockDiagMatrix` (Equation (9)). -/
theorem blockDiagMatrix_eq_fromBlocks [Fintype ι] [DecidableEq ι] [Zero R]
    (M : Matrix ι ι R) (S : Finset ι) :
    blockDiagMatrix M S =
      Matrix.fromBlocks (principalSubmatrix M S) 0 0 (principalSubmatrix M Sᶜ) := by rfl

/-- Predicate stating that `s : ι → R` is an Ising spin vector with entries in `{+1, -1}`. -/
def IsIsingSpin [One R] [Neg R] (s : ι → R) : Prop :=
  ∀ i, s i = 1 ∨ s i = -1

/-- Pointwise characterization of `IsIsingSpin`. -/
theorem isIsingSpin_iff [One R] [Neg R] {s : ι → R} :
    IsIsingSpin s ↔ ∀ i, s i = 1 ∨ s i = -1 := by rfl

/-- Ising spin encoding `s_i = +1` for `i ∈ S` and `s_i = -1` for `i ∉ S` (Equation (12)). -/
def isingSpinOfSubset [DecidableEq ι] [One R] [Neg R] (S : Finset ι) : ι → R :=
  fun i ↦ if i ∈ S then 1 else -1

/-- Subset of selected sensors `S = {i | s_i = +1}` associated with a spin vector `s`. -/
def subsetOfIsingSpin [Fintype ι] [DecidableEq R] [One R] (s : ι → R) : Finset ι :=
  Finset.univ.filter fun i ↦ s i = 1

/-- The Ising polynomial objective function `f(s_1, …, s_n)` of Equation (14). -/
def isingObjective [Fintype ι] [DecidableEq ι] [Field R]
    (M : Matrix ι ι R) (s : ι → R) : R :=
  ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) * (∏ i : ι, M i (σ i)) *
    ((1 / (2 : R) ^ Fintype.card ι) * ∏ i : ι, (s i * s (σ i) + 1))

/-- Permutation-sum formula for `isingObjective` (Equation (14)). -/
theorem isingObjective_eq_sum [Fintype ι] [DecidableEq ι] [Field R]
    (M : Matrix ι ι R) (s : ι → R) :
    isingObjective M s =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) * (∏ i : ι, M i (σ i)) *
        ((1 / (2 : R) ^ Fintype.card ι) * ∏ i : ι, (s i * s (σ i) + 1)) := by rfl

end Definitions

section MaskingAndBlockDiag

variable {ι R : Type*}

/-- Entry of `maskingMatrix S` when both indices lie in `S` (Eq. (7)). -/
theorem maskingMatrix_apply_of_mem [DecidableEq ι] [Zero R] [One R]
    {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    maskingMatrix (R := R) S i j = 1 := by
  simp [maskingMatrix, hi, hj]

/-- Entry of `maskingMatrix S` when both indices lie in `T = Sᶜ` (Eq. (7)). -/
theorem maskingMatrix_apply_of_not_mem [DecidableEq ι] [Zero R] [One R]
    {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∉ S) :
    maskingMatrix (R := R) S i j = 1 := by
  simp [maskingMatrix, hi, hj]

/-- Entry of `maskingMatrix S` when `i ∈ S` and `j ∉ S` (Eq. (7)). -/
theorem maskingMatrix_apply_of_mem_not_mem [DecidableEq ι] [Zero R] [One R]
    {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∉ S) :
    maskingMatrix (R := R) S i j = 0 := by
  simp [maskingMatrix, hi, hj]

/-- Entry of `maskingMatrix S` when `i ∉ S` and `j ∈ S` (Eq. (7)). -/
theorem maskingMatrix_apply_of_not_mem_mem [DecidableEq ι] [Zero R] [One R]
    {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∈ S) :
    maskingMatrix (R := R) S i j = 0 := by
  simp [maskingMatrix, hi, hj]

/-- The masking matrix is symmetric. -/
theorem maskingMatrix_isSymm [DecidableEq ι] [Zero R] [One R] (S : Finset ι) :
    (maskingMatrix (R := R) S).IsSymm := by
  ext i j
  simp only [transpose_apply, maskingMatrix, of_apply, iff_comm]

/-- Taking the complement `Sᶜ` leaves the masking matrix unchanged. -/
theorem maskingMatrix_compl [Fintype ι] [DecidableEq ι] [Zero R] [One R] (S : Finset ι) :
    maskingMatrix (R := R) Sᶜ = maskingMatrix (R := R) S := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [maskingMatrix, hi, hj]

/-- Entrywise formula `a_{ij} = Σ_{ij} k_{ij}` for the masked matrix (Eq. (8)). -/
@[simp]
theorem maskedMatrix_apply [DecidableEq ι] [Mul R] [Zero R] [One R]
    (M : Matrix ι ι R) (S : Finset ι) (i j : ι) :
    maskedMatrix M S i j = M i j * maskingMatrix S i j := by rfl

/-- The masked matrix is symmetric whenever `M` is symmetric. -/
theorem maskedMatrix_isSymm [DecidableEq ι] [CommMonoidWithZero R]
    {M : Matrix ι ι R} (hM : M.IsSymm) (S : Finset ι) :
    (maskedMatrix M S).IsSymm := by
  ext i j
  simp only [transpose_apply, maskedMatrix_apply]
  rw [show M j i = M i j from congr_fun (congr_fun hM i) j,
    show maskingMatrix (R := R) S j i = maskingMatrix S i j from
      congr_fun (congr_fun (maskingMatrix_isSymm S) i) j]

/-- Taking the complement `Sᶜ` leaves the masked matrix unchanged. -/
theorem maskedMatrix_compl [Fintype ι] [DecidableEq ι] [Mul R] [Zero R] [One R]
    (M : Matrix ι ι R) (S : Finset ι) :
    maskedMatrix M Sᶜ = maskedMatrix M S := by
  simp [maskedMatrix, maskingMatrix_compl]

/-- Evaluation of `partitionEquiv` on the left (`S`) summand. -/
@[simp]
theorem partitionEquiv_inl [Fintype ι] [DecidableEq ι] (S : Finset ι) (i : S) :
    partitionEquiv S (Sum.inl i) = i.1 := by
  simp [partitionEquiv]

/-- Evaluation of `partitionEquiv` on the right (`Sᶜ`) summand. -/
@[simp]
theorem partitionEquiv_inr [Fintype ι] [DecidableEq ι] (S : Finset ι) (j : (Sᶜ : Finset ι)) :
    partitionEquiv S (Sum.inr j) = j.1 := by
  simp [partitionEquiv]

/-- Equation (9): simultaneously permuting the rows and columns of `A = Σ ⊙ K` by
`partitionEquiv S` yields the block-diagonal matrix `B = diag(Σ_{SS}, Σ_{TT})`. -/
theorem maskedMatrix_submatrix_partitionEquiv [Fintype ι] [DecidableEq ι] [MulZeroOneClass R]
    (M : Matrix ι ι R) (S : Finset ι) :
    (maskedMatrix M S).submatrix (partitionEquiv S) (partitionEquiv S) =
      blockDiagMatrix M S := by
  ext (i | i) (j | j)
  · simp [blockDiagMatrix, maskingMatrix_apply_of_mem i.2 j.2]
  · have hj : j.1 ∉ S := Finset.mem_compl.mp j.2
    simp [blockDiagMatrix, maskingMatrix_apply_of_mem_not_mem i.2 hj]
  · have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
    simp [blockDiagMatrix, maskingMatrix_apply_of_not_mem_mem hi j.2]
  · have hi : i.1 ∉ S := Finset.mem_compl.mp i.2
    have hj : j.1 ∉ S := Finset.mem_compl.mp j.2
    simp [blockDiagMatrix, maskingMatrix_apply_of_not_mem hi hj]

/-- Equation (10), first equality: simultaneous row/column permutation preserves the determinant,
so `det(A) = det(B)`. -/
theorem det_maskedMatrix_eq_det_blockDiagMatrix [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) :
    (maskedMatrix M S).det = (blockDiagMatrix M S).det := by
  rw [← maskedMatrix_submatrix_partitionEquiv M S, Matrix.det_submatrix_equiv_self]

/-- Equation (10), second equality: `det(B) = det(Σ_{SS}) det(Σ_{TT})`. -/
theorem det_blockDiagMatrix_eq_objectiveFun [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) :
    (blockDiagMatrix M S).det = objectiveFun M S := by
  rw [blockDiagMatrix, Matrix.det_fromBlocks_zero₁₂, objectiveFun]

/-- Equation (10): `det(A) = det(Σ_{SS}) det(Σ_{TT}) = f(S, Sᶜ)`. -/
theorem det_maskedMatrix_eq_objectiveFun [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) :
    (maskedMatrix M S).det = objectiveFun M S :=
  (det_maskedMatrix_eq_det_blockDiagMatrix M S).trans
    (det_blockDiagMatrix_eq_objectiveFun M S)

/-- Complement symmetry of the determinant objective: `f(Sᶜ, S) = f(S, Sᶜ)`. -/
theorem objectiveFun_compl [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) :
    objectiveFun M Sᶜ = objectiveFun M S := by
  rw [← det_maskedMatrix_eq_objectiveFun, ← det_maskedMatrix_eq_objectiveFun, maskedMatrix_compl]

/-- Equation (11): Leibniz formula expansion of `det(A)` in row-indexed form
`∑ σ, ε(σ) ∏ i, a_{i, σ(i)}`. -/
theorem det_maskedMatrix_eq_leibniz [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) :
    (maskedMatrix M S).det =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) * ∏ i : ι, maskedMatrix M S i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Equation (14), intermediate expansion: factoring `a_{i, σ(i)} = Σ_{i, σ(i)} k_{i, σ(i)}` in
the Leibniz formula. -/
theorem objectiveFun_eq_leibniz_masking [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (S : Finset ι) :
    objectiveFun M S =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) *
        (∏ i : ι, M i (σ i)) * (∏ i : ι, maskingMatrix (R := R) S i (σ i)) := by
  rw [← det_maskedMatrix_eq_objectiveFun, det_maskedMatrix_eq_leibniz]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [maskedMatrix_apply, Finset.prod_mul_distrib, mul_assoc]

end MaskingAndBlockDiag

section IsingVariables

variable {ι R : Type*}

/-- Every subset-induced spin vector `isingSpinOfSubset S` takes values in `{+1, -1}`. -/
theorem isingSpinOfSubset_isIsingSpin [DecidableEq ι] [One R] [Neg R] (S : Finset ι) :
    IsIsingSpin (isingSpinOfSubset (R := R) S) := by
  intro i
  unfold isingSpinOfSubset
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Evaluation of `isingSpinOfSubset S` at `i ∈ S` (Eq. (12)). -/
theorem isingSpinOfSubset_of_mem [DecidableEq ι] [One R] [Neg R] {S : Finset ι} {i : ι}
    (hi : i ∈ S) : isingSpinOfSubset (R := R) S i = 1 := by
  simp [isingSpinOfSubset, hi]

/-- Evaluation of `isingSpinOfSubset S` at `i ∉ S` (Eq. (12)). -/
theorem isingSpinOfSubset_of_not_mem [DecidableEq ι] [One R] [Neg R] {S : Finset ι} {i : ι}
    (hi : i ∉ S) : isingSpinOfSubset (R := R) S i = -1 := by
  simp [isingSpinOfSubset, hi]

/-- Complementing `S` negates every Ising spin variable. -/
theorem isingSpinOfSubset_compl [Fintype ι] [DecidableEq ι] [Ring R] (S : Finset ι) :
    isingSpinOfSubset (R := R) Sᶜ = -isingSpinOfSubset (R := R) S := by
  ext i
  by_cases hi : i ∈ S <;> simp [isingSpinOfSubset, hi]

/-- Every Ising spin satisfies `s_i ^ 2 = 1`. -/
theorem IsIsingSpin.sq_eq_one [Ring R] {s : ι → R} (hs : IsIsingSpin s) (i : ι) :
    s i ^ 2 = 1 := by
  rcases hs i with h | h <;> simp [h]

/-- Every Ising spin satisfies `s_i * s_i = 1`. -/
theorem IsIsingSpin.mul_self [Ring R] {s : ι → R} (hs : IsIsingSpin s) (i : ι) :
    s i * s i = 1 := by
  rw [← sq]
  exact hs.sq_eq_one i

/-- Negating an Ising spin vector preserves `IsIsingSpin`. -/
theorem IsIsingSpin.neg [Ring R] {s : ι → R} (hs : IsIsingSpin s) :
    IsIsingSpin (-s) := by
  intro i
  rcases hs i with h | h
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- Characterization of `IsIsingSpin` via `s_i ^ 2 = 1` over an integral domain. -/
theorem isIsingSpin_iff_sq_eq_one [Ring R] [IsDomain R] (s : ι → R) :
    IsIsingSpin s ↔ ∀ i, s i ^ 2 = 1 := by
  constructor
  · exact fun hs i ↦ hs.sq_eq_one i
  · intro h i
    exact sq_eq_one_iff.mp (h i)

/-- Recovering `S` from `isingSpinOfSubset S` (when `2 ≠ 0` in `R`). -/
theorem subsetOfIsingSpin_isingSpinOfSubset [Fintype ι] [DecidableEq ι] [Ring R] [DecidableEq R]
    (h2 : (2 : R) ≠ 0) (S : Finset ι) :
    subsetOfIsingSpin (isingSpinOfSubset (R := R) S) = S := by
  ext i
  rw [subsetOfIsingSpin, Finset.mem_filter]
  by_cases hi : i ∈ S
  · simp [isingSpinOfSubset, hi]
  · simp only [Finset.mem_univ, true_and, isingSpinOfSubset, hi, ↓reduceIte, iff_false]
    intro h
    apply h2
    have h' : (1 : R) + 1 = 0 := by
      have hadd := congr_arg (fun x : R ↦ x + 1) h
      simpa using hadd.symm
    rw [← one_add_one_eq_two]
    exact h'

/-- Recovering an Ising spin vector from its selected subset. -/
theorem isingSpinOfSubset_subsetOfIsingSpin [Fintype ι] [DecidableEq ι] [Ring R] [DecidableEq R]
    {s : ι → R} (hs : IsIsingSpin s) :
    isingSpinOfSubset (subsetOfIsingSpin s) = s := by
  ext i
  simp only [isingSpinOfSubset, subsetOfIsingSpin, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hs i with h | h
  · simp [h]
  · split_ifs with h1
    · exact h1.symm
    · exact h.symm

/-- Equation (13): `k_{ij} = (s_i s_j + 1) / 2` for `s = isingSpinOfSubset S`. -/
theorem maskingMatrix_eq_isingSpin [DecidableEq ι] [Field R] (h2 : (2 : R) ≠ 0)
    (S : Finset ι) (i j : ι) :
    maskingMatrix (R := R) S i j =
      (1 / (2 : R)) * (isingSpinOfSubset S i * isingSpinOfSubset S j + 1) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [maskingMatrix, isingSpinOfSubset, hi, hj] <;>
    field_simp [h2] <;> ring

/-- Equation (14): exact Ising polynomial representation of the determinant objective
`f(S, Sᶜ) = f(s_1, …, s_n)`. -/
theorem objectiveFun_eq_isingObjective [Fintype ι] [DecidableEq ι] [Field R] (h2 : (2 : R) ≠ 0)
    (M : Matrix ι ι R) (S : Finset ι) :
    objectiveFun M S = isingObjective M (isingSpinOfSubset S) := by
  rw [objectiveFun_eq_leibniz_masking, isingObjective]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  calc
    ∏ i : ι, maskingMatrix (R := R) S i (σ i)
        = ∏ i : ι, ((1 / (2 : R)) *
            (isingSpinOfSubset S i * isingSpinOfSubset S (σ i) + 1)) := by
          refine Finset.prod_congr rfl fun i _ ↦ maskingMatrix_eq_isingSpin h2 S i (σ i)
    _ = (∏ _i : ι, (1 / (2 : R))) *
          ∏ i : ι, (isingSpinOfSubset S i * isingSpinOfSubset S (σ i) + 1) := by
          rw [Finset.prod_mul_distrib]
    _ = (1 / (2 : R) ^ Fintype.card ι) *
          ∏ i : ι, (isingSpinOfSubset S i * isingSpinOfSubset S (σ i) + 1) := by
          simp [Finset.prod_const, one_div]

/-- Any Ising spin vector `s` evaluates `isingObjective M s` to
`objectiveFun M (subsetOfIsingSpin s)`. -/
theorem isingObjective_eq_objectiveFun_of_isIsingSpin [Fintype ι] [DecidableEq ι] [Field R]
    [DecidableEq R] (h2 : (2 : R) ≠ 0) (M : Matrix ι ι R) {s : ι → R} (hs : IsIsingSpin s) :
    isingObjective M s = objectiveFun M (subsetOfIsingSpin s) := by
  rw [objectiveFun_eq_isingObjective h2, isingSpinOfSubset_subsetOfIsingSpin hs]

/-- Global `ℤ/2ℤ` spin-flip invariance `f(-s) = f(s)` noted in Section 4.1 (`paper.md:207`). -/
theorem isingObjective_neg [Fintype ι] [DecidableEq ι] [Field R]
    (M : Matrix ι ι R) (s : ι → R) :
    isingObjective M (-s) = isingObjective M s := by
  unfold isingObjective
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp

/-- Top-order (`2n`-th order) spin product collapses to `1` for every permutation `σ` and every
Ising spin vector `s` (generalizing Section 4, `paper.md:146`). -/
theorem prod_spin_mul_perm_eq_one [Fintype ι] [CommRing R]
    {s : ι → R} (hs : IsIsingSpin s) (σ : Equiv.Perm ι) :
    ∏ i : ι, (s i * s (σ i)) = 1 := by
  rw [Finset.prod_mul_distrib]
  have hperm : ∏ i : ι, s (σ i) = ∏ i : ι, s i :=
    Equiv.prod_comp σ s
  rw [hperm, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ hs.mul_self i

end IsingVariables

section PositiveDefinite

variable {ι : Type*}

/-- Every principal submatrix of a positive definite matrix is positive definite. -/
theorem principalSubmatrix_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) (S : Finset ι) :
    (principalSubmatrix M S).PosDef :=
  hM.submatrix Subtype.val_injective

/-- Every principal submatrix of a positive definite matrix has strictly positive determinant. -/
theorem det_principalSubmatrix_pos [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (S : Finset ι) : 0 < (principalSubmatrix M S).det :=
  (principalSubmatrix_posDef hM S).det_pos

/-- For a positive definite covariance matrix, the objective `f(S, Sᶜ)` is strictly positive. -/
theorem objectiveFun_pos [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (S : Finset ι) : 0 < objectiveFun M S :=
  mul_pos (det_principalSubmatrix_pos hM S) (det_principalSubmatrix_pos hM Sᶜ)

/-- For a positive definite covariance matrix, the Ising objective `f(s)` is strictly positive
on every Ising spin vector `s`. -/
theorem isingObjective_pos_of_isIsingSpin [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {s : ι → ℝ} (hs : IsIsingSpin s) : 0 < isingObjective M s := by
  classical
  rw [isingObjective_eq_objectiveFun_of_isIsingSpin (by norm_num) M hs]
  exact objectiveFun_pos hM _

/-- The block-diagonal matrix `B = diag(Σ_{SS}, Σ_{TT})` is positive definite whenever `M` is. -/
theorem blockDiagMatrix_posDef [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (S : Finset ι) : (blockDiagMatrix M S).PosDef := by
  have hA : (principalSubmatrix M S).PosDef := principalSubmatrix_posDef hM S
  have hD : (principalSubmatrix M Sᶜ).PosDef := principalSubmatrix_posDef hM Sᶜ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.1, rfl, rfl, hD.1⟩, fun x hx ↦ ?_⟩
  have hsplit : (star x) ⬝ᵥ (blockDiagMatrix M S *ᵥ x) =
      (star (x ∘ Sum.inl)) ⬝ᵥ (principalSubmatrix M S *ᵥ (x ∘ Sum.inl)) +
        (star (x ∘ Sum.inr)) ⬝ᵥ (principalSubmatrix M Sᶜ *ᵥ (x ∘ Sum.inr)) := by
    simp [blockDiagMatrix, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
  rw [hsplit]
  have h1 : 0 ≤ (star (x ∘ Sum.inl)) ⬝ᵥ (principalSubmatrix M S *ᵥ (x ∘ Sum.inl)) :=
    hA.posSemidef.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ (star (x ∘ Sum.inr)) ⬝ᵥ (principalSubmatrix M Sᶜ *ᵥ (x ∘ Sum.inr)) :=
    hD.posSemidef.dotProduct_mulVec_nonneg _
  by_cases hl : x ∘ Sum.inl = 0
  · have hr : x ∘ Sum.inr ≠ 0 := by
      intro hr
      apply hx
      ext (i | j)
      · exact congr_fun hl i
      · exact congr_fun hr j
    exact add_pos_of_nonneg_of_pos h1 (hD.dotProduct_mulVec_pos hr)
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl) h2

/-- The masked covariance matrix `A = Σ ⊙ K` is positive definite whenever `M` is positive
definite. -/
theorem maskedMatrix_posDef [Finite ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (S : Finset ι) : (maskedMatrix M S).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hB : ((maskedMatrix M S).submatrix (partitionEquiv S) (partitionEquiv S)).PosDef := by
    rw [maskedMatrix_submatrix_partitionEquiv]
    exact blockDiagMatrix_posDef hM S
  have hsub := hB.submatrix (partitionEquiv S).symm.injective
  simpa [Matrix.submatrix_submatrix] using hsub

/-- Fischer's inequality: for any positive semidefinite matrix `M` and subset `S`,
`det(M) ≤ det(M_{SS}) det(M_{TT}) = f(S, Sᶜ)`. -/
theorem det_le_objectiveFun [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (S : Finset ι) : M.det ≤ objectiveFun M S := by
  let A : Matrix S S ℝ := principalSubmatrix M S
  let B : Matrix S (Sᶜ : Finset ι) ℝ := M.submatrix Subtype.val Subtype.val
  let D : Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ := principalSubmatrix M Sᶜ
  have hblocks : M.submatrix (partitionEquiv S) (partitionEquiv S) =
      Matrix.fromBlocks A B Bᴴ D := by
    ext (i | i) (j | j)
    · simp [A]
    · simp [B]
    · simp only [submatrix_apply, partitionEquiv_inr, partitionEquiv_inl, fromBlocks_apply₂₁,
        conjTranspose_apply, star_trivial, B]
      have hsym : M.IsHermitian := hM.isHermitian
      have := congr_fun (congr_fun hsym j.1) i.1
      simpa [conjTranspose_apply] using this
    · simp [D]
  have hpsd : (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
    rw [← hblocks]
    exact hM.submatrix (partitionEquiv S)
  have hle := hpsd.det_fromBlocks_le
  rw [← hblocks, Matrix.det_submatrix_equiv_self] at hle
  exact hle

/-- At `S = ∅`, `objectiveFun M ∅ = M.det`. -/
theorem objectiveFun_empty [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (M : Matrix ι ι R) : objectiveFun M ∅ = M.det := by
  rw [← det_maskedMatrix_eq_objectiveFun]
  have h : maskedMatrix M ∅ = M := by
    ext i j
    simp [maskedMatrix_apply, maskingMatrix]
  rw [h]

/-- At `S = Finset.univ`, `objectiveFun M Finset.univ = M.det`. -/
theorem objectiveFun_univ [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (M : Matrix ι ι R) : objectiveFun M Finset.univ = M.det := by
  rw [← objectiveFun_compl]
  simpa using objectiveFun_empty M

end PositiveDefinite

section Figure1Example

/-- Figure 1 sensor subset `S = {S_2, S_4}` encoded in 0-based indexing as `{1, 3} ⊆ Fin 4`
(`paper.md:128–135`). -/
def figure1Subset : Finset (Fin 4) := {1, 3}

/-- Verification of the `4 × 4` masking matrix `K` for `S = {S_2, S_4}` shown in Figure 1(a)
(`paper.md:128–135`). -/
theorem figure1_maskingMatrix_apply (i j : Fin 4) :
    maskingMatrix (R := ℝ) figure1Subset i j =
      if (i.val % 2 = j.val % 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [maskingMatrix, figure1Subset]

/-- Verification of the Figure 1 determinant identity `det(A) = det(Σ_{SS}) det(Σ_{TT})` for
any `4 × 4` matrix `M` and `S = {S_2, S_4}` (`paper.md:128–135`). -/
theorem figure1_det_maskedMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (maskedMatrix M figure1Subset).det =
      (principalSubmatrix M figure1Subset).det *
        (principalSubmatrix M figure1Subsetᶜ).det :=
  det_maskedMatrix_eq_objectiveFun M figure1Subset

end Figure1Example

end Papers.arxiv_2407_14747

end
