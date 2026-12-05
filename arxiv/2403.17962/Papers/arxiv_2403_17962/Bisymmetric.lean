module

/- Source paper attribution (adapted work):
   Adapted from: Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   "X-matrices", arXiv:2403.17962, https://arxiv.org/abs/2403.17962.
   Copyright (c) 2024 Emanuele Borgonovo, Marco Artusa, Elmar Plischke, Francesco Viganò,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2403_17962.XMatrixInverse

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Pi
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Bi-Symmetric X-Matrices, Center, and Simultaneous Diagonalization

This module formalizes Section 5 (`The bi-symmetry condition`) of `XMatrices240219.tex`
(`arXiv:2403.17962`):

1. **Center of the X-matrix ring**: over any commutative ring `R`, `Subring.center
   (xMatrixSubring R n)` consists precisely of diagonal matrices invariant under anti-transposition
   (`Matrix.mem_center_xMatrixSubring_iff`), illustrated concretely for `n = 3` and `n = 4`.
2. **Bi-symmetric X-matrices (`X^b`)**: `Matrix.IsBisymmetric` (`Aᵀ = A ∧ A.antitranspose = A`)
   and the commutative subring `Matrix.bisymmetricXSubring` and subalgebra
   `Matrix.bisymmetricXSubalgebra`, together with closure under inversion
   (`Matrix.IsBisymmetric.inv`, `Matrix.bisymmetricXGLSubgroup`,
   `Matrix.bisymmetricXSubringUnitsEquiv`).
3. **Explicit common eigenbasis in characteristic `≠ 2`**: over any field `K` with `(2 : K) ≠ 0`,
   the explicit vectors `e_i + e_{i.rev}`, `e_i - e_{i.rev}` (for `i < n / 2`), and `e_{n/2}`
   (for odd `n`) form a common eigenbasis `Matrix.bisymmetricEigenbasis` for all matrices in `X^b`,
   and conjugation by `Matrix.bisymmetricEigenMatrix` embeds `X^b` into diagonal matrices.
4. **Simultaneous diagonalization of nondefective subalgebras**: a `K`-subalgebra (or scalar-closed
   subring) `Y ⊆ Mat(n, K)` whose elements are nondefective (`⨆ μ, A.toLin'.eigenspace μ = ⊤`)
   is commutative if and only if its elements admit a common basis of eigenvectors
   (`Matrix.comm_iff_exists_common_eigenbasis`).

## Main declarations

- `Matrix.mem_center_xMatrixSubring_iff`, `Matrix.mem_center_xMatrixSubring_iff_exists_diagonal`:
  characterization of `Subring.center (xMatrixSubring R n)`.
- `Matrix.IsBisymmetric`, `Matrix.isXMatrix_and_isBisymmetric_iff`,
  `Matrix.bisymmetricXSubring`, `Matrix.bisymmetricXSubalgebra`,
  `Matrix.bisymmetricXGLSubgroup`, `Matrix.bisymmetricXSubringUnitsEquiv`: bi-symmetric
  X-matrices as a commutative subring/subalgebra closed under inversion.
- `Matrix.bisymmetricEigenVec`, `Matrix.bisymmetricEigenval`, `Matrix.bisymmetricEigenMatrix`,
  `Matrix.bisymmetricEigenMatrixInv`, `Matrix.bisymmetricEigenbasis`,
  `Matrix.conj_bisymmetricEigenMatrix_eq_diagonal`: explicit common eigenbasis and diagonalization
  of `X^b` when `(2 : K) ≠ 0`.
- `Matrix.isNondefective_iff_exists_eigenbasis`, `Matrix.isNondefective_iff_exists_conj_diagonal`,
  `Matrix.comm_iff_exists_common_eigenbasis`, `Matrix.comm_iff_exists_common_eigenbasis_subring`:
  commutativity iff simultaneous diagonalization for nondefective matrix algebras.

## Source correspondence

- `XMatrices240219.tex`, Section 5 (`The bi-symmetry condition`,
  `arXiv:2403.17962`):
  - Center characterization and `3 × 3`, `4 × 4` shapes:
    `Matrix.mem_center_xMatrixSubring_iff`, `Matrix.mem_center_xMatrixSubring_fin_three_iff`,
    `Matrix.mem_center_xMatrixSubring_fin_four_iff`.
  - Definition of `X^b` and `3 × 3`, `4 × 4` examples: `Matrix.IsBisymmetric`,
    `Matrix.isBisymmetric_example_three_by_three`, `Matrix.isBisymmetric_example_four_by_four`.
  - Equations `(antitran)` and `(tran)`: `Matrix.isXMatrix_and_isBisymmetric_iff`.
  - Proposition: `Matrix.bisymmetricXSubring`, `Matrix.bisymmetricXSubalgebra`,
    `Matrix.bisymmetricXSubring_mul_comm`.
  - Common eigenbasis for `X^b`: `Matrix.bisymmetricEigenbasis`,
    `Matrix.conj_bisymmetricEigenMatrix_eq_diagonal`.
  - Proposition (nondefective subring/subalgebra commutativity iff common eigenbasis):
    `Matrix.comm_iff_exists_common_eigenbasis`, `Matrix.comm_iff_exists_common_eigenbasis_subring`.
  - Proposition (`A ∈ X^b` invertible implies `A⁻¹ ∈ X^b`, `(X^b)ˣ = GL(n, K) ∩ X^b`):
    `Matrix.IsBisymmetric.inv`, `Matrix.bisymmetricXGLSubgroup`,
    `Matrix.bisymmetricXSubringUnitsEquiv`.

## Formalization Notes

- Section 5 (`XMatrices240219.tex`, lines 661–665): the common eigenbasis matrix `C` fails to be
  invertible in characteristic `2` (`det C = 0`, and `J_2` over `ℤ/2ℤ` is non-diagonalizable),
  and the odd-`n` index bound `i = 1, ..., (n + 1) / 2` includes `i = (n + 1) / 2`, where
  `e_i - e_{n - i + 1} = 0`. Formalized with `(2 : K) ≠ 0` and the repaired off-center index
  bound `i < n / 2` in `Matrix.bisymmetricEigenbasis` (with witnesses in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Matrix

section Center

variable {n : ℕ} {R : Type*}

/-- Characterization of the center of `xMatrixSubring R n` over any commutative ring `R`:
`A` lies in the center if and only if `A` is diagonal and `A.antitranspose = A`. -/
theorem mem_center_xMatrixSubring_iff [CommRing R] {A : xMatrixSubring R n} :
    A ∈ Subring.center (xMatrixSubring R n) ↔
      IsDiag (A : Matrix (Fin n) (Fin n) R) ∧
        (A : Matrix (Fin n) (Fin n) R).antitranspose = A := by
  classical
  constructor
  · intro hA
    rw [Subring.mem_center_iff] at hA
    have hdiag : IsDiag (A : Matrix (Fin n) (Fin n) R) := by
      intro i j hij
      by_cases hrev : j = i.rev
      · subst hrev
        let E : Matrix (Fin n) (Fin n) R := diagonal (Pi.single i (1 : R))
        have hcomm := congrFun₂ (congrArg Subtype.val (hA ⟨E, isXMatrix_diagonal _⟩)) i i.rev
        simp only [Subring.coe_mul, Matrix.mul_apply, E, diagonal_apply, mul_ite, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), zero_mul] at hcomm
        simpa only [one_mul] using hcomm
      · exact A.2.apply_eq_zero hij hrev
    have hant : (A : Matrix (Fin n) (Fin n) R).antitranspose = A := by
      let J : Matrix (Fin n) (Fin n) R := antiIdentity n R
      have hcomm := congrArg Subtype.val (hA ⟨J, isXMatrix_antiIdentity⟩)
      simp only [Subring.coe_mul, J] at hcomm
      have hAJ : (A : Matrix (Fin n) (Fin n) R) * antiIdentity n R =
          antiIdentity n R * (A : Matrix (Fin n) (Fin n) R).antitranspose :=
        hdiag.isSymm.mul_antiIdentity
      calc
        (A : Matrix (Fin n) (Fin n) R).antitranspose
          = antiIdentity n R * antiIdentity n R *
              (A : Matrix (Fin n) (Fin n) R).antitranspose := by
            rw [antiIdentity_mul_antiIdentity, Matrix.one_mul]
        _ = antiIdentity n R *
              (antiIdentity n R * (A : Matrix (Fin n) (Fin n) R).antitranspose) := by
            simp only [Matrix.mul_assoc]
        _ = antiIdentity n R * ((A : Matrix (Fin n) (Fin n) R) * antiIdentity n R) := by
            rw [← hAJ]
        _ = antiIdentity n R * ((antiIdentity n R * (A : Matrix (Fin n) (Fin n) R))) := by
            rw [hcomm]
        _ = (antiIdentity n R * antiIdentity n R) * (A : Matrix (Fin n) (Fin n) R) := by
            simp only [Matrix.mul_assoc]
        _ = (A : Matrix (Fin n) (Fin n) R) := by
            rw [antiIdentity_mul_antiIdentity, Matrix.one_mul]
    exact ⟨hdiag, hant⟩
  · rintro ⟨hdiag, hant⟩
    rw [Subring.mem_center_iff]
    intro B
    ext i j
    simp only [Subring.coe_mul, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
      · rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
        · exact mul_comm _ _
        · intro k _ hki
          rw [hdiag hki.symm, zero_mul]
      · intro k _ hki
        rw [hdiag hki, mul_zero]
    · by_cases hrev : j = i.rev
      · subst hrev
        have hdiag_rev : (A : Matrix (Fin n) (Fin n) R) i.rev i.rev =
            (A : Matrix (Fin n) (Fin n) R) i i := by
          have h := congrFun₂ hant i i
          simpa [antitranspose_apply] using h
        rw [Finset.sum_eq_single i.rev _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
          · rw [hdiag_rev, mul_comm]
          · intro k _ hki
            rw [hdiag hki.symm, zero_mul]
        · intro k _ hkrev
          rw [hdiag hkrev, mul_zero]
      · have hL : ∑ k : Fin n, (B : Matrix (Fin n) (Fin n) R) i k *
            (A : Matrix (Fin n) (Fin n) R) k j = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkj : k = j
          · subst hkj; rw [B.2.apply_eq_zero hij hrev, zero_mul]
          · rw [hdiag hkj, mul_zero]
        have hR : ∑ k : Fin n, (A : Matrix (Fin n) (Fin n) R) i k *
            (B : Matrix (Fin n) (Fin n) R) k j = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hki : k = i
          · subst hki; rw [B.2.apply_eq_zero hij hrev, mul_zero]
          · rw [hdiag (Ne.symm hki), zero_mul]
        exact hL.trans hR.symm

/-- Equivalent diagonal-vector characterization of `Subring.center (xMatrixSubring R n)`:
`A` is in the center if and only if `A = diagonal d` for some `d` with `d i.rev = d i`. -/
theorem mem_center_xMatrixSubring_iff_exists_diagonal [CommRing R] {A : xMatrixSubring R n} :
    A ∈ Subring.center (xMatrixSubring R n) ↔
      ∃ d : Fin n → R, (∀ i, d i.rev = d i) ∧ (A : Matrix (Fin n) (Fin n) R) = diagonal d := by
  rw [mem_center_xMatrixSubring_iff]
  constructor
  · rintro ⟨hdiag, hant⟩
    refine ⟨fun i ↦ (A : Matrix (Fin n) (Fin n) R) i i, fun i ↦ ?_, ?_⟩
    · have h := congrFun₂ hant i i
      simpa [antitranspose_apply] using h
    · ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h, hdiag h]
  · rintro ⟨d, hd, heq⟩
    rw [heq]
    refine ⟨fun _ _ hij ↦ diagonal_apply_ne d hij, ?_⟩
    rw [diagonal_antitranspose]
    congr 1
    ext i
    exact hd i

/-- Concrete `3 × 3` characterization of `Subring.center (xMatrixSubring R 3)`. -/
theorem mem_center_xMatrixSubring_fin_three_iff [CommRing R] {A : xMatrixSubring R 3} :
    A ∈ Subring.center (xMatrixSubring R 3) ↔
      ∃ a b : R, (A : Matrix (Fin 3) (Fin 3) R) = Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => a | 1, 1 => b | 2, 2 => a
        | _, _ => 0 := by
  rw [mem_center_xMatrixSubring_iff_exists_diagonal]
  constructor
  · rintro ⟨d, hd, hA⟩
    refine ⟨d 0, d 1, ?_⟩
    rw [hA]
    ext i j
    have h20 : d 2 = d 0 := hd 0
    fin_cases i <;> fin_cases j <;> simp [h20]
  · rintro ⟨a, b, hA⟩
    refine ⟨![a, b, a], fun i ↦ by fin_cases i <;> rfl, ?_⟩
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Concrete `4 × 4` characterization of `Subring.center (xMatrixSubring R 4)`. -/
theorem mem_center_xMatrixSubring_fin_four_iff [CommRing R] {A : xMatrixSubring R 4} :
    A ∈ Subring.center (xMatrixSubring R 4) ↔
      ∃ a b : R, (A : Matrix (Fin 4) (Fin 4) R) = Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => a | 1, 1 => b | 2, 2 => b | 3, 3 => a
        | _, _ => 0 := by
  rw [mem_center_xMatrixSubring_iff_exists_diagonal]
  constructor
  · rintro ⟨d, hd, hA⟩
    refine ⟨d 0, d 1, ?_⟩
    rw [hA]
    ext i j
    have h30 : d 3 = d 0 := hd 0
    have h21 : d 2 = d 1 := hd 1
    fin_cases i <;> fin_cases j <;> simp [h30, h21]
  · rintro ⟨a, b, hA⟩
    refine ⟨![a, b, b, a], fun i ↦ by fin_cases i <;> rfl, ?_⟩
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end Center

section BisymmetricDef

variable {n : ℕ} {α : Type*}

/-- A square matrix `A` is **bi-symmetric** if it is invariant under both transposition
(`Aᵀ = A`) and anti-transposition (`A.antitranspose = A`). -/
def IsBisymmetric (A : Matrix (Fin n) (Fin n) α) : Prop :=
  Aᵀ = A ∧ A.antitranspose = A

/-- Definitional unfolding of `Matrix.IsBisymmetric`. -/
theorem isBisymmetric_def :
    IsBisymmetric (n := n) (α := α) = fun A ↦ Aᵀ = A ∧ A.antitranspose = A :=
  rfl

@[simp, grind =]
theorem isBisymmetric_iff (A : Matrix (Fin n) (Fin n) α) :
    A.IsBisymmetric ↔ Aᵀ = A ∧ A.antitranspose = A :=
  Iff.rfl

/-- Transposition invariance of a bi-symmetric matrix (`Aᵀ = A`). -/
theorem IsBisymmetric.transpose_eq {A : Matrix (Fin n) (Fin n) α} (hA : A.IsBisymmetric) :
    Aᵀ = A :=
  hA.1

/-- Anti-transposition invariance of a bi-symmetric matrix (`A.antitranspose = A`). -/
theorem IsBisymmetric.antitranspose_eq {A : Matrix (Fin n) (Fin n) α} (hA : A.IsBisymmetric) :
    A.antitranspose = A :=
  hA.2

/-- Every bi-symmetric matrix is symmetric (`A.IsSymm`). -/
theorem IsBisymmetric.isSymm {A : Matrix (Fin n) (Fin n) α} (hA : A.IsBisymmetric) :
    A.IsSymm :=
  hA.1

/-- Main-diagonal reflection symmetry `A i i = A i.rev i.rev` of a bi-symmetric matrix. -/
theorem IsBisymmetric.apply_diag_rev {A : Matrix (Fin n) (Fin n) α} (hA : A.IsBisymmetric)
    (i : Fin n) : A i i = A i.rev i.rev := by
  have h := congrFun₂ hA.2 i i
  simpa [antitranspose_apply] using h.symm

/-- Anti-diagonal reflection symmetry `A i i.rev = A i.rev i` of a bi-symmetric matrix. -/
theorem IsBisymmetric.apply_antiDiag_symm {A : Matrix (Fin n) (Fin n) α} (hA : A.IsBisymmetric)
    (i : Fin n) : A i i.rev = A i.rev i := by
  have h := congrFun₂ hA.1 i.rev i
  simpa [transpose_apply] using h

/-- The zero matrix is bi-symmetric. -/
theorem isBisymmetric_zero [Zero α] : (0 : Matrix (Fin n) (Fin n) α).IsBisymmetric :=
  ⟨transpose_zero, antitranspose_zero⟩

/-- The identity matrix is bi-symmetric. -/
theorem isBisymmetric_one [Zero α] [One α] : (1 : Matrix (Fin n) (Fin n) α).IsBisymmetric :=
  ⟨transpose_one, antitranspose_one⟩

/-- The anti-identity matrix `J` is bi-symmetric. -/
theorem isBisymmetric_antiIdentity [Zero α] [One α] :
    (antiIdentity n α).IsBisymmetric :=
  ⟨antiIdentity_transpose, antiIdentity_antitranspose⟩

/-- Sum of two bi-symmetric matrices is bi-symmetric. -/
theorem IsBisymmetric.add [Add α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : A.IsBisymmetric) (hB : B.IsBisymmetric) : (A + B).IsBisymmetric :=
  ⟨by rw [transpose_add, hA.1, hB.1], by rw [antitranspose_add, hA.2, hB.2]⟩

/-- Negation of a bi-symmetric matrix is bi-symmetric. -/
theorem IsBisymmetric.neg [Neg α] {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsBisymmetric) : (-A).IsBisymmetric :=
  ⟨by rw [transpose_neg, hA.1], by rw [antitranspose_neg, hA.2]⟩

/-- Difference of two bi-symmetric matrices is bi-symmetric. -/
theorem IsBisymmetric.sub [Sub α] {A B : Matrix (Fin n) (Fin n) α}
    (hA : A.IsBisymmetric) (hB : B.IsBisymmetric) : (A - B).IsBisymmetric :=
  ⟨by rw [transpose_sub, hA.1, hB.1], by rw [antitranspose_sub, hA.2, hB.2]⟩

/-- Scalar multiple of a bi-symmetric matrix is bi-symmetric. -/
theorem IsBisymmetric.smul {R : Type*} [SMul R α] (c : R) {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsBisymmetric) : (c • A).IsBisymmetric :=
  ⟨by rw [transpose_smul, hA.1], by rw [antitranspose_smul, hA.2]⟩

/-- The inverse of any bi-symmetric matrix over a commutative ring is bi-symmetric. -/
theorem IsBisymmetric.inv {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsBisymmetric) : A⁻¹.IsBisymmetric :=
  ⟨by rw [transpose_nonsing_inv, hA.1], by rw [antitranspose_nonsing_inv, hA.2]⟩

/-- Entrywise characterization of bi-symmetric X-matrices. -/
theorem isXMatrix_and_isBisymmetric_iff [Zero α] {A : Matrix (Fin n) (Fin n) α} :
    A.IsXMatrix ∧ A.IsBisymmetric ↔
      A.IsXMatrix ∧ (∀ i : Fin n, A i i = A i.rev i.rev) ∧
        (∀ i : Fin n, A i i.rev = A i.rev i) := by
  constructor
  · rintro ⟨hX, hB⟩
    exact ⟨hX, hB.apply_diag_rev, hB.apply_antiDiag_symm⟩
  · rintro ⟨hX, hdiag, hanti⟩
    refine ⟨hX, ?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hrev : j = i.rev
        · subst hrev; simp [hanti i]
        · have hrev' : i ≠ j.rev := fun h ↦ hrev (by rw [h, Fin.rev_rev])
          simp [hX.apply_eq_zero hij hrev, hX.apply_eq_zero (Ne.symm hij) hrev']
    · ext i j
      rw [antitranspose_apply]
      by_cases hij : i = j
      · subst hij; exact (hdiag i).symm
      · by_cases hrev : j = i.rev
        · subst hrev; simp [Fin.rev_rev]
        · have hij' : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm
          have hrev' : i.rev ≠ j.rev.rev := by
            rw [Fin.rev_rev]
            exact fun h ↦ hrev h.symm
          rw [hX.apply_eq_zero hij' hrev', hX.apply_eq_zero hij hrev]

/-- Concrete `3 × 3` bi-symmetric X-matrix example over `ℤ`. -/
theorem isBisymmetric_example_three_by_three (a b c : ℤ) :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => a | 0, 2 => c
      | 1, 1 => b
      | 2, 0 => c | 2, 2 => a
      | _, _ => 0
    A.IsXMatrix ∧ A.IsBisymmetric := by
  intro A
  refine isXMatrix_and_isBisymmetric_iff.mpr ⟨?_, ?_, ?_⟩
  · intro i j hij hrev; fin_cases i <;> fin_cases j <;> simp_all [A]
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-- Concrete `4 × 4` bi-symmetric X-matrix example over `ℤ`. -/
theorem isBisymmetric_example_four_by_four (a b c d : ℤ) :
    let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => a | 0, 3 => c
      | 1, 1 => b | 1, 2 => d
      | 2, 1 => d | 2, 2 => b
      | 3, 0 => c | 3, 3 => a
      | _, _ => 0
    A.IsXMatrix ∧ A.IsBisymmetric := by
  intro A
  refine isXMatrix_and_isBisymmetric_iff.mpr ⟨?_, ?_, ?_⟩
  · intro i j hij hrev; fin_cases i <;> fin_cases j <;> simp_all [A]
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

end BisymmetricDef

section BisymmetricSubring

variable {n : ℕ}

/-- The product of two bi-symmetric X-matrices over any commutative semiring is bi-symmetric and
commutes (`A * B = B * A`). -/
theorem mul_bisymmetric_and_comm_of_isXMatrix {R : Type*} [CommSemiring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hAX : A.IsXMatrix) (hAB : A.IsBisymmetric)
    (hBX : B.IsXMatrix) (hBB : B.IsBisymmetric) :
    (A * B).IsBisymmetric ∧ A * B = B * A := by
  have hABX : (A * B).IsXMatrix := hAX.mul hBX
  have hdiag : ∀ i : Fin n, (A * B) i i = (A * B) i.rev i.rev := by
    intro i
    by_cases hrev : i = i.rev
    · rw [← hrev]
    · have hsum_i : (A * B) i i = A i i * B i i + A i i.rev * B i.rev i := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hrev, Finset.mem_univ i.rev⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase i.rev, A i k * B k i = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          rw [hAX.apply_eq_zero hk.2.1.symm hk.1, zero_mul]
        rw [hrest, add_zero]
      have hsum_rev : (A * B) i.rev i.rev =
          A i.rev i.rev * B i.rev i.rev + A i.rev i * B i i.rev := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.rev),
          ← Finset.add_sum_erase (Finset.univ.erase i.rev) _
            (Finset.mem_erase.mpr ⟨hrev, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i.rev).erase i, A i.rev k * B k i.rev = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          have hkrev : k ≠ i.rev.rev := by rw [Fin.rev_rev]; exact hk.1
          rw [hAX.apply_eq_zero hk.2.1.symm hkrev, zero_mul]
        rw [hrest, add_zero]
      rw [hsum_i, hsum_rev, hAB.apply_diag_rev i, hBB.apply_diag_rev i,
        hAB.apply_antiDiag_symm i, hBB.apply_antiDiag_symm i]
  have hant : (A * B).antitranspose = A * B := by
    ext i j
    rw [antitranspose_apply]
    by_cases hij : i = j
    · subst hij; exact (hdiag i).symm
    · by_cases hrev : j = i.rev
      · subst hrev; simp [Fin.rev_rev]
      · have hij' : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm
        have hrev' : i.rev ≠ j.rev.rev := by rw [Fin.rev_rev]; exact fun h ↦ hrev h.symm
        rw [hABX.apply_eq_zero hij' hrev', hABX.apply_eq_zero hij hrev]
  have hcomm : A * B = B * A := by
    calc
      A * B = (A * B).antitranspose := hant.symm
      _ = B.antitranspose * A.antitranspose := antitranspose_mul A B
      _ = B * A := by rw [hAB.2, hBB.2]
  have htrans : (A * B)ᵀ = A * B := by
    rw [transpose_mul, hAB.1, hBB.1, hcomm]
  exact ⟨⟨htrans, hant⟩, hcomm⟩

/-- The commutative subring `X^b` of bi-symmetric X-matrices over any commutative ring `R`. -/
def bisymmetricXSubring (R : Type*) [CommRing R] (n : ℕ) :
    Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsXMatrix ∧ A.IsBisymmetric}
  zero_mem' := ⟨isXMatrix_zero, isBisymmetric_zero⟩
  one_mem' := ⟨isXMatrix_one, isBisymmetric_one⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  neg_mem' ha := ⟨ha.1.neg, ha.2.neg⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1, (mul_bisymmetric_and_comm_of_isXMatrix ha.1 ha.2 hb.1 hb.2).1⟩

@[simp]
theorem mem_bisymmetricXSubring {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R} :
    A ∈ bisymmetricXSubring R n ↔ A.IsXMatrix ∧ A.IsBisymmetric :=
  Iff.rfl

/-- Commutative ring structure on `bisymmetricXSubring R n`. -/
instance instCommRingBisymmetricXSubring (R : Type*) [CommRing R] (n : ℕ) :
    CommRing (bisymmetricXSubring R n) :=
  { (bisymmetricXSubring R n).toRing with
    mul_comm := fun A B ↦ Subtype.ext
      (mul_bisymmetric_and_comm_of_isXMatrix A.2.1 A.2.2 B.2.1 B.2.2).2 }

/-- Inclusion ring homomorphism `bisymmetricXSubring R n →+* xMatrixSubring R n`. -/
def bisymmetricXSubringToXMatrixSubring (R : Type*) [CommRing R] (n : ℕ) :
    bisymmetricXSubring R n →+* xMatrixSubring R n where
  toFun A := ⟨A.1, A.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_bisymmetricXSubringToXMatrixSubring {R : Type*} [CommRing R] {n : ℕ}
    (A : bisymmetricXSubring R n) :
    ((bisymmetricXSubringToXMatrixSubring R n A : xMatrixSubring R n) :
        Matrix (Fin n) (Fin n) R) =
      (A : Matrix (Fin n) (Fin n) R) :=
  rfl

/-- The commutative `R`-subalgebra of `n × n` bi-symmetric X-matrices over `R`. -/
def bisymmetricXSubalgebra (R A : Type*) [CommSemiring R] [CommRing A] [Algebra R A] (n : ℕ) :
    Subalgebra R (Matrix (Fin n) (Fin n) A) where
  carrier := {M | M.IsXMatrix ∧ M.IsBisymmetric}
  zero_mem' := ⟨isXMatrix_zero, isBisymmetric_zero⟩
  one_mem' := ⟨isXMatrix_one, isBisymmetric_one⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1, (mul_bisymmetric_and_comm_of_isXMatrix ha.1 ha.2 hb.1 hb.2).1⟩
  algebraMap_mem' r := by
    change (algebraMap R (Matrix (Fin n) (Fin n) A) r).IsXMatrix ∧
      (algebraMap R (Matrix (Fin n) (Fin n) A) r).IsBisymmetric
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨isXMatrix_one.smul r, isBisymmetric_one.smul r⟩

@[simp]
theorem mem_bisymmetricXSubalgebra {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    {M : Matrix (Fin n) (Fin n) A} :
    M ∈ bisymmetricXSubalgebra R A n ↔ M.IsXMatrix ∧ M.IsBisymmetric :=
  Iff.rfl

/-- Multiplication in `bisymmetricXSubalgebra R A n` is commutative. -/
theorem bisymmetricXSubalgebra_mul_comm {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] {n : ℕ} (M N : bisymmetricXSubalgebra R A n) : M * N = N * M :=
  Subtype.ext (mul_bisymmetric_and_comm_of_isXMatrix M.2.1 M.2.2 N.2.1 N.2.2).2

/-- Commutative semiring structure on `bisymmetricXSubalgebra R A n`. -/
instance instCommSemiringBisymmetricXSubalgebra (R A : Type*) [CommSemiring R] [CommRing A]
    [Algebra R A] (n : ℕ) : CommSemiring (bisymmetricXSubalgebra R A n) :=
  { (bisymmetricXSubalgebra R A n).toSubsemiring.toSemiring with
    mul_comm := bisymmetricXSubalgebra_mul_comm }

/-- Commutative ring structure on `bisymmetricXSubalgebra R A n`. -/
instance instCommRingBisymmetricXSubalgebra (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (n : ℕ) : CommRing (bisymmetricXSubalgebra R A n) :=
  { (bisymmetricXSubalgebra R A n).toSubring.toRing with
    mul_comm := bisymmetricXSubalgebra_mul_comm }

/-- Over a field `K`, an element of `bisymmetricXSubring K n` is a unit in `bisymmetricXSubring K n`
if and only if its determinant is nonzero. -/
theorem isUnit_bisymmetricXSubring_iff_det_ne_zero {K : Type*} [Field K]
    (A : bisymmetricXSubring K n) :
    IsUnit A ↔ (A : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : ((u : bisymmetricXSubring K n) : Matrix (Fin n) (Fin n) K) *
        ((u⁻¹ : (bisymmetricXSubring K n)ˣ) : Matrix (Fin n) (Fin n) K) = 1 :=
      congrArg Subtype.val u.mul_inv
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      ⟨⟨u.1.1, u⁻¹.1.1, hmul, congrArg Subtype.val u.inv_mul⟩, rfl⟩ |>.ne_zero
  · intro hdet
    have hunit : IsUnit (A : Matrix (Fin n) (Fin n) K).det := Ne.isUnit hdet
    have hinv : (A : Matrix (Fin n) (Fin n) K)⁻¹ ∈ bisymmetricXSubring K n :=
      ⟨A.2.1.inv, A.2.2.inv⟩
    exact ⟨⟨A, ⟨_, hinv⟩, Subtype.ext (mul_nonsing_inv _ hunit),
      Subtype.ext (nonsing_inv_mul _ hunit)⟩, rfl⟩

/-- The subgroup `GL(n, K) ∩ X^b` of invertible bi-symmetric X-matrices inside `GL (Fin n) K`. -/
def bisymmetricXGLSubgroup (K : Type*) [Field K] (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) K).IsXMatrix ∧
    (g : Matrix (Fin n) (Fin n) K).IsBisymmetric}
  one_mem' := ⟨isXMatrix_one, isBisymmetric_one⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1, (mul_bisymmetric_and_comm_of_isXMatrix ha.1 ha.2 hb.1 hb.2).1⟩
  inv_mem' {g} hg := by
    change ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).IsXMatrix ∧
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).IsBisymmetric
    rw [Matrix.coe_units_inv]
    exact ⟨hg.1.inv, hg.2.inv⟩

@[simp]
theorem mem_bisymmetricXGLSubgroup {K : Type*} [Field K] {g : GL (Fin n) K} :
    g ∈ bisymmetricXGLSubgroup K n ↔
      (g : Matrix (Fin n) (Fin n) K).IsXMatrix ∧ (g : Matrix (Fin n) (Fin n) K).IsBisymmetric :=
  Iff.rfl

/-- Multiplicative group isomorphism `(bisymmetricXSubring K n)ˣ ≃* GL(n, K) ∩ X^b`. -/
def bisymmetricXSubringUnitsEquiv (K : Type*) [Field K] (n : ℕ) :
    (bisymmetricXSubring K n)ˣ ≃* bisymmetricXGLSubgroup K n where
  toFun u := ⟨⟨u.1.1, u⁻¹.1.1, congrArg Subtype.val u.mul_inv,
    congrArg Subtype.val u.inv_mul⟩, u.1.2⟩
  invFun g := ⟨⟨g.1.1, g.2⟩, ⟨(g.1⁻¹ : GL (Fin n) K).1,
    (bisymmetricXGLSubgroup K n).inv_mem g.2⟩,
    Subtype.ext g.1.mul_inv, Subtype.ext g.1.inv_mul⟩
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

@[simp]
theorem coe_bisymmetricXSubringUnitsEquiv_apply {K : Type*} [Field K]
    (u : (bisymmetricXSubring K n)ˣ) :
    ((bisymmetricXSubringUnitsEquiv K n u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (u : Matrix (Fin n) (Fin n) K) :=
  rfl

@[simp]
theorem coe_bisymmetricXSubringUnitsEquiv_symm_apply {K : Type*} [Field K]
    (g : bisymmetricXGLSubgroup K n) :
    (((bisymmetricXSubringUnitsEquiv K n).symm g : bisymmetricXSubring K n) :
        Matrix (Fin n) (Fin n) K) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
  rfl

end BisymmetricSubring

section ExplicitEigenbasis

variable {n : ℕ}

/-- Explicit common eigenvector for `X^b`: `e_j + e_{j.rev}` for `j < j.rev`, `e_j` at the odd
center `j = j.rev`, and `e_{j.rev} - e_j` for `j.rev < j`. -/
def bisymmetricEigenVec (n : ℕ) (R : Type*) [Zero R] [One R] [Add R] [Sub R] (j : Fin n) :
    Fin n → R :=
  if j.val < j.rev.val then Pi.single j 1 + Pi.single j.rev 1
  else if j = j.rev then Pi.single j 1
  else Pi.single j.rev 1 - Pi.single j 1

/-- Definitional unfolding of `Matrix.bisymmetricEigenVec`. -/
theorem bisymmetricEigenVec_def (n : ℕ) (R : Type*) [Zero R] [One R] [Add R] [Sub R]
    (j : Fin n) :
    bisymmetricEigenVec n R j =
      if j.val < j.rev.val then Pi.single j 1 + Pi.single j.rev 1
      else if j = j.rev then Pi.single j 1
      else Pi.single j.rev 1 - Pi.single j 1 :=
  rfl

/-- Explicit eigenvalue attached to `bisymmetricEigenVec n R j` for a bi-symmetric X-matrix `A`. -/
def bisymmetricEigenval {R : Type*} [Add R] [Sub R] (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    R :=
  if j.val < j.rev.val then A j j + A j j.rev
  else if j = j.rev then A j j
  else A j.rev j.rev - A j.rev j

/-- Definitional unfolding of `Matrix.bisymmetricEigenval`. -/
theorem bisymmetricEigenval_def {R : Type*} [Add R] [Sub R] (A : Matrix (Fin n) (Fin n) R)
    (j : Fin n) :
    bisymmetricEigenval A j =
      if j.val < j.rev.val then A j j + A j j.rev
      else if j = j.rev then A j j
      else A j.rev j.rev - A j.rev j :=
  rfl

private lemma mulVec_single_of_isXMatrix {R : Type*} [NonAssocSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hX : A.IsXMatrix) (k : Fin n) :
    A *ᵥ Pi.single k 1 = fun i ↦ if i = k then A k k else if i = k.rev then A k.rev k else 0 := by
  classical
  ext i
  rw [mulVec, dotProduct, Fintype.sum_eq_single k
    (fun j hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero]), Pi.single_eq_same, mul_one]
  split_ifs with hik hirev
  · subst hik; rfl
  · subst hirev; rfl
  · exact hX.apply_eq_zero hik (fun h ↦ hirev (by rw [h, Fin.rev_rev]))

/-- Every `bisymmetricEigenVec n R j` is an eigenvector of every bi-symmetric X-matrix `A` over
any commutative ring `R`, with eigenvalue `bisymmetricEigenval A j`. -/
theorem mulVec_bisymmetricEigenVec {R : Type*} [Ring R] {A : Matrix (Fin n) (Fin n) R}
    (hX : A.IsXMatrix) (hB : A.IsBisymmetric) (j : Fin n) :
    A *ᵥ bisymmetricEigenVec n R j =
      bisymmetricEigenval A j • bisymmetricEigenVec n R j := by
  classical
  rw [bisymmetricEigenVec_def, bisymmetricEigenval_def]
  have hdiag := hB.apply_diag_rev j
  have hanti := hB.apply_antiDiag_symm j
  split_ifs with hlt heq
  · have hne : j ≠ j.rev := Fin.ne_of_lt hlt
    rw [mulVec_add, mulVec_single_of_isXMatrix hX j, mulVec_single_of_isXMatrix hX j.rev]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.rev_rev]
    by_cases hij : i = j
    · subst hij
      simp [hne, hanti]
    · by_cases hirev : i = j.rev
      · subst hirev
        simp [hne.symm, hdiag, hanti.symm, add_comm]
      · simp [hij, hirev]
  · rw [mulVec_single_of_isXMatrix hX j]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hirev : i ≠ j.rev := by rwa [← heq]
      simp [hij, hirev]
  · have hne : j ≠ j.rev := heq
    rw [mulVec_sub, mulVec_single_of_isXMatrix hX j.rev, mulVec_single_of_isXMatrix hX j]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.rev_rev]
    by_cases hij : i = j
    · subst hij
      simp [hne, hdiag, hanti]
    · by_cases hirev : i = j.rev
      · subst hirev
        simp [hne.symm]
      · simp [hij, hirev]

/-- Change-of-basis matrix `C` whose columns are `bisymmetricEigenVec n R j`. -/
def bisymmetricEigenMatrix (n : ℕ) (R : Type*) [Zero R] [One R] [Add R] [Sub R] :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ bisymmetricEigenVec n R j i

/-- Definitional unfolding of `Matrix.bisymmetricEigenMatrix`. -/
theorem bisymmetricEigenMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] [Add R] [Sub R] :
    bisymmetricEigenMatrix n R = Matrix.of fun i j ↦ bisymmetricEigenVec n R j i :=
  rfl

@[simp, grind =]
theorem bisymmetricEigenMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R] [Add R] [Sub R]
    (i j : Fin n) :
    bisymmetricEigenMatrix n R i j = bisymmetricEigenVec n R j i :=
  rfl

/-- Explicit inverse of `bisymmetricEigenMatrix n K` when `2` is invertible in `K`. -/
def bisymmetricEigenMatrixInv (n : ℕ) (K : Type*) [Field K] :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r s ↦
    if r.val < r.rev.val then
      (if s = r then (2 : K)⁻¹ else if s = r.rev then (2 : K)⁻¹ else 0)
    else if r = r.rev then
      (if s = r then 1 else 0)
    else
      (if s = r.rev then (2 : K)⁻¹ else if s = r then -(2 : K)⁻¹ else 0)

/-- Definitional unfolding of `Matrix.bisymmetricEigenMatrixInv`. -/
theorem bisymmetricEigenMatrixInv_def (n : ℕ) (K : Type*) [Field K] :
    bisymmetricEigenMatrixInv n K = Matrix.of fun r s ↦
      if r.val < r.rev.val then
        (if s = r then (2 : K)⁻¹ else if s = r.rev then (2 : K)⁻¹ else 0)
      else if r = r.rev then
        (if s = r then 1 else 0)
      else
        (if s = r.rev then (2 : K)⁻¹ else if s = r then -(2 : K)⁻¹ else 0) :=
  rfl

private lemma mulVec_bisymmetricEigenMatrixInv {K : Type*} [Field K] (v : Fin n → K) (r : Fin n) :
    (bisymmetricEigenMatrixInv n K *ᵥ v) r =
      if r.val < r.rev.val then (2 : K)⁻¹ * (v r + v r.rev)
      else if r = r.rev then v r
      else (2 : K)⁻¹ * (v r.rev - v r) := by
  classical
  rw [mulVec, dotProduct]
  simp only [bisymmetricEigenMatrixInv_def, Matrix.of_apply]
  split_ifs with hlt heq
  · have hne : r ≠ r.rev := Fin.ne_of_lt hlt
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r.rev⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase r).erase r.rev,
        (if k = r then (2 : K)⁻¹ else if k = r.rev then (2 : K)⁻¹ else 0) * v k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      simp [hk.2.1, hk.1]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hne.symm]
    ring
  · rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [hkr])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    simp
  · have hne : r ≠ r.rev := heq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r.rev),
      ← Finset.add_sum_erase (Finset.univ.erase r.rev) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase r.rev).erase r,
        (if k = r.rev then (2 : K)⁻¹ else if k = r then -(2 : K)⁻¹ else 0) * v k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      simp [hk.2.1, hk.1]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hne]
    ring

private lemma bisymmetricEigenVec_self_of_lt {R : Type*} [Ring R] {c : Fin n}
    (hc : c.val < c.rev.val) : bisymmetricEigenVec n R c c = 1 := by
  classical
  have hne : c ≠ c.rev := Fin.ne_of_lt hc
  rw [bisymmetricEigenVec_def]
  split_ifs
  simp [hne]

private lemma bisymmetricEigenVec_rev_of_lt {R : Type*} [Ring R] {c : Fin n}
    (hc : c.val < c.rev.val) : bisymmetricEigenVec n R c c.rev = 1 := by
  classical
  have hne : c.rev ≠ c := (Fin.ne_of_lt hc).symm
  rw [bisymmetricEigenVec_def]
  split_ifs
  simp [hne]

private lemma bisymmetricEigenVec_self_of_eq {R : Type*} [Ring R] {c : Fin n}
    (hc : c = c.rev) : bisymmetricEigenVec n R c c = 1 := by
  classical
  rw [bisymmetricEigenVec_def]
  split_ifs with h1
  · exact absurd (Fin.ne_of_lt h1) (not_not.mpr hc)
  · simp

private lemma bisymmetricEigenVec_self_of_gt {R : Type*} [Ring R] {c : Fin n}
    (hc : c.rev.val < c.val) : bisymmetricEigenVec n R c c = -1 := by
  classical
  rw [bisymmetricEigenVec_def]
  split_ifs with h1 h2
  · omega
  · exact absurd (by rw [← h2] at hc; exact hc) (lt_irrefl _)
  · simp [h2]

private lemma bisymmetricEigenVec_rev_of_gt {R : Type*} [Ring R] {c : Fin n}
    (hc : c.rev.val < c.val) : bisymmetricEigenVec n R c c.rev = 1 := by
  classical
  rw [bisymmetricEigenVec_def]
  split_ifs with h1 h2
  · omega
  · exact absurd (by rw [← h2] at hc; exact hc) (lt_irrefl _)
  · simp [Ne.symm h2]

private lemma bisymmetricEigenVec_of_ne {R : Type*} [Ring R] {c r : Fin n}
    (h1 : r ≠ c) (h2 : r ≠ c.rev) : bisymmetricEigenVec n R c r = 0 := by
  classical
  rw [bisymmetricEigenVec_def]
  split_ifs <;> simp [h1, h2]

/-- `bisymmetricEigenMatrixInv n K * bisymmetricEigenMatrix n K = 1` whenever `(2 : K) ≠ 0`. -/
theorem bisymmetricEigenMatrixInv_mul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    bisymmetricEigenMatrixInv n K * bisymmetricEigenMatrix n K = 1 := by
  classical
  have hhalf : (2 : K)⁻¹ * (1 + 1 : K) = 1 := by
    rw [one_add_one_eq_two, inv_mul_cancel₀ h2]
  have hhalf_sub : (2 : K)⁻¹ * (1 - (-1 : K)) = 1 := by
    rw [sub_neg_eq_add, hhalf]
  ext r c
  change (bisymmetricEigenMatrixInv n K *ᵥ bisymmetricEigenVec n K c) r = (1 : Matrix _ _ K) r c
  rw [mulVec_bisymmetricEigenMatrixInv]
  split_ifs with hlt heq
  · by_cases hrc : r = c
    · subst hrc
      rw [Matrix.one_apply_eq, bisymmetricEigenVec_self_of_lt hlt,
        bisymmetricEigenVec_rev_of_lt hlt, hhalf]
    · rw [Matrix.one_apply_ne hrc]
      by_cases hrcrev : r.rev = c
      · subst hrcrev
        have hgt : r.rev.rev.val < r.rev.val := by rw [Fin.rev_rev]; exact hlt
        have hself : bisymmetricEigenVec n K r.rev r.rev = -1 :=
          bisymmetricEigenVec_self_of_gt hgt
        have hrev : bisymmetricEigenVec n K r.rev r = 1 := by
          simpa [Fin.rev_rev] using bisymmetricEigenVec_rev_of_gt hgt
        rw [hrev, hself, add_neg_cancel, mul_zero]
      · have h1 : r ≠ c.rev := fun h ↦ hrcrev (by rw [h, Fin.rev_rev])
        have h2' : r.rev ≠ c.rev := fun h ↦ hrc (Fin.rev_injective h)
        rw [bisymmetricEigenVec_of_ne hrc h1, bisymmetricEigenVec_of_ne hrcrev h2',
          add_zero, mul_zero]
  · by_cases hrc : r = c
    · subst hrc
      rw [Matrix.one_apply_eq, bisymmetricEigenVec_self_of_eq heq]
    · rw [Matrix.one_apply_ne hrc]
      have h1 : r ≠ c.rev := fun h ↦ hrc (by rw [heq, h, Fin.rev_rev])
      rw [bisymmetricEigenVec_of_ne hrc h1]
  · have hgt : r.rev.val < r.val := by
      have hne_val : r.val ≠ r.rev.val := fun h ↦ heq (Fin.ext h)
      omega
    by_cases hrc : r = c
    · subst hrc
      rw [Matrix.one_apply_eq, bisymmetricEigenVec_rev_of_gt hgt,
        bisymmetricEigenVec_self_of_gt hgt, hhalf_sub]
    · rw [Matrix.one_apply_ne hrc]
      by_cases hrcrev : r.rev = c
      · subst hrcrev
        have hlt_c : r.rev.val < r.rev.rev.val := by rw [Fin.rev_rev]; exact hgt
        have hself : bisymmetricEigenVec n K r.rev r.rev = 1 :=
          bisymmetricEigenVec_self_of_lt hlt_c
        have hrev : bisymmetricEigenVec n K r.rev r = 1 := by
          simpa [Fin.rev_rev] using bisymmetricEigenVec_rev_of_lt hlt_c
        rw [hself, hrev, sub_self, mul_zero]
      · have h1 : r ≠ c.rev := fun h ↦ hrcrev (by rw [h, Fin.rev_rev])
        have h2' : r.rev ≠ c.rev := fun h ↦ hrc (Fin.rev_injective h)
        rw [bisymmetricEigenVec_of_ne hrc h1, bisymmetricEigenVec_of_ne hrcrev h2',
          sub_zero, mul_zero]

/-- Invertibility of `bisymmetricEigenMatrix n K` whenever `(2 : K) ≠ 0`. -/
theorem isUnit_bisymmetricEigenMatrix {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsUnit (bisymmetricEigenMatrix n K) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_left_inverse (bisymmetricEigenMatrixInv_mul h2))

/-- Conjugation by `bisymmetricEigenMatrix n K` sends every bi-symmetric X-matrix `A` to
`diagonal (bisymmetricEigenval A)` when `(2 : K) ≠ 0`. -/
theorem conj_bisymmetricEigenMatrix_eq_diagonal {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin n) (Fin n) K} (hX : A.IsXMatrix) (hB : A.IsBisymmetric) :
    (bisymmetricEigenMatrix n K)⁻¹ * A * bisymmetricEigenMatrix n K =
      diagonal (bisymmetricEigenval A) := by
  have hu : IsUnit (bisymmetricEigenMatrix n K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bisymmetricEigenMatrix h2)
  have hmul : A * bisymmetricEigenMatrix n K =
      bisymmetricEigenMatrix n K * diagonal (bisymmetricEigenval A) := by
    ext i j
    have hv := congrFun (mulVec_bisymmetricEigenVec hX hB j) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, bisymmetricEigenMatrix_apply,
      diagonal_apply, mul_ite, mul_zero, smul_eq_mul, mul_comm] using hv
  calc
    (bisymmetricEigenMatrix n K)⁻¹ * A * bisymmetricEigenMatrix n K
      = (bisymmetricEigenMatrix n K)⁻¹ * (A * bisymmetricEigenMatrix n K) := by
          simp only [Matrix.mul_assoc]
    _ = ((bisymmetricEigenMatrix n K)⁻¹ * bisymmetricEigenMatrix n K) *
          diagonal (bisymmetricEigenval A) := by
          rw [hmul, Matrix.mul_assoc]
    _ = diagonal (bisymmetricEigenval A) := by
          rw [nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Explicit common eigenvector basis `bisymmetricEigenbasis n K h2` of `Fin n → K` for all
bi-symmetric X-matrices over any field `K` with `(2 : K) ≠ 0`. -/
noncomputable def bisymmetricEigenbasis (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Module.Basis (Fin n) K (Fin n → K) :=
  (Pi.basisFun K (Fin n)).map
    (Matrix.toLinearEquiv (Pi.basisFun K (Fin n)) (bisymmetricEigenMatrix n K)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bisymmetricEigenMatrix h2)))

@[simp]
theorem bisymmetricEigenbasis_apply {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (j : Fin n) :
    bisymmetricEigenbasis n K h2 j = bisymmetricEigenVec n K j := by
  ext i
  rw [bisymmetricEigenbasis, Module.Basis.map_apply]
  change (Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
    (bisymmetricEigenMatrix n K) (Pi.basisFun K (Fin n) j)) i = _
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply', Pi.basisFun_apply]
  change ((bisymmetricEigenMatrix n K) *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
    Pi.single_eq_same, mul_one, bisymmetricEigenMatrix_apply]

/-- Conjugation by `bisymmetricEigenMatrix n K` defines an injective `K`-algebra homomorphism from
`bisymmetricXSubalgebra K K n` into `Matrix (Fin n) (Fin n) K` with diagonal image. -/
noncomputable def bisymmetricConjAlgHom (K : Type*) [Field K] (n : ℕ) (h2 : (2 : K) ≠ 0) :
    bisymmetricXSubalgebra K K n →ₐ[K] Matrix (Fin n) (Fin n) K where
  toFun A := (bisymmetricEigenMatrix n K)⁻¹ * (A : Matrix (Fin n) (Fin n) K) *
    bisymmetricEigenMatrix n K
  map_one' := by
    have hu : IsUnit (bisymmetricEigenMatrix n K).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bisymmetricEigenMatrix h2)
    change (bisymmetricEigenMatrix n K)⁻¹ * 1 * bisymmetricEigenMatrix n K = 1
    rw [Matrix.mul_one, nonsing_inv_mul _ hu]
  map_mul' A B := by
    have hu : IsUnit (bisymmetricEigenMatrix n K).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bisymmetricEigenMatrix h2)
    change (bisymmetricEigenMatrix n K)⁻¹ * ((A : Matrix (Fin n) (Fin n) K) *
        (B : Matrix (Fin n) (Fin n) K)) * bisymmetricEigenMatrix n K =
      ((bisymmetricEigenMatrix n K)⁻¹ * (A : Matrix (Fin n) (Fin n) K) *
        bisymmetricEigenMatrix n K) *
        ((bisymmetricEigenMatrix n K)⁻¹ * (B : Matrix (Fin n) (Fin n) K) *
          bisymmetricEigenMatrix n K)
    calc
      (bisymmetricEigenMatrix n K)⁻¹ * ((A : Matrix (Fin n) (Fin n) K) *
          (B : Matrix (Fin n) (Fin n) K)) * bisymmetricEigenMatrix n K
        = (bisymmetricEigenMatrix n K)⁻¹ * (A : Matrix (Fin n) (Fin n) K) *
            (bisymmetricEigenMatrix n K * (bisymmetricEigenMatrix n K)⁻¹) *
            (B : Matrix (Fin n) (Fin n) K) * bisymmetricEigenMatrix n K := by
          rw [mul_nonsing_inv _ hu, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = ((bisymmetricEigenMatrix n K)⁻¹ * (A : Matrix (Fin n) (Fin n) K) *
            bisymmetricEigenMatrix n K) *
            ((bisymmetricEigenMatrix n K)⁻¹ * (B : Matrix (Fin n) (Fin n) K) *
              bisymmetricEigenMatrix n K) := by
          simp only [Matrix.mul_assoc]
  map_zero' := by
    change (bisymmetricEigenMatrix n K)⁻¹ * 0 * bisymmetricEigenMatrix n K = 0
    simp
  map_add' A B := by
    change (bisymmetricEigenMatrix n K)⁻¹ * ((A : Matrix (Fin n) (Fin n) K) +
        (B : Matrix (Fin n) (Fin n) K)) * bisymmetricEigenMatrix n K = _
    noncomm_ring
  commutes' r := by
    have hu : IsUnit (bisymmetricEigenMatrix n K).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bisymmetricEigenMatrix h2)
    simp only [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, nonsing_inv_mul _ hu]

@[simp]
theorem bisymmetricConjAlgHom_apply {K : Type*} [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    (A : bisymmetricXSubalgebra K K n) :
    bisymmetricConjAlgHom K n h2 A =
      diagonal (bisymmetricEigenval (A : Matrix (Fin n) (Fin n) K)) :=
  conj_bisymmetricEigenMatrix_eq_diagonal h2 A.2.1 A.2.2

/-- `bisymmetricConjAlgHom K n h2` is injective. -/
theorem bisymmetricConjAlgHom_injective {K : Type*} [Field K] (n : ℕ) (h2 : (2 : K) ≠ 0) :
    Function.Injective (bisymmetricConjAlgHom K n h2) := by
  have hu : IsUnit (bisymmetricEigenMatrix n K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bisymmetricEigenMatrix h2)
  intro A B hAB
  apply Subtype.ext
  have h1 : (bisymmetricEigenMatrix n K)⁻¹ * (A : Matrix (Fin n) (Fin n) K) *
      bisymmetricEigenMatrix n K =
    (bisymmetricEigenMatrix n K)⁻¹ * (B : Matrix (Fin n) (Fin n) K) *
      bisymmetricEigenMatrix n K := hAB
  calc
    (A : Matrix (Fin n) (Fin n) K)
      = bisymmetricEigenMatrix n K *
          ((bisymmetricEigenMatrix n K)⁻¹ * (A : Matrix (Fin n) (Fin n) K) *
            bisymmetricEigenMatrix n K) * (bisymmetricEigenMatrix n K)⁻¹ := by
        rw [← Matrix.mul_assoc (bisymmetricEigenMatrix n K),
          ← Matrix.mul_assoc (bisymmetricEigenMatrix n K),
          mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu,
          Matrix.mul_one]
    _ = bisymmetricEigenMatrix n K *
          ((bisymmetricEigenMatrix n K)⁻¹ * (B : Matrix (Fin n) (Fin n) K) *
            bisymmetricEigenMatrix n K) * (bisymmetricEigenMatrix n K)⁻¹ := by rw [h1]
    _ = (B : Matrix (Fin n) (Fin n) K) := by
        rw [← Matrix.mul_assoc (bisymmetricEigenMatrix n K),
          ← Matrix.mul_assoc (bisymmetricEigenMatrix n K),
          mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu,
          Matrix.mul_one]

/-- Every matrix in the image of `bisymmetricConjAlgHom K n h2` is diagonal. -/
theorem isDiag_bisymmetricConjAlgHom {K : Type*} [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    (A : bisymmetricXSubalgebra K K n) :
    IsDiag (bisymmetricConjAlgHom K n h2 A) := by
  rw [bisymmetricConjAlgHom_apply]
  exact isDiag_diagonal _

end ExplicitEigenbasis

section NondefectiveSimultaneousDiag

variable {n : ℕ} {K : Type*} [Field K]

/-- A matrix `A : Matrix (Fin n) (Fin n) K` is **nondefective** (diagonalizable over `K`) if its
eigenspaces span `Fin n → K`. -/
def IsNondefective (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (⨆ μ : K, Module.End.eigenspace (Matrix.toLin' A) μ) = ⊤

/-- Definitional unfolding of `Matrix.IsNondefective`. -/
theorem isNondefective_def (A : Matrix (Fin n) (Fin n) K) :
    A.IsNondefective ↔ (⨆ μ : K, Module.End.eigenspace (Matrix.toLin' A) μ) = ⊤ :=
  Iff.rfl

/-- A matrix `A` is nondefective over `K` if and only if `Fin n → K` admits a `K`-basis of
eigenvectors of `A`. -/
theorem isNondefective_iff_exists_eigenbasis (A : Matrix (Fin n) (Fin n) K) :
    A.IsNondefective ↔
      ∃ b : Module.Basis (Fin n) K (Fin n → K), ∀ j : Fin n, ∃ μ : K, A *ᵥ b j = μ • b j := by
  classical
  constructor
  · intro hnd
    have hInt : DirectSum.IsInternal (fun μ : K ↦ Module.End.eigenspace (Matrix.toLin' A) μ) :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)) hnd
    let bcol := hInt.collectedBasis
      fun μ ↦ Module.Basis.ofVectorSpace K (Module.End.eigenspace (Matrix.toLin' A) μ)
    have : Finite (Σ μ : K,
        Module.Basis.ofVectorSpaceIndex K (Module.End.eigenspace (Matrix.toLin' A) μ)) :=
      bcol.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K (Fin n → K))
    let : Fintype (Σ μ : K,
        Module.Basis.ofVectorSpaceIndex K (Module.End.eigenspace (Matrix.toLin' A) μ)) :=
      Fintype.ofFinite _
    have hcard : Fintype.card (Σ μ : K,
        Module.Basis.ofVectorSpaceIndex K (Module.End.eigenspace (Matrix.toLin' A) μ)) = n := by
      rw [← Module.finrank_eq_card_basis bcol, Module.finrank_fin_fun]
    let e := Fintype.equivFinOfCardEq hcard
    refine ⟨bcol.reindex e, fun j ↦ ?_⟩
    refine ⟨(e.symm j).1, ?_⟩
    have hmem : bcol (e.symm j) ∈ Module.End.eigenspace (Matrix.toLin' A) (e.symm j).1 :=
      DirectSum.IsInternal.collectedBasis_mem hInt _ (e.symm j)
    have hj : (bcol.reindex e) j = bcol (e.symm j) := Module.Basis.reindex_apply bcol e j
    rw [hj]
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply'] using hmem
  · rintro ⟨b, hb⟩
    rw [isNondefective_def, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro - ⟨j, rfl⟩
    obtain ⟨μ, hμ⟩ := hb j
    exact SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem μ
      (Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply'] using hμ)))

/-- A matrix `A` is nondefective over `K` if and only if it is conjugate in `GL (Fin n) K` to a
diagonal matrix. -/
theorem isNondefective_iff_exists_conj_diagonal (A : Matrix (Fin n) (Fin n) K) :
    A.IsNondefective ↔
      ∃ (C : GL (Fin n) K) (d : Fin n → K),
        (C : Matrix (Fin n) (Fin n) K)⁻¹ * A * C = diagonal d := by
  classical
  rw [isNondefective_iff_exists_eigenbasis]
  constructor
  · rintro ⟨b, hb⟩
    choose d hd using hb
    let Cmat : Matrix (Fin n) (Fin n) K := (Pi.basisFun K (Fin n)).toMatrix b
    let Cinv : Matrix (Fin n) (Fin n) K := b.toMatrix (Pi.basisFun K (Fin n))
    let C : GL (Fin n) K :=
      ⟨Cmat, Cinv, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
        Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
    refine ⟨C, d, ?_⟩
    have hAC : A * Cmat = Cmat * diagonal d := by
      ext i j
      have hmul_lhs : (A * Cmat) i j = (A *ᵥ b j) i := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Cmat, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      have hmul_rhs : (Cmat * diagonal d) i j = (d j • b j) i := by
        rw [Matrix.mul_apply]
        simp [Cmat, Module.Basis.toMatrix_apply, Pi.basisFun_repr, diagonal_apply, mul_comm]
      rw [hmul_lhs, hmul_rhs, hd j]
    change Cmat⁻¹ * A * Cmat = diagonal d
    rw [Matrix.mul_assoc, hAC, ← Matrix.mul_assoc, inv_eq_left_inv C.inv_val,
      show Cinv * Cmat = 1 from C.inv_val, Matrix.one_mul]
  · rintro ⟨C, d, hC⟩
    let b : Module.Basis (Fin n) K (Fin n → K) :=
      (Pi.basisFun K (Fin n)).map
        (Matrix.toLinearEquiv (Pi.basisFun K (Fin n)) (C : Matrix (Fin n) (Fin n) K)
          ((Matrix.isUnit_iff_isUnit_det _).mp C.isUnit))
    refine ⟨b, fun j ↦ ⟨d j, ?_⟩⟩
    have hmul : A * (C : Matrix (Fin n) (Fin n) K) =
        (C : Matrix (Fin n) (Fin n) K) * diagonal d := by
      calc
        A * (C : Matrix (Fin n) (Fin n) K)
          = (C : Matrix (Fin n) (Fin n) K) *
              ((C : Matrix (Fin n) (Fin n) K)⁻¹ * A * (C : Matrix (Fin n) (Fin n) K)) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp C.isUnit),
              Matrix.one_mul]
        _ = (C : Matrix (Fin n) (Fin n) K) * diagonal d := by rw [hC]
    have hcol : b j = (C : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1 := by
      ext i
      rw [Module.Basis.map_apply]
      change (Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
        (C : Matrix (Fin n) (Fin n) K) (Pi.basisFun K (Fin n) j)) i = _
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply', Pi.basisFun_apply]
      change ((C : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1) i = _
      rw [Matrix.mulVec, dotProduct,
        Fintype.sum_eq_single j (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
        Pi.single_eq_same, mul_one]
    have hdiag_mul : diagonal d *ᵥ Pi.single j 1 = d j • Pi.single j 1 := by
      ext k
      simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      split_ifs with h <;> simp [h]
    rw [hcol, Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, hdiag_mul, Matrix.mulVec_smul]

/-- A `K`-subalgebra `Y ⊆ Mat(n, K)` whose elements are nondefective is commutative if and only if
there exists a common basis of eigenvectors for all matrices in `Y`. -/
theorem comm_iff_exists_common_eigenbasis (Y : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (hnd : ∀ A ∈ Y, A.IsNondefective) :
    (∀ A ∈ Y, ∀ B ∈ Y, A * B = B * A) ↔
      ∃ b : Module.Basis (Fin n) K (Fin n → K),
        ∀ A ∈ Y, ∀ j : Fin n, ∃ μ : K, A *ᵥ b j = μ • b j := by
  classical
  constructor
  · intro hcomm
    let r : ℕ := Module.finrank K Y
    let y : Module.Basis (Fin r) K Y := Module.finBasis K Y
    let f : Fin r → Module.End K (Fin n → K) :=
      fun k ↦ Matrix.toLin' (y k : Matrix (Fin n) (Fin n) K)
    have hf_comm : Pairwise fun k l ↦ Commute (f k) (f l) := by
      intro k l _
      dsimp only [f]
      rw [Commute, SemiconjBy]
      refine LinearMap.ext fun v ↦ ?_
      ext i
      change ((y k : Matrix (Fin n) (Fin n) K) *ᵥ
          ((y l : Matrix (Fin n) (Fin n) K) *ᵥ v)) i =
        ((y l : Matrix (Fin n) (Fin n) K) *ᵥ
          ((y k : Matrix (Fin n) (Fin n) K) *ᵥ v)) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hcomm (y k).1 (y k).2 (y l).1 (y l).2]
    have hf_gen : ∀ k : Fin r, (⨆ μ : K, (f k).maxGenEigenspace μ) = ⊤ := by
      intro k
      have hfk : (⨆ μ : K, (f k).eigenspace μ) = ⊤ := hnd (y k).1 (y k).2
      have hss : (f k).IsSemisimple := TauCeti.isSemisimple_of_iSup_eigenspace_eq_top hfk
      have heq : ∀ μ : K, (f k).maxGenEigenspace μ = (f k).eigenspace μ :=
        fun μ ↦ hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
      simp_rw [heq]
      exact hfk
    have hTop_gen :=
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        f hf_comm hf_gen
    have heq_f : ∀ (k : Fin r) (μ : K), (f k).maxGenEigenspace μ = (f k).eigenspace μ :=
      fun k μ ↦ (TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
        (hnd (y k).1 (y k).2)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
    have hTop : (⨆ χ : Fin r → K, ⨅ k : Fin r, (f k).eigenspace (χ k)) = ⊤ := by
      simpa only [heq_f] using hTop_gen
    let W : (Fin r → K) → Submodule K (Fin n → K) :=
      fun χ ↦ ⨅ k : Fin r, (f k).eigenspace (χ k)
    have hIndep : iSupIndep W := TauCeti.iSupIndep_iInf_eigenspace f
    have hInt : DirectSum.IsInternal W :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndep hTop
    let bcol := hInt.collectedBasis fun χ ↦ Module.Basis.ofVectorSpace K (W χ)
    have : Finite (Σ χ : Fin r → K, Module.Basis.ofVectorSpaceIndex K (W χ)) :=
      bcol.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K (Fin n → K))
    let : Fintype (Σ χ : Fin r → K, Module.Basis.ofVectorSpaceIndex K (W χ)) :=
      Fintype.ofFinite _
    have hcard :
        Fintype.card (Σ χ : Fin r → K, Module.Basis.ofVectorSpaceIndex K (W χ)) = n := by
      rw [← Module.finrank_eq_card_basis bcol, Module.finrank_fin_fun]
    let e := Fintype.equivFinOfCardEq hcard
    let b : Module.Basis (Fin n) K (Fin n → K) := bcol.reindex e
    refine ⟨b, fun A hA j ↦ ?_⟩
    let χ : Fin r → K := (e.symm j).1
    have hj_mem : b j ∈ W χ := by
      have hj : b j = bcol (e.symm j) := Module.Basis.reindex_apply bcol e j
      rw [hj]
      exact DirectSum.IsInternal.collectedBasis_mem hInt
        (fun χ ↦ Module.Basis.ofVectorSpace K (W χ)) (e.symm j)
    have hyk : ∀ k : Fin r, (y k : Matrix (Fin n) (Fin n) K) *ᵥ b j = χ k • b j := by
      intro k
      have hk := (Submodule.mem_iInf _).mp hj_mem k
      simpa [f, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply'] using hk
    have hrepr : (⟨A, hA⟩ : Y) = ∑ k : Fin r, y.repr ⟨A, hA⟩ k • y k := (y.sum_repr ⟨A, hA⟩).symm
    have hA_eq : A = ∑ k : Fin r, y.repr ⟨A, hA⟩ k • (y k : Matrix (Fin n) (Fin n) K) := by
      have hcoe := congrArg Y.val hrepr
      simp only [map_sum, map_smul] at hcoe
      exact hcoe
    refine ⟨∑ k : Fin r, y.repr ⟨A, hA⟩ k * χ k, ?_⟩
    conv_lhs => rw [hA_eq]
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, hyk k, smul_smul]
  · rintro ⟨b, hb⟩ A hA B hB
    apply Matrix.toLinAlgEquiv'.injective
    refine b.ext fun j ↦ ?_
    obtain ⟨μ, hμ⟩ := hb A hA j
    obtain ⟨ν, hν⟩ := hb B hB j
    simp only [Matrix.toLinAlgEquiv'_apply]
    change (A * B) *ᵥ b j = (B * A) *ᵥ b j
    rw [← Matrix.mulVec_mulVec, hν, Matrix.mulVec_smul, hμ, smul_smul,
      ← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul, hν, smul_smul, mul_comm]

/-- Subring formulation of simultaneous diagonalizability: any subring `Y ⊆ Mat(n, K)` closed
under scalar multiplication by `K` whose elements are nondefective is commutative if and only if
its elements admit a common basis of eigenvectors. -/
theorem comm_iff_exists_common_eigenbasis_subring (Y : Subring (Matrix (Fin n) (Fin n) K))
    (hsmul : ∀ (c : K) {A : Matrix (Fin n) (Fin n) K}, A ∈ Y → c • A ∈ Y)
    (hnd : ∀ A ∈ Y, A.IsNondefective) :
    (∀ A ∈ Y, ∀ B ∈ Y, A * B = B * A) ↔
      ∃ b : Module.Basis (Fin n) K (Fin n → K),
        ∀ A ∈ Y, ∀ j : Fin n, ∃ μ : K, A *ᵥ b j = μ • b j := by
  let Yalg : Subalgebra K (Matrix (Fin n) (Fin n) K) :=
    { Y with
      algebraMap_mem' := fun c ↦ by
        change algebraMap K (Matrix (Fin n) (Fin n) K) c ∈ Y
        rw [Algebra.algebraMap_eq_smul_one]
        exact hsmul c Y.one_mem }
  exact comm_iff_exists_common_eigenbasis Yalg hnd

end NondefectiveSimultaneousDiag

end Matrix
