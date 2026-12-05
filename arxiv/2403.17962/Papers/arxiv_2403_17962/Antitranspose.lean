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

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Anti-Transpose and Anti-Identity Matrix

This module develops the anti-identity matrix `Matrix.antiIdentity` and auxiliary properties
of the anti-transpose `Matrix.antitranspose` (imported from
`TauCeti.LinearAlgebra.Matrix.Antitranspose`) for `n × n` matrices over general algebraic
structures.

## Main declarations

- `Matrix.antiIdentity`: the `n × n` anti-identity matrix `J` with `J i j = 1` if `j = i.rev`
  and `0` otherwise.
- `Matrix.antiIdentity_mul_antiIdentity`, `Matrix.isUnit_antiIdentity`,
  `Matrix.antiIdentity_transpose`, `Matrix.antiIdentity_antitranspose`,
  `Matrix.det_antiIdentity_sq`: involution, unit, symmetry, and determinant identities for `J`.
- `Matrix.antitranspose_eq_transpose_antiIdentity_mul`,
  `Matrix.antitranspose_eq_antiIdentity_mul_transpose_mul_antiIdentity`: relation between
  anti-transpose, transpose, and conjugation by `J`.
- `Matrix.IsSymm.antitranspose`, `Matrix.IsSymm.mul_antiIdentity`,
  `Matrix.IsSymm.antiIdentity_mul`, `Matrix.diagonal_antitranspose`,
  `Matrix.diagonal_mul_antiIdentity`, `Matrix.antiIdentity_mul_diagonal`: symmetry preservation
  and commutation with `J`.
- `Matrix.antitranspose_pow`, `Matrix.antitranspose_nonsing_inv`: compatibility of
  anti-transposition with matrix powers and matrix inverses.
- `Matrix.antitranspose_example_three_by_three`: concrete `3 × 3` matrix anti-transpose witness.

## Source correspondence

- `XMatrices240219.tex`, Section 2 (`Notation and preliminary
  remarks`, `arXiv:2403.17962`):
  - Definition: `Matrix.antitranspose`
    (`TauCeti.LinearAlgebra.Matrix.Antitranspose`).
  - Example (3 × 3 concrete example): `Matrix.antitranspose_example_three_by_three`.
  - Anti-identity `J`: `Matrix.antiIdentity`.
  - Lemma (`A^{\AT} = (JAJ)^T`): `Matrix.antitranspose_eq_transpose_antiIdentity_mul`.
  - Corollary: `Matrix.IsSymm.antitranspose`,
    `Matrix.IsSymm.mul_antiIdentity`.
  - Corollary: `Matrix.antitranspose_mul`
    (`TauCeti.LinearAlgebra.Matrix.Antitranspose`), together with `Matrix.antitranspose_pow` and
    `Matrix.antitranspose_nonsing_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Matrix

section AntiIdentity

variable {n : ℕ} {R : Type*}

/-- The `n × n` anti-identity matrix `J`, having `1` on the anti-diagonal (`j = i.rev`) and `0`
elsewhere. -/
def antiIdentity (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j = i.rev then 1 else 0

/-- Definitional unfolding of `Matrix.antiIdentity`. -/
theorem antiIdentity_def [Zero R] [One R] :
    antiIdentity n R = Matrix.of fun i j : Fin n ↦ if j = i.rev then 1 else 0 :=
  rfl

/-- Entrywise characterization of `Matrix.antiIdentity`. -/
@[simp, grind =]
theorem antiIdentity_apply [Zero R] [One R] (i j : Fin n) :
    antiIdentity n R i j = if j = i.rev then 1 else 0 :=
  rfl

/-- `Matrix.antiIdentity n R` equals the permutation matrix of `Fin.revPerm`. -/
theorem antiIdentity_eq_permMatrix [Zero R] [One R] :
    antiIdentity n R = Equiv.Perm.permMatrix R (Fin.revPerm (n := n)) := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- The anti-identity matrix is symmetric (`Jᵀ = J`). -/
@[simp]
theorem antiIdentity_transpose [Zero R] [One R] :
    (antiIdentity n R)ᵀ = antiIdentity n R := by
  ext i j
  simp only [transpose_apply, antiIdentity_apply]
  have h : (i = j.rev) ↔ (j = i.rev) := by
    constructor <;> intro h' <;> simp [h']
  simp [h]

/-- The anti-identity matrix is invariant under anti-transposition (`J^{\AT} = J`). -/
@[simp]
theorem antiIdentity_antitranspose [Zero R] [One R] :
    (antiIdentity n R).antitranspose = antiIdentity n R := by
  ext i j
  simp only [antitranspose_apply, antiIdentity_apply, Fin.rev_rev, eq_comm]

/-- Left multiplication by `Matrix.antiIdentity` reverses row indices. -/
@[simp]
theorem antiIdentity_mul_apply [NonAssocSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    (antiIdentity n R * A) i j = A i.rev j := by
  simp [Matrix.mul_apply, antiIdentity_apply]

/-- Right multiplication by `Matrix.antiIdentity` reverses column indices. -/
@[simp]
theorem mul_antiIdentity_apply [NonAssocSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    (A * antiIdentity n R) i j = A i j.rev := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single j.rev ?_ ?_).trans ?_
  · intro k _ hk
    have hne : j ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
    simp [antiIdentity_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ j.rev) h
  · simp [antiIdentity_apply]

/-- The anti-identity matrix is involutory (`J * J = 1`). -/
@[simp]
theorem antiIdentity_mul_antiIdentity [NonAssocSemiring R] :
    antiIdentity n R * antiIdentity n R = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.rev_eq_iff, eq_comm]

/-- Over any semiring, `Matrix.antiIdentity n R` is a unit (with inverse itself). -/
theorem isUnit_antiIdentity [Semiring R] : IsUnit (antiIdentity n R) :=
  ⟨⟨antiIdentity n R, antiIdentity n R, antiIdentity_mul_antiIdentity,
    antiIdentity_mul_antiIdentity⟩, rfl⟩

/-- Over any commutative ring, the square of `det (antiIdentity n R)` is `1`. -/
@[simp]
theorem det_antiIdentity_sq [CommRing R] : (antiIdentity n R).det ^ 2 = 1 := by
  rw [sq, ← det_mul, antiIdentity_mul_antiIdentity, det_one]

end AntiIdentity

section AntitransposeRelations

variable {n : ℕ} {R : Type*}

/-- Relation between anti-transpose and transpose: `A^{\AT} = (J * A * J)ᵀ`. -/
theorem antitranspose_eq_transpose_antiIdentity_mul [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.antitranspose = (antiIdentity n R * A * antiIdentity n R)ᵀ := by
  ext i j
  simp [antitranspose_apply]

/-- Conjugation form of the anti-transpose: `A^{\AT} = J * Aᵀ * J`. -/
theorem antitranspose_eq_antiIdentity_mul_transpose_mul_antiIdentity [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.antitranspose = antiIdentity n R * Aᵀ * antiIdentity n R := by
  ext i j
  simp [antitranspose_apply]

/-- If `A` is symmetric, then `A.antitranspose` is symmetric as well. -/
theorem IsSymm.antitranspose {α : Type*} {A : Matrix (Fin n) (Fin n) α} (hA : A.IsSymm) :
    A.antitranspose.IsSymm := by
  ext i j
  simp only [transpose_apply, antitranspose_apply]
  have h1 : A i.rev j.rev = Aᵀ i.rev j.rev := by rw [hA.eq]
  simpa [transpose_apply] using h1

/-- If `A` is symmetric, then `A * J = J * A^{\AT}`. -/
theorem IsSymm.mul_antiIdentity [Semiring R] {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) :
    A * antiIdentity n R = antiIdentity n R * A.antitranspose := by
  ext i j
  simp only [mul_antiIdentity_apply, antiIdentity_mul_apply, antitranspose_apply]
  have h1 : A i j.rev = Aᵀ i j.rev := by rw [hA.eq]
  simpa [transpose_apply, Fin.rev_rev] using h1

/-- If `A` is symmetric, then `J * A = A^{\AT} * J`. -/
theorem IsSymm.antiIdentity_mul [Semiring R] {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) :
    antiIdentity n R * A = A.antitranspose * antiIdentity n R := by
  calc
    antiIdentity n R * A = antiIdentity n R * A * (antiIdentity n R * antiIdentity n R) := by
      rw [antiIdentity_mul_antiIdentity, Matrix.mul_one]
    _ = antiIdentity n R * (A * antiIdentity n R) * antiIdentity n R := by
      simp only [Matrix.mul_assoc]
    _ = antiIdentity n R * (antiIdentity n R * A.antitranspose) * antiIdentity n R := by
      rw [hA.mul_antiIdentity]
    _ = (antiIdentity n R * antiIdentity n R) * A.antitranspose * antiIdentity n R := by
      simp only [Matrix.mul_assoc]
    _ = A.antitranspose * antiIdentity n R := by
      rw [antiIdentity_mul_antiIdentity, Matrix.one_mul]

/-- The anti-transpose of a diagonal matrix is the diagonal matrix with reversed entries. -/
@[simp]
theorem diagonal_antitranspose [Zero R] (d : Fin n → R) :
    (diagonal d).antitranspose = diagonal (d ∘ Fin.rev) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [antitranspose_apply]
  · have hrev : j.rev ≠ i.rev := fun h' ↦ h (Fin.rev_injective h').symm
    simp [antitranspose_apply, h, hrev]

/-- For a diagonal matrix `D`, `D * J = J * D^{\AT}`. -/
theorem diagonal_mul_antiIdentity [Semiring R] (d : Fin n → R) :
    diagonal d * antiIdentity n R = antiIdentity n R * (diagonal d).antitranspose :=
  (isSymm_diagonal d).mul_antiIdentity

/-- For a diagonal matrix `D`, `J * D = D^{\AT} * J`. -/
theorem antiIdentity_mul_diagonal [Semiring R] (d : Fin n → R) :
    antiIdentity n R * diagonal d = (diagonal d).antitranspose * antiIdentity n R :=
  (isSymm_diagonal d).antiIdentity_mul

/-- Anti-transposition reverses powers: `(A ^ m).antitranspose = A.antitranspose ^ m`. -/
@[simp]
theorem antitranspose_pow [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    (A ^ m).antitranspose = A.antitranspose ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, antitranspose_mul, ih, ← pow_succ']

/-- Anti-transposition commutes with matrix inversion over any commutative ring. -/
@[simp]
theorem antitranspose_nonsing_inv [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A⁻¹.antitranspose = A.antitranspose⁻¹ := by
  by_cases hu : IsUnit A.det
  · have hmul : A.antitranspose * A⁻¹.antitranspose = 1 := by
      rw [← antitranspose_mul, nonsing_inv_mul A hu, antitranspose_one]
    exact (inv_eq_right_inv hmul).symm
  · have hu' : ¬ IsUnit A.antitranspose.det := by simpa [det_antitranspose] using hu
    rw [nonsing_inv_apply_not_isUnit A hu, nonsing_inv_apply_not_isUnit A.antitranspose hu',
      antitranspose_zero]

end AntitransposeRelations

section Examples

/-- Concrete `3 × 3` anti-transpose witness over `ℤ` matching Section 2 of `XMatrices240219.tex`. -/
theorem antitranspose_example_three_by_three :
    (Matrix.of fun i j : Fin 3 ↦ (i.val : ℤ) * 3 + (j.val : ℤ) + 1).antitranspose =
      Matrix.of fun i j : Fin 3 ↦ (2 - (j.val : ℤ)) * 3 + (2 - (i.val : ℤ)) + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antitranspose_apply]

end Examples

end Matrix
