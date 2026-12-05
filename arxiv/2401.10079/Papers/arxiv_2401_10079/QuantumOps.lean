module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac D. Smith, Hendrik Poulsen Nautrup,
   Hans J. Briegel, "Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing",
   arXiv:2401.10079, https://arxiv.org/abs/2401.10079, DOI:
   https://doi.org/10.1103/PhysRevLett.132.220602. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Papers.arxiv_2401_10079.GFlow
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Quantum Gates, Local Clifford Equivalence, and Bloch-Plane Projections

This module provides the finite-dimensional Hilbert-space operators on
`InformationTheory.Coding.QubitHilbert` needed to formalize `arXiv:2401.10079`: single-qubit
Pauli, Hadamard, and rotation gates (`R_Z`, `R_X`), local tensor products, single-qubit Clifford
gates and local Clifford equivalence of `InformationTheory.Coding.StabilizerCode`s, two-qubit
`CNOT` and `CZ` gates, Bloch-sphere `XY`/`XZ`/`YZ`-plane measurement bases, single-qubit and
subset projective contractions, and the stabilizer-code scalar-action characterization.

## Main definitions

* `Papers.«arxiv-2401.10079».singlePauliMat`, `Papers.«arxiv-2401.10079».pauliYMat`,
  `Papers.«arxiv-2401.10079».hadamardMat`, `Papers.«arxiv-2401.10079».rotZMat`,
  `Papers.«arxiv-2401.10079».rotXMat`: single-qubit matrices on `ZMod 2`.
* `Papers.«arxiv-2401.10079».localProductMat`, `Papers.«arxiv-2401.10079».hadamardOnMat`:
  multi-qubit tensor-product matrices on `ι → ZMod 2`.
* `Papers.«arxiv-2401.10079».IsSingleQubitClifford`,
  `Papers.«arxiv-2401.10079».IsLocalCliffordEquiv`: local Clifford unitaries and equivalence of
  stabilizer codes.
* `Papers.«arxiv-2401.10079».cnotMat`, `Papers.«arxiv-2401.10079».czMat`: two-qubit `CNOT` and
  `CZ` entangling gates.
* `Papers.«arxiv-2401.10079».blochPlaneKet`, `Papers.«arxiv-2401.10079».blochCoordX`,
  `Papers.«arxiv-2401.10079».blochCoordY`, `Papers.«arxiv-2401.10079».blochCoordZ`,
  `Papers.«arxiv-2401.10079».projectSingle`, `Papers.«arxiv-2401.10079».projectCompl`:
  Bloch-sphere measurement states, coordinates, and projective contractions.

## Main results

* `Papers.«arxiv-2401.10079».toEuclideanLin_apply` (`toEuclideanLin_apply`): coordinate evaluation
  of `Matrix.toEuclideanLin` on `QubitHilbert`.
* `Papers.«arxiv-2401.10079».isSingleQubitClifford_hadamard`: the Hadamard gate is single-qubit
  Clifford.
* `Papers.«arxiv-2401.10079».hadamardMat_mul_rotZMat_mul_hadamardMat`: `H R_Z(θ) H = R_X(θ)`.
* `Papers.«arxiv-2401.10079».braPlus_rotZ_hadamard_eq_yzPlaneBra`:
  `⟨+| R_Z(θ) H = ⟨0| R_X(θ) = ⟨+_{θ, YZ}|` (`main.tex:221`).
* `Papers.«arxiv-2401.10079».blochCoordX_blochPlaneKet_yz`: every `YZ`-plane ket has vanishing
  Bloch `X`-coordinate.
* `Papers.«arxiv-2401.10079».symplecticVec_mem_of_acts_as_scalar_on_codeSubspace`: a multi-qubit
  Pauli operator acting as a nonzero scalar on a stabilizer code subspace lies in its symplectic
  subspace.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_10079

open Complex Finset Matrix InformationTheory.Coding
open scoped BigOperators ComplexConjugate

/-! ### 1. Arithmetic and computational-basis helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_sum (f : ZMod 2 → ℂ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_val_one, zmod2_one_add_one]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  congr 1
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma star_inv_sqrt_two : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- Computational basis vector `|x⟩` in `QubitHilbert ι`. -/
def ket {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : QubitHilbert ι :=
  EuclideanSpace.single x 1

/-- Coordinate evaluation of a computational basis state `|x⟩`. -/
@[simp]
theorem ket_apply {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket]

/-- Every computational basis state `|x⟩` has unit norm. -/
@[simp]
theorem norm_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2) :
    ‖ket x‖ = 1 := by
  simp [ket]

/-- Action of `Matrix.toEuclideanLin` on `QubitHilbert ι` evaluated at a coordinate. -/
theorem toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (ψ : QubitHilbert ι) (u : ι → ZMod 2) :
    (Matrix.toEuclideanLin M ψ).ofLp u = ∑ v : ι → ZMod 2, M u v * ψ.ofLp v := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Composition of `Matrix.toEuclideanLin` corresponds to matrix multiplication. -/
theorem toEuclideanLin_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext ψ u
  simp only [LinearMap.comp_apply, toEuclideanLin_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- `Matrix.toEuclideanLin` of the identity matrix is `LinearMap.id`. -/
theorem toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.toEuclideanLin (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = LinearMap.id := by
  ext ψ u
  simp

/-- Unitary matrices preserve the Euclidean norm on `QubitHilbert ι`. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ)
    (ψ : QubitHilbert ι) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have hmul : Uᴴ * U = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
    exact hU
  have hsq : ‖Matrix.toEuclideanLin U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hinner :
        @inner ℂ _ _ (Matrix.toEuclideanLin U ψ) (Matrix.toEuclideanLin U ψ) =
          @inner ℂ _ _ ψ ψ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      calc
        (U *ᵥ ψ.ofLp) ⬝ᵥ star (U *ᵥ ψ.ofLp)
            = star (U *ᵥ ψ.ofLp) ⬝ᵥ (U *ᵥ ψ.ofLp) := dotProduct_comm _ _
        _ = (star ψ.ofLp ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ ψ.ofLp) := by rw [Matrix.star_mulVec]
        _ = ((star ψ.ofLp ᵥ* Uᴴ) ᵥ* U) ⬝ᵥ ψ.ofLp := by rw [Matrix.dotProduct_mulVec]
        _ = (star ψ.ofLp ᵥ* (Uᴴ * U)) ⬝ᵥ ψ.ofLp := by rw [Matrix.vecMul_vecMul]
        _ = star ψ.ofLp ⬝ᵥ ψ.ofLp := by rw [hmul, Matrix.vecMul_one]
        _ = ψ.ofLp ⬝ᵥ star ψ.ofLp := dotProduct_comm _ _
    have h1 : (@inner ℂ _ _ (Matrix.toEuclideanLin U ψ) (Matrix.toEuclideanLin U ψ)).re =
        ‖Matrix.toEuclideanLin U ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : (@inner ℂ _ _ ψ ψ).re = ‖ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h1, ← h2, hinner]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin U ψ), norm_nonneg ψ]

/-! ### 2. Single-qubit Pauli, Hadamard, and rotation matrices -/

/-- Single-qubit Pauli matrix `X^x Z^z` on `ZMod 2`: `(0,0) ↦ I`, `(1,0) ↦ X`, `(0,1) ↦ Z`,
`(1,1) ↦ X Z = -i Y`. -/
def singlePauliMat (x z : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b + x then (-1 : ℂ) ^ (z * b).val else 0

/-- Single-qubit Pauli `Y = i X Z = [[0, -i], [i, 0]]`. -/
def pauliYMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Complex.I • singlePauliMat 1 1

/-- Entry evaluation of `singlePauliMat`. -/
theorem singlePauliMat_apply (x z a b : ZMod 2) :
    singlePauliMat x z a b = if a = b + x then (-1 : ℂ) ^ (z * b).val else 0 := by
  rfl

/-- `singlePauliMat 0 0` is the identity matrix. -/
@[simp]
theorem singlePauliMat_zero_zero : singlePauliMat 0 0 = 1 := by
  ext a b
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [singlePauliMat]

/-- Single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]`. -/
def hadamardMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (a * b).val

/-- Entry evaluation of `hadamardMat`. -/
theorem hadamardMat_apply (a b : ZMod 2) :
    hadamardMat a b = ((Real.sqrt 2 : ℂ)⁻¹) * (-1 : ℂ) ^ (a * b).val := by
  rfl

/-- `hadamardMat` is Hermitian (`Hᴴ = H`). -/
@[simp]
theorem hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext a b
  rw [Matrix.conjTranspose_apply, hadamardMat_apply, hadamardMat_apply, star_mul',
    star_inv_sqrt_two, star_pow, star_neg, star_one, mul_comm b a]

/-- `hadamardMat` squares to the identity (`H * H = 1`). -/
@[simp]
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  ext a b
  rw [Matrix.mul_apply, zmod2_sum]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [hadamardMat_apply, Matrix.one_apply, mul_zero, mul_one, zmod2_val_zero,
      zmod2_val_one, pow_zero, pow_one, mul_neg_one, ↓reduceIte]
  · calc
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
          = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
      _ = 1 := by norm_num
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [h01]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10]
  · calc
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
          -((Real.sqrt 2 : ℂ)⁻¹) * -((Real.sqrt 2 : ℂ)⁻¹)
          = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [neg_mul_neg, inv_sqrt_two_mul_self]
      _ = 1 := by norm_num

/-- `hadamardMat` is unitary. -/
theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamardMat_conjTranspose,
    hadamardMat_mul_self]

/-- Conjugation of single-qubit Paulis by Hadamard: `H I H = I`. -/
theorem hadamard_conj_pauliI :
    hadamardMat * singlePauliMat 0 0 * hadamardMatᴴ = singlePauliMat 0 0 := by
  rw [singlePauliMat_zero_zero, Matrix.mul_one, hadamardMat_conjTranspose, hadamardMat_mul_self]

/-- Conjugation of single-qubit Paulis by Hadamard: `H X H = Z`. -/
theorem hadamard_conj_pauliX :
    hadamardMat * singlePauliMat 1 0 * hadamardMatᴴ = singlePauliMat 0 1 := by
  rw [hadamardMat_conjTranspose]
  ext a b
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [Matrix.mul_apply, zmod2_sum, hadamardMat_apply, singlePauliMat_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [zero_add, add_zero, mul_zero, mul_one, zmod2_val_zero, zmod2_val_one,
      pow_zero, pow_one, mul_neg_one, zmod2_one_add_one, h01, h10, ↓reduceIte]
  · calc
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
          = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [inv_sqrt_two_mul_self]
      _ = 1 := by norm_num
  · ring
  · ring
  · calc
      -((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ + (Real.sqrt 2 : ℂ)⁻¹ * -((Real.sqrt 2 : ℂ)⁻¹)
          = -((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) := by
            rw [neg_mul, mul_neg, inv_sqrt_two_mul_self]; ring
      _ = -1 := by norm_num

/-- Conjugation of single-qubit Paulis by Hadamard: `H Z H = X`. -/
theorem hadamard_conj_pauliZ :
    hadamardMat * singlePauliMat 0 1 * hadamardMatᴴ = singlePauliMat 1 0 := by
  calc
    hadamardMat * singlePauliMat 0 1 * hadamardMatᴴ
        = hadamardMat * (hadamardMat * singlePauliMat 1 0 * hadamardMatᴴ) * hadamardMatᴴ := by
          rw [hadamard_conj_pauliX]
    _ = (hadamardMat * hadamardMat) * singlePauliMat 1 0 * (hadamardMat * hadamardMat) := by
          simp only [hadamardMat_conjTranspose, Matrix.mul_assoc]
    _ = singlePauliMat 1 0 := by rw [hadamardMat_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation of `X Z` by Hadamard: `H (X Z) H = -(X Z)`. -/
theorem hadamard_conj_pauliXZ :
    hadamardMat * singlePauliMat 1 1 * hadamardMatᴴ = -(singlePauliMat 1 1) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hmul : singlePauliMat 1 0 * singlePauliMat 0 1 = singlePauliMat 1 1 := by
    ext a b
    simp only [Matrix.mul_apply, zmod2_sum, singlePauliMat_apply]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [h01, h10, zmod2_one_add_one, zmod2_val_one]
  have hanti : singlePauliMat 0 1 * singlePauliMat 1 0 = -(singlePauliMat 1 1) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.neg_apply, zmod2_sum, singlePauliMat_apply]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [h01, h10, zmod2_one_add_one, zmod2_val_one]
  calc
    hadamardMat * singlePauliMat 1 1 * hadamardMatᴴ
        = (hadamardMat * singlePauliMat 1 0 * hadamardMatᴴ) *
            (hadamardMat * singlePauliMat 0 1 * hadamardMatᴴ) := by
          rw [← hmul]
          simp only [hadamardMat_conjTranspose, Matrix.mul_assoc]
          have hHH : hadamardMat * (hadamardMat * (singlePauliMat 0 1 * hadamardMat)) =
              singlePauliMat 0 1 * hadamardMat := by
            rw [← Matrix.mul_assoc hadamardMat hadamardMat, hadamardMat_mul_self, Matrix.one_mul]
          rw [hHH]
    _ = singlePauliMat 0 1 * singlePauliMat 1 0 := by
          rw [hadamard_conj_pauliX, hadamard_conj_pauliZ]
    _ = -(singlePauliMat 1 1) := hanti

/-- Single-qubit `Z`-rotation `R_Z(θ) = exp(-i (θ / 2) Z) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
def rotZMat (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun b : ZMod 2 ↦
    if b = 0 then Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
    else Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)

/-- Pauli expansion `R_Z(θ) = cos(θ/2) I - i sin(θ/2) Z`. -/
theorem rotZMat_eq_cos_sin (θ : ℝ) :
    rotZMat θ =
      ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • singlePauliMat 0 1 := by
  ext a b
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [rotZMat, Matrix.diagonal_apply_eq, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, singlePauliMat_apply, add_zero, mul_zero, zmod2_val_zero, pow_zero,
      smul_eq_mul, mul_one]
    rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · simp [rotZMat, Matrix.one_apply_ne h01, singlePauliMat_apply, h01]
  · simp [rotZMat, Matrix.one_apply_ne h10, singlePauliMat_apply, h10]
  · simp only [rotZMat, Matrix.diagonal_apply_eq, h10, ↓reduceIte, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, singlePauliMat_apply, add_zero, mul_one,
      zmod2_val_one, pow_one, smul_eq_mul, mul_neg_one]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

/-- `rotZMat θ` is unitary. -/
theorem rotZMat_mem_unitaryGroup (θ : ℝ) : rotZMat θ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, rotZMat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  by_cases hab : a = b
  · subst hab
    rcases zmod2_cases a with rfl | rfl
    · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, ↓reduceIte]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add]
      have h0 : ((-(θ / 2) : ℝ) : ℂ) * -Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
        ring
      rw [h0, Complex.exp_zero]
    · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, h10, ↓reduceIte]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add]
      have h0 : ((θ / 2 : ℝ) : ℂ) * -Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero]
  · simp [hab]

/-- Single-qubit `X`-rotation `R_X(θ) = cos(θ/2) I - i sin(θ/2) X`. -/
def rotXMat (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) -
    (Complex.I * (Real.sin (θ / 2) : ℂ)) • singlePauliMat 1 0

/-- Conjugating `R_Z(θ)` by Hadamard gives `R_X(θ)`: `H R_Z(θ) H = R_X(θ)`. -/
theorem hadamardMat_mul_rotZMat_mul_hadamardMat (θ : ℝ) :
    hadamardMat * rotZMat θ * hadamardMat = rotXMat θ := by
  rw [rotZMat_eq_cos_sin, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hadamardMat_mul_self]
  have hZ : hadamardMat * singlePauliMat 0 1 * hadamardMat = singlePauliMat 1 0 := by
    simpa [hadamardMat_conjTranspose] using hadamard_conj_pauliZ
  rw [hZ, rotXMat]

/-- `rotXMat θ` is unitary. -/
theorem rotXMat_mem_unitaryGroup (θ : ℝ) : rotXMat θ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [← hadamardMat_mul_rotZMat_mul_hadamardMat]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hadamardMat_mem_unitaryGroup (rotZMat_mem_unitaryGroup θ))
    hadamardMat_mem_unitaryGroup

/-- Single-qubit computational basis state `|0⟩`. -/
def ketZero : ZMod 2 → ℂ := fun b ↦ if b = 0 then 1 else 0

/-- Evaluation of `|0⟩` at `0`. -/
@[simp]
theorem ketZero_zero : ketZero 0 = 1 := by simp [ketZero]

/-- Evaluation of `|0⟩` at `1`. -/
@[simp]
theorem ketZero_one : ketZero 1 = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [ketZero, h10]

/-- Single-qubit computational basis state `|1⟩`. -/
def ketOne : ZMod 2 → ℂ := fun b ↦ if b = 1 then 1 else 0

/-- Evaluation of `|1⟩` at `0`. -/
@[simp]
theorem ketOne_zero : ketOne 0 = 0 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [ketOne, h01]

/-- Evaluation of `|1⟩` at `1`. -/
@[simp]
theorem ketOne_one : ketOne 1 = 1 := by simp [ketOne]

/-- Single-qubit `|+⟩ = (1 / √2) (|0⟩ + |1⟩)` state. -/
def ketPlus : ZMod 2 → ℂ := fun _ ↦ (Real.sqrt 2 : ℂ)⁻¹

/-- `H |0⟩ = |+⟩`. -/
theorem hadamardMat_mulVec_ketZero : hadamardMat *ᵥ ketZero = ketPlus := by
  ext a
  rw [Matrix.mulVec, dotProduct, zmod2_sum]
  rcases zmod2_cases a with rfl | rfl <;>
    simp [hadamardMat_apply, ketZero, ketPlus]

/-- `H |+⟩ = |0⟩`. -/
theorem hadamardMat_mulVec_ketPlus : hadamardMat *ᵥ ketPlus = ketZero := by
  rw [← hadamardMat_mulVec_ketZero, Matrix.mulVec_mulVec, hadamardMat_mul_self, Matrix.one_mulVec]

/-- Single-qubit identity `⟨+| R_Z(θ) H = ⟨0| R_X(θ)` (`main.tex:221`). -/
theorem braPlus_rotZ_hadamard_eq_braZero_rotX (θ : ℝ) :
    star ketPlus ᵥ* (rotZMat θ * hadamardMat) = star ketZero ᵥ* rotXMat θ := by
  rw [← hadamardMat_mulVec_ketZero, Matrix.star_mulVec, hadamardMat_conjTranspose,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hadamardMat_mul_rotZMat_mul_hadamardMat]

/-! ### 3. Local tensor products and local Clifford equivalence -/

/-- Tensor product `⨂_q U_q` of single-qubit matrices on `ι → ZMod 2`. -/
def localProductMat {ι : Type*} [Fintype ι] (U : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ ∏ q : ι, U q (u q) (v q)

/-- Entry evaluation of `localProductMat`. -/
theorem localProductMat_apply {ι : Type*} [Fintype ι] (U : ι → Matrix (ZMod 2) (ZMod 2) ℂ)
    (u v : ι → ZMod 2) :
    localProductMat U u v = ∏ q : ι, U q (u q) (v q) := by
  rfl

/-- `localProductMat` is multiplicative in the per-site matrix family. -/
theorem localProductMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U W : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    localProductMat U * localProductMat W = localProductMat (fun q ↦ U q * W q) := by
  ext u v
  simp only [Matrix.mul_apply, localProductMat_apply]
  calc
    ∑ w : ι → ZMod 2, (∏ q : ι, U q (u q) (w q)) * ∏ q : ι, W q (w q) (v q)
        = ∑ w : ι → ZMod 2, ∏ q : ι, U q (u q) (w q) * W q (w q) (v q) := by
          refine Finset.sum_congr rfl fun w _ ↦ (Finset.prod_mul_distrib).symm
    _ = ∏ q : ι, ∑ b : ZMod 2, U q (u q) b * W q b (v q) :=
          (Fintype.prod_sum (fun q b ↦ U q (u q) b * W q b (v q))).symm

/-- `localProductMat` of the constant identity family is the identity matrix. -/
@[simp]
theorem localProductMat_one {ι : Type*} [Fintype ι] :
    localProductMat (fun _ : ι ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  classical
  ext u v
  rw [localProductMat_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (huv h).elim)]
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp huv
    exact Finset.prod_eq_zero (Finset.mem_univ q₀) (Matrix.one_apply_ne hq₀)

/-- Conjugate transpose commutes with `localProductMat`. -/
theorem localProductMat_conjTranspose {ι : Type*} [Fintype ι]
    (U : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (localProductMat U)ᴴ = localProductMat (fun q ↦ (U q)ᴴ) := by
  ext u v
  simp [Matrix.conjTranspose_apply, localProductMat_apply]

/-- Tensor product of unitary single-qubit gates is unitary. -/
theorem localProductMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup (ZMod 2) ℂ) :
    localProductMat U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, localProductMat_conjTranspose,
    localProductMat_mul]
  have h1 : (fun q ↦ (U q)ᴴ * U q) = fun _ ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    ext q a b
    have hq : (U q)ᴴ * U q = 1 := by
      have h := hU q
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
      exact h
    exact congrFun (congrFun hq a) b
  rw [h1, localProductMat_one]

/-- Every multi-qubit `PauliOp` matrix factors as a global phase times a `localProductMat`. -/
theorem pauliOp_toMatrix_eq_localProductMat {ι : Type*} [Fintype ι] (P : PauliOp ι) :
    P.toMatrix =
      (Complex.I ^ P.phase.val) •
        localProductMat (fun q ↦ singlePauliMat (P.xVec q) (P.zVec q)) := by
  ext u v
  simp only [PauliOp.toMatrix_apply, Matrix.smul_apply, localProductMat_apply,
    singlePauliMat_apply, smul_eq_mul]
  by_cases huv : u = v + P.xVec
  · subst huv
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (huv h).elim)]
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp huv
    have hq₀' : u q₀ ≠ v q₀ + P.xVec q₀ := hq₀
    rw [Finset.prod_eq_zero (Finset.mem_univ q₀) (ite_eq_right_iff.mpr (fun h ↦ (hq₀' h).elim)),
      mul_zero]

/-- A single-qubit matrix `U` is a single-qubit Clifford gate if it is unitary and normalizes the
single-qubit Pauli group `{i^α X^x Z^z}`. -/
def IsSingleQubitClifford (U : Matrix (ZMod 2) (ZMod 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ZMod 2) ℂ ∧
    ∀ (α : ZMod 4) (x z : ZMod 2), ∃ (α' : ZMod 4) (x' z' : ZMod 2),
      U * ((Complex.I ^ α.val) • singlePauliMat x z) * Uᴴ =
        (Complex.I ^ α'.val) • singlePauliMat x' z'

/-- The identity matrix is a single-qubit Clifford gate. -/
theorem isSingleQubitClifford_one :
    IsSingleQubitClifford (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  refine ⟨Submonoid.one_mem _, fun α x z ↦ ⟨α, x, z, ?_⟩⟩
  simp

/-- The Hadamard matrix `H` is a single-qubit Clifford gate. -/
theorem isSingleQubitClifford_hadamard : IsSingleQubitClifford hadamardMat := by
  refine ⟨hadamardMat_mem_unitaryGroup, fun α x z ↦ ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · exact ⟨α, 0, 0, by rw [hadamard_conj_pauliI]⟩
  · exact ⟨α, 1, 0, by rw [hadamard_conj_pauliZ]⟩
  · exact ⟨α, 0, 1, by rw [hadamard_conj_pauliX]⟩
  · refine ⟨α + 2, 1, 1, ?_⟩
    rw [hadamard_conj_pauliXZ, smul_neg]
    have hI2 : (Complex.I : ℂ) ^ (α + 2 : ZMod 4).val = -(Complex.I ^ α.val) := by
      have hcases : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by revert α; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · have h0 : (0 : ZMod 4).val = 0 := rfl
        have h2 : (2 : ZMod 4).val = 2 := rfl
        simp [h0, h2]
      · have h1 : (1 : ZMod 4).val = 1 := rfl
        have h3 : ((1 : ZMod 4) + 2).val = 3 := rfl
        rw [h1, h3, pow_one, pow_succ, Complex.I_sq]; ring
      · have h2 : (2 : ZMod 4).val = 2 := rfl
        have h4 : ((2 : ZMod 4) + 2).val = 0 := rfl
        rw [h2, h4, pow_zero, Complex.I_sq]; ring
      · have h3 : (3 : ZMod 4).val = 3 := rfl
        have h5 : ((3 : ZMod 4) + 2).val = 1 := rfl
        rw [h3, h5, pow_one, pow_succ, Complex.I_sq]; ring
    rw [hI2, neg_smul]

/-- Two stabilizer codes `C₁, C₂` on `ι` are **local Clifford equivalent** if there exists a family
of single-qubit Clifford gates `U : ι → U(2)` whose tensor product conjugates the stabilizer group
of `C₁` onto that of `C₂`. -/
def IsLocalCliffordEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : StabilizerCode ι) : Prop :=
  ∃ U : ι → Matrix (ZMod 2) (ZMod 2) ℂ,
    (∀ q, IsSingleQubitClifford (U q)) ∧
      (fun P : PauliOp ι ↦ localProductMat U * P.toMatrix * (localProductMat U)ᴴ) ''
        (C₁.stabilizer : Set (PauliOp ι)) =
        PauliOp.toMatrix '' (C₂.stabilizer : Set (PauliOp ι))

/-- Characterization of local Clifford equivalence `IsLocalCliffordEquiv`. -/
theorem isLocalCliffordEquiv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : StabilizerCode ι) :
    IsLocalCliffordEquiv C₁ C₂ ↔
      ∃ U : ι → Matrix (ZMod 2) (ZMod 2) ℂ,
        (∀ q, IsSingleQubitClifford (U q)) ∧
          (fun P : PauliOp ι ↦ localProductMat U * P.toMatrix * (localProductMat U)ᴴ) ''
            (C₁.stabilizer : Set (PauliOp ι)) =
            PauliOp.toMatrix '' (C₂.stabilizer : Set (PauliOp ι)) :=
  Iff.rfl

/-- Local Clifford equivalence implies isometric mapping of code subspaces. -/
theorem mapsTo_codeSubspace_of_localClifford {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₁ C₂ : StabilizerCode ι} {U : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hU : ∀ q, U q ∈ Matrix.unitaryGroup (ZMod 2) ℂ)
    (hconj : (fun P : PauliOp ι ↦ localProductMat U * P.toMatrix * (localProductMat U)ᴴ) ''
        (C₁.stabilizer : Set (PauliOp ι)) =
        PauliOp.toMatrix '' (C₂.stabilizer : Set (PauliOp ι)))
    {ψ : QubitHilbert ι} (hψ : ψ ∈ C₁.codeSubspace) :
    Matrix.toEuclideanLin (localProductMat U) ψ ∈ C₂.codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff] at hψ ⊢
  intro Q hQ
  have hQmem : Q.toMatrix ∈ PauliOp.toMatrix '' (C₂.stabilizer : Set (PauliOp ι)) := ⟨Q, hQ, rfl⟩
  rw [← hconj] at hQmem
  rcases hQmem with ⟨P, hP, hPQ⟩
  have hUU : (localProductMat U)ᴴ * localProductMat U = 1 := by
    have h := localProductMat_mem_unitaryGroup hU
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
    exact h
  calc
    Q.toLin (Matrix.toEuclideanLin (localProductMat U) ψ)
        = (Matrix.toEuclideanLin Q.toMatrix ∘ₗ Matrix.toEuclideanLin (localProductMat U)) ψ := by
          rw [PauliOp.toLin_def]; rfl
    _ = Matrix.toEuclideanLin (Q.toMatrix * localProductMat U) ψ := by
          rw [← toEuclideanLin_mul]
    _ = Matrix.toEuclideanLin (localProductMat U * P.toMatrix) ψ := by
          rw [← hPQ, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
    _ = Matrix.toEuclideanLin (localProductMat U) (P.toLin ψ) := by
          rw [toEuclideanLin_mul, LinearMap.comp_apply, PauliOp.toLin_def]
    _ = Matrix.toEuclideanLin (localProductMat U) ψ := by
          rw [hψ P hP]

/-- Multi-qubit Hadamard gate `H_S = ⨂_{q ∈ S} H_q ⊗ ⨂_{q ∉ S} I_q` acting on a subset `S`. -/
def hadamardOnMat {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  localProductMat fun q ↦ if q ∈ S then hadamardMat else 1

/-- Expansion of `hadamardOnMat S` as a `localProductMat`. -/
theorem hadamardOnMat_eq_localProductMat {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    hadamardOnMat S = localProductMat fun q ↦ if q ∈ S then hadamardMat else 1 := by
  rfl

/-- `hadamardOnMat S` is Hermitian. -/
@[simp]
theorem hadamardOnMat_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (hadamardOnMat S)ᴴ = hadamardOnMat S := by
  rw [hadamardOnMat, localProductMat_conjTranspose]
  congr 1; funext q
  split_ifs
  · exact hadamardMat_conjTranspose
  · exact conjTranspose_one

/-- `hadamardOnMat S` squares to `1`. -/
@[simp]
theorem hadamardOnMat_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    hadamardOnMat S * hadamardOnMat S = 1 := by
  rw [hadamardOnMat, localProductMat_mul]
  have h1 : (fun q ↦ (if q ∈ S then hadamardMat else 1) * (if q ∈ S then hadamardMat else 1)) =
      fun _ ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    funext q
    split_ifs <;> simp
  rw [h1, localProductMat_one]

/-- `hadamardOnMat S` is unitary. -/
theorem hadamardOnMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    hadamardOnMat S ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamardOnMat_conjTranspose,
    hadamardOnMat_mul_self]

/-- Conjugating a pure `Z`-Pauli `pauliZ z` by `hadamardOnMat S` turns `Z_q` into `X_q` for `q ∈ S`
and leaves `Z_q` unchanged for `q ∉ S`. -/
theorem hadamardOnMat_conj_pauliZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (z : ι → ZMod 2) :
    hadamardOnMat S * (PauliOp.pauliZ z).toMatrix * (hadamardOnMat S)ᴴ =
      (PauliOp.mk 0 (fun q ↦ if q ∈ S then z q else 0)
        (fun q ↦ if q ∈ S then 0 else z q)).toMatrix := by
  rw [pauliOp_toMatrix_eq_localProductMat, pauliOp_toMatrix_eq_localProductMat]
  simp only [PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply,
    ZMod.val_zero, pow_zero, one_smul, hadamardOnMat, localProductMat_conjTranspose]
  rw [localProductMat_mul, localProductMat_mul]
  congr 1
  funext q
  by_cases hq : q ∈ S
  · simp only [hq, ↓reduceIte]
    rcases zmod2_cases (z q) with hz | hz
    · rw [hz, hadamard_conj_pauliI]
    · rw [hz, hadamard_conj_pauliZ]
  · simp only [hq, ↓reduceIte, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-! ### 4. Two-qubit entangling gates `CNOT` and `CZ` -/

/-- Two-qubit controlled-NOT matrix `CNOT_{c,t}` on `ι → ZMod 2`. -/
def cnotMat {ι : Type*} [Fintype ι] [DecidableEq ι] (c t : ι) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u = Function.update v t (v t + v c) then 1 else 0

/-- Entry evaluation of `cnotMat`. -/
theorem cnotMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (c t : ι) (u v : ι → ZMod 2) :
    cnotMat c t u v = if u = Function.update v t (v t + v c) then 1 else 0 := by
  rfl

/-- Two-qubit controlled-Z matrix `CZ_{a,b}` on `ι → ZMod 2`. -/
def czMat {ι : Type*} [Fintype ι] (a b : ι) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.diagonal fun v ↦ (-1 : ℂ) ^ (v a * v b).val

/-- Diagonal formula for `czMat`. -/
theorem czMat_eq_diagonal {ι : Type*} [Fintype ι] (a b : ι) :
    czMat a b = Matrix.diagonal fun v ↦ (-1 : ℂ) ^ (v a * v b).val := by
  rfl

/-- Any two `CZ` gates commute. -/
theorem czMat_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c d : ι) :
    Commute (czMat a b) (czMat c d) := by
  rw [Commute, SemiconjBy, czMat, czMat, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext v; ring

/-- `CZ_{a,b}` is symmetric in `a` and `b`. -/
theorem czMat_symm {ι : Type*} [Fintype ι] (a b : ι) :
    czMat a b = czMat b a := by
  simp only [czMat]
  congr 1; funext v; rw [mul_comm]

/-- `CZ_{a,b}` is unitary. -/
theorem czMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    czMat a b ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, czMat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, star_pow,
      star_neg, star_one, ← pow_add]
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  · simp [huv]

/-- `CNOT_{c,t}` is unitary whenever `c ≠ t`. -/
theorem cnotMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {c t : ι}
    (hct : c ≠ t) : cnotMat c t ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  have hinv : Function.Involutive (fun v : ι → ZMod 2 ↦ Function.update v t (v t + v c)) := by
    intro v
    ext q
    by_cases hqt : q = t
    · subst hqt
      simp only [Function.update_self, Function.update_of_ne hct]
      rcases zmod2_cases (v q) with h1 | h1 <;> rcases zmod2_cases (v c) with h2 | h2 <;>
        simp [h1, h2, zmod2_one_add_one]
    · simp [Function.update_of_ne hqt]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsingle :
      (∑ w : ι → ZMod 2, (cnotMat c t)ᴴ u w * cnotMat c t w v) =
        (cnotMat c t)ᴴ u (Function.update v t (v t + v c)) *
          cnotMat c t (Function.update v t (v t + v c)) v := by
    refine Finset.sum_eq_single (Function.update v t (v t + v c))
      (fun w _ hw ↦ by simp [cnotMat, hw]) (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [hsingle]
  simp only [Matrix.conjTranspose_apply, cnotMat, Matrix.of_apply, ↓reduceIte, mul_one]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : Function.update v t (v t + v c) ≠ Function.update u t (u t + u c) :=
      fun h ↦ huv (hinv.injective h).symm
    simp [huv, hne]

/-! ### 5. Bloch-sphere measurement bases, coordinates, and projective contractions -/

/-- Orthonormal single-qubit measurement basis states `|+_{α, p}⟩` (`m = 0`) and `|-_{α, p}⟩`
(`m = 1`) in each Bloch plane `p ∈ {XY, XZ, YZ}` (`main.tex:192, 221, 273`). -/
def blochPlaneKet (p : MeasurementPlane) (α : ℝ) (m : ZMod 2) : ZMod 2 → ℂ :=
  match p with
  | .XY => fun b ↦
      ((Real.sqrt 2 : ℂ)⁻¹) *
        if b = 0 then 1
        else (-1 : ℂ) ^ m.val * Complex.exp ((α : ℂ) * Complex.I)
  | .XZ => fun b ↦
      if m = 0 then
        if b = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)
      else
        if b = 0 then -(Real.sin (α / 2) : ℂ) else (Real.cos (α / 2) : ℂ)
  | .YZ => fun b ↦
      if m = 0 then
        if b = 0 then (Real.cos (α / 2) : ℂ) else Complex.I * (Real.sin (α / 2) : ℂ)
      else
        if b = 0 then Complex.I * (Real.sin (α / 2) : ℂ) else (Real.cos (α / 2) : ℂ)

/-- Real Bloch `X`-coordinate `Re ⟨ψ | X | ψ⟩` of a single-qubit state `ψ`. -/
def blochCoordX (ψ : ZMod 2 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (singlePauliMat 1 0 *ᵥ ψ)).re

/-- Real Bloch `Y`-coordinate `Re ⟨ψ | Y | ψ⟩` of a single-qubit state `ψ`. -/
def blochCoordY (ψ : ZMod 2 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (pauliYMat *ᵥ ψ)).re

/-- Real Bloch `Z`-coordinate `Re ⟨ψ | Z | ψ⟩` of a single-qubit state `ψ`. -/
def blochCoordZ (ψ : ZMod 2 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (singlePauliMat 0 1 *ᵥ ψ)).re

/-- Every `YZ`-plane measurement basis state has zero Bloch `X`-coordinate (`main.tex:223`). -/
theorem blochCoordX_blochPlaneKet_yz (α : ℝ) (m : ZMod 2) :
    blochCoordX (blochPlaneKet .YZ α m) = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_cases m with rfl | rfl
  · have hval :
        star (blochPlaneKet .YZ α 0) ⬝ᵥ (singlePauliMat 1 0 *ᵥ blochPlaneKet .YZ α 0) = 0 := by
      simp only [blochPlaneKet, dotProduct, Matrix.mulVec, zmod2_sum, singlePauliMat_apply, h10,
        h01, zmod2_one_add_one, zero_add, zmod2_val_zero, pow_zero, ↓reduceIte,
        zero_mul, add_zero, one_mul, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, map_mul, Complex.conj_I]
      ring
    rw [blochCoordX, hval, Complex.zero_re]
  · have hval :
        star (blochPlaneKet .YZ α 1) ⬝ᵥ (singlePauliMat 1 0 *ᵥ blochPlaneKet .YZ α 1) = 0 := by
      simp only [blochPlaneKet, dotProduct, Matrix.mulVec, zmod2_sum, singlePauliMat_apply, h10,
        h01, zmod2_one_add_one, zero_add, zmod2_val_zero, pow_zero, ↓reduceIte,
        zero_mul, add_zero, one_mul, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, map_mul, Complex.conj_I]
      ring
    rw [blochCoordX, hval, Complex.zero_re]

/-- Every `XZ`-plane measurement basis state has zero Bloch `Y`-coordinate. -/
theorem blochCoordY_blochPlaneKet_xz (α : ℝ) (m : ZMod 2) :
    blochCoordY (blochPlaneKet .XZ α m) = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_cases m with rfl | rfl
  · have hval :
        star (blochPlaneKet .XZ α 0) ⬝ᵥ (pauliYMat *ᵥ blochPlaneKet .XZ α 0) = 0 := by
      simp only [pauliYMat, blochPlaneKet, dotProduct, Matrix.mulVec, zmod2_sum, Matrix.smul_apply,
        singlePauliMat_apply, h10, h01, zmod2_one_add_one, zero_add, mul_zero, mul_one,
        zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, ↓reduceIte, smul_eq_mul, mul_zero,
        zero_mul, add_zero, zero_add, mul_one, mul_neg_one, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal]
      ring
    rw [blochCoordY, hval, Complex.zero_re]
  · have hval :
        star (blochPlaneKet .XZ α 1) ⬝ᵥ (pauliYMat *ᵥ blochPlaneKet .XZ α 1) = 0 := by
      simp only [pauliYMat, blochPlaneKet, dotProduct, Matrix.mulVec, zmod2_sum, Matrix.smul_apply,
        singlePauliMat_apply, h10, h01, zmod2_one_add_one, zero_add, mul_zero, mul_one,
        zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, ↓reduceIte, smul_eq_mul, mul_zero,
        zero_mul, add_zero, zero_add, mul_one, mul_neg_one, Pi.star_apply, Complex.star_def,
        map_neg, Complex.conj_ofReal]
      ring
    rw [blochCoordY, hval, Complex.zero_re]

/-- Every `XY`-plane measurement basis state has zero Bloch `Z`-coordinate. -/
theorem blochCoordZ_blochPlaneKet_xy (α : ℝ) (m : ZMod 2) :
    blochCoordZ (blochPlaneKet .XY α m) = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hexp :
      star (Complex.exp ((α : ℂ) * Complex.I)) * Complex.exp ((α : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    have h0 : (α : ℂ) * -Complex.I + (α : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hpow : ((-1 : ℂ) ^ m.val) * ((-1 : ℂ) ^ m.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hval :
      star (blochPlaneKet .XY α m) ⬝ᵥ (singlePauliMat 0 1 *ᵥ blochPlaneKet .XY α m) = 0 := by
    simp only [blochPlaneKet, dotProduct, Matrix.mulVec, zmod2_sum, singlePauliMat_apply, add_zero,
      ↓reduceIte, h01, h10, mul_zero, zero_mul, zero_add, mul_one, zmod2_val_zero, zmod2_val_one,
      pow_zero, pow_one, Pi.star_apply, star_mul', star_inv_sqrt_two, star_one, star_pow,
      star_neg]
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * (1 * (Real.sqrt 2 : ℂ)⁻¹) +
          (Real.sqrt 2 : ℂ)⁻¹ * ((-1 : ℂ) ^ m.val * star (Complex.exp ((α : ℂ) * Complex.I))) *
            (-1 * ((Real.sqrt 2 : ℂ)⁻¹ * ((-1 : ℂ) ^ m.val * Complex.exp ((α : ℂ) * Complex.I))))
          = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ *
              (1 - (((-1 : ℂ) ^ m.val) * ((-1 : ℂ) ^ m.val)) *
                (star (Complex.exp ((α : ℂ) * Complex.I)) *
                  Complex.exp ((α : ℂ) * Complex.I))) := by ring
      _ = 0 := by rw [hpow, hexp]; ring
  rw [blochCoordZ, hval, Complex.zero_re]

/-- The `YZ`-plane ket `|+_{θ, YZ}⟩` has Bloch `Y`-coordinate `sin θ` and `Z`-coordinate `cos θ`. -/
theorem blochCoords_yz_pos (θ : ℝ) :
    blochCoordY (blochPlaneKet .YZ θ 0) = Real.sin θ ∧
      blochCoordZ (blochPlaneKet .YZ θ 0) = Real.cos θ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  constructor
  · have hval :
        star (blochPlaneKet .YZ θ 0) ⬝ᵥ (pauliYMat *ᵥ blochPlaneKet .YZ θ 0) =
          ((2 * Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) := by
      simp only [pauliYMat, blochPlaneKet, ↓reduceIte, dotProduct, Matrix.mulVec, zmod2_sum,
        Matrix.smul_apply, singlePauliMat_apply, h10, h01, zmod2_one_add_one, zero_add, mul_zero,
        mul_one, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, smul_eq_mul, mul_neg_one,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal, map_mul,
        Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination -(Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) * Complex.I_sq * 2
    rw [blochCoordY, hval, Complex.ofReal_re]
    simpa [mul_div_cancel₀ θ (two_ne_zero : (2 : ℝ) ≠ 0)] using (Real.sin_two_mul (θ / 2)).symm
  · have hval :
        star (blochPlaneKet .YZ θ 0) ⬝ᵥ (singlePauliMat 0 1 *ᵥ blochPlaneKet .YZ θ 0) =
          ((Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
      simp only [blochPlaneKet, ↓reduceIte, dotProduct, Matrix.mulVec, zmod2_sum,
        singlePauliMat_apply, add_zero, h10, h01, mul_zero, mul_one, zmod2_val_zero,
        zmod2_val_one, pow_zero, pow_one, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.ofReal_sub, Complex.ofReal_pow]
      linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
    rw [blochCoordZ, hval, Complex.ofReal_re]
    simpa [mul_div_cancel₀ θ (two_ne_zero : (2 : ℝ) ≠ 0)] using (Real.cos_two_mul' (θ / 2)).symm

/-- Exact link to Eq. (8) (`main.tex:221`): `⟨0| R_X(θ) = ⟨+_{θ, YZ}|`. -/
theorem braZero_rotX_eq_yzPlaneBra (θ : ℝ) :
    star ketZero ᵥ* rotXMat θ = star (blochPlaneKet .YZ θ 0) := by
  ext b
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [Matrix.vecMul, dotProduct, zmod2_sum]
  rcases zmod2_cases b with rfl | rfl <;>
    simp [ketZero, rotXMat, blochPlaneKet, singlePauliMat_apply, h01, h10, zmod2_one_add_one,
      Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Exact link for the negative outcome: `⟨1| R_X(θ) = ⟨-_{θ, YZ}|`. -/
theorem braOne_rotX_eq_yzPlaneBra (θ : ℝ) :
    star ketOne ᵥ* rotXMat θ = star (blochPlaneKet .YZ θ 1) := by
  ext b
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [Matrix.vecMul, dotProduct, zmod2_sum]
  rcases zmod2_cases b with rfl | rfl <;>
    simp [ketOne, rotXMat, blochPlaneKet, singlePauliMat_apply, h01, h10, zmod2_one_add_one,
      Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Exact single-qubit Eq. (8) (`main.tex:221`): `⟨+| R_Z(θ) H = ⟨+_{θ, YZ}|`. -/
theorem braPlus_rotZ_hadamard_eq_yzPlaneBra (θ : ℝ) :
    star ketPlus ᵥ* (rotZMat θ * hadamardMat) = star (blochPlaneKet .YZ θ 0) := by
  rw [braPlus_rotZ_hadamard_eq_braZero_rotX, braZero_rotX_eq_yzPlaneBra]

/-- Single-qubit Pauli flipping between positive and negative measurement outcomes in plane `p`
(`main.tex:273`): `Z` for `XY`, `X Z` for `XZ`, and `X` for `YZ`. -/
def planeFlipPauli {V : Type*} [DecidableEq V] (p : MeasurementPlane) (v : V) : PauliOp V :=
  match p with
  | .XY => PauliOp.pauliZ (Pi.single v 1)
  | .XZ => PauliOp.mk 0 (Pi.single v 1) (Pi.single v 1)
  | .YZ => PauliOp.pauliX (Pi.single v 1)

/-- Explicit value of `planeFlipPauli .XY v`. -/
@[simp]
theorem planeFlipPauli_xy {V : Type*} [DecidableEq V] (v : V) :
    planeFlipPauli .XY v = PauliOp.pauliZ (Pi.single v 1) := by
  rfl

/-- Explicit value of `planeFlipPauli .XZ v`. -/
@[simp]
theorem planeFlipPauli_xz {V : Type*} [DecidableEq V] (v : V) :
    planeFlipPauli .XZ v = PauliOp.mk 0 (Pi.single v 1) (Pi.single v 1) := by
  rfl

/-- Explicit value of `planeFlipPauli .YZ v`. -/
@[simp]
theorem planeFlipPauli_yz {V : Type*} [DecidableEq V] (v : V) :
    planeFlipPauli .YZ v = PauliOp.pauliX (Pi.single v 1) := by
  rfl

/-- Sign factor relating `⟨-_{α, p}|` to `⟨+_{α, p}| F_p` (`1` for `XY`/`YZ`, `-1` for `XZ`). -/
def planeFlipSign (p : MeasurementPlane) : ℂ :=
  match p with
  | .XY => 1
  | .XZ => -1
  | .YZ => 1

/-- Explicit evaluation of `planeFlipSign` on each plane. -/
@[simp]
theorem planeFlipSign_xy : planeFlipSign .XY = 1 := by rfl

/-- Explicit evaluation of `planeFlipSign` on `XZ`. -/
@[simp]
theorem planeFlipSign_xz : planeFlipSign .XZ = -1 := by rfl

/-- Explicit evaluation of `planeFlipSign` on `YZ`. -/
@[simp]
theorem planeFlipSign_yz : planeFlipSign .YZ = 1 := by rfl

/-- Explicit evaluation of `blochPlaneKet` on `XY`. -/
theorem blochPlaneKet_xy (α : ℝ) (m b : ZMod 2) :
    blochPlaneKet .XY α m b =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        if b = 0 then 1
        else (-1 : ℂ) ^ m.val * Complex.exp ((α : ℂ) * Complex.I) := by
  rfl

/-- Explicit evaluation of `blochPlaneKet` on `XZ`. -/
theorem blochPlaneKet_xz (α : ℝ) (m b : ZMod 2) :
    blochPlaneKet .XZ α m b =
      if m = 0 then
        if b = 0 then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)
      else
        if b = 0 then -(Real.sin (α / 2) : ℂ) else (Real.cos (α / 2) : ℂ) := by
  rfl

/-- Explicit evaluation of `blochPlaneKet` on `YZ`. -/
theorem blochPlaneKet_yz (α : ℝ) (m b : ZMod 2) :
    blochPlaneKet .YZ α m b =
      if m = 0 then
        if b = 0 then (Real.cos (α / 2) : ℂ) else Complex.I * (Real.sin (α / 2) : ℂ)
      else
        if b = 0 then Complex.I * (Real.sin (α / 2) : ℂ) else (Real.cos (α / 2) : ℂ) := by
  rfl

/-- Single-qubit Pauli-conjugation relation `⟨-_{α, p}| = c_p · ⟨+_{α, p}| F_p` for all three
measurement planes (`main.tex:273`). -/
theorem bra_blochPlaneKet_one_eq (p : MeasurementPlane) (α : ℝ) :
    star (blochPlaneKet p α 1) =
      planeFlipSign p •
        (star (blochPlaneKet p α 0) ᵥ*
          match p with
          | .XY => singlePauliMat 0 1
          | .XZ => singlePauliMat 1 1
          | .YZ => singlePauliMat 1 0) := by
  ext b
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  cases p
  · rcases zmod2_cases b with rfl | rfl <;>
      simp [blochPlaneKet, planeFlipSign, Matrix.vecMul, dotProduct,
        singlePauliMat_apply, h10, zmod2_val_one]
  · rcases zmod2_cases b with rfl | rfl <;>
      simp [blochPlaneKet, planeFlipSign, Matrix.vecMul, dotProduct,
        singlePauliMat_apply, h10, zmod2_one_add_one, zmod2_val_one,
        Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · rcases zmod2_cases b with rfl | rfl <;>
      simp [blochPlaneKet, planeFlipSign, Matrix.vecMul, dotProduct,
        singlePauliMat_apply, h10, zmod2_one_add_one,
        Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Extend an assignment on `{w // w ≠ v}` by setting coordinate `v` to `b`. -/
def extendSingle {V : Type*} [DecidableEq V] (v : V) (y : {w : V // w ≠ v} → ZMod 2)
    (b : ZMod 2) : V → ZMod 2 :=
  fun w ↦ if h : w = v then b else y ⟨w, h⟩

/-- Evaluating `extendSingle` at `v` yields `b`. -/
@[simp]
theorem extendSingle_self {V : Type*} [DecidableEq V] (v : V) (y : {w : V // w ≠ v} → ZMod 2)
    (b : ZMod 2) : extendSingle v y b v = b := by
  simp [extendSingle]

/-- Evaluating `extendSingle` at `w ≠ v` yields `y ⟨w, h⟩`. -/
@[simp]
theorem extendSingle_of_ne {V : Type*} [DecidableEq V] (v : V) (y : {w : V // w ≠ v} → ZMod 2)
    (b : ZMod 2) {w : V} (hw : w ≠ v) : extendSingle v y b w = y ⟨w, hw⟩ := by
  simp [extendSingle, hw]

/-- Projective contraction of a single qubit `v` against a bra `bra : ZMod 2 → ℂ`. -/
def projectSingle {V : Type*} [DecidableEq V] (v : V) (bra : ZMod 2 → ℂ) :
    QubitHilbert V →ₗ[ℂ] QubitHilbert {w : V // w ≠ v} where
  toFun ψ := WithLp.toLp 2 fun y ↦ ∑ b : ZMod 2, bra b * ψ.ofLp (extendSingle v y b)
  map_add' ψ φ := by
    ext y
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c ψ := by
    ext y
    simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate evaluation of `projectSingle`. -/
theorem projectSingle_apply {V : Type*} [DecidableEq V] (v : V) (bra : ZMod 2 → ℂ)
    (ψ : QubitHilbert V) (y : {w : V // w ≠ v} → ZMod 2) :
    (projectSingle v bra ψ).ofLp y = ∑ b : ZMod 2, bra b * ψ.ofLp (extendSingle v y b) := by
  rfl

/-- Combine assignments on `I` and `Iᶜ` into an assignment on `V`. -/
def joinAssign {V : Type*} [DecidableEq V] (I : Finset V) (x : {v : V // v ∈ I} → ZMod 2)
    (y : {v : V // v ∉ I} → ZMod 2) : V → ZMod 2 :=
  fun v ↦ if h : v ∈ I then x ⟨v, h⟩ else y ⟨v, h⟩

/-- Evaluating `joinAssign` on `v ∈ I`. -/
@[simp]
theorem joinAssign_of_mem {V : Type*} [DecidableEq V] (I : Finset V)
    (x : {v : V // v ∈ I} → ZMod 2) (y : {v : V // v ∉ I} → ZMod 2) {v : V} (hv : v ∈ I) :
    joinAssign I x y v = x ⟨v, hv⟩ := by
  simp [joinAssign, hv]

/-- Evaluating `joinAssign` on `v ∉ I`. -/
@[simp]
theorem joinAssign_of_notMem {V : Type*} [DecidableEq V] (I : Finset V)
    (x : {v : V // v ∈ I} → ZMod 2) (y : {v : V // v ∉ I} → ZMod 2) {v : V} (hv : v ∉ I) :
    joinAssign I x y v = y ⟨v, hv⟩ := by
  simp [joinAssign, hv]

/-- Bijection splitting `V → ZMod 2` into `({v // v ∈ I} → ZMod 2) × ({v // v ∉ I} → ZMod 2)`. -/
def splitAssignEquiv {V : Type*} [DecidableEq V] (I : Finset V) :
    (V → ZMod 2) ≃ ({v : V // v ∈ I} → ZMod 2) × ({v : V // v ∉ I} → ZMod 2) where
  toFun z := (fun i ↦ z i.1, fun p ↦ z p.1)
  invFun xy := joinAssign I xy.1 xy.2
  left_inv z := by
    ext v
    by_cases hv : v ∈ I <;> simp [joinAssign, hv]
  right_inv xy := by
    ext i
    · simp [joinAssign, i.2]
    · simp [joinAssign, i.2]

/-- Forward action of `splitAssignEquiv I`. -/
@[simp]
theorem splitAssignEquiv_apply {V : Type*} [DecidableEq V] (I : Finset V) (z : V → ZMod 2) :
    splitAssignEquiv I z = (fun i ↦ z i.1, fun p ↦ z p.1) := by
  rfl

/-- Inverse action of `splitAssignEquiv I`. -/
@[simp]
theorem splitAssignEquiv_symm_apply {V : Type*} [DecidableEq V] (I : Finset V)
    (xy : ({v : V // v ∈ I} → ZMod 2) × ({v : V // v ∉ I} → ZMod 2)) :
    (splitAssignEquiv I).symm xy = joinAssign I xy.1 xy.2 := by
  rfl

/-- Reassembling a split assignment recovers the original assignment. -/
@[simp]
theorem joinAssign_split {V : Type*} [DecidableEq V] (I : Finset V) (z : V → ZMod 2) :
    joinAssign I (fun i ↦ z i.1) (fun p ↦ z p.1) = z :=
  (splitAssignEquiv I).left_inv z

/-- Projective contraction of all qubits outside `I` against local bras
`bras : {v // v ∉ I} → (ZMod 2 → ℂ)`. -/
def projectCompl {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (bras : {v : V // v ∉ I} → ZMod 2 → ℂ) :
    QubitHilbert V →ₗ[ℂ] QubitHilbert {v : V // v ∈ I} where
  toFun ψ := WithLp.toLp 2 fun x ↦
    ∑ y : {v : V // v ∉ I} → ZMod 2, (∏ p, bras p (y p)) * ψ.ofLp (joinAssign I x y)
  map_add' ψ φ := by
    ext x
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c ψ := by
    ext x
    simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate evaluation of `projectCompl`. -/
theorem projectCompl_apply {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (bras : {v : V // v ∉ I} → ZMod 2 → ℂ) (ψ : QubitHilbert V)
    (x : {v : V // v ∈ I} → ZMod 2) :
    (projectCompl I bras ψ).ofLp x =
      ∑ y : {v : V // v ∉ I} → ZMod 2, (∏ p, bras p (y p)) * ψ.ofLp (joinAssign I x y) := by
  rfl

/-- Composing `projectCompl I bras` with a local product unitary `localProductMat U` acting as the
identity on `I` transforms each bra `bras p` to `bras p ᵥ* U p`. -/
theorem projectCompl_comp_localProductMat {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (bras : {v : V // v ∉ I} → ZMod 2 → ℂ) (U : V → Matrix (ZMod 2) (ZMod 2) ℂ)
    (hI : ∀ v ∈ I, U v = 1) (ψ : QubitHilbert V) :
    projectCompl I bras (Matrix.toEuclideanLin (localProductMat U) ψ) =
      projectCompl I (fun p ↦ bras p ᵥ* U p.1) ψ := by
  ext x
  simp only [projectCompl_apply, toEuclideanLin_apply, localProductMat_apply]
  trans ∑ y : {v : V // v ∉ I} → ZMod 2,
      ∑ z : {v : V // v ∉ I} → ZMod 2,
        (∏ p, bras p (y p) * U p.1 (y p) (z p)) * ψ.ofLp (joinAssign I x z)
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    have hsplit :
        (∑ v : V → ZMod 2, (∏ p, bras p (y p)) * ((∏ q, U q (joinAssign I x y q) (v q)) *
          ψ.ofLp v)) =
        ∑ xy : ({v : V // v ∈ I} → ZMod 2) × ({v : V // v ∉ I} → ZMod 2),
          (∏ p, bras p (y p)) *
            ((∏ q, U q (joinAssign I x y q) (joinAssign I xy.1 xy.2 q)) *
              ψ.ofLp (joinAssign I xy.1 xy.2)) :=
      Fintype.sum_equiv (splitAssignEquiv I) _ _ fun v ↦ by
        have hv : joinAssign I (fun i ↦ v i.1) (fun p ↦ v p.1) = v :=
          (splitAssignEquiv I).left_inv v
        simp [splitAssignEquiv, hv]
    rw [hsplit, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hprod :
          (∏ q : V, U q (joinAssign I x y q) (joinAssign I x z q)) =
            ∏ p : {v : V // v ∉ I}, U p.1 (y p) (z p) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun q ↦ q ∈ I)]
        rw [Finset.prod_eq_one (fun q _ ↦ by simp [q.2, hI q.1 q.2]), one_mul]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        simp [p.2]
      rw [hprod, ← mul_assoc, ← Finset.prod_mul_distrib]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx'
      have hzero : (∏ q : V, U q (joinAssign I x y q) (joinAssign I x' z q)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀.1) ?_
        rw [joinAssign_of_mem I x y i₀.2, joinAssign_of_mem I x' z i₀.2, hI i₀.1 i₀.2,
          Matrix.one_apply_ne (Ne.symm hi₀)]
      rw [hzero, zero_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    exact (Fintype.prod_sum (fun (p : {v : V // v ∉ I}) (b : ZMod 2) ↦
      bras p b * U p.1 b (z p))).symm

/-! ### 6. Stabilizer-code scalar-action characterization -/

/-- Two multi-qubit Pauli operators either commute or anticommute (`P * Q = ± Q * P`), determined
by their binary symplectic inner product. -/
theorem pauliOp_mul_comm_or_anticomm {ι : Type*} [Fintype ι] (P Q : PauliOp ι) :
    (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 ∧ P * Q = Q * P) ∨
      (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 ∧
        P * Q = PauliOp.negOne * (Q * P)) := by
  rcases zmod2_cases (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec) with h0 | h1
  · exact Or.inl ⟨h0, (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h0⟩
  · refine Or.inr ⟨h1, ?_⟩
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.xVec_mul,
        PauliOp.zVec_negOne, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
        Nat.cast_zero, mul_zero, add_zero]
      have hsum :
          (∑ i : ι, P.zVec i * Q.xVec i) + (∑ i : ι, Q.zVec i * P.xVec i) = 1 := by
        rw [← Finset.sum_add_distrib]
        rw [PauliOp.symplecticInner_def] at h1
        simpa [PauliOp.symplecticVec_apply, add_comm, mul_comm] using h1
      have hdiff : ∀ a b : ZMod 2, a + b = 1 →
          2 * (a.val : ZMod 4) = 2 + 2 * (b.val : ZMod 4) := by decide
      have h := hdiff _ _ hsum
      linear_combination h
    · simp [add_comm]
    · simp [add_comm]

/-- A multi-qubit Pauli operator that acts as a nonzero scalar on every vector in a stabilizer code
subspace `C.codeSubspace` must have its symplectic vector in `C.symplecticSubspace`. -/
theorem symplecticVec_mem_of_acts_as_scalar_on_codeSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : StabilizerCode ι) (P : PauliOp ι) {c : ℂ} (hc : c ≠ 0)
    (hact : ∀ ψ ∈ C.codeSubspace, P.toLin ψ = c • ψ) :
    P.symplecticVec ∈ C.symplecticSubspace := by
  have hdim_pos : 0 < Module.finrank ℂ C.codeSubspace := by
    rw [C.finrank_codeSubspace]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
  have hnt : Nontrivial C.codeSubspace := Module.nontrivial_of_finrank_pos hdim_pos
  obtain ⟨⟨ψ₀, hψ₀_mem⟩, hψ₀_ne⟩ := exists_ne (0 : C.codeSubspace)
  have hψ₀_ne0 : ψ₀ ≠ 0 := fun h ↦ hψ₀_ne (Subtype.ext h)
  have hP_cent : P ∈ C.centralizer := by
    rw [StabilizerCode.centralizer_def, Subgroup.mem_centralizer_iff]
    intro S hS
    rcases pauliOp_mul_comm_or_anticomm S P with ⟨_, hcomm⟩ | ⟨_, hanti⟩
    · exact hcomm
    · exfalso
      have h1 : (S * P).toLin ψ₀ = c • ψ₀ := by
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, hact ψ₀ hψ₀_mem, map_smul,
          (StabilizerCode.mem_codeSubspace_iff.mp hψ₀_mem) S hS]
      have h2 : (PauliOp.negOne * (P * S)).toLin ψ₀ = -(c • ψ₀) := by
        rw [PauliOp.toLin_mul, PauliOp.toLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
          (StabilizerCode.mem_codeSubspace_iff.mp hψ₀_mem) S hS, hact ψ₀ hψ₀_mem,
          PauliOp.toLin_def, PauliOp.toMatrix_negOne]
        ext u
        simp
      rw [hanti] at h1
      have h3 : (2 * c) • ψ₀ = 0 := by
        have h4 : c • ψ₀ + c • ψ₀ = 0 := by
          calc
            c • ψ₀ + c • ψ₀ = c • ψ₀ + -(c • ψ₀) := by rw [← h2, h1]
            _ = 0 := add_neg_cancel _
        rw [← add_smul] at h4
        simpa [two_mul] using h4
      rcases smul_eq_zero.mp h3 with h2c | h0
      · exact hc (mul_eq_zero.mp h2c |>.resolve_left two_ne_zero)
      · exact hψ₀_ne0 h0
  by_contra hnot
  let W := C.symplecticSubspace
  let Wperp := PauliOp.symplecticBilin.orthogonal W
  let Wperp2 := PauliOp.symplecticBilin.orthogonal Wperp
  have hW_le : W ≤ Wperp2 := by
    intro v hv w hw
    exact PauliOp.isRefl_symplecticBilin v w (hw v hv)
  have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]; omega
  have hle_W : Module.finrank (ZMod 2) W ≤ 2 * Fintype.card ι := by
    rw [← hV]; exact Submodule.finrank_le W
  have hrk_eq : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) Wperp2 := by
    have h1 : Module.finrank (ZMod 2) Wperp =
        2 * Fintype.card ι - Module.finrank (ZMod 2) W := by
      rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin, hV]
    have h2 : Module.finrank (ZMod 2) Wperp2 =
        2 * Fintype.card ι - Module.finrank (ZMod 2) Wperp := by
      rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin, hV]
    omega
  have hW_eq : W = Wperp2 := Submodule.eq_of_le_of_finrank_eq hW_le hrk_eq
  have hnot2 : P.symplecticVec ∉ Wperp2 := hW_eq ▸ hnot
  have hex : ∃ w ∈ Wperp, PauliOp.symplecticInner w P.symplecticVec ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot2 fun w hw ↦ by
      rw [PauliOp.symplecticBilin_apply]
      exact hall w hw
  obtain ⟨w, hw_mem, hw_ne⟩ := hex
  let L : PauliOp ι := ⟨0, fun q ↦ (w q).1, fun q ↦ (w q).2⟩
  have hL_symp : L.symplecticVec = w := by
    ext q <;> simp [PauliOp.symplecticVec_apply, L]
  have hL_cent : L ∈ C.centralizer :=
    C.mem_centralizer_iff_mem_orthogonal.mpr (hL_symp ▸ hw_mem)
  have hLψ₀_mem : L.toLin ψ₀ ∈ C.codeSubspace := by
    rw [StabilizerCode.mem_codeSubspace_iff]
    intro S hS
    rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul]
    have hcomm : S * L = L * S := by
      rw [StabilizerCode.centralizer_def, Subgroup.mem_centralizer_iff] at hL_cent
      exact hL_cent S hS
    rw [hcomm, PauliOp.toLin_mul, LinearMap.comp_apply,
      (StabilizerCode.mem_codeSubspace_iff.mp hψ₀_mem) S hS]
  have hLψ₀_ne0 : L.toLin ψ₀ ≠ 0 := by
    intro h0
    have hinv : (L⁻¹ * L).toLin ψ₀ = ψ₀ := by simp
    rw [PauliOp.toLin_mul, LinearMap.comp_apply, h0, map_zero] at hinv
    exact hψ₀_ne0 hinv.symm
  have hinner_ne : PauliOp.symplecticInner P.symplecticVec L.symplecticVec ≠ 0 := by
    rw [PauliOp.symplecticInner_comm, hL_symp]; exact hw_ne
  rcases pauliOp_mul_comm_or_anticomm P L with ⟨h0, _⟩ | ⟨_, hanti⟩
  · exact hinner_ne h0
  · have h1 : (P * L).toLin ψ₀ = c • (L.toLin ψ₀) := by
      rw [PauliOp.toLin_mul, LinearMap.comp_apply, hact (L.toLin ψ₀) hLψ₀_mem]
    have h2 : (PauliOp.negOne * (L * P)).toLin ψ₀ = -(c • (L.toLin ψ₀)) := by
      rw [PauliOp.toLin_mul, PauliOp.toLin_mul, LinearMap.comp_apply, LinearMap.comp_apply,
        hact ψ₀ hψ₀_mem, map_smul, PauliOp.toLin_def, PauliOp.toMatrix_negOne]
      ext u
      simp
    rw [hanti] at h1
    have h3 : (2 * c) • (L.toLin ψ₀) = 0 := by
      have h4 : c • (L.toLin ψ₀) + c • (L.toLin ψ₀) = 0 := by
        calc
          c • (L.toLin ψ₀) + c • (L.toLin ψ₀) = c • (L.toLin ψ₀) + -(c • (L.toLin ψ₀)) := by
            rw [← h2, h1]
          _ = 0 := add_neg_cancel _
      rw [← add_smul] at h4
      simpa [two_mul] using h4
    rcases smul_eq_zero.mp h3 with h2c | h0
    · exact hc (mul_eq_zero.mp h2c |>.resolve_left two_ne_zero)
    · exact hLψ₀_ne0 h0

end Papers.arxiv_2401_10079
