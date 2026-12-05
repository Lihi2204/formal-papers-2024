module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Mo, Lei Zhang, Yu-Ao Chen, Yingjian
   Liu, Tengxiang Lin, Xin Wang, "Parameterized quantum comb and simpler circuits for reversing
   unknown qubit-unitary operations", arXiv:2403.03761 (v2), https://arxiv.org/abs/2403.03761,
   DOI: https://doi.org/10.1038/s41534-025-00979-1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.SequentialComb
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Pauli Algebra, `SU(2)` Decomposition, and 4-Qubit Unitary Inversion Circuits

This module formalizes the single-qubit Pauli algebra, the `SU(2)` Pauli decomposition and
conjugation identities (Eq. (S2) and the Appendix B commutator display at `main.tex:713-715`),
and the 3-qubit and 4-qubit gate library for the unitary inversion circuits `C_IV` (Fig. 2) and
`C_V` (Fig. S2) under standard Lean axioms:

1. **Vectors and tensor kets**: `kronVec`, `ket0`, `ket1`, `ketPlus`, `ket00`, `ket01`, `ket10`,
   `ket11`, `ket0Perp`, and `ket000`, with linearity, Kronecker action, and unit-norm proofs.
2. **Pauli matrices, Hadamard, and `SU(2)` identities**: `pauliX`, `pauliY`, `pauliZ`,
   `hadamardH`, `su2ScalarPart`, `su2PauliVec`, `su2_eq_pauli_decomp`,
   `su2_sq_add_dot_eq_one`, `su2_angle_pauli_decomp`, `two_inv_eq_pauli_conj` (Eq. (S2)),
   `su2_conj_inv_add_eq`, `unitary_eq_phase_mul_su2`, and `inv_mul_pauli{X,Y,Z}_sub`
   (corrected commutator identity at `main.tex:713-715` with the imaginary factor restored).
3. **3-qubit and 4-qubit gate library and sequential comb realizations**: `ctrl0NegZ`, `gateO`,
   `concreteGateF`, `antiToffoli1`, `ctrl1F`, `gateG`, `ctrl34X`, `ctrl24Y`, `ctrl34Y`,
   `ctrl24X`, `gateQU`, `gateC0NegZ4`, `gateH23`, `gateX1`, `gateG4`, circuits `circuitC4Of` /
   `circuitC4` and `circuitC5Of` / `circuitC5`, and their `QuantumInformation.SequentialComb`
   realizations `combC4Of` / `combC4` and `combC5Of` / `combC5`.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_03761

/-! ### 1. Vectors and Tensor Kets -/

section Vectors

/-- Tensor product of two complex column vectors `u : α → ℂ` and `v : β → ℂ`. -/
def kronVec {α β : Type*} (u : α → ℂ) (v : β → ℂ) : (α × β) → ℂ := fun p ↦ u p.1 * v p.2

theorem kronVec_def {α β : Type*} (u : α → ℂ) (v : β → ℂ) :
    kronVec u v = fun p ↦ u p.1 * v p.2 := (rfl)

@[simp] theorem kronVec_apply {α β : Type*} (u : α → ℂ) (v : β → ℂ) (p : α × β) :
    kronVec u v p = u p.1 * v p.2 := (rfl)

theorem kronVec_add_left {α β : Type*} (u₁ u₂ : α → ℂ) (v : β → ℂ) :
    kronVec (u₁ + u₂) v = kronVec u₁ v + kronVec u₂ v := by ext p; simp [add_mul]
theorem kronVec_add_right {α β : Type*} (u : α → ℂ) (v₁ v₂ : β → ℂ) :
    kronVec u (v₁ + v₂) = kronVec u v₁ + kronVec u v₂ := by ext p; simp [mul_add]
theorem kronVec_sub_left {α β : Type*} (u₁ u₂ : α → ℂ) (v : β → ℂ) :
    kronVec (u₁ - u₂) v = kronVec u₁ v - kronVec u₂ v := by ext p; simp [sub_mul]
theorem kronVec_sub_right {α β : Type*} (u : α → ℂ) (v₁ v₂ : β → ℂ) :
    kronVec u (v₁ - v₂) = kronVec u v₁ - kronVec u v₂ := by ext p; simp [mul_sub]
theorem kronVec_smul_left {α β : Type*} (c : ℂ) (u : α → ℂ) (v : β → ℂ) :
    kronVec (c • u) v = c • kronVec u v := by ext p; simp [mul_assoc]
theorem kronVec_smul_right {α β : Type*} (c : ℂ) (u : α → ℂ) (v : β → ℂ) :
    kronVec u (c • v) = c • kronVec u v := by ext p; simp [mul_left_comm]
theorem kronVec_neg_left {α β : Type*} (u : α → ℂ) (v : β → ℂ) :
    kronVec (-u) v = -kronVec u v := by ext p; simp
theorem kronVec_neg_right {α β : Type*} (u : α → ℂ) (v : β → ℂ) :
    kronVec u (-v) = -kronVec u v := by ext p; simp
@[simp] theorem kronVec_zero_left {α β : Type*} (v : β → ℂ) :
    kronVec (0 : α → ℂ) v = 0 := by ext p; simp
@[simp] theorem kronVec_zero_right {α β : Type*} (u : α → ℂ) :
    kronVec u (0 : β → ℂ) = 0 := by ext p; simp

/-- Action of `A ⊗ₖ B` on `kronVec u v`. -/
theorem kronecker_mulVec_kronVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (u : α → ℂ) (v : β → ℂ) :
    ((A : Matrix α α ℂ) ⊗ₖ (B : Matrix β β ℂ)) *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, kronVec_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Squared norm of `kronVec u v` factors as the product of the squared norms of `u` and `v`. -/
theorem sum_mul_star_kronVec {α β : Type*} [Fintype α] [Fintype β] (u : α → ℂ) (v : β → ℂ) :
    (∑ p : α × β, kronVec u v p * star (kronVec u v p)) =
      (∑ i : α, u i * star (u i)) * (∑ j : β, v j * star (v j)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [kronVec_apply, star_mul']; ring

/-- Computational basis vector `|0⟩` in `ℂ²`. -/
def ket0 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
theorem ket0_def : ket0 = fun i ↦ if i = 0 then 1 else 0 := (rfl)
@[simp] theorem ket0_apply (i : Fin 2) : ket0 i = if i = 0 then 1 else 0 := (rfl)

/-- Computational basis vector `|1⟩` in `ℂ²`. -/
def ket1 : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
theorem ket1_def : ket1 = fun i ↦ if i = 1 then 1 else 0 := (rfl)
@[simp] theorem ket1_apply (i : Fin 2) : ket1 i = if i = 1 then 1 else 0 := (rfl)

/-- Hadamard basis vector `|+⟩ = (|0⟩ + |1⟩) / √2` in `ℂ²`. -/
def ketPlus : Fin 2 → ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • (ket0 + ket1)
theorem ketPlus_def : ketPlus = ((Real.sqrt 2 : ℂ)⁻¹) • (ket0 + ket1) := (rfl)
@[simp] theorem ketPlus_apply (i : Fin 2) : ketPlus i = (Real.sqrt 2 : ℂ)⁻¹ := by
  fin_cases i <;> simp [ketPlus_def]

/-- Two-qubit computational basis ket `|00⟩`. -/
def ket00 : (Fin 2 × Fin 2) → ℂ := kronVec ket0 ket0
theorem ket00_def : ket00 = kronVec ket0 ket0 := (rfl)
@[simp] theorem ket00_apply (p : Fin 2 × Fin 2) : ket00 p = if p = (0, 0) then 1 else 0 := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [ket00_def]

/-- Two-qubit computational basis ket `|01⟩`. -/
def ket01 : (Fin 2 × Fin 2) → ℂ := kronVec ket0 ket1
theorem ket01_def : ket01 = kronVec ket0 ket1 := (rfl)
@[simp] theorem ket01_apply (p : Fin 2 × Fin 2) : ket01 p = if p = (0, 1) then 1 else 0 := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [ket01_def]

/-- Two-qubit computational basis ket `|10⟩`. -/
def ket10 : (Fin 2 × Fin 2) → ℂ := kronVec ket1 ket0
theorem ket10_def : ket10 = kronVec ket1 ket0 := (rfl)
@[simp] theorem ket10_apply (p : Fin 2 × Fin 2) : ket10 p = if p = (1, 0) then 1 else 0 := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [ket10_def]

/-- Two-qubit computational basis ket `|11⟩`. -/
def ket11 : (Fin 2 × Fin 2) → ℂ := kronVec ket1 ket1
theorem ket11_def : ket11 = kronVec ket1 ket1 := (rfl)
@[simp] theorem ket11_apply (p : Fin 2 × Fin 2) : ket11 p = if p = (1, 1) then 1 else 0 := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [ket11_def]

/-- Uniform superposition `|0^⊥⟩ = (|01⟩ + |10⟩ + |11⟩) / √3` orthogonal to `|00⟩`. -/
def ket0Perp : (Fin 2 × Fin 2) → ℂ := ((Real.sqrt 3 : ℂ)⁻¹) • (ket01 + ket10 + ket11)
theorem ket0Perp_def : ket0Perp = ((Real.sqrt 3 : ℂ)⁻¹) • (ket01 + ket10 + ket11) := (rfl)
@[simp] theorem ket0Perp_apply (p : Fin 2 × Fin 2) :
    ket0Perp p = if p = (0, 0) then 0 else (Real.sqrt 3 : ℂ)⁻¹ := by
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [ket0Perp_def]

/-- Three-qubit initial ancilla ket `|000⟩`. -/
def ket000 : (Fin 2 × (Fin 2 × Fin 2)) → ℂ := kronVec ket0 ket00
theorem ket000_def : ket000 = kronVec ket0 ket00 := (rfl)
@[simp] theorem ket000_apply (p : Fin 2 × (Fin 2 × Fin 2)) :
    ket000 p = if p = (0, (0, 0)) then 1 else 0 := by
  rcases p with ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [ket000_def]

private lemma inv_sqrt_sq_real (r : ℝ) (hr : 0 ≤ r) :
    ((Real.sqrt r : ℂ)⁻¹) * ((Real.sqrt r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  rw [← mul_inv, hsq]

private lemma inv_sqrt_mul_star_real (r : ℝ) (hr : 0 ≤ r) :
    ((Real.sqrt r : ℂ)⁻¹) * star ((Real.sqrt r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by
  have hstar : star ((Real.sqrt r : ℂ)⁻¹) = (Real.sqrt r : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [hstar, inv_sqrt_sq_real r hr]

theorem ket0_norm : ∑ i : Fin 2, ket0 i * star (ket0 i) = 1 := by simp
theorem ket1_norm : ∑ i : Fin 2, ket1 i * star (ket1 i) = 1 := by simp
theorem ketPlus_norm : ∑ i : Fin 2, ketPlus i * star (ketPlus i) = 1 := by
  simp only [Fin.sum_univ_two, ketPlus_apply]
  rw [inv_sqrt_mul_star_real 2 (by norm_num)]; norm_num
theorem ket00_norm : ∑ p : Fin 2 × Fin 2, ket00 p * star (ket00 p) = 1 := by
  rw [ket00_def, sum_mul_star_kronVec, ket0_norm, mul_one]
theorem ket01_norm : ∑ p : Fin 2 × Fin 2, ket01 p * star (ket01 p) = 1 := by
  rw [ket01_def, sum_mul_star_kronVec, ket0_norm, ket1_norm, mul_one]
theorem ket10_norm : ∑ p : Fin 2 × Fin 2, ket10 p * star (ket10 p) = 1 := by
  rw [ket10_def, sum_mul_star_kronVec, ket1_norm, ket0_norm, mul_one]
theorem ket11_norm : ∑ p : Fin 2 × Fin 2, ket11 p * star (ket11 p) = 1 := by
  rw [ket11_def, sum_mul_star_kronVec, ket1_norm, mul_one]
theorem ket0Perp_norm : ∑ p : Fin 2 × Fin 2, ket0Perp p * star (ket0Perp p) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ket0Perp_apply, Prod.mk.injEq, Fin.isValue, and_self, ↓reduceIte,
    zero_mul, zero_add, one_ne_zero, and_false, false_and]
  rw [inv_sqrt_mul_star_real 3 (by norm_num)]; norm_num
theorem ket000_norm : ∑ p : Fin 2 × (Fin 2 × Fin 2), ket000 p * star (ket000 p) = 1 := by
  rw [ket000_def, sum_mul_star_kronVec, ket0_norm, ket00_norm, mul_one]

end Vectors

/-! ### 2. Pauli Matrices, Hadamard, `SU(2)` Decomposition, and Algebraic Identities -/

section PauliAndSU2

/-- Pauli `X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := (rfl)
@[simp] theorem pauliX_apply (i j : Fin 2) : pauliX i j = if i = j then 0 else 1 := by
  rw [pauliX_def, TauCeti.pauli_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Pauli `Y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := (rfl)
@[simp] theorem pauliY_apply (i j : Fin 2) :
    pauliY i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := by
  rw [pauliY_def, TauCeti.pauli_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := (rfl)
@[simp] theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  rw [pauliZ_def, TauCeti.pauli_apply]; fin_cases i <;> fin_cases j <;> simp

/-- Single-qubit Hadamard matrix `H`. -/
def hadamardH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

theorem hadamardH_def :
    hadamardH = ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1 :=
  (rfl)

@[simp] theorem hadamardH_apply (i j : Fin 2) :
    hadamardH i j = (Real.sqrt 2 : ℂ)⁻¹ * (if i = 1 ∧ j = 1 then -1 else 1) := (rfl)

@[simp] theorem pauliX_conjTranspose : pauliXᴴ = pauliX := TauCeti.isHermitian_pauli _
@[simp] theorem pauliY_conjTranspose : pauliYᴴ = pauliY := TauCeti.isHermitian_pauli _
@[simp] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := TauCeti.isHermitian_pauli _

@[simp] theorem hadamardH_conjTranspose : hadamardHᴴ = hadamardH := by
  ext i j
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hstar]

@[simp] theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

@[simp] theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

@[simp] theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

@[simp] theorem hadamardH_mul_self : hadamardH * hadamardH = 1 := by
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [inv_sqrt_sq_real 2 (by norm_num)]; norm_num
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [hadamardH_apply, h2] <;> norm_num

private lemma herm_invol_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hH : Mᴴ = M) (hM : M * M = 1) : M ∈ Matrix.unitaryGroup n ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, hH, hM])

theorem pauliX_mem_unitary : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  herm_invol_mem_unitary pauliX_conjTranspose pauliX_mul_self
theorem pauliY_mem_unitary : pauliY ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  herm_invol_mem_unitary pauliY_conjTranspose pauliY_mul_self
theorem pauliZ_mem_unitary : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  herm_invol_mem_unitary pauliZ_conjTranspose pauliZ_mul_self
theorem hadamardH_mem_unitary : hadamardH ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  herm_invol_mem_unitary hadamardH_conjTranspose hadamardH_mul_self

private lemma pauli_mul_basis (x y z : Fin 3 → ℝ) (hd : x ⬝ᵥ y = 0) (hc : x ⨯₃ y = z) :
    TauCeti.pauli x * TauCeti.pauli y = Complex.I • TauCeti.pauli z := by
  rw [TauCeti.pauli_mul_pauli, hd, hc]; simp

private lemma pauli_mul_neg_basis (x y z : Fin 3 → ℝ) (hd : x ⬝ᵥ y = 0) (hc : x ⨯₃ y = -z) :
    TauCeti.pauli x * TauCeti.pauli y = (-Complex.I) • TauCeti.pauli z := by
  rw [TauCeti.pauli_mul_pauli, hd, hc, map_neg]; simp

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  rw [pauliX_def, pauliY_def, pauliZ_def]
  exact pauli_mul_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext k; fin_cases k <;> simp [cross_apply])
theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  rw [pauliY_def, pauliX_def, pauliZ_def]
  exact pauli_mul_neg_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext k; fin_cases k <;> simp [cross_apply])
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  rw [pauliY_def, pauliZ_def, pauliX_def]
  exact pauli_mul_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext k; fin_cases k <;> simp [cross_apply])
theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  rw [pauliZ_def, pauliY_def, pauliX_def]
  exact pauli_mul_neg_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext k; fin_cases k <;> simp [cross_apply])
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  rw [pauliZ_def, pauliX_def, pauliY_def]
  exact pauli_mul_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext k; fin_cases k <;> simp [cross_apply])
theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  rw [pauliX_def, pauliZ_def, pauliY_def]
  exact pauli_mul_neg_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext k; fin_cases k <;> simp [cross_apply])

@[simp] theorem pauliX_mul_pauliY_mul_pauliX : pauliX * pauliY * pauliX = -pauliY := by
  rw [pauliX_mul_pauliY, smul_mul_assoc, pauliZ_mul_pauliX, smul_smul]; simp
@[simp] theorem pauliX_mul_pauliZ_mul_pauliX : pauliX * pauliZ * pauliX = -pauliZ := by
  rw [pauliX_mul_pauliZ, smul_mul_assoc, pauliY_mul_pauliX, smul_smul]; simp
@[simp] theorem pauliY_mul_pauliX_mul_pauliY : pauliY * pauliX * pauliY = -pauliX := by
  rw [pauliY_mul_pauliX, smul_mul_assoc, pauliZ_mul_pauliY, smul_smul]; simp
@[simp] theorem pauliY_mul_pauliZ_mul_pauliY : pauliY * pauliZ * pauliY = -pauliZ := by
  rw [pauliY_mul_pauliZ, smul_mul_assoc, pauliX_mul_pauliY, smul_smul]; simp
@[simp] theorem pauliZ_mul_pauliX_mul_pauliZ : pauliZ * pauliX * pauliZ = -pauliX := by
  rw [pauliZ_mul_pauliX, smul_mul_assoc, pauliY_mul_pauliZ, smul_smul]; simp
@[simp] theorem pauliZ_mul_pauliY_mul_pauliZ : pauliZ * pauliY * pauliZ = -pauliY := by
  rw [pauliZ_mul_pauliY, smul_mul_assoc, pauliX_mul_pauliZ, smul_smul]; simp

@[simp] theorem hadamardH_mul_pauliZ_mul_hadamardH :
    hadamardH * pauliZ * hadamardH = pauliX := by
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [inv_sqrt_sq_real 2 (by norm_num)]; norm_num
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamardH_apply, pauliZ_apply, pauliX_apply]
  fin_cases i <;> fin_cases j <;> simp [h2] <;> norm_num

@[simp] theorem hadamardH_mul_pauliX_mul_hadamardH :
    hadamardH * pauliX * hadamardH = pauliZ := by
  calc hadamardH * pauliX * hadamardH
      = (hadamardH * hadamardH) * pauliZ * (hadamardH * hadamardH) := by
        rw [← hadamardH_mul_pauliZ_mul_hadamardH]; simp only [mul_assoc]
    _ = pauliZ := by rw [hadamardH_mul_self, one_mul, mul_one]

@[simp] theorem pauliX_mulVec_ket0 : pauliX *ᵥ ket0 = ket1 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem pauliX_mulVec_ket1 : pauliX *ᵥ ket1 = ket0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem pauliX_mulVec_ketPlus : pauliX *ᵥ ketPlus = ketPlus := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem pauliY_mulVec_ket0 : pauliY *ᵥ ket0 = Complex.I • ket1 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem pauliY_mulVec_ket1 : pauliY *ᵥ ket1 = (-Complex.I) • ket0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem pauliZ_mulVec_ket0 : pauliZ *ᵥ ket0 = ket0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem pauliZ_mulVec_ket1 : pauliZ *ᵥ ket1 = -ket1 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem hadamardH_mulVec_ket0 : hadamardH *ᵥ ket0 = ketPlus := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
theorem hadamardH_mulVec_ket1 :
    hadamardH *ᵥ ket1 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket0 - ket1) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
@[simp] theorem hadamardH_mulVec_ketPlus : hadamardH *ᵥ ketPlus = ket0 := by
  rw [← hadamardH_mulVec_ket0, Matrix.mulVec_mulVec, hadamardH_mul_self, Matrix.one_mulVec]

/-- Real scalar coefficient in the Pauli decomposition of `g ∈ SU(2)`. -/
def su2ScalarPart (g : TauCeti.SU2) : ℝ :=
  (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2
theorem su2ScalarPart_def (g : TauCeti.SU2) :
    su2ScalarPart g = (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 := (rfl)

/-- Real Pauli vector `(n_x, n_y, n_z)` (scaled by `sin(θ/2)`) in `g ∈ SU(2)`. -/
def su2PauliVec (g : TauCeti.SU2) : Fin 3 → ℝ :=
  TauCeti.pauliCoord
    ((Complex.I / 2) • ((g : Matrix (Fin 2) (Fin 2) ℂ) - star (g : Matrix (Fin 2) (Fin 2) ℂ)))
theorem su2PauliVec_def (g : TauCeti.SU2) :
    su2PauliVec g = TauCeti.pauliCoord ((Complex.I / 2) •
      ((g : Matrix (Fin 2) (Fin 2) ℂ) - star (g : Matrix (Fin 2) (Fin 2) ℂ))) := (rfl)

private lemma unitary_inv_eq_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) : U⁻¹ = Uᴴ :=
  Matrix.inv_eq_right_inv (by simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp hU)

theorem su2_inv_eq_conjTranspose (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  unitary_inv_eq_conjTranspose _ (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)

/-- Pauli decomposition `g = s • 1 - i • pauli v` for `g ∈ SU(2)`. -/
theorem su2_eq_pauli_decomp (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (su2ScalarPart g : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I • TauCeti.pauli (su2PauliVec g) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  let A : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I / 2) • (M - star M)
  have htr_real : (Matrix.trace M).im = 0 := by
    have hs := TauCeti.SU2.isSelfAdjoint_trace g
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.ext_iff, Complex.conj_im] at hs
    linarith [hs.2]
  have htr_eq : Matrix.trace M = ((2 * su2ScalarPart g : ℝ) : ℂ) := by
    rw [su2ScalarPart_def]
    apply Complex.ext
    · dsimp [M]; ring
    · simpa using htr_real
  have hadd : M + star M = (2 * (su2ScalarPart g : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa [M, htr_eq] using TauCeti.SU2.coe_add_star g
  have hA_herm : A.IsHermitian := by
    dsimp [A]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_star]
    have hstar : star (Complex.I / 2) = -(Complex.I / 2) := by simp [neg_div]
    rw [hstar, neg_smul, ← smul_neg, neg_sub]
  have hA_tr : A.trace = 0 := by
    dsimp [A]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, Complex.star_def]
    have hconj : (starRingEnd ℂ) (Matrix.trace M) = Matrix.trace M := by
      rw [Complex.ext_iff]; simp [htr_real]
    rw [hconj, sub_self, smul_zero]
  rw [su2PauliVec_def, TauCeti.pauli_pauliCoord hA_herm hA_tr]
  dsimp [A]
  rw [smul_smul, show Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) by
    linear_combination (1 / 2 : ℂ) * Complex.I_sq]
  ext i j
  have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X i j) hadd
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    Matrix.one_apply]
  linear_combination (1 / 2 : ℂ) * hij

/-- Pauli decomposition `g⁻¹ = s • 1 + i • pauli v` for `g ∈ SU(2)`. -/
theorem su2_inv_eq_pauli_decomp (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      (su2ScalarPart g : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • TauCeti.pauli (su2PauliVec g) := by
  rw [su2_inv_eq_conjTranspose]
  nth_rw 1 [su2_eq_pauli_decomp g]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli _).eq]
  have hstar_s : star (su2ScalarPart g : ℂ) = (su2ScalarPart g : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hstar_s, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]

/-- Normalization `s² + v ⬝ᵥ v = 1` for `g ∈ SU(2)`. -/
theorem su2_sq_add_dot_eq_one (g : TauCeti.SU2) :
    su2ScalarPart g ^ 2 + su2PauliVec g ⬝ᵥ su2PauliVec g = 1 := by
  have hunit : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
    rw [su2_inv_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  rw [su2_inv_eq_pauli_decomp g] at hunit
  nth_rw 1 [su2_eq_pauli_decomp g] at hunit
  have hmul :
      ((su2ScalarPart g : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I • TauCeti.pauli (su2PauliVec g)) *
      ((su2ScalarPart g : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • TauCeti.pauli (su2PauliVec g)) =
      (((su2ScalarPart g ^ 2 + su2PauliVec g ⬝ᵥ su2PauliVec g : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm]
    simp only [one_mul, mul_one, TauCeti.pauli_mul_self, smul_smul, Complex.I_mul_I]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hmul] at hunit
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hunit
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact Complex.ofReal_injective (by simpa using h00)

/-- Angle-axis Pauli decomposition `g = cos(θ/2) • 1 - i sin(θ/2) • pauli n` for `g ∈ SU(2)`. -/
theorem su2_angle_pauli_decomp (g : TauCeti.SU2) :
    ∃ (θ : ℝ) (n : Fin 3 → ℝ), n ⬝ᵥ n = 1 ∧
      su2ScalarPart g = Real.cos (θ / 2) ∧
      su2PauliVec g = Real.sin (θ / 2) • n ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) =
        (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I * (Real.sin (θ / 2) : ℂ)) • TauCeti.pauli n := by
  have hnorm := su2_sq_add_dot_eq_one g
  have hdot_nn : 0 ≤ su2PauliVec g ⬝ᵥ su2PauliVec g := by
    simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
  have hs_le : su2ScalarPart g ^ 2 ≤ 1 := by linarith
  have hs_bounds : -1 ≤ su2ScalarPart g ∧ su2ScalarPart g ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  let θ : ℝ := 2 * Real.arccos (su2ScalarPart g)
  have hθ : θ / 2 = Real.arccos (su2ScalarPart g) := by simp [θ]
  have hcos : Real.cos (θ / 2) = su2ScalarPart g := by
    rw [hθ, Real.cos_arccos hs_bounds.1 hs_bounds.2]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = su2PauliVec g ⬝ᵥ su2PauliVec g := by
    have hcs := Real.sin_sq_add_cos_sq (θ / 2); rw [hcos] at hcs; linarith
  by_cases hsin : Real.sin (θ / 2) = 0
  · have hdot0 : su2PauliVec g ⬝ᵥ su2PauliVec g = 0 := by rw [← hsin_sq, hsin]; norm_num
    have hv0 : su2PauliVec g = 0 := by
      simp only [dotProduct, Fin.sum_univ_three] at hdot0
      ext k; fin_cases k <;> dsimp <;>
        nlinarith [sq_nonneg (su2PauliVec g 0), sq_nonneg (su2PauliVec g 1),
          sq_nonneg (su2PauliVec g 2)]
    refine ⟨θ, ![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], hcos.symm, ?_, ?_⟩
    · rw [hv0, hsin, zero_smul]
    · rw [su2_eq_pauli_decomp g, hcos, hv0, map_zero, smul_zero, hsin]; simp
  · let r : ℝ := Real.sin (θ / 2)
    let n : Fin 3 → ℝ := r⁻¹ • su2PauliVec g
    have hv : su2PauliVec g = r • n := by
      ext k; simp only [n, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hsin, one_mul]
    refine ⟨θ, n, ?_, hcos.symm, hv, ?_⟩
    · have hdot : n ⬝ᵥ n = (r⁻¹) ^ 2 * (su2PauliVec g ⬝ᵥ su2PauliVec g) := by
        simp only [n, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hdot, ← hsin_sq, inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero 2 hsin)
    · rw [su2_eq_pauli_decomp g, hcos, hv, map_smul]
      ext i j; simp [r, Complex.real_smul, mul_assoc]

private lemma pauli_conj_sum_pauli (v : Fin 3 → ℝ) :
    pauliX * TauCeti.pauli v * pauliX + pauliY * TauCeti.pauli v * pauliY +
        pauliZ * TauCeti.pauli v * pauliZ = -TauCeti.pauli v := by
  have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    ext k; fin_cases k <;> simp
  rw [hv]
  simp only [map_add, map_smul, ← pauliX_def, ← pauliY_def, ← pauliZ_def,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [pauliX_mul_self, one_mul, pauliX_mul_pauliY_mul_pauliX, pauliX_mul_pauliZ_mul_pauliX,
    pauliY_mul_pauliX_mul_pauliY, pauliY_mul_self, one_mul, pauliY_mul_pauliZ_mul_pauliY,
    pauliZ_mul_pauliX_mul_pauliZ, pauliZ_mul_pauliY_mul_pauliZ, pauliZ_mul_self, one_mul]
  module

/-- Eq. (S2): For every `g ∈ SU(2)`, `2 g⁻¹ = X g X + Y g Y + Z g Z - g`. -/
theorem two_inv_eq_pauli_conj (g : TauCeti.SU2) :
    (2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ) * pauliX +
        pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ) * pauliY +
        pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ) * pauliZ -
        (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2_inv_eq_pauli_decomp g]
  nth_rw 1 2 3 4 [su2_eq_pauli_decomp g]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one,
    pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self]
  have hre (A B C D E : Matrix (Fin 2) (Fin 2) ℂ) (h : B + C + D = -E) :
      (2 : ℂ) • (A + E) = (A - B) + (A - C) + (A - D) - (A - E) := by
    rw [eq_neg_iff_add_eq_zero] at h
    calc (2 : ℂ) • (A + E) = (2 : ℂ) • (A + E) - (B + C + D + E) := by rw [h, sub_zero]
      _ = (A - B) + (A - C) + (A - D) - (A - E) := by module
  refine hre _ _ _ _ _ ?_
  simpa only [smul_add, smul_neg] using
    congrArg (fun X ↦ Complex.I • X) (pauli_conj_sum_pauli (su2PauliVec g))

/-- Dual Pauli conjugation identity for `g ∈ SU(2)`:
`X g⁻¹ X + Y g⁻¹ Y + Z g⁻¹ Z = 2 g + g⁻¹`. -/
theorem su2_conj_inv_add_eq (g : TauCeti.SU2) :
    pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX +
        pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY +
        pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ =
      (2 : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) + (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
  have h := two_inv_eq_pauli_conj g⁻¹
  have hinv_coe : ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
    rw [su2_inv_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]; rfl
  rw [hinv_coe] at h
  have hinv_inv : ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹)⁻¹ = (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [su2_inv_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
    have hg1 : star (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup g⁻¹.2
    rw [unitary_inv_eq_conjTranspose _ hg1, ← Matrix.star_eq_conjTranspose, star_star]
  rw [hinv_inv] at h
  exact eq_add_of_sub_eq h.symm

/-- Every `U ∈ U(2)` differs from some `g ∈ SU(2)` by a unit-modulus scalar phase `α`. -/
theorem unitary_eq_phase_mul_su2 (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (α : ℂ) (g : TauCeti.SU2), α * star α = 1 ∧ U = α • (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨c, hc⟩ := Matrix.exists_circle_smul_mem_specialUnitaryGroup ⟨U, hU⟩
  refine ⟨((c : ℂ)⁻¹), ⟨(c : ℂ) • U, hc⟩, ?_, ?_⟩
  · rw [← Circle.coe_inv]
    exact Unitary.mem_iff_self_mul_star.mp (Circle.coe_mem_unitary c⁻¹)
  · rw [smul_smul, inv_mul_cancel₀ c.coe_ne_zero, one_smul]

private lemma inv_mul_pauli_sub (g : TauCeti.SU2) (k : Fin 3) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * TauCeti.pauli (Pi.single k 1) -
        TauCeti.pauli (Pi.single k 1) * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Complex.I * (su2PauliVec g k : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2_inv_eq_pauli_decomp g]
  nth_rw 1 [su2_eq_pauli_decomp g]
  rw [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm]
  have hsub :
      ((su2ScalarPart g : ℂ) • TauCeti.pauli (Pi.single k 1) +
        Complex.I • (TauCeti.pauli (su2PauliVec g) * TauCeti.pauli (Pi.single k 1))) -
      ((su2ScalarPart g : ℂ) • TauCeti.pauli (Pi.single k 1) -
        Complex.I • (TauCeti.pauli (Pi.single k 1) * TauCeti.pauli (su2PauliVec g))) =
      Complex.I • (TauCeti.pauli (su2PauliVec g) * TauCeti.pauli (Pi.single k 1) +
        TauCeti.pauli (Pi.single k 1) * TauCeti.pauli (su2PauliVec g)) := by module
  rw [hsub, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli,
    dotProduct_comm (Pi.single k 1) (su2PauliVec g),
    ← cross_anticomm (su2PauliVec g) (Pi.single k 1), map_neg, smul_neg]
  have hdot : (su2PauliVec g ⬝ᵥ Pi.single k 1) = su2PauliVec g k := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot]; module

theorem inv_mul_pauliX_sub (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX - pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Complex.I * (su2PauliVec g 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hx : pauliX = TauCeti.pauli (Pi.single 0 1) := by
    rw [pauliX_def]; congr 1; ext i; fin_cases i <;> simp
  rw [hx]; exact inv_mul_pauli_sub g 0

theorem inv_mul_pauliY_sub (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY - pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Complex.I * (su2PauliVec g 1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hy : pauliY = TauCeti.pauli (Pi.single 1 1) := by
    rw [pauliY_def]; congr 1; ext i; fin_cases i <;> simp
  rw [hy]; exact inv_mul_pauli_sub g 1

theorem inv_mul_pauliZ_sub (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ - pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * Complex.I * (su2PauliVec g 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hz : pauliZ = TauCeti.pauli (Pi.single 2 1) := by
    rw [pauliZ_def]; congr 1; ext i; fin_cases i <;> simp
  rw [hz]; exact inv_mul_pauli_sub g 2

end PauliAndSU2

/-! ### 3. Three-Qubit and Four-Qubit Gate Library and Circuits `C_IV` / `C_V` -/

section GatesAndCircuits

/-- Three ancilla qubits `(q1, (q2, q3))`. -/
abbrev Anc3 : Type := Fin 2 × (Fin 2 × Fin 2)

/-- Four-qubit register `(ancillas, target)`. -/
abbrev Qubit4 : Type := Anc3 × Fin 2

/-- Two-qubit 0-controlled `(-Z)` gate `|0⟩⟨0| ⊗ (-Z) + |1⟩⟨1| ⊗ I`. -/
def ctrl0NegZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then (if a.1 = 0 then -pauliZ a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0

theorem ctrl0NegZ_def :
    ctrl0NegZ = Matrix.of fun a b ↦
      if a.1 = b.1 then (if a.1 = 0 then -pauliZ a.2 b.2 else if a.2 = b.2 then 1 else 0)
      else 0 := (rfl)

@[simp] theorem ctrl0NegZ_apply (a b : Fin 2 × Fin 2) :
    ctrl0NegZ a b =
      if a.1 = b.1 then
        (if a.1 = 0 then (if a.2 = b.2 then (if a.2 = 0 then -1 else 1) else 0)
         else if a.2 = b.2 then 1 else 0)
      else 0 := by
  rw [ctrl0NegZ_def, Matrix.of_apply, pauliZ_apply]
  split_ifs <;> simp

@[simp] theorem ctrl0NegZ_conjTranspose : ctrl0NegZᴴ = ctrl0NegZ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.conjTranspose_apply]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp

@[simp] theorem ctrl0NegZ_mul_self : ctrl0NegZ * ctrl0NegZ = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp

theorem ctrl0NegZ_mem_unitary : ctrl0NegZ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  herm_invol_mem_unitary ctrl0NegZ_conjTranspose ctrl0NegZ_mul_self

/-- Two-qubit gate `O = (H ⊗ H) · ctrl0NegZ · (H ⊗ H) = I_4 - 2 |++⟩⟨++|`. -/
def gateO : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (hadamardH ⊗ₖ hadamardH) * ctrl0NegZ * (hadamardH ⊗ₖ hadamardH)

theorem gateO_def :
    gateO = (hadamardH ⊗ₖ hadamardH) * ctrl0NegZ * (hadamardH ⊗ₖ hadamardH) := (rfl)

/-- Explicit Pauli decomposition `gateO = (1/2) • (1 - X ⊗ 1 - 1 ⊗ X - X ⊗ X)`. -/
theorem gateO_eq_pauli_sum :
    gateO = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX - pauliX ⊗ₖ pauliX) := by
  have hctrl : ctrl0NegZ =
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ - pauliZ ⊗ₖ pauliZ) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp <;> norm_num
  rw [gateO_def, hctrl, mul_smul_comm, smul_mul_assoc]
  congr 1
  simp only [mul_sub, sub_mul, ← Matrix.mul_kronecker_mul, hadamardH_mul_self,
    Matrix.mul_one, hadamardH_mul_pauliZ_mul_hadamardH, Matrix.one_kronecker_one]

@[simp] theorem gateO_conjTranspose : gateOᴴ = gateO := by
  rw [gateO_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, hadamardH_conjTranspose, ctrl0NegZ_conjTranspose, mul_assoc]

@[simp] theorem gateO_mul_self : gateO * gateO = 1 := by
  have hH : (hadamardH ⊗ₖ hadamardH) * (hadamardH ⊗ₖ hadamardH) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hadamardH_mul_self, Matrix.one_kronecker_one]
  rw [gateO_def]
  simp only [mul_assoc]
  rw [← mul_assoc (hadamardH ⊗ₖ hadamardH) (hadamardH ⊗ₖ hadamardH) _, hH, one_mul,
    ← mul_assoc ctrl0NegZ ctrl0NegZ _, ctrl0NegZ_mul_self, one_mul, hH]

theorem gateO_mem_unitary : gateO ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  herm_invol_mem_unitary gateO_conjTranspose gateO_mul_self

private lemma gateO_mulVec_basis (u v : Fin 2 → ℂ) :
    gateO *ᵥ kronVec u v = (1 / 2 : ℂ) •
      (kronVec u v - kronVec (pauliX *ᵥ u) v - kronVec u (pauliX *ᵥ v) -
        kronVec (pauliX *ᵥ u) (pauliX *ᵥ v)) := by
  rw [gateO_eq_pauli_sum, Matrix.smul_mulVec]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, kronecker_mulVec_kronVec]

theorem gateO_mulVec_ket00 :
    gateO *ᵥ ket00 = (1 / 2 : ℂ) • (ket00 - ket01 - ket10 - ket11) := by
  rw [ket00_def, gateO_mulVec_basis, pauliX_mulVec_ket0,
    ← ket00_def, ← ket01_def, ← ket10_def, ← ket11_def]; congr 1; abel
theorem gateO_mulVec_ket01 :
    gateO *ᵥ ket01 = (1 / 2 : ℂ) • (-ket00 + ket01 - ket10 - ket11) := by
  rw [ket01_def, gateO_mulVec_basis, pauliX_mulVec_ket0, pauliX_mulVec_ket1,
    ← ket00_def, ← ket01_def, ← ket10_def, ← ket11_def]; congr 1; abel
theorem gateO_mulVec_ket10 :
    gateO *ᵥ ket10 = (1 / 2 : ℂ) • (-ket00 - ket01 + ket10 - ket11) := by
  rw [ket10_def, gateO_mulVec_basis, pauliX_mulVec_ket0, pauliX_mulVec_ket1,
    ← ket00_def, ← ket01_def, ← ket10_def, ← ket11_def]; congr 1; abel
theorem gateO_mulVec_ket11 :
    gateO *ᵥ ket11 = (1 / 2 : ℂ) • (-ket00 - ket01 - ket10 + ket11) := by
  rw [ket11_def, gateO_mulVec_basis, pauliX_mulVec_ket1,
    ← ket00_def, ← ket01_def, ← ket10_def, ← ket11_def]; congr 1; abel

/-- Explicit real orthogonal 2-qubit unitary gate `F` mapping `|00⟩` to `|0^⊥⟩`. -/
def concreteGateF : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((Real.sqrt 3 : ℂ)⁻¹) • Matrix.of fun a b ↦
    if b = (0, 0) then (if a = (0, 0) then 0 else 1)
    else if b = (0, 1) then (if a = (0, 0) ∨ a = (0, 1) then 1 else if a = (1, 0) then -1 else 0)
    else if b = (1, 0) then (if a = (0, 0) ∨ a = (1, 0) then 1 else if a = (1, 1) then -1 else 0)
    else (if a = (0, 0) ∨ a = (1, 1) then 1 else if a = (0, 1) then -1 else 0)

theorem concreteGateF_def :
    concreteGateF = ((Real.sqrt 3 : ℂ)⁻¹) • Matrix.of fun a b ↦
      if b = (0, 0) then (if a = (0, 0) then 0 else 1)
      else if b = (0, 1) then
        (if a = (0, 0) ∨ a = (0, 1) then 1 else if a = (1, 0) then -1 else 0)
      else if b = (1, 0) then
        (if a = (0, 0) ∨ a = (1, 0) then 1 else if a = (1, 1) then -1 else 0)
      else (if a = (0, 0) ∨ a = (1, 1) then 1 else if a = (0, 1) then -1 else 0) := (rfl)

@[simp] theorem concreteGateF_apply (a b : Fin 2 × Fin 2) :
    concreteGateF a b = (Real.sqrt 3 : ℂ)⁻¹ *
      (if b = (0, 0) then (if a = (0, 0) then 0 else 1)
      else if b = (0, 1) then
        (if a = (0, 0) ∨ a = (0, 1) then 1 else if a = (1, 0) then -1 else 0)
      else if b = (1, 0) then
        (if a = (0, 0) ∨ a = (1, 0) then 1 else if a = (1, 1) then -1 else 0)
      else (if a = (0, 0) ∨ a = (1, 1) then 1 else if a = (0, 1) then -1 else 0)) := (rfl)

theorem concreteGateF_mem_unitary : concreteGateF ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have h3 : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
    rw [inv_sqrt_sq_real 3 (by norm_num)]; norm_num
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.conjTranspose_apply, h3] <;> norm_num

@[simp] theorem concreteGateF_mulVec_ket00 : concreteGateF *ᵥ ket00 = ket0Perp := by
  ext ⟨a₁, a₂⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases a₂ <;> simp

/-- Three-qubit `00`-controlled `X` gate on qubit 1 controlled by qubits `(2, 3)`. -/
def antiToffoli1 : Matrix Anc3 Anc3 ℂ :=
  Matrix.of fun a b ↦
    if a.2 = b.2 then (if a.2 = (0, 0) then pauliX a.1 b.1 else if a.1 = b.1 then 1 else 0) else 0
theorem antiToffoli1_def : antiToffoli1 = Matrix.of fun a b ↦
    if a.2 = b.2 then (if a.2 = (0, 0) then pauliX a.1 b.1 else if a.1 = b.1 then 1 else 0)
    else 0 := (rfl)
@[simp] theorem antiToffoli1_apply (a b : Anc3) :
    antiToffoli1 a b = if a.2 = b.2 then
      (if a.2 = (0, 0) then (if a.1 = b.1 then 0 else 1) else if a.1 = b.1 then 1 else 0)
    else 0 := by rw [antiToffoli1_def, Matrix.of_apply, pauliX_apply]

@[simp] theorem antiToffoli1_conjTranspose : antiToffoli1ᴴ = antiToffoli1 := by
  ext ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩; rw [Matrix.conjTranspose_apply]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> simp

@[simp] theorem antiToffoli1_mul_self : antiToffoli1 * antiToffoli1 = 1 := by
  ext ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, antiToffoli1_apply]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> simp

theorem antiToffoli1_mem_unitary : antiToffoli1 ∈ Matrix.unitaryGroup Anc3 ℂ :=
  herm_invol_mem_unitary antiToffoli1_conjTranspose antiToffoli1_mul_self

theorem antiToffoli1_mulVec_kronVec_ket00 (u : Fin 2 → ℂ) :
    antiToffoli1 *ᵥ kronVec u ket00 = kronVec (pauliX *ᵥ u) ket00 := by
  ext ⟨a₁, a₂, a₃⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> simp [Matrix.mulVec, dotProduct]
theorem antiToffoli1_mulVec_kronVec_ket01 (u : Fin 2 → ℂ) :
    antiToffoli1 *ᵥ kronVec u ket01 = kronVec u ket01 := by
  ext ⟨a₁, a₂, a₃⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> simp
theorem antiToffoli1_mulVec_kronVec_ket10 (u : Fin 2 → ℂ) :
    antiToffoli1 *ᵥ kronVec u ket10 = kronVec u ket10 := by
  ext ⟨a₁, a₂, a₃⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> simp
theorem antiToffoli1_mulVec_kronVec_ket11 (u : Fin 2 → ℂ) :
    antiToffoli1 *ᵥ kronVec u ket11 = kronVec u ket11 := by
  ext ⟨a₁, a₂, a₃⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> simp

/-- Three-qubit `1`-controlled gate on qubits `(2, 3)` controlled by qubit 1. -/
def ctrl1F (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix Anc3 Anc3 ℂ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then (if a.1 = 1 then F a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0

theorem ctrl1F_def (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ctrl1F F = Matrix.of fun a b ↦
      if a.1 = b.1 then (if a.1 = 1 then F a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0 :=
  (rfl)

@[simp] theorem ctrl1F_apply (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Anc3) :
    ctrl1F F a b =
      if a.1 = b.1 then (if a.1 = 1 then F a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0 :=
  (rfl)

@[simp] theorem ctrl1F_conjTranspose (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (ctrl1F F)ᴴ = ctrl1F Fᴴ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.conjTranspose_apply, ctrl1F_apply, ctrl1F_apply]
  fin_cases a₁ <;> fin_cases b₁ <;> simp [Matrix.conjTranspose_apply, eq_comm]

theorem ctrl1F_mul (F₁ F₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ctrl1F F₁ * ctrl1F F₂ = ctrl1F (F₁ * F₂) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases b₁ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, eq_comm]

@[simp] theorem ctrl1F_one : ctrl1F 1 = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; fin_cases a₁ <;> fin_cases b₁ <;> simp [Matrix.one_apply, eq_comm]

theorem ctrl1F_mem_unitary {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ctrl1F F ∈ Matrix.unitaryGroup Anc3 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ctrl1F_conjTranspose, ctrl1F_mul]
  have hF1 : F * Fᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hF
  rw [hF1, ctrl1F_one]

theorem ctrl1F_mulVec_kronVec_ket0 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (v : (Fin 2 × Fin 2) → ℂ) :
    ctrl1F F *ᵥ kronVec ket0 v = kronVec ket0 v := by
  ext ⟨a₁, a₂⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases a₁ <;> simp [Fintype.sum_prod_type]

theorem ctrl1F_mulVec_kronVec_ket1 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (v : (Fin 2 × Fin 2) → ℂ) :
    ctrl1F F *ᵥ kronVec ket1 v = kronVec ket1 (F *ᵥ v) := by
  ext ⟨a₁, a₂⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases a₁ <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Three-qubit block `G` acting on ancilla qubits `(1, 2, 3)`. -/
def gateG (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix Anc3 Anc3 ℂ :=
  ctrl1F F * antiToffoli1 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO)

theorem gateG_def (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    gateG F = ctrl1F F * antiToffoli1 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO) := (rfl)

@[simp] theorem gateG_conjTranspose (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (gateG F)ᴴ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO) * antiToffoli1 * ctrl1F Fᴴ := by
  rw [gateG_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, gateO_conjTranspose,
    antiToffoli1_conjTranspose, ctrl1F_conjTranspose, mul_assoc]

theorem gateG_mem_unitary {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    gateG F ∈ Matrix.unitaryGroup Anc3 ℂ := by
  rw [gateG_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (ctrl1F_mem_unitary hF) antiToffoli1_mem_unitary)
    (Matrix.kronecker_mem_unitary (Submonoid.one_mem _) gateO_mem_unitary)

private def ancCtrlGate (p : Anc3 → Prop) [DecidablePred p]
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit4 Qubit4 ℂ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then (if p a.1 then M a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0

private lemma ancCtrlGate_conjTranspose (p : Anc3 → Prop) [DecidablePred p]
    (M : Matrix (Fin 2) (Fin 2) ℂ) : (ancCtrlGate p M)ᴴ = ancCtrlGate p Mᴴ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; rw [Matrix.conjTranspose_apply]
  change star (if b₁ = a₁ then (if p b₁ then M b₂ a₂ else if b₂ = a₂ then 1 else 0) else 0) =
    if a₁ = b₁ then (if p a₁ then star (M b₂ a₂) else if a₂ = b₂ then 1 else 0) else 0
  by_cases h : a₁ = b₁
  · subst h; by_cases hp : p a₁ <;> simp [hp, eq_comm]
  · simp [h, Ne.symm h]

private lemma ancCtrlGate_mul (p : Anc3 → Prop) [DecidablePred p]
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    ancCtrlGate p M₁ * ancCtrlGate p M₂ = ancCtrlGate p (M₁ * M₂) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ c₁ : Anc3, ∑ c₂ : Fin 2,
      (if a₁ = c₁ then (if p a₁ then M₁ a₂ c₂ else if a₂ = c₂ then 1 else 0) else 0) *
      (if c₁ = b₁ then (if p c₁ then M₂ c₂ b₂ else if c₂ = b₂ then 1 else 0) else 0)) =
    if a₁ = b₁ then (if p a₁ then (M₁ * M₂) a₂ b₂ else if a₂ = b₂ then 1 else 0) else 0
  rw [Finset.sum_eq_single a₁]
  · by_cases hab : a₁ = b₁
    · subst hab; by_cases hp : p a₁
      · simp [hp, Matrix.mul_apply]
      · simp only [↓reduceIte, hp]; fin_cases a₂ <;> fin_cases b₂ <;> simp
    · simp [hab]
  · intro c₁ _ hc₁; simp [Ne.symm hc₁]
  · intro ha; exact absurd (Finset.mem_univ a₁) ha

private lemma ancCtrlGate_one (p : Anc3 → Prop) [DecidablePred p] : ancCtrlGate p 1 = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  change (if a₁ = b₁ then (if p a₁ then (1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ b₂
      else if a₂ = b₂ then 1 else 0) else 0) =
    if (a₁, a₂) = (b₁, b₂) then 1 else 0
  by_cases hab : a₁ = b₁
  · subst hab; simp [Matrix.one_apply]
  · simp [hab]

private lemma ancCtrlGate_mulVec_kronVec (p : Anc3 → Prop) [DecidablePred p]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Anc3 → ℂ) (φ : Fin 2 → ℂ)
    (hconst : ∀ q : Anc3, v q ≠ 0 → p q) :
    ancCtrlGate p M *ᵥ kronVec v φ = kronVec v (M *ᵥ φ) := by
  ext ⟨a₁, a₂⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  change (∑ c₁ : Anc3, ∑ c₂ : Fin 2,
      (if a₁ = c₁ then (if p a₁ then M a₂ c₂ else if a₂ = c₂ then 1 else 0) else 0) *
      (v c₁ * φ c₂)) = v a₁ * (M *ᵥ φ) a₂
  rw [Finset.sum_eq_single a₁]
  · by_cases hv : v a₁ = 0
    · simp [hv]
    · simp only [↓reduceIte, hconst a₁ hv, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro c₁ _ hc₁; simp [Ne.symm hc₁]
  · intro ha; exact absurd (Finset.mem_univ a₁) ha

private lemma ancCtrlGate_mulVec_kronVec_not (p : Anc3 → Prop) [DecidablePred p]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Anc3 → ℂ) (φ : Fin 2 → ℂ)
    (hconst : ∀ q : Anc3, v q ≠ 0 → ¬p q) :
    ancCtrlGate p M *ᵥ kronVec v φ = kronVec v φ := by
  ext ⟨a₁, a₂⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  change (∑ c₁ : Anc3, ∑ c₂ : Fin 2,
      (if a₁ = c₁ then (if p a₁ then M a₂ c₂ else if a₂ = c₂ then 1 else 0) else 0) *
      (v c₁ * φ c₂)) = v a₁ * φ a₂
  rw [Finset.sum_eq_single a₁]
  · by_cases hv : v a₁ = 0
    · simp [hv]
    · simp only [↓reduceIte, hconst a₁ hv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
  · intro c₁ _ hc₁; simp [Ne.symm hc₁]
  · intro ha; exact absurd (Finset.mem_univ a₁) ha

/-- Four-qubit `CX` gate controlled on qubit 3 targeting qubit 4. -/
def ctrl34X : Matrix Qubit4 Qubit4 ℂ := Matrix.of fun a b ↦
  if a.1 = b.1 then (if a.1.2.2 = 1 then pauliX a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0
theorem ctrl34X_def : ctrl34X = Matrix.of fun a b ↦
    if a.1 = b.1 then (if a.1.2.2 = 1 then pauliX a.2 b.2 else if a.2 = b.2 then 1 else 0)
    else 0 := (rfl)
@[simp] theorem ctrl34X_apply (a b : Qubit4) : ctrl34X a b =
    if a.1 = b.1 then (if a.1.2.2 = 1 then (if a.2 = b.2 then 0 else 1)
    else if a.2 = b.2 then 1 else 0) else 0 := by
  rw [ctrl34X_def, Matrix.of_apply, pauliX_apply]

/-- Four-qubit `CY` gate controlled on qubit 2 targeting qubit 4. -/
def ctrl24Y : Matrix Qubit4 Qubit4 ℂ := Matrix.of fun a b ↦
  if a.1 = b.1 then (if a.1.2.1 = 1 then pauliY a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0
theorem ctrl24Y_def : ctrl24Y = Matrix.of fun a b ↦
    if a.1 = b.1 then (if a.1.2.1 = 1 then pauliY a.2 b.2 else if a.2 = b.2 then 1 else 0)
    else 0 := (rfl)
@[simp] theorem ctrl24Y_apply (a b : Qubit4) : ctrl24Y a b =
    if a.1 = b.1 then
      (if a.1.2.1 = 1 then (if a.2 = b.2 then 0 else if a.2 = 0 then -Complex.I else Complex.I)
       else if a.2 = b.2 then 1 else 0)
    else 0 := by
  rw [ctrl24Y_def, Matrix.of_apply, pauliY_apply]

/-- Four-qubit `CY` gate controlled on qubit 3 targeting qubit 4. -/
def ctrl34Y : Matrix Qubit4 Qubit4 ℂ := Matrix.of fun a b ↦
  if a.1 = b.1 then (if a.1.2.2 = 1 then pauliY a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0
theorem ctrl34Y_def : ctrl34Y = Matrix.of fun a b ↦
    if a.1 = b.1 then (if a.1.2.2 = 1 then pauliY a.2 b.2 else if a.2 = b.2 then 1 else 0)
    else 0 := (rfl)
@[simp] theorem ctrl34Y_apply (a b : Qubit4) : ctrl34Y a b =
    if a.1 = b.1 then
      (if a.1.2.2 = 1 then (if a.2 = b.2 then 0 else if a.2 = 0 then -Complex.I else Complex.I)
       else if a.2 = b.2 then 1 else 0)
    else 0 := by
  rw [ctrl34Y_def, Matrix.of_apply, pauliY_apply]

/-- Four-qubit `CX` gate controlled on qubit 2 targeting qubit 4. -/
def ctrl24X : Matrix Qubit4 Qubit4 ℂ := Matrix.of fun a b ↦
  if a.1 = b.1 then (if a.1.2.1 = 1 then pauliX a.2 b.2 else if a.2 = b.2 then 1 else 0) else 0
theorem ctrl24X_def : ctrl24X = Matrix.of fun a b ↦
    if a.1 = b.1 then (if a.1.2.1 = 1 then pauliX a.2 b.2 else if a.2 = b.2 then 1 else 0)
    else 0 := (rfl)
@[simp] theorem ctrl24X_apply (a b : Qubit4) : ctrl24X a b =
    if a.1 = b.1 then (if a.1.2.1 = 1 then (if a.2 = b.2 then 0 else 1)
    else if a.2 = b.2 then 1 else 0) else 0 := by
  rw [ctrl24X_def, Matrix.of_apply, pauliX_apply]

@[simp] theorem ctrl34X_conjTranspose : ctrl34Xᴴ = ctrl34X := by
  change (ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX)ᴴ = ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX
  rw [ancCtrlGate_conjTranspose, pauliX_conjTranspose]
@[simp] theorem ctrl34X_mul_self : ctrl34X * ctrl34X = 1 := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX * ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX = 1
  rw [ancCtrlGate_mul, pauliX_mul_self, ancCtrlGate_one]
theorem ctrl34X_mem_unitary : ctrl34X ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  herm_invol_mem_unitary ctrl34X_conjTranspose ctrl34X_mul_self

@[simp] theorem ctrl24Y_conjTranspose : ctrl24Yᴴ = ctrl24Y := by
  change (ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY)ᴴ = ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY
  rw [ancCtrlGate_conjTranspose, pauliY_conjTranspose]
@[simp] theorem ctrl24Y_mul_self : ctrl24Y * ctrl24Y = 1 := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY * ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY = 1
  rw [ancCtrlGate_mul, pauliY_mul_self, ancCtrlGate_one]
theorem ctrl24Y_mem_unitary : ctrl24Y ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  herm_invol_mem_unitary ctrl24Y_conjTranspose ctrl24Y_mul_self

@[simp] theorem ctrl34Y_conjTranspose : ctrl34Yᴴ = ctrl34Y := by
  change (ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY)ᴴ = ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY
  rw [ancCtrlGate_conjTranspose, pauliY_conjTranspose]
@[simp] theorem ctrl34Y_mul_self : ctrl34Y * ctrl34Y = 1 := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY * ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY = 1
  rw [ancCtrlGate_mul, pauliY_mul_self, ancCtrlGate_one]
theorem ctrl34Y_mem_unitary : ctrl34Y ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  herm_invol_mem_unitary ctrl34Y_conjTranspose ctrl34Y_mul_self

@[simp] theorem ctrl24X_conjTranspose : ctrl24Xᴴ = ctrl24X := by
  change (ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX)ᴴ = ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX
  rw [ancCtrlGate_conjTranspose, pauliX_conjTranspose]
@[simp] theorem ctrl24X_mul_self : ctrl24X * ctrl24X = 1 := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX * ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX = 1
  rw [ancCtrlGate_mul, pauliX_mul_self, ancCtrlGate_one]
theorem ctrl24X_mem_unitary : ctrl24X ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  herm_invol_mem_unitary ctrl24X_conjTranspose ctrl24X_mul_self

theorem ctrl34X_mulVec_ket00 (a φ : Fin 2 → ℂ) :
    ctrl34X *ᵥ kronVec (kronVec a ket00) φ = kronVec (kronVec a ket00) φ := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all
theorem ctrl34X_mulVec_ket01 (a φ : Fin 2 → ℂ) :
    ctrl34X *ᵥ kronVec (kronVec a ket01) φ = kronVec (kronVec a ket01) (pauliX *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all
theorem ctrl34X_mulVec_ket10 (a φ : Fin 2 → ℂ) :
    ctrl34X *ᵥ kronVec (kronVec a ket10) φ = kronVec (kronVec a ket10) φ := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all
theorem ctrl34X_mulVec_ket11 (a φ : Fin 2 → ℂ) :
    ctrl34X *ᵥ kronVec (kronVec a ket11) φ = kronVec (kronVec a ket11) (pauliX *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all

theorem ctrl24Y_mulVec_ket00 (a φ : Fin 2 → ℂ) :
    ctrl24Y *ᵥ kronVec (kronVec a ket00) φ = kronVec (kronVec a ket00) φ := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all
theorem ctrl24Y_mulVec_ket01 (a φ : Fin 2 → ℂ) :
    ctrl24Y *ᵥ kronVec (kronVec a ket01) φ = kronVec (kronVec a ket01) φ := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all
theorem ctrl24Y_mulVec_ket10 (a φ : Fin 2 → ℂ) :
    ctrl24Y *ᵥ kronVec (kronVec a ket10) φ = kronVec (kronVec a ket10) (pauliY *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all
theorem ctrl24Y_mulVec_ket11 (a φ : Fin 2 → ℂ) :
    ctrl24Y *ᵥ kronVec (kronVec a ket11) φ = kronVec (kronVec a ket11) (pauliY *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all

theorem ctrl34Y_mulVec_ket00 (a φ : Fin 2 → ℂ) :
    ctrl34Y *ᵥ kronVec (kronVec a ket00) φ = kronVec (kronVec a ket00) φ := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all
theorem ctrl34Y_mulVec_ket01 (a φ : Fin 2 → ℂ) :
    ctrl34Y *ᵥ kronVec (kronVec a ket01) φ = kronVec (kronVec a ket01) (pauliY *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all
theorem ctrl34Y_mulVec_ket10 (a φ : Fin 2 → ℂ) :
    ctrl34Y *ᵥ kronVec (kronVec a ket10) φ = kronVec (kronVec a ket10) φ := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all
theorem ctrl34Y_mulVec_ket11 (a φ : Fin 2 → ℂ) :
    ctrl34Y *ᵥ kronVec (kronVec a ket11) φ = kronVec (kronVec a ket11) (pauliY *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.2 = 1) pauliY *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, _, k3⟩ hq ↦ by fin_cases k3 <;> simp_all

theorem ctrl24X_mulVec_ket00 (a φ : Fin 2 → ℂ) :
    ctrl24X *ᵥ kronVec (kronVec a ket00) φ = kronVec (kronVec a ket00) φ := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all
theorem ctrl24X_mulVec_ket01 (a φ : Fin 2 → ℂ) :
    ctrl24X *ᵥ kronVec (kronVec a ket01) φ = kronVec (kronVec a ket01) φ := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec_not _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all
theorem ctrl24X_mulVec_ket10 (a φ : Fin 2 → ℂ) :
    ctrl24X *ᵥ kronVec (kronVec a ket10) φ = kronVec (kronVec a ket10) (pauliX *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all
theorem ctrl24X_mulVec_ket11 (a φ : Fin 2 → ℂ) :
    ctrl24X *ᵥ kronVec (kronVec a ket11) φ = kronVec (kronVec a ket11) (pauliX *ᵥ φ) := by
  change ancCtrlGate (fun q ↦ q.2.1 = 1) pauliX *ᵥ _ = _
  exact ancCtrlGate_mulVec_kronVec _ _ _ _ fun ⟨_, k2, _⟩ hq ↦ by fin_cases k2 <;> simp_all

/-- Four-qubit gate `I ⊗ Q_U` encoding Pauli-conjugated calls to `U`. -/
def gateQU (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit4 Qubit4 ℂ :=
  (ctrl34X * ctrl24Y) * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * (ctrl24Y * ctrl34X)

theorem gateQU_def (U : Matrix (Fin 2) (Fin 2) ℂ) :
    gateQU U = (ctrl34X * ctrl24Y) * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * (ctrl24Y * ctrl34X) :=
  (rfl)

theorem gateQU_mem_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    gateQU U ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  rw [gateQU_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ ctrl34X_mem_unitary ctrl24Y_mem_unitary)
    (Matrix.kronecker_mem_unitary (Submonoid.one_mem _) hU))
    (Submonoid.mul_mem _ ctrl24Y_mem_unitary ctrl34X_mem_unitary)

theorem gateQU_smul (α : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    gateQU (α • U) = α • gateQU U := by
  rw [gateQU_def, gateQU_def, Matrix.kronecker_smul, mul_smul_comm, smul_mul_assoc]

theorem gateQU_mulVec_ket00 (U : Matrix (Fin 2) (Fin 2) ℂ) (a φ : Fin 2 → ℂ) :
    gateQU U *ᵥ kronVec (kronVec a ket00) φ = kronVec (kronVec a ket00) (U *ᵥ φ) := by
  simp only [gateQU_def, mul_assoc, ← Matrix.mulVec_mulVec]
  rw [ctrl34X_mulVec_ket00, ctrl24Y_mulVec_ket00, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    ctrl24Y_mulVec_ket00, ctrl34X_mulVec_ket00]

theorem gateQU_mulVec_ket01 (U : Matrix (Fin 2) (Fin 2) ℂ) (a φ : Fin 2 → ℂ) :
    gateQU U *ᵥ kronVec (kronVec a ket01) φ =
      kronVec (kronVec a ket01) ((pauliX * U * pauliX) *ᵥ φ) := by
  simp only [gateQU_def, mul_assoc, ← Matrix.mulVec_mulVec]
  rw [ctrl34X_mulVec_ket01, ctrl24Y_mulVec_ket01, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    ctrl24Y_mulVec_ket01, ctrl34X_mulVec_ket01]

theorem gateQU_mulVec_ket10 (U : Matrix (Fin 2) (Fin 2) ℂ) (a φ : Fin 2 → ℂ) :
    gateQU U *ᵥ kronVec (kronVec a ket10) φ =
      kronVec (kronVec a ket10) ((pauliY * U * pauliY) *ᵥ φ) := by
  simp only [gateQU_def, mul_assoc, ← Matrix.mulVec_mulVec]
  rw [ctrl34X_mulVec_ket10, ctrl24Y_mulVec_ket10, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    ctrl24Y_mulVec_ket10, ctrl34X_mulVec_ket10]

theorem gateQU_mulVec_ket11 (U : Matrix (Fin 2) (Fin 2) ℂ) (a φ : Fin 2 → ℂ) :
    gateQU U *ᵥ kronVec (kronVec a ket11) φ =
      kronVec (kronVec a ket11) ((pauliZ * U * pauliZ) *ᵥ φ) := by
  conv_lhs => simp only [gateQU_def, mul_assoc, ← Matrix.mulVec_mulVec]
  rw [ctrl34X_mulVec_ket11, ctrl24Y_mulVec_ket11, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    ctrl24Y_mulVec_ket11, ctrl34X_mulVec_ket11]
  have hZ : pauliX * (pauliY * (U * (pauliY * pauliX))) = pauliZ * U * pauliZ := by
    rw [← mul_assoc pauliX pauliY _, ← mul_assoc (pauliX * pauliY) U _,
      pauliX_mul_pauliY, pauliY_mul_pauliX]
    simp [smul_smul]
  congr 1; simp only [Matrix.mulVec_mulVec]; rw [hZ]

/-- Action of `gateQU U` on computational basis states of qubits `(2, 3)`. -/
theorem gateQU_action (U : Matrix (Fin 2) (Fin 2) ℂ) (a φ : Fin 2 → ℂ) :
    gateQU U *ᵥ kronVec (kronVec a ket00) φ = kronVec (kronVec a ket00) (U *ᵥ φ) ∧
    gateQU U *ᵥ kronVec (kronVec a ket01) φ =
      kronVec (kronVec a ket01) ((pauliX * U * pauliX) *ᵥ φ) ∧
    gateQU U *ᵥ kronVec (kronVec a ket10) φ =
      kronVec (kronVec a ket10) ((pauliY * U * pauliY) *ᵥ φ) ∧
    gateQU U *ᵥ kronVec (kronVec a ket11) φ =
      kronVec (kronVec a ket11) ((pauliZ * U * pauliZ) *ᵥ φ) :=
  ⟨gateQU_mulVec_ket00 U a φ, gateQU_mulVec_ket01 U a φ,
    gateQU_mulVec_ket10 U a φ, gateQU_mulVec_ket11 U a φ⟩

/-- Four-qubit gate `I ⊗ ctrl0NegZ ⊗ I`. -/
def gateC0NegZ4 : Matrix Qubit4 Qubit4 ℂ :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ctrl0NegZ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem gateC0NegZ4_def : gateC0NegZ4 =
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ctrl0NegZ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)
theorem gateC0NegZ4_mem_unitary : gateC0NegZ4 ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  Matrix.kronecker_mem_unitary
    (Matrix.kronecker_mem_unitary (Submonoid.one_mem _) ctrl0NegZ_mem_unitary)
    (Submonoid.one_mem _)

/-- Four-qubit gate `I ⊗ H ⊗ H ⊗ I`. -/
def gateH23 : Matrix Qubit4 Qubit4 ℂ :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (hadamardH ⊗ₖ hadamardH)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem gateH23_def : gateH23 = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (hadamardH ⊗ₖ hadamardH)) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)
theorem gateH23_mem_unitary : gateH23 ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  Matrix.kronecker_mem_unitary
    (Matrix.kronecker_mem_unitary (Submonoid.one_mem _)
      (Matrix.kronecker_mem_unitary hadamardH_mem_unitary hadamardH_mem_unitary))
    (Submonoid.one_mem _)

/-- Four-qubit Pauli-`X` gate on qubit 1. -/
def gateX1 : Matrix Qubit4 Qubit4 ℂ :=
  (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem gateX1_def : gateX1 = (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)
theorem gateX1_mem_unitary : gateX1 ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  Matrix.kronecker_mem_unitary
    (Matrix.kronecker_mem_unitary pauliX_mem_unitary (Submonoid.one_mem _)) (Submonoid.one_mem _)

/-- Four-qubit lifting `G ⊗ I` of `gateG F`. -/
def gateG4 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix Qubit4 Qubit4 ℂ :=
  gateG F ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem gateG4_def (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    gateG4 F = gateG F ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)
theorem gateG4_mem_unitary {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    gateG4 F ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  Matrix.kronecker_mem_unitary (gateG_mem_unitary hF) (Submonoid.one_mem _)
theorem gateG4_conjTranspose (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (gateG4 F)ᴴ = (gateG F)ᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [gateG4_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

private lemma conjTranspose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M ∈ Matrix.unitaryGroup n ℂ) :
    Mᴴ ∈ Matrix.unitaryGroup n ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hM)

/-- 4-slot unitary inversion circuit `C_IV(U)` parameterized by two-qubit gate `F`. -/
def circuitC4Of (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit4 Qubit4 ℂ :=
  ctrl24X * ctrl34Y * gateH23 *
    (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateC0NegZ4 * gateQU U *
    (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateQU U * gateH23

theorem circuitC4Of_def (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    circuitC4Of F U =
      ctrl24X * ctrl34Y * gateH23 *
        (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateC0NegZ4 * gateQU U *
        (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateQU U * gateH23 := (rfl)

theorem circuitC4Of_mem_unitary {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    circuitC4Of F U ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  rw [circuitC4Of_def]
  have hG4 := gateG4_mem_unitary hF
  have hG4d := conjTranspose_mem_unitaryGroup hG4
  have hQ := gateQU_mem_unitary hU
  iterate 14 apply Submonoid.mul_mem _
  all_goals first
    | exact ctrl24X_mem_unitary | exact ctrl34Y_mem_unitary | exact gateH23_mem_unitary
    | exact hG4d | exact hQ | exact gateX1_mem_unitary | exact hG4 | exact gateC0NegZ4_mem_unitary

theorem circuitC4Of_smul (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (α : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    circuitC4Of F (α • U) = α ^ 4 • circuitC4Of F U := by
  rw [circuitC4Of_def, circuitC4Of_def, gateQU_smul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]; congr 1; ring

/-- 5-slot ancilla-resetting unitary inversion circuit `C_V(U)` parameterized by `F`. -/
def circuitC5Of (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit4 Qubit4 ℂ :=
  gateH23 * gateQU U *
    (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateC0NegZ4 * gateQU U *
    (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateQU U * gateH23

theorem circuitC5Of_def (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    circuitC5Of F U =
      gateH23 * gateQU U *
        (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateC0NegZ4 * gateQU U *
        (gateG4 F)ᴴ * gateQU U * gateX1 * gateG4 F * gateQU U * gateH23 := (rfl)

theorem circuitC5Of_mem_unitary {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    circuitC5Of F U ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  rw [circuitC5Of_def]
  have hG4 := gateG4_mem_unitary hF
  have hG4d := conjTranspose_mem_unitaryGroup hG4
  have hQ := gateQU_mem_unitary hU
  iterate 13 apply Submonoid.mul_mem _
  all_goals first
    | exact gateH23_mem_unitary | exact hQ | exact hG4d | exact gateX1_mem_unitary
    | exact hG4 | exact gateC0NegZ4_mem_unitary

theorem circuitC5Of_smul (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (α : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    circuitC5Of F (α • U) = α ^ 5 • circuitC5Of F U := by
  rw [circuitC5Of_def, circuitC5Of_def, gateQU_smul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]; congr 1; ring

/-- The 5 unitary comb teeth realizing `circuitC4Of F`. -/
def teethC4 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Fin 5 → Matrix Qubit4 Qubit4 ℂ
  | 0 => (ctrl24Y * ctrl34X) * gateH23
  | 1 => (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * (ctrl34X * ctrl24Y)
  | 2 => (ctrl24Y * ctrl34X) * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y)
  | 3 => (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * gateC0NegZ4 * (ctrl34X * ctrl24Y)
  | 4 => ctrl24X * ctrl34Y * gateH23 * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y)

theorem teethC4_zero (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC4 F 0 = (ctrl24Y * ctrl34X) * gateH23 := (rfl)
theorem teethC4_one (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC4 F 1 = (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * (ctrl34X * ctrl24Y) := (rfl)
theorem teethC4_two (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC4 F 2 = (ctrl24Y * ctrl34X) * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y) := (rfl)
theorem teethC4_three (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC4 F 3 =
      (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * gateC0NegZ4 * (ctrl34X * ctrl24Y) := (rfl)
theorem teethC4_four (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC4 F 4 = ctrl24X * ctrl34Y * gateH23 * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y) := (rfl)

theorem teethC4_mem_unitary (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ∀ k : Fin 5, teethC4 F k ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  have hG4 := gateG4_mem_unitary hF
  have hG4d := conjTranspose_mem_unitaryGroup hG4
  have henc := Submonoid.mul_mem _ ctrl24Y_mem_unitary ctrl34X_mem_unitary
  have hdec := Submonoid.mul_mem _ ctrl34X_mem_unitary ctrl24Y_mem_unitary
  let m {A B : Matrix Qubit4 Qubit4 ℂ} (hA : A ∈ Matrix.unitaryGroup Qubit4 ℂ)
      (hB : B ∈ Matrix.unitaryGroup Qubit4 ℂ) := Submonoid.mul_mem _ hA hB
  intro k; fin_cases k <;> dsimp [teethC4]
  · exact m henc gateH23_mem_unitary
  · exact m (m (m henc gateX1_mem_unitary) hG4) hdec
  · exact m (m henc hG4d) hdec
  · exact m (m (m (m henc gateX1_mem_unitary) hG4) gateC0NegZ4_mem_unitary) hdec
  · exact m (m (m (m ctrl24X_mem_unitary ctrl34Y_mem_unitary) gateH23_mem_unitary) hG4d) hdec

theorem unitaryChainOp_teethC4 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    QuantumInformation.unitaryChainOp (teethC4 F) (fun _ ↦ U) = circuitC4Of F U := by
  rw [QuantumInformation.unitaryChainOp_def]
  simp only [QuantumInformation.unitaryChainOpPrefix_succ,
    QuantumInformation.unitaryChainOpPrefix_zero]
  change teethC4 F 4 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
      (teethC4 F 3 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
        (teethC4 F 2 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
          (teethC4 F 1 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * teethC4 F 0))))))) =
    circuitC4Of F U
  simp only [teethC4_zero, teethC4_one, teethC4_two, teethC4_three, teethC4_four,
    circuitC4Of_def, gateQU_def, mul_assoc]

/-- 4-slot sequential quantum comb realizing `circuitC4Of F`. -/
def combC4Of (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    QuantumInformation.SequentialComb 4 (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (fun _ ↦ Anc3) :=
  QuantumInformation.SequentialComb.ofUnitaryTeeth
    (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
    (teethC4 F) (teethC4_mem_unitary F hF)

theorem combC4Of_def (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    combC4Of F hF = QuantumInformation.SequentialComb.ofUnitaryTeeth
      (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
      (teethC4 F) (teethC4_mem_unitary F hF) := (rfl)

/-- The 6 unitary comb teeth realizing `circuitC5Of F`. -/
def teethC5 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Fin 6 → Matrix Qubit4 Qubit4 ℂ
  | 0 => (ctrl24Y * ctrl34X) * gateH23
  | 1 => (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * (ctrl34X * ctrl24Y)
  | 2 => (ctrl24Y * ctrl34X) * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y)
  | 3 => (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * gateC0NegZ4 * (ctrl34X * ctrl24Y)
  | 4 => (ctrl24Y * ctrl34X) * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y)
  | 5 => gateH23 * (ctrl34X * ctrl24Y)

theorem teethC5_zero (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC5 F 0 = (ctrl24Y * ctrl34X) * gateH23 := (rfl)
theorem teethC5_one (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC5 F 1 = (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * (ctrl34X * ctrl24Y) := (rfl)
theorem teethC5_two (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC5 F 2 = (ctrl24Y * ctrl34X) * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y) := (rfl)
theorem teethC5_three (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC5 F 3 =
      (ctrl24Y * ctrl34X) * gateX1 * gateG4 F * gateC0NegZ4 * (ctrl34X * ctrl24Y) := (rfl)
theorem teethC5_four (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC5 F 4 = (ctrl24Y * ctrl34X) * (gateG4 F)ᴴ * (ctrl34X * ctrl24Y) := (rfl)
theorem teethC5_five (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    teethC5 F 5 = gateH23 * (ctrl34X * ctrl24Y) := (rfl)

theorem teethC5_mem_unitary (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ∀ k : Fin 6, teethC5 F k ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  have hG4 := gateG4_mem_unitary hF
  have hG4d := conjTranspose_mem_unitaryGroup hG4
  have henc := Submonoid.mul_mem _ ctrl24Y_mem_unitary ctrl34X_mem_unitary
  have hdec := Submonoid.mul_mem _ ctrl34X_mem_unitary ctrl24Y_mem_unitary
  let m {A B : Matrix Qubit4 Qubit4 ℂ} (hA : A ∈ Matrix.unitaryGroup Qubit4 ℂ)
      (hB : B ∈ Matrix.unitaryGroup Qubit4 ℂ) := Submonoid.mul_mem _ hA hB
  intro k; fin_cases k <;> dsimp [teethC5]
  · exact m henc gateH23_mem_unitary
  · exact m (m (m henc gateX1_mem_unitary) hG4) hdec
  · exact m (m henc hG4d) hdec
  · exact m (m (m (m henc gateX1_mem_unitary) hG4) gateC0NegZ4_mem_unitary) hdec
  · exact m (m henc hG4d) hdec
  · exact m gateH23_mem_unitary hdec

theorem unitaryChainOp_teethC5 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    QuantumInformation.unitaryChainOp (teethC5 F) (fun _ ↦ U) = circuitC5Of F U := by
  rw [QuantumInformation.unitaryChainOp_def]
  simp only [QuantumInformation.unitaryChainOpPrefix_succ,
    QuantumInformation.unitaryChainOpPrefix_zero]
  change teethC5 F 5 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
      (teethC5 F 4 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
        (teethC5 F 3 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
          (teethC5 F 2 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
            (teethC5 F 1 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * teethC5 F 0))))))))) =
    circuitC5Of F U
  simp only [teethC5_zero, teethC5_one, teethC5_two, teethC5_three, teethC5_four, teethC5_five,
    circuitC5Of_def, gateQU_def, mul_assoc]

/-- 5-slot sequential quantum comb realizing `circuitC5Of F`. -/
def combC5Of (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    QuantumInformation.SequentialComb 5 (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (fun _ ↦ Anc3) :=
  QuantumInformation.SequentialComb.ofUnitaryTeeth
    (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
    (teethC5 F) (teethC5_mem_unitary F hF)

theorem combC5Of_def (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    combC5Of F hF = QuantumInformation.SequentialComb.ofUnitaryTeeth
      (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
      (teethC5 F) (teethC5_mem_unitary F hF) := (rfl)

/-- Concrete 4-slot unitary inversion circuit `C_IV(U)` instantiated at `concreteGateF`. -/
def circuitC4 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit4 Qubit4 ℂ :=
  circuitC4Of concreteGateF U
theorem circuitC4_def (U : Matrix (Fin 2) (Fin 2) ℂ) :
    circuitC4 U = circuitC4Of concreteGateF U := (rfl)
theorem circuitC4_mem_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    circuitC4 U ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  circuitC4Of_mem_unitary concreteGateF_mem_unitary hU

/-- Concrete 5-slot unitary inversion circuit `C_V(U)` instantiated at `concreteGateF`. -/
def circuitC5 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Qubit4 Qubit4 ℂ :=
  circuitC5Of concreteGateF U
theorem circuitC5_def (U : Matrix (Fin 2) (Fin 2) ℂ) :
    circuitC5 U = circuitC5Of concreteGateF U := (rfl)
theorem circuitC5_mem_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    circuitC5 U ∈ Matrix.unitaryGroup Qubit4 ℂ :=
  circuitC5Of_mem_unitary concreteGateF_mem_unitary hU

/-- Concrete 4-slot sequential comb realizing `circuitC4`. -/
def combC4 : QuantumInformation.SequentialComb 4 (Fin 2) (Fin 2) (fun _ ↦ Fin 2)
    (fun _ ↦ Fin 2) (fun _ ↦ Anc3) :=
  combC4Of concreteGateF concreteGateF_mem_unitary
theorem combC4_def : combC4 = combC4Of concreteGateF concreteGateF_mem_unitary := (rfl)

/-- Concrete 5-slot sequential comb realizing `circuitC5`. -/
def combC5 : QuantumInformation.SequentialComb 5 (Fin 2) (Fin 2) (fun _ ↦ Fin 2)
    (fun _ ↦ Fin 2) (fun _ ↦ Anc3) :=
  combC5Of concreteGateF concreteGateF_mem_unitary
theorem combC5_def : combC5 = combC5Of concreteGateF concreteGateF_mem_unitary := (rfl)

end GatesAndCircuits

end Papers.arxiv_2403_03761

end
