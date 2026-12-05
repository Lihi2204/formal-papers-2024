module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Xiong, Jianzhou Liu, "The Role of
   Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue
   Distributions", arXiv:2410.18592, https://arxiv.org/abs/2410.18592. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18592.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spin States, Pauli Representation Tensors, and Classicality

This module formalizes the quantum-information constructions and spin-state classicality results
from Sections 2.2 and 4 of Xiong and Liu, *The Role of Tensor-Generated Matrices in Analyzing
Spin State Classicality and Tensor H-Eigenvalue Distributions* (`arXiv:2410.18592`), using
standard Lean axioms.

## Main declarations

* `pauli4`, `pauliTensorOp`, `qubitPermMatrix`, `symmetrizerMatrix`: Pauli basis operators and
  symmetrization on the `m`-qubit space `(ℂ^2)^{⊗ m}`.
* `IsSpinState`, `symmetrizer_conj_eq_self_iff`: spin-`j` density matrices (`m = 2j` symmetric
  qubits).
* `spinRepTensor`, `pauli_expansion`, `spinRepTensor_eq_iff_eq`, `spinRepTensor_isSymmetric`,
  `spinRepTensor_zero`, `spinRepTensor_sum_two_pauli_eq_one`: representation tensor `𝒜(ρ)` and its
  symmetry, normalization, and Pauli-SWAP trace identity.
* `blochVec4`, `qubitBlochVec`, `qubitCoherentState`, `spinCoherentDensity`,
  `IsClassicalSpinState`, `exists_unit_spinor_qubitBlochVec_eq`,
  `isClassicalSpinState_implies_tensor_decomp`: spin coherent states and classicality.
* `isClassicalSpinState_two_of_isPositiveSemidefiniteTensor`: the Giraud–Braun–Braun theorem for
  spin-1 (`m = 2`) states via spectral chord decomposition.
* `tgmWeight_zero_zero_ge_of_isSpinState`, `tensorGeneratedMatrix_zero_zero_nonpos_of_isSpinState`:
  exact higher-spin (`m ≥ 4`) obstruction showing `(A(𝒜(ρ)))_{00} ≤ 0`.
* `maxMixedSpinOne`, `coherentZSpinOne`, `tensorGeneratedMatrix_copositive`: spin-1 witnesses
  and copositivity of entrywise nonnegative tensor-generated matrices.
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2410_18592

section PauliAndSymmetricSpace

/-- The four `2 × 2` Pauli matrices `σ_0 = I, σ_1 = X, σ_2 = Y, σ_3 = Z`. -/
def pauli4 (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

theorem pauli4_def (μ : Fin 4) :
    pauli4 μ = match μ with
      | 0 => !![1, 0; 0, 1]
      | 1 => !![0, 1; 1, 0]
      | 2 => !![0, -Complex.I; Complex.I, 0]
      | 3 => !![1, 0; 0, -1] := by rfl

@[simp] theorem pauli4_zero : pauli4 0 = !![1, 0; 0, 1] := by rfl
@[simp] theorem pauli4_one : pauli4 1 = !![0, 1; 1, 0] := by rfl
@[simp] theorem pauli4_two : pauli4 2 = !![0, -Complex.I; Complex.I, 0] := by rfl
@[simp] theorem pauli4_three : pauli4 3 = !![1, 0; 0, -1] := by rfl

private theorem pauli4_zero_apply (x y : Fin 2) :
    pauli4 0 x y = if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> simp

/-- Each Pauli matrix `σ_μ` is Hermitian. -/
theorem pauli4_isHermitian (μ : Fin 4) : (pauli4 μ).IsHermitian := by
  ext i j; fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Each Pauli matrix squares to the identity: `σ_μ^2 = I`. -/
theorem pauli4_mul_self (μ : Fin 4) : pauli4 μ * pauli4 μ = 1 := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Trace orthogonality of Pauli matrices: `Tr(σ_μ σ_ν) = 2 δ_{μν}`. -/
theorem pauli4_trace_mul (μ ν : Fin 4) :
    (pauli4 μ * pauli4 ν).trace = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Single-qubit Pauli completeness identity. -/
theorem pauli4_completeness (b₁ c₁ b₂ c₂ : Fin 2) :
    ∑ μ : Fin 4, pauli4 μ b₁ c₁ * pauli4 μ c₂ b₂ =
      if b₁ = b₂ ∧ c₁ = c₂ then (2 : ℂ) else 0 := by
  fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
    simp [Fin.sum_univ_four] <;> ring

/-- Two-qubit Pauli SWAP identity:
`∑_{a=1}^3 (σ_a)_{b₁, c₁} (σ_a)_{b₂, c₂} = 2 δ_{b₁, c₂} δ_{b₂, c₁} - δ_{b₁, c₁} δ_{b₂, c₂}`. -/
theorem pauli4_swap_sum (b₁ c₁ b₂ c₂ : Fin 2) :
    ∑ a : Fin 3, pauli4 a.succ b₁ c₁ * pauli4 a.succ b₂ c₂ =
      (if b₁ = c₂ ∧ b₂ = c₁ then (2 : ℂ) else 0) -
        (if b₁ = c₁ ∧ b₂ = c₂ then (1 : ℂ) else 0) := by
  fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
    simp [Fin.sum_univ_three] <;> ring

/-- Tensor product `σ_{idx 0} ⊗ ⋯ ⊗ σ_{idx (m-1)}` on `(ℂ^2)^{⊗ m}`. -/
def pauliTensorOp (m : ℕ) (idx : Fin m → Fin 4) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun b c ↦ ∏ k : Fin m, pauli4 (idx k) (b k) (c k)

theorem pauliTensorOp_def (m : ℕ) (idx : Fin m → Fin 4) :
    pauliTensorOp m idx = fun b c ↦ ∏ k : Fin m, pauli4 (idx k) (b k) (c k) := by rfl

@[simp]
theorem pauliTensorOp_apply (m : ℕ) (idx : Fin m → Fin 4) (b c : Fin m → Fin 2) :
    pauliTensorOp m idx b c = ∏ k : Fin m, pauli4 (idx k) (b k) (c k) := by rfl

/-- Every Pauli tensor operator is Hermitian. -/
theorem pauliTensorOp_isHermitian (m : ℕ) (idx : Fin m → Fin 4) :
    (pauliTensorOp m idx).IsHermitian := by
  ext b c
  simp only [Matrix.conjTranspose_apply, pauliTensorOp_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h := congrFun (congrFun (pauli4_isHermitian (idx k)).eq (b k)) (c k)
  simpa [Matrix.conjTranspose_apply] using h

/-- The all-zero Pauli tensor operator is the identity matrix. -/
theorem pauliTensorOp_zero (m : ℕ) : pauliTensorOp m 0 = 1 := by
  ext b c
  simp only [pauliTensorOp_apply, Pi.zero_apply, pauli4_zero_apply, Matrix.one_apply]
  by_cases h : b = c
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin m, b k ≠ c k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Qubit permutation unitary `U_σ` on `(ℂ^2)^{⊗ m}` defined by `(U_σ)_{b,c} = δ_{b ∘ σ, c}`. -/
def qubitPermMatrix (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun b c ↦ if b ∘ σ = c then 1 else 0

theorem qubitPermMatrix_def (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    qubitPermMatrix m σ = fun b c ↦ if b ∘ σ = c then 1 else 0 := by rfl

@[simp]
theorem qubitPermMatrix_apply (m : ℕ) (σ : Equiv.Perm (Fin m)) (b c : Fin m → Fin 2) :
    qubitPermMatrix m σ b c = if b ∘ σ = c then 1 else 0 := by rfl

theorem qubitPermMatrix_mul_apply (m : ℕ) (σ : Equiv.Perm (Fin m))
    (M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (b c : Fin m → Fin 2) :
    (qubitPermMatrix m σ * M) b c = M (b ∘ σ) c := by
  simp [Matrix.mul_apply]

theorem qubitPermMatrix_conjTranspose (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (qubitPermMatrix m σ)ᴴ = qubitPermMatrix m σ.symm := by
  ext b c
  simp only [Matrix.conjTranspose_apply, qubitPermMatrix_apply]
  have hiff : c ∘ σ = b ↔ b ∘ σ.symm = c :=
    ⟨fun h ↦ funext fun k ↦ by rw [← h]; simp, fun h ↦ funext fun k ↦ by rw [← h]; simp⟩
  by_cases h : c ∘ σ = b <;> simp [h, ← hiff]

theorem mul_qubitPermMatrix_conjTranspose_apply (m : ℕ) (σ : Equiv.Perm (Fin m))
    (M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (b c : Fin m → Fin 2) :
    (M * (qubitPermMatrix m σ)ᴴ) b c = M b (c ∘ σ) := by
  rw [qubitPermMatrix_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (c ∘ σ)]
  · simp [Function.comp_assoc]
  · intro d _ hd
    have hne : d ∘ σ.symm ≠ c := fun h ↦ hd (funext fun k ↦ by rw [← h]; simp)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem qubitPermMatrix_mul_qubitPermMatrix (m : ℕ) (σ τ : Equiv.Perm (Fin m)) :
    qubitPermMatrix m σ * qubitPermMatrix m τ = qubitPermMatrix m (σ * τ) := by
  ext b c; rw [qubitPermMatrix_mul_apply]; rfl

/-- Permuting the Pauli multi-index conjugates `pauliTensorOp` by `qubitPermMatrix`. -/
theorem pauliTensorOp_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) (idx : Fin m → Fin 4) :
    pauliTensorOp m (idx ∘ σ) =
      (qubitPermMatrix m σ)ᴴ * pauliTensorOp m idx * qubitPermMatrix m σ := by
  ext b c
  rw [qubitPermMatrix_conjTranspose, Matrix.mul_assoc, qubitPermMatrix_mul_apply]
  have hright :
      (pauliTensorOp m idx * qubitPermMatrix m σ) (b ∘ σ.symm) c =
        pauliTensorOp m idx (b ∘ σ.symm) (c ∘ σ.symm) := by
    simpa [qubitPermMatrix_conjTranspose] using
      mul_qubitPermMatrix_conjTranspose_apply m σ.symm (pauliTensorOp m idx) (b ∘ σ.symm) c
  rw [hright, pauliTensorOp_apply, pauliTensorOp_apply]
  simpa using Equiv.prod_comp σ fun k ↦ pauli4 (idx k) (b (σ.symm k)) (c (σ.symm k))

/-- Symmetrizer `P = (1 / m!) ∑_{σ ∈ S_m} U_σ` onto the symmetric subspace `Sym^m(ℂ^2)`. -/
noncomputable def symmetrizerMatrix (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  ((Nat.factorial m : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), qubitPermMatrix m σ

theorem symmetrizerMatrix_def (m : ℕ) :
    symmetrizerMatrix m =
      ((Nat.factorial m : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), qubitPermMatrix m σ := by rfl

theorem qubitPermMatrix_mul_symmetrizerMatrix (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    qubitPermMatrix m τ * symmetrizerMatrix m = symmetrizerMatrix m := by
  rw [symmetrizerMatrix_def, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun σ _ ↦ qubitPermMatrix_mul_qubitPermMatrix m τ σ]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ qubitPermMatrix m σ)

theorem symmetrizerMatrix_isHermitian (m : ℕ) : (symmetrizerMatrix m).IsHermitian := by
  rw [Matrix.IsHermitian, symmetrizerMatrix_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hstar : star ((Nat.factorial m : ℂ)⁻¹) = (Nat.factorial m : ℂ)⁻¹ := by simp
  rw [hstar]
  congr 1
  rw [Finset.sum_congr rfl fun σ _ ↦ qubitPermMatrix_conjTranspose m σ]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun σ ↦ qubitPermMatrix m σ)

theorem symmetrizerMatrix_mul_self (m : ℕ) :
    symmetrizerMatrix m * symmetrizerMatrix m = symmetrizerMatrix m := by
  nth_rw 1 [symmetrizerMatrix_def]
  rw [Matrix.smul_mul, Matrix.sum_mul,
    Finset.sum_congr rfl fun σ _ ↦ qubitPermMatrix_mul_symmetrizerMatrix m σ,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, Fintype.card_perm,
    Fintype.card_fin, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    one_smul]

/-- A Hermitian operator on `(ℂ^2)^{⊗ m}` is supported on the symmetric subspace
(`P ρ Pᴴ = ρ`) if and only if it is left-invariant under all qubit permutations. -/
theorem symmetrizer_conj_eq_self_iff {m : ℕ}
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    symmetrizerMatrix m * ρ * (symmetrizerMatrix m)ᴴ = ρ ↔
      ∀ (σ : Equiv.Perm (Fin m)) (b c : Fin m → Fin 2), ρ (b ∘ σ) c = ρ b c := by
  constructor
  · intro hP σ b c
    have hU : qubitPermMatrix m σ * ρ = ρ := by
      calc
        qubitPermMatrix m σ * ρ
          = (qubitPermMatrix m σ * symmetrizerMatrix m) * ρ * (symmetrizerMatrix m)ᴴ := by
              nth_rw 1 [← hP]; simp only [Matrix.mul_assoc]
        _ = symmetrizerMatrix m * ρ * (symmetrizerMatrix m)ᴴ := by
              rw [qubitPermMatrix_mul_symmetrizerMatrix]
        _ = ρ := hP
    simpa [qubitPermMatrix_mul_apply] using congrFun (congrFun hU b) c
  · intro hinv
    have hU : ∀ σ : Equiv.Perm (Fin m), qubitPermMatrix m σ * ρ = ρ := fun σ ↦ by
      ext b c; rw [qubitPermMatrix_mul_apply]; exact hinv σ b c
    have hPleft : symmetrizerMatrix m * ρ = ρ := by
      rw [symmetrizerMatrix_def, Matrix.smul_mul, Matrix.sum_mul,
        Finset.sum_congr rfl fun σ _ ↦ hU σ, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, Fintype.card_perm, Fintype.card_fin, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]
    have hPright : ρ * (symmetrizerMatrix m)ᴴ = ρ := by
      rw [← hρ.eq, ← Matrix.conjTranspose_mul, hPleft, hρ.eq]
    rw [hPleft, hPright]

/-- A spin-`j` density matrix (`m = 2j` symmetric qubits): positive semidefinite, unit trace,
and supported on the symmetric subspace `Sym^m(ℂ^2)`. -/
def IsSpinState (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∀ (σ : Equiv.Perm (Fin m)) (b c : Fin m → Fin 2), ρ (b ∘ σ) c = ρ b c

theorem isSpinState_def (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    IsSpinState m ρ ↔
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
        ∀ (σ : Equiv.Perm (Fin m)) (b c : Fin m → Fin 2), ρ (b ∘ σ) c = ρ b c := by rfl

theorem IsSpinState.posSemidef {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : IsSpinState m ρ) : ρ.PosSemidef := hρ.1
theorem IsSpinState.isHermitian {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : IsSpinState m ρ) : ρ.IsHermitian := hρ.1.isHermitian
theorem IsSpinState.trace_eq_one {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : IsSpinState m ρ) : ρ.trace = 1 := hρ.2.1
theorem IsSpinState.perm_left {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : IsSpinState m ρ) (σ : Equiv.Perm (Fin m)) (b c : Fin m → Fin 2) :
    ρ (b ∘ σ) c = ρ b c := hρ.2.2 σ b c

theorem IsSpinState.perm_right {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : IsSpinState m ρ) (σ : Equiv.Perm (Fin m)) (b c : Fin m → Fin 2) :
    ρ b (c ∘ σ) = ρ b c := by
  have h1 := congrFun (congrFun hρ.isHermitian.eq b) (c ∘ σ)
  have h2 := congrFun (congrFun hρ.isHermitian.eq b) c
  simp only [Matrix.conjTranspose_apply] at h1 h2
  rw [← h1, hρ.perm_left σ c b, h2]

theorem IsSpinState.qubitPermMatrix_mul {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : IsSpinState m ρ) (σ : Equiv.Perm (Fin m)) : qubitPermMatrix m σ * ρ = ρ := by
  ext b c; rw [qubitPermMatrix_mul_apply]; exact hρ.perm_left σ b c

theorem IsSpinState.mul_qubitPermMatrix_conjTranspose {m : ℕ}
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsSpinState m ρ)
    (σ : Equiv.Perm (Fin m)) : ρ * (qubitPermMatrix m σ)ᴴ = ρ := by
  ext b c; rw [mul_qubitPermMatrix_conjTranspose_apply]; exact hρ.perm_right σ b c

end PauliAndSymmetricSpace

section RepresentationTensor

/-- Representation tensor `𝒜(ρ) ∈ ℝ^{[m × 4]}` of an `m`-qubit operator `ρ`
(eq. `\eqref{eqOc3}`): `(𝒜(ρ))_{idx} = Re(Tr(ρ σ_{idx}))`. -/
noncomputable def spinRepTensor (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    Hypermatrix m (Fin 4) ℝ :=
  fun idx ↦ ((ρ * pauliTensorOp m idx).trace).re

theorem spinRepTensor_def (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    spinRepTensor m ρ = fun idx ↦ ((ρ * pauliTensorOp m idx).trace).re := by rfl

@[simp]
theorem spinRepTensor_apply (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (idx : Fin m → Fin 4) :
    spinRepTensor m ρ idx = ((ρ * pauliTensorOp m idx).trace).re := by rfl

/-- For any Hermitian `ρ`, `Tr(ρ σ_{idx})` is purely real. -/
theorem spinRepTensor_trace_im_eq_zero {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : ρ.IsHermitian) (idx : Fin m → Fin 4) :
    ((ρ * pauliTensorOp m idx).trace).im = 0 := by
  have hstar : star (ρ * pauliTensorOp m idx).trace = (ρ * pauliTensorOp m idx).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      (pauliTensorOp_isHermitian m idx).eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Casting `spinRepTensor m ρ idx` to `ℂ` recovers `Tr(ρ σ_{idx})` for Hermitian `ρ`. -/
theorem ofReal_spinRepTensor {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : ρ.IsHermitian) (idx : Fin m → Fin 4) :
    (spinRepTensor m ρ idx : ℂ) = (ρ * pauliTensorOp m idx).trace := by
  apply Complex.ext <;> simp [spinRepTensor_apply, spinRepTensor_trace_im_eq_zero hρ idx]

/-- Pauli basis expansion (eq. `\eqref{eqOc2}`) for any `m`-qubit matrix `ρ`. -/
theorem pauli_expansion {m : ℕ} (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    ρ = ((2 : ℂ) ^ m)⁻¹ •
      ∑ idx : Fin m → Fin 4, (ρ * pauliTensorOp m idx).trace • pauliTensorOp m idx := by
  ext b c
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hsum :
      ∑ idx : Fin m → Fin 4, (ρ * pauliTensorOp m idx).trace * pauliTensorOp m idx b c =
        (2 : ℂ) ^ m * ρ b c := by
    calc
      ∑ idx : Fin m → Fin 4, (ρ * pauliTensorOp m idx).trace * pauliTensorOp m idx b c
        = ∑ idx : Fin m → Fin 4, ∑ x : Fin m → Fin 2, ∑ y : Fin m → Fin 2,
            ρ x y * (pauliTensorOp m idx y x * pauliTensorOp m idx b c) := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
      _ = ∑ x : Fin m → Fin 2, ∑ y : Fin m → Fin 2,
            ρ x y * ∑ idx : Fin m → Fin 4,
              (pauliTensorOp m idx y x * pauliTensorOp m idx b c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x : Fin m → Fin 2, ∑ y : Fin m → Fin 2,
            ρ x y * (if y = c ∧ x = b then (2 : ℂ) ^ m else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            congr 1
            have hprod :
                ∑ idx : Fin m → Fin 4, (pauliTensorOp m idx y x * pauliTensorOp m idx b c) =
                  ∏ k : Fin m, (if y k = c k ∧ x k = b k then (2 : ℂ) else 0) := by
              rw [← Finset.prod_congr rfl fun k _ ↦ by
                simpa [and_comm] using pauli4_completeness (y k) (x k) (c k) (b k),
                Fintype.prod_sum]
              exact Finset.sum_congr rfl fun idx _ ↦ by
                simp only [pauliTensorOp_apply, Finset.prod_mul_distrib]
            rw [hprod]
            by_cases hxy : y = c ∧ x = b
            · rcases hxy with ⟨rfl, rfl⟩; simp
            · simp only [hxy, ↓reduceIte]
              have hex : ∃ k : Fin m, ¬ (y k = c k ∧ x k = b k) := by
                by_contra hall; push Not at hall
                exact hxy ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
              obtain ⟨k, hk⟩ := hex
              exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      _ = (2 : ℂ) ^ m * ρ b c := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single c]
              · simp [mul_comm]
              · intro y _ hyc; simp [hyc]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x _ hxb; exact Finset.sum_eq_zero fun y _ ↦ by simp [hxb]
            · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0)), one_mul]

/-- Pauli expansion in terms of `spinRepTensor` for Hermitian `ρ`. -/
theorem pauli_expansion_of_isHermitian {m : ℕ}
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    ρ = ((2 : ℂ) ^ m)⁻¹ •
      ∑ idx : Fin m → Fin 4, (spinRepTensor m ρ idx : ℂ) • pauliTensorOp m idx := by
  conv_lhs => rw [pauli_expansion ρ]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [ofReal_spinRepTensor hρ idx]

/-- Injectivity of `spinRepTensor` on Hermitian `m`-qubit matrices. -/
theorem spinRepTensor_eq_iff_eq {m : ℕ}
    {ρ₁ ρ₂ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian) :
    spinRepTensor m ρ₁ = spinRepTensor m ρ₂ ↔ ρ₁ = ρ₂ :=
  ⟨fun h ↦ by rw [pauli_expansion_of_isHermitian h₁, pauli_expansion_of_isHermitian h₂, h],
   fun h ↦ by rw [h]⟩

/-- Injectivity of `spinRepTensor 2` on spin-1 density matrices. -/
theorem spinRepTensor_eq_iff_eq_two
    {ρ₁ ρ₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (h₁ : IsSpinState 2 ρ₁) (h₂ : IsSpinState 2 ρ₂) :
    spinRepTensor 2 ρ₁ = spinRepTensor 2 ρ₂ ↔ ρ₁ = ρ₂ :=
  spinRepTensor_eq_iff_eq h₁.isHermitian h₂.isHermitian

/-- The representation tensor `𝒜(ρ)` of a spin state is symmetric. -/
theorem spinRepTensor_isSymmetric {m : ℕ}
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsSpinState m ρ) :
    (spinRepTensor m ρ).IsSymmetric := by
  intro σ idx
  simp only [spinRepTensor_apply]
  congr 1
  rw [pauliTensorOp_perm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hρ.mul_qubitPermMatrix_conjTranspose σ,
    Matrix.trace_mul_comm (ρ * pauliTensorOp m idx) (qubitPermMatrix m σ),
    ← Matrix.mul_assoc, hρ.qubitPermMatrix_mul σ]

/-- The `(0, …, 0)` entry of `𝒜(ρ)` equals `1` for every spin state. -/
theorem spinRepTensor_zero {m : ℕ} {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ}
    (hρ : IsSpinState m ρ) :
    spinRepTensor m ρ (fun _ ↦ 0) = 1 := by
  have h0 : (fun _ : Fin m ↦ (0 : Fin 4)) = 0 := rfl
  rw [spinRepTensor_apply, h0, pauliTensorOp_zero, Matrix.mul_one, hρ.trace_eq_one]; simp

/-- Generalized Pauli-SWAP trace identity: for any `m ≥ 2`, spin state `ρ`, and tail indices
`tail : Fin m → Fin 4`, `∑_{a=1}^3 (𝒜(ρ))_{a, a, tail} = (𝒜(ρ))_{0, 0, tail}`. -/
theorem spinRepTensor_sum_two_pauli {m : ℕ} (hm : 2 ≤ m)
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsSpinState m ρ)
    (tail : Fin m → Fin 4) :
    ∑ a : Fin 3,
        spinRepTensor m ρ
          (fun k ↦ if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then a.succ else tail k) =
      spinRepTensor m ρ
        (fun k ↦ if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then 0 else tail k) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  have hsum_op :
      ∑ a : Fin 3, pauliTensorOp m (fun k ↦ if k = i₀ ∨ k = i₁ then a.succ else 0) =
        (2 : ℂ) • qubitPermMatrix m (Equiv.swap i₀ i₁) - 1 := by
    ext b c
    simp only [Matrix.sum_apply, pauliTensorOp_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, qubitPermMatrix_apply, Matrix.one_apply]
    have hrest : ∀ a : Fin 3,
        ∏ k : Fin m, pauli4 (if k = i₀ ∨ k = i₁ then a.succ else 0) (b k) (c k) =
          (pauli4 a.succ (b i₀) (c i₀) * pauli4 a.succ (b i₁) (c i₁)) *
            ∏ k ∈ (Finset.univ.erase i₀).erase i₁, pauli4 0 (b k) (c k) := fun a ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩), ← mul_assoc]
      simp only [true_or, or_true, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk0, hk1]
    simp_rw [hrest, ← Finset.sum_mul, pauli4_swap_sum, pauli4_zero_apply]
    have htail :
        ∏ k ∈ (Finset.univ.erase i₀).erase i₁, (if b k = c k then (1 : ℂ) else 0) =
          if ∀ k : Fin m, k ≠ i₀ → k ≠ i₁ → b k = c k then (1 : ℂ) else 0 := by
      by_cases h : ∀ k : Fin m, k ≠ i₀ → k ≠ i₁ → b k = c k
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
        refine Finset.prod_eq_one fun k hk ↦ by
          have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [h k hk0 hk1]
      · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h]; push Not at h
        obtain ⟨k, hk0, hk1, hbc⟩ := h
        exact Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hk1, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩⟩)
          (by simp [hbc])
    rw [htail]
    have hswap_iff :
        b ∘ Equiv.swap i₀ i₁ = c ↔
          (b i₀ = c i₁ ∧ b i₁ = c i₀) ∧ ∀ k : Fin m, k ≠ i₀ → k ≠ i₁ → b k = c k := by
      constructor
      · intro h
        exact ⟨⟨by simpa [Equiv.swap_apply_right] using congrFun h i₁,
                by simpa [Equiv.swap_apply_left] using congrFun h i₀⟩,
          fun k hk0 hk1 ↦ by simpa [Equiv.swap_apply_of_ne_of_ne hk0 hk1] using congrFun h k⟩
      · rintro ⟨⟨h0, h1⟩, hrest⟩; funext k
        by_cases hk0 : k = i₀
        · subst hk0; simp [Equiv.swap_apply_left, h1]
        · by_cases hk1 : k = i₁
          · subst hk1; simp [Equiv.swap_apply_right, h0]
          · simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1, hrest k hk0 hk1]
    have heq_iff :
        b = c ↔ (b i₀ = c i₀ ∧ b i₁ = c i₁) ∧ ∀ k : Fin m, k ≠ i₀ → k ≠ i₁ → b k = c k := by
      constructor
      · rintro rfl; exact ⟨⟨rfl, rfl⟩, fun _ _ _ ↦ rfl⟩
      · rintro ⟨⟨h0, h1⟩, hrest⟩; funext k
        by_cases hk0 : k = i₀
        · subst hk0; exact h0
        · by_cases hk1 : k = i₁
          · subst hk1; exact h1
          · exact hrest k hk0 hk1
    by_cases hother : ∀ k : Fin m, k ≠ i₀ → k ≠ i₁ → b k = c k
    · have ht : (∀ k : Fin m, k ≠ i₀ → k ≠ i₁ → b k = c k) ↔ True := iff_true_intro hother
      simp only [hswap_iff, heq_iff, ht, and_true, ↓reduceIte, mul_one]; split_ifs <;> ring
    · have hf : (∀ k : Fin m, k ≠ i₀ → k ≠ i₁ → b k = c k) ↔ False := iff_false_intro hother
      simp only [hswap_iff, heq_iff, hf, and_false, ↓reduceIte, mul_zero, sub_zero]
  let Q := pauliTensorOp m (fun k ↦ if k = i₀ ∨ k = i₁ then 0 else tail k)
  have hfac : ∀ a : Fin 3,
      pauliTensorOp m (fun k ↦ if k = i₀ ∨ k = i₁ then a.succ else tail k) =
        pauliTensorOp m (fun k ↦ if k = i₀ ∨ k = i₁ then a.succ else 0) * Q := fun a ↦ by
    ext b c
    simp only [Matrix.mul_apply, pauliTensorOp_apply, Q]
    have hprod_mul : ∀ d : Fin m → Fin 2,
        (∏ k : Fin m, pauli4 (if k = i₀ ∨ k = i₁ then a.succ else 0) (b k) (d k)) *
          (∏ k : Fin m, pauli4 (if k = i₀ ∨ k = i₁ then 0 else tail k) (d k) (c k)) =
          ∏ k : Fin m,
            (pauli4 (if k = i₀ ∨ k = i₁ then a.succ else 0) (b k) (d k) *
              pauli4 (if k = i₀ ∨ k = i₁ then 0 else tail k) (d k) (c k)) := fun d ↦
      (Finset.prod_mul_distrib).symm
    simp_rw [hprod_mul]
    rw [← Fintype.prod_sum (fun (k : Fin m) (x : Fin 2) ↦
      pauli4 (if k = i₀ ∨ k = i₁ then a.succ else 0) (b k) x *
        pauli4 (if k = i₀ ∨ k = i₁ then 0 else tail k) x (c k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k = i₀ ∨ k = i₁
    · simp only [hk, ↓reduceIte, pauli4_zero_apply]
      rw [Finset.sum_eq_single (c k)]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    · simp only [hk, ↓reduceIte, pauli4_zero_apply]
      rw [Finset.sum_eq_single (b k)]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
  have htrace :
      ∑ a : Fin 3,
          (ρ * pauliTensorOp m (fun k ↦ if k = i₀ ∨ k = i₁ then a.succ else tail k)).trace =
        (ρ * Q).trace := by
    simp_rw [hfac, ← Matrix.mul_assoc]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hsum_op, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one]
    have hperm : ρ * qubitPermMatrix m (Equiv.swap i₀ i₁) = ρ := by
      simpa [qubitPermMatrix_conjTranspose] using
        hρ.mul_qubitPermMatrix_conjTranspose (Equiv.swap i₀ i₁)
    rw [hperm, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  simpa [spinRepTensor_apply, Q, Complex.re_sum] using congrArg Complex.re htrace

/-- Key Pauli-SWAP trace identity: for any `m ≥ 2` and spin state `ρ`,
`∑_{a=1}^3 (𝒜(ρ))_{a, a, 0, …, 0} = 1`. -/
theorem spinRepTensor_sum_two_pauli_eq_one {m : ℕ} (hm : 2 ≤ m)
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsSpinState m ρ) :
    ∑ a : Fin 3,
        spinRepTensor m ρ (fun k ↦ if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then a.succ else 0) =
      1 := by
  have h := spinRepTensor_sum_two_pauli hm hρ (fun _ ↦ 0)
  have h0 : (fun k : Fin m ↦ if k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ then (0 : Fin 4) else 0) =
      fun _ ↦ 0 := funext fun _ ↦ by simp
  rw [h0, spinRepTensor_zero hρ] at h
  exact h

end RepresentationTensor

section CoherentStatesAndClassicality

/-- Four-component Bloch vector `(1, n_1, n_2, n_3)` associated to `n : Fin 3 → ℝ`. -/
def blochVec4 (n : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons 1 n

theorem blochVec4_def (n : Fin 3 → ℝ) : blochVec4 n = Fin.cons 1 n := by rfl
@[simp] theorem blochVec4_zero (n : Fin 3 → ℝ) : blochVec4 n 0 = 1 := by rfl
@[simp] theorem blochVec4_succ (n : Fin 3 → ℝ) (a : Fin 3) : blochVec4 n a.succ = n a := by rfl

/-- Bloch vector `n_a(u) = Re(⟨u | σ_a | u⟩)` of a single-qubit spinor `u : Fin 2 → ℂ`. -/
noncomputable def qubitBlochVec (u : Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun a ↦ (dotProduct (star u) (pauli4 a.succ *ᵥ u)).re

theorem qubitBlochVec_def (u : Fin 2 → ℂ) :
    qubitBlochVec u = fun a ↦ (dotProduct (star u) (pauli4 a.succ *ᵥ u)).re := by rfl

@[simp]
theorem qubitBlochVec_apply (u : Fin 2 → ℂ) (a : Fin 3) :
    qubitBlochVec u a = (dotProduct (star u) (pauli4 a.succ *ᵥ u)).re := by rfl

/-- Single-qubit spin coherent state parametrized by spherical angles `(θ, φ)`
(eq. `\eqref{coherntn}`). -/
noncomputable def qubitCoherentState (θ φ : ℝ) : Fin 2 → ℂ :=
  ![Complex.cos (θ / 2), Complex.exp (Complex.I * φ) * Complex.sin (θ / 2)]

theorem qubitCoherentState_def (θ φ : ℝ) :
    qubitCoherentState θ φ =
      ![Complex.cos (θ / 2), Complex.exp (Complex.I * φ) * Complex.sin (θ / 2)] := by rfl

/-- Every spherical spin coherent state is a unit spinor. -/
theorem qubitCoherentState_norm_sq (θ φ : ℝ) :
    ∑ b : Fin 2, ‖qubitCoherentState θ φ b‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two, qubitCoherentState_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  have hcos : ‖Complex.cos ((θ / 2 : ℝ) : ℂ)‖ = |Real.cos (θ / 2)| := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  have hsin : ‖Complex.sin ((θ / 2 : ℝ) : ℂ)‖ = |Real.sin (θ / 2)| := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have hdiv : ((θ : ℂ) / 2) = ((θ / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv, hexp, one_mul, hcos, hsin, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]

private theorem qubitBlochVec_coords (u : Fin 2 → ℂ) :
    qubitBlochVec u 0 = 2 * ((u 0).re * (u 1).re + (u 0).im * (u 1).im) ∧
    qubitBlochVec u 1 = 2 * ((u 0).re * (u 1).im - (u 0).im * (u 1).re) ∧
    qubitBlochVec u 2 =
      ((u 0).re ^ 2 + (u 0).im ^ 2) - ((u 1).re ^ 2 + (u 1).im ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [qubitBlochVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Every unit spinor produces a unit Bloch vector in `S^2`. -/
theorem qubitBlochVec_norm_sq {u : Fin 2 → ℂ} (hu : ∑ b : Fin 2, ‖u b‖ ^ 2 = 1) :
    ∑ a : Fin 3, (qubitBlochVec u a) ^ 2 = 1 := by
  rw [Fin.sum_univ_two, complex_norm_sq_eq, complex_norm_sq_eq] at hu
  obtain ⟨h0, h1, h2⟩ := qubitBlochVec_coords u
  rw [Fin.sum_univ_three, h0, h1, h2]
  nlinarith [sq_nonneg ((u 0).re ^ 2 + (u 0).im ^ 2 + (u 1).re ^ 2 + (u 1).im ^ 2 - 1)]

/-- Every unit vector `n ∈ S^2` is the Bloch vector of some unit spinor `u : Fin 2 → ℂ`. -/
theorem exists_unit_spinor_qubitBlochVec_eq {n : Fin 3 → ℝ}
    (hn : ∑ a : Fin 3, (n a) ^ 2 = 1) :
    ∃ u : Fin 2 → ℂ, (∑ b : Fin 2, ‖u b‖ ^ 2 = 1) ∧ qubitBlochVec u = n := by
  rw [Fin.sum_univ_three] at hn
  by_cases hneg : n 2 = -1
  · refine ⟨![0, 1], by simp [Fin.sum_univ_two], ?_⟩
    have hn0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have hn1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    funext a
    fin_cases a <;> simp [hn0, hn1, hneg, qubitBlochVec_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  · have hpos : 0 < 1 + n 2 := by
      have hge : -1 ≤ n 2 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      exact lt_of_le_of_ne (by linarith) (fun h ↦ hneg (by linarith))
    let r : ℝ := Real.sqrt ((1 + n 2) / 2)
    let s : ℝ := Real.sqrt (2 * (1 + n 2))
    have hr_sq : r ^ 2 = (1 + n 2) / 2 := Real.sq_sqrt (by linarith)
    have hs_sq : s ^ 2 = 2 * (1 + n 2) := Real.sq_sqrt (by linarith)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hrs : 2 * r / s = 1 := by
      have h2r : 2 * r = s := by
        have h1 : (2 * r) ^ 2 = s ^ 2 := by nlinarith
        have h2 : 0 ≤ 2 * r := by positivity
        nlinarith
      rw [h2r, div_self hs_pos.ne']
    let u : Fin 2 → ℂ := ![(r : ℂ), ((n 0 / s : ℝ) : ℂ) + Complex.I * ((n 1 / s : ℝ) : ℂ)]
    have hu0_re : (u 0).re = r := by simp [u]
    have hu0_im : (u 0).im = 0 := by simp [u]
    have hu1_re : (u 1).re = n 0 / s := by simp [u]
    have hu1_im : (u 1).im = n 1 / s := by simp [u]
    have h12 : (n 0 / s) ^ 2 + (n 1 / s) ^ 2 = (1 - n 2) / 2 := by
      have hnum : (n 0) ^ 2 + (n 1) ^ 2 = (1 - n 2) * (1 + n 2) := by linarith
      rw [div_pow, div_pow, ← add_div, hnum, hs_sq]
      field_simp [hpos.ne']
    refine ⟨u, ?_, ?_⟩
    · rw [Fin.sum_univ_two, complex_norm_sq_eq, complex_norm_sq_eq,
        hu0_re, hu0_im, hu1_re, hu1_im]
      linarith
    · obtain ⟨c0, c1, c2⟩ := qubitBlochVec_coords u
      funext a
      fin_cases a
      · change qubitBlochVec u 0 = n 0
        rw [c0, hu0_re, hu0_im, hu1_re, hu1_im]
        calc 2 * (r * (n 0 / s) + 0 * (n 1 / s)) = (2 * r / s) * n 0 := by ring
          _ = n 0 := by rw [hrs, one_mul]
      · change qubitBlochVec u 1 = n 1
        rw [c1, hu0_re, hu0_im, hu1_re, hu1_im]
        calc 2 * (r * (n 1 / s) - 0 * (n 0 / s)) = (2 * r / s) * n 1 := by ring
          _ = n 1 := by rw [hrs, one_mul]
      · change qubitBlochVec u 2 = n 2
        rw [c2, hu0_re, hu0_im, hu1_re, hu1_im]
        linarith

/-- Product spin coherent state density matrix `(|u⟩⟨u|)^{⊗ m}` on `(ℂ^2)^{⊗ m}`. -/
def spinCoherentDensity (m : ℕ) (u : Fin 2 → ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun b c ↦ ∏ k : Fin m, u (b k) * star (u (c k))

theorem spinCoherentDensity_def (m : ℕ) (u : Fin 2 → ℂ) :
    spinCoherentDensity m u = fun b c ↦ ∏ k : Fin m, u (b k) * star (u (c k)) := by rfl

@[simp]
theorem spinCoherentDensity_apply (m : ℕ) (u : Fin 2 → ℂ) (b c : Fin m → Fin 2) :
    spinCoherentDensity m u b c = ∏ k : Fin m, u (b k) * star (u (c k)) := by rfl

/-- Every unit spinor generates a valid spin state `spinCoherentDensity m u`. -/
theorem isSpinState_spinCoherentDensity (m : ℕ) {u : Fin 2 → ℂ}
    (hu : ∑ b : Fin 2, ‖u b‖ ^ 2 = 1) :
    IsSpinState m (spinCoherentDensity m u) := by
  let v : (Fin m → Fin 2) → ℂ := fun b ↦ ∏ k : Fin m, u (b k)
  have hfactor : ∀ b c, spinCoherentDensity m u b c = v b * star (v c) := fun b c ↦ by
    simp [spinCoherentDensity_apply, v, Finset.prod_mul_distrib, star_prod]
  have hherm : (spinCoherentDensity m u).IsHermitian := by
    ext b c; simp [Matrix.conjTranspose_apply, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun x ↦ ?_⟩
    have hq :
        dotProduct (star x) (spinCoherentDensity m u *ᵥ x) =
          (∑ b : Fin m → Fin 2, star (x b) * v b) *
            star (∑ c : Fin m → Fin 2, star (x c) * v c) := by
      rw [star_sum, Finset.sum_mul]
      simp only [dotProduct, Matrix.mulVec, hfactor, Finset.mul_sum, star_mul', star_star,
        Pi.star_apply]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hq, Complex.star_def, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _
  · simp only [Matrix.trace, Matrix.diag, spinCoherentDensity_apply]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (s : Fin 2) ↦ u s * star (u s))]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    have h1 : ∑ s : Fin 2, u s * star (u s) = ((∑ s : Fin 2, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hu]; simp
  · intro σ b c
    rw [hfactor, hfactor]
    exact congrArg (· * star (v c)) (Equiv.prod_comp σ fun k ↦ u (b k))

/-- Representation tensor of a product spin coherent state is the symmetric rank-1 tensor
`n(u)^{⊗ m}` (eq. `\eqref{eqw}` base case). -/
theorem spinRepTensor_spinCoherentDensity (m : ℕ) {u : Fin 2 → ℂ}
    (hu : ∑ b : Fin 2, ‖u b‖ ^ 2 = 1) (idx : Fin m → Fin 4) :
    spinRepTensor m (spinCoherentDensity m u) idx =
      ∏ k : Fin m, blochVec4 (qubitBlochVec u) (idx k) := by
  have h1q : ∀ μ : Fin 4,
      ∑ s : Fin 2, ∑ t : Fin 2, u s * star (u t) * pauli4 μ t s =
        (blochVec4 (qubitBlochVec u) μ : ℂ) := by
    intro μ
    have hquad :
        ∑ s : Fin 2, ∑ t : Fin 2, u s * star (u t) * pauli4 μ t s =
          dotProduct (star u) (pauli4 μ *ᵥ u) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hquad]
    refine Fin.cases ?_ ?_ μ
    · simp only [blochVec4_zero, Complex.ofReal_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        pauli4_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.star_apply, one_mul, zero_mul, add_zero, zero_add]
      rw [Fin.sum_univ_two] at hu
      have hcast := congrArg ((↑) : ℝ → ℂ) hu
      simp only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self] at hcast
      simpa [Complex.star_def] using hcast
    · intro a
      simp only [blochVec4_succ, qubitBlochVec_apply]
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im]
        have hstar :
            star (dotProduct (star u) (pauli4 a.succ *ᵥ u)) =
              dotProduct (star u) (pauli4 a.succ *ᵥ u) := by
          simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum, Pi.star_apply,
            star_star]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          have hh := congrFun (congrFun (pauli4_isHermitian a.succ).eq t) s
          simp only [Matrix.conjTranspose_apply] at hh
          rw [hh]; ring
        have him := congrArg Complex.im hstar
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
  have htrace :
      (spinCoherentDensity m u * pauliTensorOp m idx).trace =
        ((∏ k : Fin m, blochVec4 (qubitBlochVec u) (idx k) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, spinCoherentDensity_apply,
      pauliTensorOp_apply, Complex.ofReal_prod]
    let e : (Fin m → Fin 2 × Fin 2) ≃ (Fin m → Fin 2) × (Fin m → Fin 2) :=
      { toFun := fun p ↦ (fun k ↦ (p k).1, fun k ↦ (p k).2)
        invFun := fun q k ↦ (q.1 k, q.2 k)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    calc
      ∑ b : Fin m → Fin 2, ∑ c : Fin m → Fin 2,
          (∏ k : Fin m, u (b k) * star (u (c k))) * ∏ k : Fin m, pauli4 (idx k) (c k) (b k)
        = ∑ p : Fin m → Fin 2 × Fin 2,
            ∏ k : Fin m, (u (p k).1 * star (u (p k).2) * pauli4 (idx k) (p k).2 (p k).1) := by
            rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
            exact Finset.sum_congr rfl fun p _ ↦ (Finset.prod_mul_distrib).symm
      _ = ∏ k : Fin m, ∑ st : Fin 2 × Fin 2, u st.1 * star (u st.2) * pauli4 (idx k) st.2 st.1 := by
            rw [Fintype.prod_sum]
      _ = ∏ k : Fin m, (blochVec4 (qubitBlochVec u) (idx k) : ℂ) :=
            Finset.prod_congr rfl fun k _ ↦ by rw [Fintype.sum_prod_type]; exact h1q (idx k)
  rw [spinRepTensor_apply, htrace, Complex.ofReal_re]

/-- Classicality of a spin-`j` (`m = 2j` qubits) state (eq. `\eqref{eqclassical}`):
convex combination of product spin coherent states. -/
def IsClassicalSpinState (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (u : Fin r → Fin 2 → ℂ),
    (∀ t, 0 ≤ w t) ∧
    (∑ t, w t = 1) ∧
    (∀ t, ∑ b : Fin 2, ‖u t b‖ ^ 2 = 1) ∧
    ρ = ∑ t, (w t : ℂ) • spinCoherentDensity m (u t)

theorem isClassicalSpinState_def (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    IsClassicalSpinState m ρ ↔
      ∃ (r : ℕ) (w : Fin r → ℝ) (u : Fin r → Fin 2 → ℂ),
        (∀ t, 0 ≤ w t) ∧
        (∑ t, w t = 1) ∧
        (∀ t, ∑ b : Fin 2, ‖u t b‖ ^ 2 = 1) ∧
        ρ = ∑ t, (w t : ℂ) • spinCoherentDensity m (u t) := by rfl

/-- Every classical spin state is a spin state. -/
theorem IsClassicalSpinState.isSpinState {m : ℕ}
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsClassicalSpinState m ρ) :
    IsSpinState m ρ := by
  obtain ⟨r, w, u, hw, hsum, hu, rfl⟩ := hρ
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isSpinState_spinCoherentDensity m (hu t)).isHermitian.eq]
    · simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_nonneg fun t _ ↦ ?_
      have hpsd := (isSpinState_spinCoherentDensity m (hu t)).posSemidef
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
      exact mul_nonneg (by exact_mod_cast hw t) (hpsd.2 x)
  · simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    calc
      ∑ t : Fin r, (w t : ℂ) * (spinCoherentDensity m (u t)).trace
        = ∑ t : Fin r, (w t : ℂ) := Finset.sum_congr rfl fun t _ ↦ by
            rw [(isSpinState_spinCoherentDensity m (hu t)).trace_eq_one, mul_one]
      _ = ((∑ t : Fin r, w t : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
      _ = 1 := by rw [hsum]; simp
  · intro σ b c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [(isSpinState_spinCoherentDensity m (hu t)).perm_left σ b c]

/-- Forward tensor decomposition of classical spin states (eq. `\eqref{eqw}`):
`𝒜(ρ) = ∑_t w_t n_t^{⊗ m}` with unit Bloch vectors `n_t ∈ S^2`. -/
theorem isClassicalSpinState_implies_tensor_decomp {m : ℕ}
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsClassicalSpinState m ρ) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (n : Fin r → Fin 3 → ℝ),
      (∀ t, 0 ≤ w t) ∧
      (∑ t, w t = 1) ∧
      (∀ t, ∑ a : Fin 3, (n t a) ^ 2 = 1) ∧
      ∀ idx : Fin m → Fin 4,
        spinRepTensor m ρ idx = ∑ t, w t * ∏ k : Fin m, blochVec4 (n t) (idx k) := by
  obtain ⟨r, w, u, hw, hsum, hu, rfl⟩ := hρ
  refine ⟨r, w, fun t ↦ qubitBlochVec (u t), hw, hsum, fun t ↦ qubitBlochVec_norm_sq (hu t), ?_⟩
  intro idx
  simp only [spinRepTensor_apply, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← spinRepTensor_apply, spinRepTensor_spinCoherentDensity m (hu t) idx]

end CoherentStatesAndClassicality

section GiraudBraunBraunSpinOne

private def fin2PairEquiv (α : Type*) : (α × α) ≃ (Fin 2 → α) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext k; fin_cases k <;> rfl

private theorem fin2PairEquiv_apply {α : Type*} (p : α × α) :
    fin2PairEquiv α p = ![p.1, p.2] := rfl

private theorem posSemidef_fin3_spectral_decomp {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosSemidef) :
    ∃ (lam : Fin 3 → ℝ) (e : Fin 3 → Fin 3 → ℝ),
      (∀ a, 0 ≤ lam a) ∧
      (∀ a b, dotProduct (e a) (e b) = if a = b then 1 else 0) ∧
      (∀ i j, M i j = ∑ a : Fin 3, lam a * e a i * e a j) ∧
      ∑ a : Fin 3, lam a = M.trace := by
  have hH : M.IsHermitian := hM.isHermitian
  let lam : Fin 3 → ℝ := hH.eigenvalues
  let e : Fin 3 → Fin 3 → ℝ := fun a i ↦ (hH.eigenvectorBasis a).ofLp i
  have horth : ∀ a b : Fin 3, dotProduct (e a) (e b) = if a = b then 1 else 0 := by
    intro a b
    have hinner := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal a b
    have hdot : @inner ℝ _ _ (hH.eigenvectorBasis a) (hH.eigenvectorBasis b) =
        dotProduct (e a) (e b) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e, mul_comm]
    rw [← hdot, hinner]
  have hspec : ∀ i j : Fin 3, M i j = ∑ a : Fin 3, lam a * e a i * e a j := by
    intro i j
    have hij := congrFun (congrFun hH.spectral_theorem i) j
    have hU : ∀ x y : Fin 3, (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) x y = e y x :=
      fun _ _ ↦ rfl
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, hU] at hij
    simpa [lam, mul_assoc, mul_left_comm, mul_comm] using hij
  have htrace : ∑ a : Fin 3, lam a = M.trace := by
    simp only [Matrix.trace, Matrix.diag, hspec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hnorm : ∑ i : Fin 3, e a i * e a i = 1 := by simpa [dotProduct] using horth a a
    calc lam a = lam a * ∑ i : Fin 3, e a i * e a i := by rw [hnorm, mul_one]
      _ = ∑ i : Fin 3, lam a * e a i * e a i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact ⟨lam, e, hM.eigenvalues_nonneg, horth, hspec, htrace⟩

/-- Giraud–Braun–Braun theorem for spin-1 (`m = 2`): if the representation tensor `𝒜(ρ)` of a
spin-1 state is positive semidefinite, then `ρ` is classical. -/
theorem isClassicalSpinState_two_of_isPositiveSemidefiniteTensor
    {ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hρ : IsSpinState 2 ρ)
    (hpsd : IsPositiveSemidefiniteTensor (spinRepTensor 2 ρ)) :
    IsClassicalSpinState 2 ρ := by
  let A : Hypermatrix 2 (Fin 4) ℝ := spinRepTensor 2 ρ
  have hAsym : A.IsSymmetric := spinRepTensor_isSymmetric hρ
  have hA00 : A ![0, 0] = 1 := by
    have heq : (fun _ : Fin 2 ↦ (0 : Fin 4)) = ![0, 0] := by ext k; fin_cases k <;> rfl
    simpa [A, heq] using spinRepTensor_zero hρ
  let v : Fin 3 → ℝ := fun a ↦ A ![0, a.succ]
  let T : Matrix (Fin 3) (Fin 3) ℝ := fun a b ↦ A ![a.succ, b.succ]
  have hAsym2 : ∀ i j : Fin 4, A ![i, j] = A ![j, i] := fun i j ↦ by
    have h := hAsym (Equiv.swap (0 : Fin 2) 1) ![j, i]
    have hcomp : (![j, i] ∘ Equiv.swap (0 : Fin 2) 1) = ![i, j] := by ext k; fin_cases k <;> simp
    rwa [hcomp] at h
  have hTtrace : T.trace = 1 := by
    have h := spinRepTensor_sum_two_pauli_eq_one (le_refl 2) hρ
    rw [Matrix.trace, ← h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change A ![a.succ, a.succ] = A _
    congr 1; ext k; fin_cases k <;> simp
  let M : Matrix (Fin 3) (Fin 3) ℝ := T - Matrix.vecMulVec v v
  have hM_herm : M.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    change T b a - v b * v a = T a b - v a * v b
    change A ![b.succ, a.succ] - v b * v a = A ![a.succ, b.succ] - v a * v b
    rw [hAsym2 b.succ a.succ, mul_comm (v b) (v a)]
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun y ↦ ?_⟩
    let c : ℝ := -dotProduct v y
    let x : Fin 4 → ℝ := Fin.cons c y
    have heval : A.eval x = c ^ 2 + 2 * c * dotProduct v y + dotProduct y (T *ᵥ y) := by
      rw [Hypermatrix.eval_def, ← Equiv.sum_comp (fin2PairEquiv (Fin 4)), Fintype.sum_prod_type]
      have hpair :
          ∑ i : Fin 4, ∑ j : Fin 4,
              A (fin2PairEquiv (Fin 4) (i, j)) * ∏ k : Fin 2, x (fin2PairEquiv (Fin 4) (i, j) k) =
            ∑ i : Fin 4, ∑ j : Fin 4, A ![i, j] * (x i * x j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [fin2PairEquiv_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]
      rw [hpair, Fin.sum_univ_succ]
      conv_lhs => arg 1; rw [Fin.sum_univ_succ]
      have htail :
          ∑ i : Fin 3, ∑ j : Fin 4, A ![i.succ, j] * (x i.succ * x j) =
            ∑ i : Fin 3, (A ![i.succ, 0] * (x i.succ * x 0) +
              ∑ j : Fin 3, A ![i.succ, j.succ] * (x i.succ * x j.succ)) :=
        Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_succ _
      rw [htail, Finset.sum_add_distrib]
      simp only [x, Fin.cons_zero, Fin.cons_succ, hA00]
      have hcross1 : ∑ j : Fin 3, A ![0, j.succ] * (c * y j) = c * dotProduct v y := by
        simp only [dotProduct, v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hcross2 : ∑ i : Fin 3, A ![i.succ, 0] * (y i * c) = c * dotProduct v y := by
        simp only [dotProduct, v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hAsym2 i.succ 0]; ring
      have hquad : ∑ i : Fin 3, ∑ j : Fin 3, A ![i.succ, j.succ] * (y i * y j) =
          dotProduct y (T *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, T, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcross1, hcross2, hquad]; ring
    have hnonneg : 0 ≤ A.eval x := (isPositiveSemidefiniteTensor_iff.mp hpsd) x
    have hquadM : dotProduct (star y) (M *ᵥ y) = dotProduct y (T *ᵥ y) - (dotProduct v y) ^ 2 := by
      simp only [M, Matrix.sub_mulVec, dotProduct_sub, star_trivial]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsimp : c ^ 2 + 2 * c * dotProduct v y + dotProduct y (T *ᵥ y) =
        dotProduct y (T *ᵥ y) - (dotProduct v y) ^ 2 := by dsimp [c]; ring
    linarith
  obtain ⟨lam, e, hlam, horth, hspec, hMtrace⟩ := posSemidef_fin3_spectral_decomp hM_psd
  have hMtrace_eq : M.trace = 1 - dotProduct v v := by rw [Matrix.trace_sub, hTtrace]; rfl
  let r : ℝ := 1 - dotProduct v v
  have hr_eq : ∑ a : Fin 3, lam a = r := by rw [hMtrace, hMtrace_eq]
  have hr_nonneg : 0 ≤ r := hr_eq ▸ Finset.sum_nonneg fun a _ ↦ hlam a
  have hfrom_tensor :
      ∀ (k : ℕ) (w : Fin k → ℝ) (n : Fin k → Fin 3 → ℝ),
        (∀ t, 0 ≤ w t) → (∑ t, w t = 1) → (∀ t, ∑ a : Fin 3, (n t a) ^ 2 = 1) →
        (∀ a : Fin 3, ∑ t, w t * n t a = v a) →
        (∀ a b : Fin 3, ∑ t, w t * n t a * n t b = T a b) →
        IsClassicalSpinState 2 ρ := by
    intro k w n hw hws hn hv_eq hT_eq
    choose u hu_unit hu_bloch using fun t ↦ exists_unit_spinor_qubitBlochVec_eq (hn t)
    let ρ' : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
      ∑ t : Fin k, (w t : ℂ) • spinCoherentDensity 2 (u t)
    have hcl' : IsClassicalSpinState 2 ρ' := ⟨k, w, u, hw, hws, hu_unit, rfl⟩
    have hrep_eq : spinRepTensor 2 ρ' = spinRepTensor 2 ρ := by
      funext idx
      have hidx_eq : idx = ![idx 0, idx 1] := by ext j; fin_cases j <;> rfl
      have hrep' : spinRepTensor 2 ρ' idx =
          ∑ t : Fin k, w t * (blochVec4 (n t) (idx 0) * blochVec4 (n t) (idx 1)) := by
        simp only [ρ', spinRepTensor_apply, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            ← spinRepTensor_apply, spinRepTensor_spinCoherentDensity 2 (hu_unit t) idx,
            hu_bloch t, Fin.prod_univ_two]
      rw [hrep', hidx_eq]
      change _ = A ![idx 0, idx 1]
      refine Fin.cases ?_ (fun a ↦ ?_) (idx 0) <;> refine Fin.cases ?_ (fun b ↦ ?_) (idx 1)
      · rw [hA00]; simp [hws]
      · simp [hv_eq b, v]
      · rw [hAsym2 a.succ 0]; simp [hv_eq a, v]
      · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, blochVec4_succ, ← mul_assoc] using
          hT_eq a b
    rw [((spinRepTensor_eq_iff_eq_two hcl'.isSpinState hρ).mp hrep_eq).symm]
    exact hcl'
  by_cases hr0 : r = 0
  · have hlam0 : ∀ a : Fin 3, lam a = 0 := fun a ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hlam b).mp (hr_eq.trans hr0) a (Finset.mem_univ a)
    have hv_unit : ∑ a : Fin 3, (v a) ^ 2 = 1 := by
      have : dotProduct v v = 1 := by linarith
      simpa [dotProduct, sq] using this
    have hT_eq : ∀ a b : Fin 3, T a b = v a * v b := fun a b ↦ by
      have hM0 : M a b = 0 := by rw [hspec a b]; simp [hlam0]
      simp only [M, Matrix.sub_apply, Matrix.vecMulVec_apply] at hM0
      linarith
    exact hfrom_tensor 1 (fun _ ↦ 1) (fun _ ↦ v)
      (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ hv_unit)
      (fun _ ↦ by simp) (fun a b ↦ by simp [hT_eq a b])
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    let b : Fin 3 → ℝ := fun a ↦ dotProduct v (e a)
    let d : Fin 3 → ℝ := fun a ↦ Real.sqrt ((b a) ^ 2 + r)
    have hd_pos : ∀ a, 0 < d a := fun a ↦ Real.sqrt_pos.mpr (by positivity)
    have hd_sq : ∀ a, (d a) ^ 2 = (b a) ^ 2 + r := fun a ↦ Real.sq_sqrt (by positivity)
    let tp : Fin 3 → ℝ := fun a ↦ -b a + d a
    let tm : Fin 3 → ℝ := fun a ↦ -b a - d a
    have htp_pos : ∀ a, 0 < tp a := fun a ↦ by
      have : b a < d a := by nlinarith [hd_sq a, hd_pos a]
      dsimp [tp]; linarith
    have htm_neg : ∀ a, tm a < 0 := fun a ↦ by
      have : -d a < b a := by nlinarith [hd_sq a, hd_pos a]
      dsimp [tm]; linarith
    let pp : Fin 3 → ℝ := fun a ↦ (-tm a) / (2 * d a)
    let pm : Fin 3 → ℝ := fun a ↦ tp a / (2 * d a)
    have hp_sum : ∀ a, pp a + pm a = 1 := fun a ↦ by
      have hdn : d a ≠ 0 := (hd_pos a).ne'
      dsimp [pp, pm, tp, tm]; field_simp [hdn]; ring
    have hp_mean : ∀ a, pp a * tp a + pm a * tm a = 0 := fun a ↦ by
      have hdn : d a ≠ 0 := (hd_pos a).ne'
      dsimp [pp, pm]; field_simp [hdn]; ring
    have hp_var : ∀ a, pp a * (tp a) ^ 2 + pm a * (tm a) ^ 2 = r := fun a ↦ by
      have hds := hd_sq a
      dsimp [pp, pm, tp, tm]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_iff (by linarith [hd_pos a])]
      calc
        -(-b a - d a) * (-b a + d a) ^ 2 + (-b a + d a) * (-b a - d a) ^ 2
          = ((d a) ^ 2 - (b a) ^ 2) * (2 * d a) := by ring
        _ = r * (2 * d a) := by rw [hds]; ring
    let np : Fin 3 → Fin 3 → ℝ := fun a i ↦ v i + tp a * e a i
    let nm : Fin 3 → Fin 3 → ℝ := fun a i ↦ v i + tm a * e a i
    have hunit : ∀ (a : Fin 3) (t : ℝ), t ^ 2 + 2 * b a * t = r →
        ∑ i : Fin 3, (v i + t * e a i) ^ 2 = 1 := fun a t ht ↦ by
      have he_norm : ∑ i : Fin 3, (e a i) ^ 2 = 1 := by simpa [dotProduct, sq] using horth a a
      have hv_norm : ∑ i : Fin 3, (v i) ^ 2 = 1 - r := by
        simpa [dotProduct, sq] using (show dotProduct v v = 1 - r by dsimp [r]; ring)
      calc
        ∑ i : Fin 3, (v i + t * e a i) ^ 2
          = (∑ i : Fin 3, (v i) ^ 2) + 2 * t * b a + t ^ 2 * (∑ i : Fin 3, (e a i) ^ 2) := by
              simp only [b, dotProduct, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · congr 1
                exact Finset.sum_congr rfl fun i _ ↦ by ring
              · exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (1 - r) + 2 * t * b a + t ^ 2 * 1 := by rw [hv_norm, he_norm]
        _ = 1 := by linarith
    let e6 : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
    let w6 : Fin 6 → ℝ := fun t ↦
      if (e6.symm t).2 = 0 then (lam (e6.symm t).1 / r) * pp (e6.symm t).1
      else (lam (e6.symm t).1 / r) * pm (e6.symm t).1
    let n6 : Fin 6 → Fin 3 → ℝ := fun t ↦
      if (e6.symm t).2 = 0 then np (e6.symm t).1 else nm (e6.symm t).1
    have hsum6 : ∀ f : Fin 6 → ℝ,
        ∑ t : Fin 6, f t = ∑ a : Fin 3, (f (e6 (a, 0)) + f (e6 (a, 1))) := fun f ↦ by
      rw [← Equiv.sum_comp e6, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_two _
    refine hfrom_tensor 6 w6 n6 ?_ ?_ ?_ ?_ ?_
    · intro t; dsimp [w6]; split_ifs
      · exact mul_nonneg (div_nonneg (hlam _) hr_pos.le)
          (div_nonneg (by linarith [htm_neg (e6.symm t).1]) (by linarith [hd_pos (e6.symm t).1]))
      · exact mul_nonneg (div_nonneg (hlam _) hr_pos.le)
          (div_nonneg (htp_pos _).le (by linarith [hd_pos (e6.symm t).1]))
    · rw [hsum6]
      simp only [w6, Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      have h1 : ∀ a : Fin 3, lam a / r * pp a + lam a / r * pm a = lam a / r := fun a ↦ by
        rw [← mul_add, hp_sum a, mul_one]
      simp_rw [h1, ← Finset.sum_div, hr_eq, div_self hr_pos.ne']
    · intro t; dsimp [n6]; split_ifs
      · exact hunit _ (tp _) (by dsimp [tp]; nlinarith [hd_sq (e6.symm t).1])
      · exact hunit _ (tm _) (by dsimp [tm]; nlinarith [hd_sq (e6.symm t).1])
    · intro i; rw [hsum6]
      simp only [w6, n6, Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      have hterm : ∀ a : Fin 3,
          lam a / r * pp a * np a i + lam a / r * pm a * nm a i = (lam a / r) * v i := fun a ↦ by
        dsimp [np, nm]
        calc _ = (lam a / r) * ((pp a + pm a) * v i + (pp a * tp a + pm a * tm a) * e a i) := by
                ring
          _ = (lam a / r) * v i := by rw [hp_sum a, hp_mean a]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, hr_eq, div_self hr_pos.ne', one_mul]
    · intro i j; rw [hsum6]
      simp only [w6, n6, Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      have hterm : ∀ a : Fin 3,
          lam a / r * pp a * np a i * np a j + lam a / r * pm a * nm a i * nm a j =
            (lam a / r) * (v i * v j) + lam a * e a i * e a j := fun a ↦ by
        dsimp [np, nm]
        calc _ = (lam a / r) *
                ((pp a + pm a) * (v i * v j) +
                  (pp a * tp a + pm a * tm a) * (v i * e a j + e a i * v j) +
                  (pp a * (tp a) ^ 2 + pm a * (tm a) ^ 2) * (e a i * e a j)) := by ring
          _ = (lam a / r) * (v i * v j + r * (e a i * e a j)) := by
                rw [hp_sum a, hp_mean a, hp_var a]; ring
          _ = (lam a / r) * (v i * v j) + lam a * e a i * e a j := by field_simp [hr_pos.ne']
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hr_eq,
        div_self hr_pos.ne', one_mul, ← hspec i j]
      simp [M, Matrix.vecMulVec_apply]

end GiraudBraunBraunSpinOne

section HigherSpinObstruction

/-- For any `m ≥ 4` and any spin state `ρ`, the `(0, 0)` self-weight of its representation
tensor satisfies `s_{00}(𝒜(ρ)) ≥ (m - 2)(m - 3) / 2`. -/
theorem tgmWeight_zero_zero_ge_of_isSpinState {m : ℕ} (hm : 4 ≤ m)
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsSpinState m ρ) :
    ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) / 2 ≤
      tgmWeight (by omega) (spinRepTensor m ρ) 0 0 := by
  let A := spinRepTensor m ρ
  have hAsym : A.IsSymmetric := spinRepTensor_isSymmetric hρ
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  let twoIdx : Fin 3 → Fin m → Fin 4 := fun a j ↦ if j = i₀ ∨ j = i₁ then a.succ else 0
  have htwo_sum : ∑ a : Fin 3, A (twoIdx a) = 1 :=
    spinRepTensor_sum_two_pauli_eq_one (by omega) hρ
  have hpair_eq : ∀ (S : Finset (Fin m)), S.card = 2 → ∀ a : Fin 3,
      A (fun j ↦ if j ∈ S then a.succ else 0) = A (twoIdx a) := by
    intro S hScard a
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hScard
    let σ₁ : Equiv.Perm (Fin m) := Equiv.swap i₀ p
    let q' : Fin m := σ₁.symm q
    have hq'0 : q' ≠ i₀ := fun h ↦ by
      have hq : q = σ₁ i₀ := by rw [← h]; simp [q']
      rw [Equiv.swap_apply_left] at hq; exact hpq hq.symm
    let σ : Equiv.Perm (Fin m) := σ₁ * Equiv.swap i₁ q'
    have hσ0 : σ i₀ = p := by simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne h01 hq'0.symm]
    have hσ1 : σ i₁ = q := by simp [σ, q']
    have hcomp : (fun j ↦ if j ∈ ({p, q} : Finset (Fin m)) then a.succ else 0) ∘ σ = twoIdx a := by
      funext j
      simp only [Function.comp_apply, Finset.mem_insert, Finset.mem_singleton, twoIdx]
      have hiff : σ j = p ∨ σ j = q ↔ j = i₀ ∨ j = i₁ := by
        rw [← hσ0, ← hσ1, σ.injective.eq_iff, σ.injective.eq_iff]
      by_cases hj : j = i₀ ∨ j = i₁ <;> simp [hj, hiff]
    rw [← hAsym σ, hcomp]
  have hinner_ge : ∀ k ∈ Finset.univ.erase i₀,
      ((Nat.choose (m - 2) 2 : ℕ) : ℝ) ≤
        ∑ idx : Fin m → Fin 4,
          if idx i₀ = 0 ∧ idx k = 0 ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0 := by
    intro k hk
    let U : Finset (Fin m) := (Finset.univ.erase i₀).erase k
    have hUcard : U.card = m - 2 := by
      rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]
      omega
    let P2 : Finset (Finset (Fin m)) := U.powersetCard 2
    let f : Fin 3 × Finset (Fin m) → Fin m → Fin 4 := fun p j ↦ if j ∈ p.2 then p.1.succ else 0
    have hfinj : Set.InjOn f ↑((Finset.univ : Finset (Fin 3)) ×ˢ P2) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hS₁ : p₁.2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).2
      have hS_eq : p₁.2 = p₂.2 := by
        ext j
        have hj := congrFun heq j; dsimp [f] at hj
        by_cases h1 : j ∈ p₁.2 <;> by_cases h2 : j ∈ p₂.2
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte] at hj; exact absurd hj (Fin.succ_ne_zero _)
        · simp only [h1, h2, ↓reduceIte] at hj; exact absurd hj.symm (Fin.succ_ne_zero _)
        · simp [h1, h2]
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < p₁.2.card by omega)
      have ha_eq : p₁.1 = p₂.1 := by
        have hj' := congrFun heq j; dsimp [f] at hj'
        have hj2 : j ∈ p₂.2 := hS_eq ▸ hj
        simp only [hj, hj2, ↓reduceIte] at hj'
        exact Fin.succ_injective _ hj'
      exact Prod.ext ha_eq hS_eq
    let g : (Fin m → Fin 4) → ℝ :=
      fun idx ↦ if idx i₀ = 0 ∧ idx k = 0 ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0
    have hsub : ∑ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ P2, g (f p) ≤ ∑ idx, g idx := by
      rw [← Finset.sum_image (f := g) (g := f) (fun x hx y hy hxy ↦ hfinj hx hy hxy)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun idx _ _ ↦ by dsimp [g]; split_ifs <;> [exact norm_nonneg (A idx); exact le_rfl])
    have hcond : ∀ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ P2,
        (f p) i₀ = 0 ∧ (f p) k = 0 ∧ ¬ IsDiagIndex (f p) := by
      intro p hp
      obtain ⟨hsubU, hcard2⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2
      have hi₀_not : i₀ ∉ p.2 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hsubU h)).2).1 rfl
      have hk_not : k ∉ p.2 := fun h ↦ (Finset.mem_erase.mp (hsubU h)).1 rfl
      refine ⟨by simp [f, hi₀_not], by simp [f, hk_not], fun hdiag ↦ ?_⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < p.2.card by omega)
      have hji := (isDiagIndex_def _).mp hdiag j i₀
      simp [f, hj, hi₀_not] at hji
    calc
      ((Nat.choose (m - 2) 2 : ℕ) : ℝ)
        = (P2.card : ℝ) * 1 := by rw [Finset.card_powersetCard, hUcard, mul_one]
      _ = ∑ S ∈ P2, ∑ a : Fin 3, A (twoIdx a) := by simp [htwo_sum]
      _ ≤ ∑ S ∈ P2, ∑ a : Fin 3, ‖A (twoIdx a)‖ :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
              by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ = ∑ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ P2, g (f p) := by
            rw [Finset.sum_product_right]
            refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hc := hcond (a, S) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hS⟩)
            dsimp [g]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
              hpair_eq S (Finset.mem_powersetCard.mp hS).2 a]
      _ ≤ ∑ idx, g idx := hsub
  have hchoose_real :
      ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) / 2 = ((Nat.choose (m - 2) 2 : ℕ) : ℝ) := by
    have hnat : 2 * Nat.choose (m - 2) 2 = (m - 2) * (m - 3) := by
      rw [Nat.choose_two_right, show m - 2 - 1 = m - 3 by omega]
      exact Nat.mul_div_cancel' (by
        have hev := Nat.even_mul_pred_self (m - 2)
        rw [show m - 2 - 1 = m - 3 by omega] at hev
        exact even_iff_two_dvd.mp hev)
    have hcast : (2 : ℝ) * ((Nat.choose (m - 2) 2 : ℕ) : ℝ) =
        ((m - 2 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hchoose_real, tgmWeight_def]
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hsum_ge :
      ((m - 1 : ℕ) : ℝ) * ((Nat.choose (m - 2) 2 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.univ.erase i₀,
          ∑ idx : Fin m → Fin 4,
            if idx i₀ = 0 ∧ idx k = 0 ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0 := by
    calc
      ((m - 1 : ℕ) : ℝ) * ((Nat.choose (m - 2) 2 : ℕ) : ℝ)
        = ∑ _ ∈ Finset.univ.erase i₀, ((Nat.choose (m - 2) 2 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
              nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hinner_ge
  have hmul := mul_le_mul_of_nonneg_left hsum_ge
    (show (0 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) by positivity)
  have hcancel :
      (1 / ((m - 1 : ℕ) : ℝ)) * (((m - 1 : ℕ) : ℝ) * ((Nat.choose (m - 2) 2 : ℕ) : ℝ)) =
        ((Nat.choose (m - 2) 2 : ℕ) : ℝ) := by field_simp [hm1.ne']
  linarith

/-- For any higher spin `j ≥ 2` (`m ≥ 4`) and any spin state `ρ`, the `(0, 0)` diagonal entry
of the tensor-generated matrix of `𝒜(ρ)` is nonpositive. -/
theorem tensorGeneratedMatrix_zero_zero_nonpos_of_isSpinState {m : ℕ} (hm : 4 ≤ m)
    {ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hρ : IsSpinState m ρ) :
    tensorGeneratedMatrix (by omega) (spinRepTensor m ρ) 0 0 ≤ 0 := by
  rw [tensorGeneratedMatrix_apply_self, spinRepTensor_zero hρ, norm_one]
  have hge := tgmWeight_zero_zero_ge_of_isSpinState hm hρ
  have hm2 : (2 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m - 2 by omega)
  have hm3 : (1 : ℝ) ≤ ((m - 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 3 by omega)
  nlinarith

end HigherSpinObstruction

section WitnessesAndCopositivity

private theorem univ_perm_fin2 :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

private theorem one_ne_swap_fin2 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide

/-- Maximally mixed spin-1 density matrix `(1 / 3) P_sym` on `(ℂ^2)^{⊗ 2}`. -/
noncomputable def maxMixedSpinOne : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  ((1 / 3 : ℂ)) • symmetrizerMatrix 2

theorem maxMixedSpinOne_def : maxMixedSpinOne = ((1 / 3 : ℂ)) • symmetrizerMatrix 2 := by rfl

/-- The maximally mixed spin-1 matrix is a valid spin-1 state. -/
theorem isSpinState_maxMixedSpinOne : IsSpinState 2 maxMixedSpinOne := by
  have hP_psd : (symmetrizerMatrix 2).PosSemidef := by
    have hsq : symmetrizerMatrix 2 = (symmetrizerMatrix 2)ᴴ * symmetrizerMatrix 2 := by
      rw [(symmetrizerMatrix_isHermitian 2).eq, symmetrizerMatrix_mul_self]
    rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hP_trace : (symmetrizerMatrix 2).trace = 3 := by
    have hcard2 : (Nat.factorial 2 : ℂ) = 2 := by norm_num
    rw [symmetrizerMatrix_def, hcard2, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      univ_perm_fin2, Finset.sum_pair one_ne_swap_fin2]
    have htr1 : (qubitPermMatrix 2 1).trace = 4 := by
      simp [Matrix.trace, Matrix.diag, qubitPermMatrix_apply]
    have htr2 : (qubitPermMatrix 2 (Equiv.swap 0 1)).trace = 2 := by
      rw [Matrix.trace, ← Equiv.sum_comp (fin2PairEquiv (Fin 2)), Fintype.sum_prod_type]
      have hswap : ∀ a b : Fin 2, (![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b]) ↔ a = b :=
        fun a b ↦ ⟨fun h ↦ by simpa using (congrFun h 0).symm,
          fun h ↦ by subst h; ext k; fin_cases k <;> simp⟩
      simp only [fin2PairEquiv_apply, Matrix.diag, qubitPermMatrix_apply, hswap, Fin.sum_univ_two]
      norm_num
    rw [htr1, htr2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [maxMixedSpinOne_def]
    have hsmul : ((1 / 3 : ℂ) • symmetrizerMatrix 2) = (1 / 3 : ℝ) • symmetrizerMatrix 2 := by
      ext b c; simp [Complex.real_smul]
    rw [hsmul]; exact hP_psd.smul (by positivity)
  · rw [maxMixedSpinOne_def, Matrix.trace_smul, smul_eq_mul, hP_trace]; norm_num
  · intro σ b c
    rw [maxMixedSpinOne_def]
    have hmul := congrFun (congrFun (qubitPermMatrix_mul_symmetrizerMatrix 2 σ) b) c
    rw [qubitPermMatrix_mul_apply] at hmul; simp [Matrix.smul_apply, hmul]

/-- The representation tensor of `maxMixedSpinOne` is diagonal with entries `(1, 1/3, 1/3, 1/3)`. -/
theorem spinRepTensor_maxMixedSpinOne (idx : Fin 2 → Fin 4) :
    spinRepTensor 2 maxMixedSpinOne idx =
      if idx 0 = idx 1 then (if idx 0 = 0 then 1 else 1 / 3) else 0 := by
  have htr :
      (maxMixedSpinOne * pauliTensorOp 2 idx).trace =
        if idx 0 = idx 1 then (if idx 0 = 0 then (1 : ℂ) else 1 / 3) else 0 := by
    have hcard2 : (Nat.factorial 2 : ℂ) = 2 := by norm_num
    rw [maxMixedSpinOne_def, symmetrizerMatrix_def, hcard2, smul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, univ_perm_fin2, Finset.sum_pair one_ne_swap_fin2,
      Matrix.add_mul, Matrix.trace_add]
    have htr_id :
        (qubitPermMatrix 2 1 * pauliTensorOp 2 idx).trace =
          (pauli4 (idx 0)).trace * (pauli4 (idx 1)).trace := by
      simp only [Matrix.trace, Matrix.diag, qubitPermMatrix_mul_apply]
      rw [← Equiv.sum_comp (fin2PairEquiv (Fin 2)), Fintype.sum_prod_type]
      simp only [fin2PairEquiv_apply, pauliTensorOp_apply, Fin.prod_univ_two, Function.comp_apply,
        Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
    have htr_swap :
        (qubitPermMatrix 2 (Equiv.swap 0 1) * pauliTensorOp 2 idx).trace =
          (pauli4 (idx 0) * pauli4 (idx 1)).trace := by
      simp only [Matrix.trace, Matrix.diag, qubitPermMatrix_mul_apply]
      rw [← Equiv.sum_comp (fin2PairEquiv (Fin 2)), Fintype.sum_prod_type]
      simp only [fin2PairEquiv_apply, pauliTensorOp_apply, Fin.prod_univ_two, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mul_apply]
      rw [Finset.sum_comm]
    have htr_pauli : ∀ μ : Fin 4, (pauli4 μ).trace = if μ = 0 then 2 else 0 := fun μ ↦ by
      fin_cases μ <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    rw [htr_id, htr_swap, pauli4_trace_mul, htr_pauli (idx 0), htr_pauli (idx 1)]
    by_cases h01 : idx 0 = idx 1
    · rw [h01]; by_cases h1 : idx 1 = 0 <;> simp [h1]; norm_num
    · simp only [h01, ↓reduceIte, add_zero]
      by_cases h0 : idx 0 = 0
      · have h1 : idx 1 ≠ 0 := fun hc ↦ h01 (h0.trans hc.symm)
        simp [h0, h1]
      · simp [h0]
  rw [spinRepTensor_apply, htr]; split_ifs <;> norm_num

private theorem isStronglySymmetric_of_isSymmetric_two {V R : Type*} [DecidableEq V]
    {A : Hypermatrix 2 V R} (hA : A.IsSymmetric) : IsStronglySymmetric A := by
  rw [isStronglySymmetric_def]
  intro idx₁ idx₂ hsupp
  have hmem : ∀ (f g : Fin 2 → V), indexSupport f = indexSupport g →
      ∀ j : Fin 2, f j = g 0 ∨ f j = g 1 := fun f g hfg j ↦ by
    obtain ⟨k, hk⟩ := mem_indexSupport_iff.mp (hfg ▸ mem_indexSupport_iff.mpr ⟨j, rfl⟩)
    fin_cases k <;> [exact Or.inl hk.symm; exact Or.inr hk.symm]
  have h0 := hmem idx₁ idx₂ hsupp 0; have h1 := hmem idx₁ idx₂ hsupp 1
  have h2 := hmem idx₂ idx₁ hsupp.symm 0; have h3 := hmem idx₂ idx₁ hsupp.symm 1
  by_cases heq : idx₁ = idx₂
  · rw [heq]
  · have hswap : idx₁ = idx₂ ∘ Equiv.swap 0 1 := by
      ext k; fin_cases k
      · rcases h0 with h00 | h01
        · rcases h1 with h10 | h11
          · rcases h3 with h30 | h31 <;> simp_all
          · exact absurd (by ext j; fin_cases j <;> assumption) heq
        · simpa using h01
      · rcases h1 with h10 | h11
        · simpa using h10
        · rcases h0 with h00 | h01
          · exact absurd (by ext j; fin_cases j <;> assumption) heq
          · rcases h2 with h20 | h21 <;> simp_all
    rw [hswap, hA]

/-- The representation tensor of `maxMixedSpinOne` is strongly symmetric. -/
theorem isStronglySymmetric_spinRepTensor_maxMixedSpinOne :
    IsStronglySymmetric (spinRepTensor 2 maxMixedSpinOne) :=
  isStronglySymmetric_of_isSymmetric_two (spinRepTensor_isSymmetric isSpinState_maxMixedSpinOne)

/-- The tensor-generated matrix of `spinRepTensor 2 maxMixedSpinOne` is an `H`-matrix. -/
theorem isHMatrix_tgm_maxMixedSpinOne :
    (tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 maxMixedSpinOne)).IsHMatrix := by
  have hdiag :
      tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 maxMixedSpinOne) =
        Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 1 / 3) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [tensorGeneratedMatrix_apply_self, tgmWeight_self_eq_zero_two, sub_zero,
        spinRepTensor_maxMixedSpinOne, Matrix.diagonal_apply_eq]
      by_cases hi : i = 0 <;> simp [hi]
    · rw [tensorGeneratedMatrix_apply_ne _ _ hij, Matrix.diagonal_apply_ne _ hij, tgmWeight_def]
      suffices h0 : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 2), ∑ idx : Fin 2 → Fin 4,
          (if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then
            ‖spinRepTensor 2 maxMixedSpinOne idx‖ else 0) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
      have hk1 : k = 1 := by
        have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        fin_cases k <;> [exact absurd rfl hne; rfl]
      split_ifs with h
      · have h0 : idx 0 = i := h.1
        have h1 : idx 1 = j := by simpa [hk1] using h.2.1
        rw [spinRepTensor_maxMixedSpinOne, h0, h1, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij),
          norm_zero]
      · rfl
  rw [hdiag, Matrix.isHMatrix_diagonal_iff]
  intro i; by_cases hi : i = 0 <;> simp [hi]

/-- Coherent spin-1 state along the `+z` axis (`|00⟩⟨00|`). -/
def coherentZSpinOne : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  spinCoherentDensity 2 ![1, 0]

theorem coherentZSpinOne_def : coherentZSpinOne = spinCoherentDensity 2 ![1, 0] := by rfl

/-- The `+z` spin-1 coherent state is a valid spin-1 state. -/
theorem isSpinState_coherentZSpinOne : IsSpinState 2 coherentZSpinOne :=
  isSpinState_spinCoherentDensity 2 (by simp [Fin.sum_univ_two])

/-- Explicit formula for the representation tensor of `coherentZSpinOne`. -/
theorem spinRepTensor_coherentZSpinOne (idx : Fin 2 → Fin 4) :
    spinRepTensor 2 coherentZSpinOne idx =
      if (idx 0 = 0 ∨ idx 0 = 3) ∧ (idx 1 = 0 ∨ idx 1 = 3) then 1 else 0 := by
  have hu : ∑ b : Fin 2, ‖(![1, 0] : Fin 2 → ℂ) b‖ ^ 2 = 1 := by simp [Fin.sum_univ_two]
  rw [coherentZSpinOne_def, spinRepTensor_spinCoherentDensity 2 hu idx, Fin.prod_univ_two]
  have hbloch : ∀ μ : Fin 4, blochVec4 (qubitBlochVec ![1, 0]) μ =
      if μ = 0 ∨ μ = 3 then 1 else 0 := fun μ ↦ by
    refine Fin.cases (by simp) (fun a ↦ ?_) μ
    rw [blochVec4_succ]
    fin_cases a <;>
      simp [qubitBlochVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hbloch (idx 0), hbloch (idx 1)]; split_ifs <;> simp_all

/-- The representation tensor of `coherentZSpinOne` is a Qi–Xu–Xu strongly symmetric hierarchically
dominated nonnegative tensor (`h {0, 3} = 1`, all other weights `0`). -/
theorem isHierarchicallyDominatedNonneg_spinRepTensor_coherentZSpinOne :
    IsHierarchicallyDominatedNonneg (spinRepTensor 2 coherentZSpinOne) := by
  rw [isHierarchicallyDominatedNonneg_def]
  refine ⟨fun T ↦ if T = ({0, 3} : Finset (Fin 4)) then 1 else 0,
    fun T ↦ by dsimp only; split_ifs <;> norm_num, fun idx ↦ ?_⟩
  rw [spinRepTensor_coherentZSpinOne]
  have hmem : ({0, 3} : Finset (Fin 4)) ∈
      Finset.univ.filter (fun T : Finset (Fin 4) ↦ indexSupport idx ⊆ T ∧ T.card ≤ 2) ↔
      (idx 0 = 0 ∨ idx 0 = 3) ∧ (idx 1 = 0 ∨ idx 1 = 3) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff,
      mem_indexSupport_iff, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two]
    exact ⟨fun h ↦ ⟨h.1 (Or.inl rfl), h.1 (Or.inr rfl)⟩,
      fun h ↦ ⟨by rintro v (rfl | rfl) <;> [exact h.1; exact h.2], by decide⟩⟩
  rw [Finset.sum_ite_eq', if_congr hmem rfl rfl]

/-- The tensor-generated matrix of `coherentZSpinOne` is not an `H`-matrix (its `(1, 1)` diagonal
entry vanishes). -/
theorem not_isHMatrix_tgm_coherentZSpinOne :
    ¬ (tensorGeneratedMatrix (le_refl 2) (spinRepTensor 2 coherentZSpinOne)).IsHMatrix := by
  intro hH; have hne := hH.diag_ne_zero (1 : Fin 4)
  rw [tensorGeneratedMatrix_apply_self, tgmWeight_self_eq_zero_two, sub_zero,
    spinRepTensor_coherentZSpinOne] at hne; simp at hne

/-- If `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖` for all `i`, then every entry of the tensor-generated matrix is
nonnegative. -/
theorem tensorGeneratedMatrix_entrywise_nonneg {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖) (i j : V) :
    0 ≤ tensorGeneratedMatrix hm A i j := by
  by_cases hij : i = j
  · subst hij; rw [tensorGeneratedMatrix_apply_self]; linarith [hdiag i]
  · rw [tensorGeneratedMatrix_apply_ne hm A hij]; exact tgmWeight_nonneg hm A i j

/-- If `s_{ii}(𝒜) ≤ ‖a_{i⋯i}‖` for all `i`, then the tensor-generated matrix is copositive:
`xᵀ (A x) ≥ 0` for every entrywise nonnegative vector `x`. -/
theorem tensorGeneratedMatrix_copositive {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (hdiag : ∀ i : V, tgmWeight hm A i i ≤ ‖A (fun _ ↦ i)‖)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ dotProduct x ((tensorGeneratedMatrix hm A) *ᵥ x) :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) <|
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (tensorGeneratedMatrix_entrywise_nonneg hm hdiag i j) (hx j)

end WitnessesAndCopositivity

end Papers.arxiv_2410_18592
