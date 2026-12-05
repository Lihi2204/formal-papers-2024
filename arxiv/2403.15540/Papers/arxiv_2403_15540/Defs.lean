module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Unstructured Search via CTQW and QAOA (`arXiv:2403.15540`)

This module defines the `n`-qubit unstructured search Hamiltonians, continuous-time quantum walk
(CTQW) evolution, Quantum Approximate Optimization Algorithm (QAOA) ansatz, and core parameters
from Campos, Rabinovich, and Uvarov (`arXiv:2403.15540`, Section II and Appendix A).

## Main definitions

- `BitString`: `n`-bit computational basis strings `Fin n → Bool` on `Cslib.Quantum.Qubits n`.
- `plusState`: uniform superposition `|+⟩^{⊗ n}` in `Cslib.Quantum.Qubits n`.
- `pauliXAt`, `pauliZAt`, `mixerMatrix`, `pauliZSum`: single-qubit Pauli operators `X_j`, `Z_j`
  and the hypercube transverse-field mixer `H_x = ∑_j X_j`.
- `targetProjMatrix`, `zeroProjMatrix`: target state projector `H_w = |w⟩⟨w|` and `H_0`.
- `ctqwHamiltonian`, `ctqwUnitary`, `ctqwState`, `ctqwOverlap`: CTQW evolution
  `U(α, t) = exp(-i (α H_x + H_w) t)` and target overlap `|⟨w | U(α, t) | +^n⟩|^2` (Eqs. 1–2).
- `qaoaLayer`, `qaoaUnitary`, `qaoaState`, `qaoaOverlap`: depth-`p` QAOA ansatz and target
  overlap `|⟨w | ψ_p(γ, β)⟩|^2` (Eqs. 6–7).
- `binomProb`, `alphaStar`, `tStar`: binomial weights `P_k = C(n, k) / 2^n`, optimal CTQW
  parameter `α* = (1/2) ∑_{k=1}^n P_k / k` (Appendix A Eq. A10), and evolution time
  `t* = (π / 2) √(2^n)`.

## Main results

- `ctqwUnitary_mem_unitaryGroup`, `qaoaUnitary_mem_unitaryGroup`: unitarity of CTQW and QAOA.
- `ctqwOverlap_target_indep`, `qaoaOverlap_target_indep`: target-string independence via
  bit-flip conjugation `U_x` (Section II.A–B).
- `exists_reduced_qaoa_angles`: periodicity reduction of arbitrary real QAOA angles into
  `γ_k ∈ [0, 2π)` and `β_k ∈ [0, π)` preserving target overlap exactly.
- `exp_mixer_apply_plusState`: `|+⟩^{⊗ n}` is an eigenstate of `exp(-i t H_x)` with phase
  `exp(-i t n)`.
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset
open scoped ComplexOrder Function

/-- An `n`-bit computational basis string `Fin n → Bool`. -/
abbrev BitString (n : ℕ) := Fin n → Bool

/-- The all-zeros bit string `0^n`. -/
def zeroBitString (n : ℕ) : BitString n := fun _ ↦ false

/-- Every coordinate of `zeroBitString n` is `false`. -/
lemma zeroBitString_apply (n : ℕ) (i : Fin n) : zeroBitString n i = false := by rfl

/-- Bitwise XOR of two `n`-bit strings. -/
def bitFlip {n : ℕ} (w z : BitString n) : BitString n := fun i ↦ xor (w i) (z i)

/-- Coordinate formula for `bitFlip`. -/
lemma bitFlip_apply {n : ℕ} (w z : BitString n) (i : Fin n) :
    bitFlip w z i = xor (w i) (z i) := by rfl

/-- The Hamming weight (number of `true` bits) of an `n`-bit string. -/
def hammingWeight {n : ℕ} (z : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ z i = true).card

/-- Formula for `hammingWeight`. -/
lemma hammingWeight_eq {n : ℕ} (z : BitString n) :
    hammingWeight z = (Finset.univ.filter fun i : Fin n ↦ z i = true).card := by rfl

/-- Bitwise XOR with a fixed string `w` is involutive. -/
lemma bitFlip_involutive {n : ℕ} (w : BitString n) : Function.Involutive (bitFlip w) := by
  intro z
  funext i
  simp only [bitFlip]
  cases w i <;> cases z i <;> rfl

/-- Bitwise XOR of a string with itself is `0^n`. -/
lemma bitFlip_self {n : ℕ} (w : BitString n) : bitFlip w w = zeroBitString n := by
  funext i
  simp only [bitFlip, zeroBitString]
  cases w i <;> rfl

/-- Bitwise XOR with `0^n` on the right is the identity. -/
lemma bitFlip_zero_right {n : ℕ} (w : BitString n) : bitFlip w (zeroBitString n) = w := by
  funext i
  simp only [bitFlip, zeroBitString]
  cases w i <;> rfl

/-- Bitwise XOR commutes with single-bit negation. -/
lemma bitFlip_update {n : ℕ} (w z : BitString n) (j : Fin n) :
    bitFlip w (Function.update z j (!z j)) =
      Function.update (bitFlip w z) j (!(bitFlip w z j)) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [bitFlip, Function.update_self]
    cases w i <;> cases z i <;> rfl
  · simp [bitFlip, Function.update_of_ne hi]

/-- The Hamming weight of an `n`-bit string is at most `n`. -/
lemma hammingWeight_le {n : ℕ} (z : BitString n) : hammingWeight z ≤ n := by
  calc
    hammingWeight z ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- The all-zeros string has Hamming weight `0`. -/
lemma hammingWeight_zeroBitString (n : ℕ) : hammingWeight (zeroBitString n) = 0 := by
  simp [hammingWeight, zeroBitString]

/-- A bit string has Hamming weight `0` iff it equals `0^n`. -/
lemma hammingWeight_eq_zero_iff {n : ℕ} {z : BitString n} :
    hammingWeight z = 0 ↔ z = zeroBitString n := by
  constructor
  · intro h
    funext i
    have hmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ z j = true) := by
      rw [Finset.card_eq_zero.mp h]
      simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hz : z i
    · rfl
    · exact absurd hz hmem
  · rintro rfl
    exact hammingWeight_zeroBitString n

/-! ### Uniform superposition state `|+⟩^{⊗ n}` -/

/-- The uniform superposition state `|+⟩^{⊗ n} = 2^{-n/2} ∑_z |z⟩` in `Cslib.Quantum.Qubits n`. -/
noncomputable def plusState (n : ℕ) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 (fun _ : BitString n ↦ ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ))

/-- Coordinate formula for `|+⟩^{⊗ n}`. -/
lemma plusState_apply (n : ℕ) (z : BitString n) :
    (plusState n).ofLp z = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) := by rfl

/-- The uniform superposition state `|+⟩^{⊗ n}` has unit norm. -/
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [EuclideanSpace.norm_eq]
  have hterm : ∀ z : BitString n, ‖(plusState n).ofLp z‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    intro z
    rw [plusState_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_inv_cancel₀ hpos.ne', Real.sqrt_one]

/-! ### Pauli operators, hypercube mixer `H_x`, and target projector `H_w` -/

/-- Pauli `X` acting on qubit `j` of an `n`-qubit system. -/
def pauliXAt (n : ℕ) (j : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun y z ↦ if y = Function.update z j (!z j) then 1 else 0

/-- Pauli `Z` acting on qubit `j` of an `n`-qubit system. -/
def pauliZAt (n : ℕ) (j : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun z ↦ if z j then (-1 : ℂ) else 1

/-- The hypercube adjacency / transverse-field mixer `H_x = ∑_{j=1}^n X_j`. -/
def mixerMatrix (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ j : Fin n, pauliXAt n j

/-- Sum formula for `mixerMatrix`. -/
lemma mixerMatrix_eq (n : ℕ) : mixerMatrix n = ∑ j : Fin n, pauliXAt n j := by rfl

/-- The sum of Pauli `Z` operators `∑_{j=1}^n Z_j` used in the Hadamard-basis diagonalization. -/
def pauliZSum (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ j : Fin n, pauliZAt n j

/-- Sum formula for `pauliZSum`. -/
lemma pauliZSum_eq (n : ℕ) : pauliZSum n = ∑ j : Fin n, pauliZAt n j := by rfl

/-- The rank-1 projector `H_w = |w⟩⟨w|` onto the target computational basis state `|w⟩`. -/
def targetProjMatrix (n : ℕ) (w : BitString n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun y z ↦ if y = w ∧ z = w then 1 else 0

/-- The projector `H_0 = |0^n⟩⟨0^n|` onto the all-zeros state. -/
def zeroProjMatrix (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  targetProjMatrix n (zeroBitString n)

/-- Formula relating `zeroProjMatrix` to `targetProjMatrix`. -/
lemma zeroProjMatrix_eq (n : ℕ) : zeroProjMatrix n = targetProjMatrix n (zeroBitString n) := by rfl

/-- The bit-flip unitary `U_x = ⊗_{j=1}^n X_j^{w_j}` mapping `|0^n⟩` to `|w⟩`. -/
def bitFlipMatrix (n : ℕ) (w : BitString n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun y z ↦ if y = bitFlip w z then 1 else 0

private lemma update_not_involutive {n : ℕ} (j : Fin n) (z : BitString n) :
    Function.update (Function.update z j (!z j)) j (!(Function.update z j (!z j) j)) = z := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

/-- Entry formula for `pauliXAt`. -/
lemma pauliXAt_apply (n : ℕ) (j : Fin n) (y z : BitString n) :
    pauliXAt n j y z = if y = Function.update z j (!z j) then 1 else 0 := by rfl

/-- Entry formula for `pauliZAt`. -/
lemma pauliZAt_apply (n : ℕ) (j : Fin n) (y z : BitString n) :
    pauliZAt n j y z = if y = z then (if z j then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = z
  · subst h; simp [pauliZAt]
  · simp [pauliZAt, h]

/-- Each `X_j` is Hermitian. -/
lemma pauliXAt_isHermitian (n : ℕ) (j : Fin n) : (pauliXAt n j).IsHermitian := by
  ext y z
  simp only [Matrix.conjTranspose_apply, pauliXAt_apply]
  have hiff : z = Function.update y j (!y j) ↔ y = Function.update z j (!z j) := by
    constructor <;> intro h
    · rw [h]; exact (update_not_involutive j y).symm
    · rw [h]; exact (update_not_involutive j z).symm
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact star_zero ℂ

/-- Each `X_j` squares to the identity. -/
lemma pauliXAt_mul_self (n : ℕ) (j : Fin n) : pauliXAt n j * pauliXAt n j = 1 := by
  ext y z
  simp only [Matrix.mul_apply, pauliXAt_apply, Matrix.one_apply]
  have hsum :
      (∑ x : BitString n,
        (if y = Function.update x j (!x j) then (1 : ℂ) else 0) *
        (if x = Function.update z j (!z j) then 1 else 0)) =
      if y = Function.update (Function.update z j (!z j)) j
          (!(Function.update z j (!z j) j)) then 1 else 0 := by
    rw [Finset.sum_eq_single (Function.update z j (!z j))]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, update_not_involutive j z]

/-- Distinct single-qubit Pauli `X` operators commute. -/
lemma pauliXAt_commute (n : ℕ) (i j : Fin n) : Commute (pauliXAt n i) (pauliXAt n j) := by
  change pauliXAt n i * pauliXAt n j = pauliXAt n j * pauliXAt n i
  ext y z
  simp only [Matrix.mul_apply, pauliXAt_apply]
  have hL :
      (∑ x : BitString n,
        (if y = Function.update x i (!x i) then (1 : ℂ) else 0) *
        (if x = Function.update z j (!z j) then 1 else 0)) =
      if y = Function.update (Function.update z j (!z j)) i
          (!(Function.update z j (!z j) i)) then 1 else 0 := by
    rw [Finset.sum_eq_single (Function.update z j (!z j))]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR :
      (∑ x : BitString n,
        (if y = Function.update x j (!x j) then (1 : ℂ) else 0) *
        (if x = Function.update z i (!z i) then 1 else 0)) =
      if y = Function.update (Function.update z i (!z i)) j
          (!(Function.update z i (!z i) j)) then 1 else 0 := by
    rw [Finset.sum_eq_single (Function.update z i (!z i))]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  have heq :
      Function.update (Function.update z j (!z j)) i (!(Function.update z j (!z j) i)) =
      Function.update (Function.update z i (!z i)) j (!(Function.update z i (!z i) j)) := by
    funext k
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hki : k = i
      · subst hki; simp [Function.update_of_ne hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Function.update_of_ne (Ne.symm hij)]
        · simp [Function.update_of_ne hki, Function.update_of_ne hkj]
  rw [heq]

/-- The mixer matrix `H_x` is Hermitian. -/
theorem mixerMatrix_isHermitian (n : ℕ) : (mixerMatrix n).IsHermitian := by
  rw [mixerMatrix, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ pauliXAt_isHermitian n j

/-- The target projector `H_w = |w⟩⟨w|` is Hermitian. -/
theorem targetProjMatrix_isHermitian (n : ℕ) (w : BitString n) :
    (targetProjMatrix n w).IsHermitian := by
  ext y z
  simp only [Matrix.conjTranspose_apply, targetProjMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h3.2, h3.1⟩ h1
  · exact star_zero ℂ

/-- The target projector `H_w` is idempotent: `H_w * H_w = H_w`. -/
theorem targetProjMatrix_mul_self (n : ℕ) (w : BitString n) :
    targetProjMatrix n w * targetProjMatrix n w = targetProjMatrix n w := by
  ext y z
  simp only [Matrix.mul_apply, targetProjMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single w]
  · by_cases hy : y = w <;> by_cases hz : z = w <;> simp [hy, hz]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `H_w` on a computational basis vector. -/
theorem targetProjMatrix_mulVec (n : ℕ) (w : BitString n) (v : BitString n → ℂ) (y : BitString n) :
    (targetProjMatrix n w *ᵥ v) y = if y = w then v w else 0 := by
  simp only [Matrix.mulVec, dotProduct, targetProjMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single w]
  · by_cases hy : y = w <;> simp [hy]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `X_j` on a vector. -/
theorem pauliXAt_mulVec (n : ℕ) (j : Fin n) (v : BitString n → ℂ) (y : BitString n) :
    (pauliXAt n j *ᵥ v) y = v (Function.update y j (!y j)) := by
  simp only [Matrix.mulVec, dotProduct, pauliXAt_apply]
  rw [Finset.sum_eq_single (Function.update y j (!y j))]
  · rw [update_not_involutive j y]; simp
  · intro x _ hx
    have hne : y ≠ Function.update x j (!x j) := by
      intro h; apply hx; rw [h]; exact (update_not_involutive j x).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `H_x` on a vector. -/
theorem mixerMatrix_mulVec (n : ℕ) (v : BitString n → ℂ) (y : BitString n) :
    (mixerMatrix n *ᵥ v) y = ∑ j : Fin n, v (Function.update y j (!y j)) := by
  simp only [mixerMatrix, Matrix.sum_mulVec, Finset.sum_apply, pauliXAt_mulVec]

/-- `|+⟩^{⊗ n}` is an eigenvector of `H_x` with eigenvalue `n`. -/
theorem mixerMatrix_mulVec_plusState (n : ℕ) :
    mixerMatrix n *ᵥ (plusState n).ofLp = (n : ℂ) • (plusState n).ofLp := by
  funext y
  simp [mixerMatrix_mulVec, plusState_apply]

/-- The bit-flip matrix `U_x` is Hermitian. -/
theorem bitFlipMatrix_isHermitian (n : ℕ) (w : BitString n) : (bitFlipMatrix n w).IsHermitian := by
  ext y z
  simp only [Matrix.conjTranspose_apply, bitFlipMatrix, Matrix.of_apply]
  have hiff : z = bitFlip w y ↔ y = bitFlip w z := by
    constructor <;> intro h
    · rw [h]; exact (bitFlip_involutive w y).symm
    · rw [h]; exact (bitFlip_involutive w z).symm
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact star_zero ℂ

/-- The bit-flip matrix `U_x` squares to the identity. -/
theorem bitFlipMatrix_mul_self (n : ℕ) (w : BitString n) :
    bitFlipMatrix n w * bitFlipMatrix n w = 1 := by
  ext y z
  simp only [Matrix.mul_apply, bitFlipMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (bitFlip w z)]
  · rw [bitFlip_involutive w z]; simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The bit-flip matrix `U_x` is unitary. -/
theorem bitFlipMatrix_mem_unitaryGroup (n : ℕ) (w : BitString n) :
    bitFlipMatrix n w ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (bitFlipMatrix_isHermitian n w).eq]
  exact bitFlipMatrix_mul_self n w

/-- Action of `U_x` on a vector permutes coordinates by bitwise XOR with `w`. -/
theorem bitFlipMatrix_mulVec (n : ℕ) (w : BitString n) (v : BitString n → ℂ) (y : BitString n) :
    (bitFlipMatrix n w *ᵥ v) y = v (bitFlip w y) := by
  simp only [Matrix.mulVec, dotProduct, bitFlipMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (bitFlip w y)]
  · rw [bitFlip_involutive w y]; simp
  · intro x _ hx
    have hne : y ≠ bitFlip w x := by
      intro h; apply hx; rw [h]; exact (bitFlip_involutive w x).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `U_x` fixes `|+⟩^{⊗ n}`. -/
theorem bitFlipMatrix_mulVec_plusState (n : ℕ) (w : BitString n) :
    bitFlipMatrix n w *ᵥ (plusState n).ofLp = (plusState n).ofLp := by
  funext y
  simp [bitFlipMatrix_mulVec, plusState_apply]

/-- `U_x` maps `|0^n⟩` to `|w⟩`. -/
theorem bitFlipMatrix_mulVec_ket_zero (n : ℕ) (w : BitString n) :
    bitFlipMatrix n w *ᵥ (Cslib.Quantum.ket (zeroBitString n)).ofLp =
      (Cslib.Quantum.ket w).ofLp := by
  funext y
  simp only [bitFlipMatrix_mulVec, Cslib.Quantum.ket_apply]
  have hiff : bitFlip w y = zeroBitString n ↔ y = w := by
    constructor
    · intro h
      have h1 := congrArg (bitFlip w) h
      rw [bitFlip_involutive w y, bitFlip_zero_right] at h1
      exact h1
    · intro h
      rw [h, bitFlip_self]
  by_cases hy : y = w
  · subst hy
    simp only [bitFlip_self, ↓reduceIte]
  · have hz : bitFlip w y ≠ zeroBitString n := mt hiff.mp hy
    simp only [hz, hy, ↓reduceIte]

/-- `U_x` commutes with `H_x`. -/
theorem bitFlipMatrix_conj_mixer (n : ℕ) (w : BitString n) :
    bitFlipMatrix n w * mixerMatrix n * bitFlipMatrix n w = mixerMatrix n := by
  have hmul : ∀ j : Fin n,
      bitFlipMatrix n w * pauliXAt n j * bitFlipMatrix n w = pauliXAt n j := by
    intro j
    ext y z
    simp only [Matrix.mul_apply, bitFlipMatrix, pauliXAt_apply, Matrix.of_apply]
    have hinner : ∀ x : BitString n,
        (∑ u : BitString n,
          (if y = bitFlip w u then (1 : ℂ) else 0) *
          (if u = Function.update x j (!x j) then 1 else 0)) =
        if y = bitFlip w (Function.update x j (!x j)) then 1 else 0 := by
      intro x
      rw [Finset.sum_eq_single (Function.update x j (!x j))]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single (bitFlip w z)]
    · rw [bitFlip_update, bitFlip_involutive w z]; simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc
    bitFlipMatrix n w * mixerMatrix n * bitFlipMatrix n w
        = ∑ j : Fin n, bitFlipMatrix n w * pauliXAt n j * bitFlipMatrix n w := by
          simp [mixerMatrix, Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ j : Fin n, pauliXAt n j := Finset.sum_congr rfl fun j _ ↦ hmul j
    _ = mixerMatrix n := rfl

/-- `U_x` conjugates `H_0` into `H_w`. -/
theorem bitFlipMatrix_conj_zeroProj (n : ℕ) (w : BitString n) :
    bitFlipMatrix n w * zeroProjMatrix n * bitFlipMatrix n w = targetProjMatrix n w := by
  ext y z
  simp only [Matrix.mul_apply, bitFlipMatrix, zeroProjMatrix, targetProjMatrix, Matrix.of_apply]
  have hinner : ∀ x : BitString n,
      (∑ u : BitString n,
        (if y = bitFlip w u then (1 : ℂ) else 0) *
        (if u = zeroBitString n ∧ x = zeroBitString n then 1 else 0)) =
      if y = w ∧ x = zeroBitString n then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single (zeroBitString n)]
    · rw [bitFlip_zero_right]
      by_cases hy : y = w <;> by_cases hx : x = zeroBitString n <;> simp [hy, hx]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (zeroBitString n)]
  · have hiff : zeroBitString n = bitFlip w z ↔ z = w := by
      constructor
      · intro h
        have h1 := congrArg (bitFlip w) h
        rw [bitFlip_zero_right, bitFlip_involutive w z] at h1
        exact h1.symm
      · intro h
        rw [h, bitFlip_self]
    by_cases hy : y = w <;> by_cases hz : z = w
    · have h0 : zeroBitString n = bitFlip w z := hiff.mpr hz
      simp only [hy, hz, h0, and_self, ↓reduceIte, mul_one]
    · have h0 : zeroBitString n ≠ bitFlip w z := mt hiff.mp hz
      simp only [hy, hz, h0, and_self, and_false, ↓reduceIte, mul_zero]
    · simp only [hy, false_and, ↓reduceIte, zero_mul]
    · simp only [hy, false_and, ↓reduceIte, zero_mul]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Unitary exponentials of Hermitian matrices -/

/-- `Matrix.toEuclideanCLM` commutes with `NormedSpace.exp` on complex matrices. -/
theorem toEuclideanCLM_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hcont : Continuous
      (e.symm : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) → Matrix ι ι ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have heval : ∀ L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
        (e.symm L) i j = (L (Cslib.Quantum.ket j)).ofLp i := by
      intro L
      have h1 := Matrix.ofLp_toEuclideanCLM (e.symm L) (Cslib.Quantum.ket j)
      have h2 : e (e.symm L) = L := e.apply_symm_apply L
      rw [show Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (e.symm L) = L from h2] at h1
      have h3 := congrFun h1 i
      rw [h3]
      simp [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
    simp_rw [heval]
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) (Cslib.Quantum.ket j)).continuous
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (e A)).map
    e.symm.toAddMonoidHom hcont
  have hterm :
      (fun k : ℕ ↦ e.symm (((k.factorial : ℂ)⁻¹ • (e A) ^ k))) =
        (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • A ^ k)) := by
    funext k
    rw [map_smul, map_pow, e.symm_apply_apply]
    have hq : ((k.factorial : ℚ)⁻¹ : ℚ) • (A ^ k) = ((k.factorial : ℂ)⁻¹ : ℂ) • (A ^ k) := by
      rw [← Rat.cast_smul_eq_qsmul ℂ]
      push_cast; rfl
    exact hq.symm
  change HasSum (fun k : ℕ ↦ e.symm (((k.factorial : ℂ)⁻¹ • (e A) ^ k)))
    (e.symm (NormedSpace.exp (e A))) at hsum
  rw [hterm] at hsum
  have hEq : NormedSpace.exp A = e.symm (NormedSpace.exp (e A)) := by
    rw [NormedSpace.exp_eq_tsum_rat]
    exact hsum.tsum_eq
  rw [hEq, e.apply_symm_apply]

/-- If `H` is a Hermitian complex matrix and `t : ℝ`, then `exp (-i t H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  set M : Matrix ι ι ℂ := (-Complex.I * (t : ℂ)) • H
  have hskew : Mᴴ = -M := by
    simp only [M, Matrix.conjTranspose_smul, hH.eq, star_mul', Complex.star_def,
      Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg, ← neg_smul]
    congr 1; ring
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hskew,
    ← Matrix.exp_add_of_commute M (-M) (Commute.neg_right (Commute.refl M)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- If `A *ᵥ v = c • v`, then `exp(A) *ᵥ v = exp(c) • v`. -/
theorem exp_mulVec_of_eigenvec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {v : ι → ℂ} {c : ℂ} (hv : A *ᵥ v = c • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp c • v := by
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hTx : T x = c • x := by
    ext i
    change (A *ᵥ v) i = c * v i
    rw [hv]; rfl
  have hpow : ∀ k : ℕ, (T ^ k) x = (c ^ k) • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change T ((T ^ k) x) = _
      rw [ih, map_smul, hTx, smul_smul, mul_comm, pow_succ']
  have hsum1 : HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹ • T ^ k) x)) (NormedSpace.exp T x) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T
    have heval : Continuous (fun L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦ L x) :=
      ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) x |>.continuous
    exact h.map
      ({ toFun := fun L ↦ L x
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } :
        (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →+ EuclideanSpace ℂ ι) heval
  have hsum2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * c ^ k) • x) (Complex.exp c • x) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c
    rw [← Complex.exp_eq_exp_ℂ] at h
    have hsm : Continuous (fun z : ℂ ↦ z • x) := continuous_id.smul continuous_const
    exact h.map
      ({ toFun := fun z : ℂ ↦ z • x
         map_zero' := zero_smul _ _
         map_add' := fun a b ↦ add_smul a b x } : ℂ →+ EuclideanSpace ℂ ι) hsm
  have hterm : (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹ • T ^ k) x)) =
      (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * c ^ k) • x) := by
    funext k
    rw [smul_apply, hpow k, smul_smul]
  rw [hterm] at hsum1
  have hEq : NormedSpace.exp T x = Complex.exp c • x := hsum1.unique hsum2
  funext i
  have hi := congrArg (fun u : EuclideanSpace ℂ ι ↦ u.ofLp i) hEq
  rw [← toEuclideanCLM_exp A, Matrix.ofLp_toEuclideanCLM] at hi
  exact hi

/-- `|+⟩^{⊗ n}` is an eigenstate of `exp(-i t H_x)` with phase `exp(-i t n)`. -/
theorem exp_mixer_apply_plusState (n : ℕ) (t : ℝ) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • mixerMatrix n)) (plusState n) =
      Complex.exp (-Complex.I * (t : ℂ) * (n : ℂ)) • plusState n := by
  ext y
  rw [Matrix.ofLp_toEuclideanCLM]
  have heig : ((-Complex.I * (t : ℂ)) • mixerMatrix n) *ᵥ (plusState n).ofLp =
      (-Complex.I * (t : ℂ) * (n : ℂ)) • (plusState n).ofLp := by
    rw [Matrix.smul_mulVec, mixerMatrix_mulVec_plusState, smul_smul]
  exact congrFun (exp_mulVec_of_eigenvec heig) y

/-! ### CTQW evolution and overlap (Section II.A) -/

/-- The CTQW Hamiltonian `H(α) = α H_x + H_w` for target `w` and parameter `α`. -/
def ctqwHamiltonian (n : ℕ) (w : BitString n) (α : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
  (α : ℂ) • mixerMatrix n + targetProjMatrix n w

/-- Formula for `ctqwHamiltonian`. -/
lemma ctqwHamiltonian_eq (n : ℕ) (w : BitString n) (α : ℝ) :
    ctqwHamiltonian n w α = (α : ℂ) • mixerMatrix n + targetProjMatrix n w := by rfl

/-- The CTQW Hamiltonian `α H_x + H_w` is Hermitian. -/
theorem ctqwHamiltonian_isHermitian (n : ℕ) (w : BitString n) (α : ℝ) :
    (ctqwHamiltonian n w α).IsHermitian := by
  rw [ctqwHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, (mixerMatrix_isHermitian n).eq,
    (targetProjMatrix_isHermitian n w).eq]

/-- The CTQW unitary evolution operator `U(α, t) = exp(-i (α H_x + H_w) t)` (Eq. 1). -/
noncomputable def ctqwUnitary (n : ℕ) (w : BitString n) (α t : ℝ) :
    Matrix (BitString n) (BitString n) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • ctqwHamiltonian n w α)

/-- Formula for `ctqwUnitary`. -/
lemma ctqwUnitary_eq (n : ℕ) (w : BitString n) (α t : ℝ) :
    ctqwUnitary n w α t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • ctqwHamiltonian n w α) := by
  rfl

/-- The CTQW evolution operator `U(α, t)` is unitary. -/
theorem ctqwUnitary_mem_unitaryGroup (n : ℕ) (w : BitString n) (α t : ℝ) :
    ctqwUnitary n w α t ∈ Matrix.unitaryGroup (BitString n) ℂ :=
  exp_neg_I_smul_mem_unitaryGroup (ctqwHamiltonian_isHermitian n w α) t

/-- The CTQW evolved state `U(α, t) |+⟩^{⊗ n}`. -/
noncomputable def ctqwState (n : ℕ) (w : BitString n) (α t : ℝ) : Cslib.Quantum.Qubits n :=
  Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (ctqwUnitary n w α t) (plusState n)

/-- Formula for `ctqwState`. -/
lemma ctqwState_eq (n : ℕ) (w : BitString n) (α t : ℝ) :
    ctqwState n w α t =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (ctqwUnitary n w α t) (plusState n) := by
  rfl

/-- The CTQW state has unit norm. -/
theorem norm_ctqwState (n : ℕ) (w : BitString n) (α t : ℝ) :
    ‖ctqwState n w α t‖ = 1 := by
  have hU := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM
    (ctqwUnitary n w α t)).mp (ctqwUnitary_mem_unitaryGroup n w α t)
  rw [ctqwState, hU, norm_plusState]

/-- The CTQW target overlap `|⟨w | U(α, t) | +^n⟩|^2` (Eq. 2 / Eq. 5). -/
noncomputable def ctqwOverlap (n : ℕ) (w : BitString n) (α t : ℝ) : ℝ :=
  ‖inner ℂ (Cslib.Quantum.ket w) (ctqwState n w α t)‖ ^ 2

/-- Formula for `ctqwOverlap`. -/
lemma ctqwOverlap_eq (n : ℕ) (w : BitString n) (α t : ℝ) :
    ctqwOverlap n w α t = ‖inner ℂ (Cslib.Quantum.ket w) (ctqwState n w α t)‖ ^ 2 := by rfl

/-- The CTQW target overlap equals `Cslib.Quantum.measureProb` on `{w}`. -/
theorem ctqwOverlap_eq_measureProb (n : ℕ) (w : BitString n) (α t : ℝ) :
    ctqwOverlap n w α t = Cslib.Quantum.measureProb (ctqwState n w α t) {w} := by
  rw [ctqwOverlap, Cslib.Quantum.measureProb, Finset.sum_singleton]
  congr 2
  rw [PiLp.inner_apply, Finset.sum_eq_single w]
  · simp [Cslib.Quantum.ket_apply]
  · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The CTQW target overlap lies in `[0, 1]`. -/
theorem ctqwOverlap_nonneg (n : ℕ) (w : BitString n) (α t : ℝ) :
    0 ≤ ctqwOverlap n w α t := sq_nonneg _

/-- The CTQW target overlap is at most `1`. -/
theorem ctqwOverlap_le_one (n : ℕ) (w : BitString n) (α t : ℝ) :
    ctqwOverlap n w α t ≤ 1 := by
  rw [ctqwOverlap_eq_measureProb]
  calc
    Cslib.Quantum.measureProb (ctqwState n w α t) {w}
        ≤ Cslib.Quantum.measureProb (ctqwState n w α t) Finset.univ :=
          Cslib.Quantum.measureProb_le_measureProb_univ _ _
    _ = ‖ctqwState n w α t‖ ^ 2 := Cslib.Quantum.measureProb_univ _
    _ = 1 := by rw [norm_ctqwState, one_pow]

private lemma exp_conj_involutive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U * U = 1) (A : Matrix ι ι ℂ) :
    U * NormedSpace.exp A * U = NormedSpace.exp (U * A * U) := by
  have hu : IsUnit U := ⟨⟨U, U, hU, hU⟩, rfl⟩
  have hinv : U⁻¹ = U := Matrix.inv_eq_right_inv hU
  calc
    U * NormedSpace.exp A * U = U * NormedSpace.exp A * U⁻¹ := by rw [hinv]
    _ = NormedSpace.exp (U * A * U⁻¹) := (Matrix.exp_conj U A hu).symm
    _ = NormedSpace.exp (U * A * U) := by rw [hinv]

/-- Target-string independence of the CTQW unitary via bit-flip conjugation `U_x`. -/
theorem bitFlipMatrix_conj_ctqwUnitary (n : ℕ) (w : BitString n) (α t : ℝ) :
    bitFlipMatrix n w * ctqwUnitary n (zeroBitString n) α t * bitFlipMatrix n w =
      ctqwUnitary n w α t := by
  rw [ctqwUnitary, ctqwUnitary, exp_conj_involutive (bitFlipMatrix_mul_self n w)]
  congr 1
  simp only [ctqwHamiltonian, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have hproj := bitFlipMatrix_conj_zeroProj n w
  unfold zeroProjMatrix at hproj
  rw [bitFlipMatrix_conj_mixer, hproj]

/-- Target-string independence of the CTQW overlap (Section II.A, line 148). -/
theorem ctqwOverlap_target_indep (n : ℕ) (w : BitString n) (α t : ℝ) :
    ctqwOverlap n w α t = ctqwOverlap n (zeroBitString n) α t := by
  rw [ctqwOverlap, ctqwOverlap]
  have hstate : ctqwState n w α t =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
        (ctqwState n (zeroBitString n) α t) := by
    ext y
    rw [ctqwState, ctqwState, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      Matrix.ofLp_toEuclideanCLM, ← bitFlipMatrix_conj_ctqwUnitary, ← Matrix.mulVec_mulVec,
      bitFlipMatrix_mulVec_plusState, Matrix.mulVec_mulVec]
  have hket : Cslib.Quantum.ket w =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
        (Cslib.Quantum.ket (zeroBitString n)) := by
    ext y
    rw [Matrix.ofLp_toEuclideanCLM, bitFlipMatrix_mulVec_ket_zero]
  rw [hstate, hket]
  let U : Matrix.unitaryGroup (BitString n) ℂ :=
    ⟨bitFlipMatrix n w, bitFlipMatrix_mem_unitaryGroup n w⟩
  have h1 : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
      (Cslib.Quantum.ket (zeroBitString n)) =
      Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket (zeroBitString n)) := by
    ext y; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM, U]
  have h2 : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
      (ctqwState n (zeroBitString n) α t) =
      Cslib.Quantum.unitaryEquiv U (ctqwState n (zeroBitString n) α t) := by
    ext y; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM, U]
  rw [h1, h2, (Cslib.Quantum.unitaryEquiv U).inner_map_map]

/-! ### QAOA ansatz, unitarity, target independence, and angle periodicity (Section II.B) -/

/-- A single QAOA layer `exp(-i β H_x) exp(-i γ H_w)`. -/
noncomputable def qaoaLayer (n : ℕ) (w : BitString n) (γ β : ℝ) :
    Matrix (BitString n) (BitString n) ℂ :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) *
    NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n w)

/-- Formula for `qaoaLayer`. -/
lemma qaoaLayer_eq (n : ℕ) (w : BitString n) (γ β : ℝ) :
    qaoaLayer n w γ β =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) *
        NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n w) := by rfl

/-- Each QAOA layer is unitary. -/
theorem qaoaLayer_mem_unitaryGroup (n : ℕ) (w : BitString n) (γ β : ℝ) :
    qaoaLayer n w γ β ∈ Matrix.unitaryGroup (BitString n) ℂ :=
  Submonoid.mul_mem _
    (exp_neg_I_smul_mem_unitaryGroup (mixerMatrix_isHermitian n) β)
    (exp_neg_I_smul_mem_unitaryGroup (targetProjMatrix_isHermitian n w) γ)

/-- Depth-`p` QAOA unitary `∏_{k=1}^p exp(-i β_k H_x) exp(-i γ_k H_w)` (Eq. 6). -/
noncomputable def qaoaUnitary (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    Matrix (BitString n) (BitString n) ℂ :=
  (List.ofFn fun k : Fin p ↦ qaoaLayer n w (γ k) (β k)).prod

/-- Formula for `qaoaUnitary`. -/
lemma qaoaUnitary_eq (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaUnitary n w p γ β = (List.ofFn fun k : Fin p ↦ qaoaLayer n w (γ k) (β k)).prod := by rfl

/-- The depth-`p` QAOA unitary is unitary. -/
theorem qaoaUnitary_mem_unitaryGroup (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaUnitary n w p γ β ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [qaoaUnitary]
  refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  rw [List.mem_ofFn] at hM
  rcases hM with ⟨k, rfl⟩
  exact qaoaLayer_mem_unitaryGroup n w (γ k) (β k)

/-- The depth-`p` QAOA candidate state `|ψ_p(γ, β)⟩` (Eq. 6). -/
noncomputable def qaoaState (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    Cslib.Quantum.Qubits n :=
  Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (qaoaUnitary n w p γ β) (plusState n)

/-- Formula for `qaoaState`. -/
lemma qaoaState_eq (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaState n w p γ β =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (qaoaUnitary n w p γ β) (plusState n) := by
  rfl

/-- Every QAOA state has unit norm. -/
theorem norm_qaoaState (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    ‖qaoaState n w p γ β‖ = 1 := by
  have hU := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM
    (qaoaUnitary n w p γ β)).mp (qaoaUnitary_mem_unitaryGroup n w p γ β)
  rw [qaoaState, hU, norm_plusState]

/-- The QAOA target overlap `|⟨w | ψ_p(γ, β)⟩|^2` (Eq. 7). -/
noncomputable def qaoaOverlap (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) : ℝ :=
  ‖inner ℂ (Cslib.Quantum.ket w) (qaoaState n w p γ β)‖ ^ 2

/-- Formula for `qaoaOverlap`. -/
lemma qaoaOverlap_eq (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaOverlap n w p γ β = ‖inner ℂ (Cslib.Quantum.ket w) (qaoaState n w p γ β)‖ ^ 2 := by rfl

/-- The QAOA target overlap equals `Cslib.Quantum.measureProb` on `{w}`. -/
theorem qaoaOverlap_eq_measureProb (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaOverlap n w p γ β = Cslib.Quantum.measureProb (qaoaState n w p γ β) {w} := by
  rw [qaoaOverlap, Cslib.Quantum.measureProb, Finset.sum_singleton]
  congr 2
  rw [PiLp.inner_apply, Finset.sum_eq_single w]
  · simp [Cslib.Quantum.ket_apply]
  · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The QAOA target overlap is nonnegative (Eq. 7, lower bound). -/
theorem qaoaOverlap_nonneg (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    0 ≤ qaoaOverlap n w p γ β := sq_nonneg _

/-- The QAOA target overlap is at most `1` (Eq. 7, upper bound). -/
theorem qaoaOverlap_le_one (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaOverlap n w p γ β ≤ 1 := by
  rw [qaoaOverlap_eq_measureProb]
  calc
    Cslib.Quantum.measureProb (qaoaState n w p γ β) {w}
        ≤ Cslib.Quantum.measureProb (qaoaState n w p γ β) Finset.univ :=
          Cslib.Quantum.measureProb_le_measureProb_univ _ _
    _ = ‖qaoaState n w p γ β‖ ^ 2 := Cslib.Quantum.measureProb_univ _
    _ = 1 := by rw [norm_qaoaState, one_pow]

/-- Bit-flip conjugation maps a `0^n`-QAOA layer to a `w`-QAOA layer. -/
theorem bitFlipMatrix_conj_qaoaLayer (n : ℕ) (w : BitString n) (γ β : ℝ) :
    bitFlipMatrix n w * qaoaLayer n (zeroBitString n) γ β * bitFlipMatrix n w =
      qaoaLayer n w γ β := by
  have hmx : bitFlipMatrix n w *
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) * bitFlipMatrix n w =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) := by
    rw [exp_conj_involutive (bitFlipMatrix_mul_self n w), Matrix.mul_smul, Matrix.smul_mul,
      bitFlipMatrix_conj_mixer]
  have hpj : bitFlipMatrix n w *
      NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n (zeroBitString n)) *
      bitFlipMatrix n w =
      NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n w) := by
    rw [exp_conj_involutive (bitFlipMatrix_mul_self n w), Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun M ↦ NormedSpace.exp ((-Complex.I * (γ : ℂ)) • M))
      (bitFlipMatrix_conj_zeroProj n w)
  have hmid :
      bitFlipMatrix n w *
          (NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) *
            NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n (zeroBitString n))) *
          bitFlipMatrix n w =
        (bitFlipMatrix n w * NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) *
          bitFlipMatrix n w) *
        (bitFlipMatrix n w *
          NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n (zeroBitString n)) *
          bitFlipMatrix n w) := by
    calc
      bitFlipMatrix n w *
          (NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) *
            NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n (zeroBitString n))) *
          bitFlipMatrix n w
          = (bitFlipMatrix n w * NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n)) *
            (1 * (NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n (zeroBitString n)) *
              bitFlipMatrix n w)) := by
            simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = (bitFlipMatrix n w * NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n)) *
            ((bitFlipMatrix n w * bitFlipMatrix n w) *
              (NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n (zeroBitString n)) *
                bitFlipMatrix n w)) := by
            rw [bitFlipMatrix_mul_self]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [qaoaLayer, qaoaLayer, hmid, hmx, hpj]

/-- Bit-flip conjugation maps a depth-`p` `0^n`-QAOA unitary to a `w`-QAOA unitary. -/
theorem bitFlipMatrix_conj_qaoaUnitary (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    bitFlipMatrix n w * qaoaUnitary n (zeroBitString n) p γ β * bitFlipMatrix n w =
      qaoaUnitary n w p γ β := by
  have hlist : ∀ (L : List (Matrix (BitString n) (BitString n) ℂ)),
      bitFlipMatrix n w * L.prod * bitFlipMatrix n w =
        (L.map fun M ↦ bitFlipMatrix n w * M * bitFlipMatrix n w).prod := by
    intro L
    induction L with
    | nil => simp [bitFlipMatrix_mul_self]
    | cons M L ih =>
      simp only [List.prod_cons, List.map_cons]
      rw [← ih]
      calc
        bitFlipMatrix n w * (M * L.prod) * bitFlipMatrix n w
            = (bitFlipMatrix n w * M) * (1 * (L.prod * bitFlipMatrix n w)) := by
              simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = (bitFlipMatrix n w * M) *
              ((bitFlipMatrix n w * bitFlipMatrix n w) * (L.prod * bitFlipMatrix n w)) := by
              rw [bitFlipMatrix_mul_self]
        _ = (bitFlipMatrix n w * M * bitFlipMatrix n w) *
              (bitFlipMatrix n w * L.prod * bitFlipMatrix n w) := by
              simp only [Matrix.mul_assoc]
  rw [qaoaUnitary, qaoaUnitary, hlist, List.map_ofFn]
  congr 2
  funext k
  exact bitFlipMatrix_conj_qaoaLayer n w (γ k) (β k)

/-- Target-string independence of the QAOA overlap (Section II.B, line 187). -/
theorem qaoaOverlap_target_indep (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    qaoaOverlap n w p γ β = qaoaOverlap n (zeroBitString n) p γ β := by
  rw [qaoaOverlap, qaoaOverlap]
  have hstate : qaoaState n w p γ β =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
        (qaoaState n (zeroBitString n) p γ β) := by
    ext y
    rw [qaoaState, qaoaState, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      Matrix.ofLp_toEuclideanCLM, ← bitFlipMatrix_conj_qaoaUnitary, ← Matrix.mulVec_mulVec,
      bitFlipMatrix_mulVec_plusState, Matrix.mulVec_mulVec]
  have hket : Cslib.Quantum.ket w =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
        (Cslib.Quantum.ket (zeroBitString n)) := by
    ext y
    rw [Matrix.ofLp_toEuclideanCLM, bitFlipMatrix_mulVec_ket_zero]
  rw [hstate, hket]
  let U : Matrix.unitaryGroup (BitString n) ℂ :=
    ⟨bitFlipMatrix n w, bitFlipMatrix_mem_unitaryGroup n w⟩
  have h1 : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
      (Cslib.Quantum.ket (zeroBitString n)) =
      Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket (zeroBitString n)) := by
    ext y; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM, U]
  have h2 : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (bitFlipMatrix n w)
      (qaoaState n (zeroBitString n) p γ β) =
      Cslib.Quantum.unitaryEquiv U (qaoaState n (zeroBitString n) p γ β) := by
    ext y; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM, U]
  rw [h1, h2, (Cslib.Quantum.unitaryEquiv U).inner_map_map]

private lemma exp_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ))
  rw [toEuclideanCLM_exp, map_add, map_one, map_smul, map_smul]
  set T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P
  have hT : T * T = T := by
    rw [← map_mul, hP]
  have hpow : ∀ k : ℕ, (c • T) ^ (k + 1) = (c ^ (k + 1)) • T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hT, ← pow_succ]
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • T)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c
  rw [← Complex.exp_eq_exp_ℂ] at h2
  have h2_shift : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1))
      (Complex.exp c - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr h2
    simpa [Finset.sum_range_one] using h0
  have h1_shift : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ • (c • T) ^ (k + 1)))
      (NormedSpace.exp (c • T) - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr h1
    simpa [Finset.sum_range_one] using h0
  have h2_smul : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) • T)
      ((Complex.exp c - 1) • T) :=
    h2_shift.map
      ({ toFun := fun z : ℂ ↦ z • T
         map_zero' := zero_smul _ _
         map_add' := fun a b ↦ add_smul a b T } :
        ℂ →+ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
      (continuous_id.smul continuous_const)
  have hterm : (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ • (c • T) ^ (k + 1))) =
      (fun k : ℕ ↦ (((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) • T) := by
    funext k
    rw [hpow k, smul_smul]
  rw [hterm] at h1_shift
  exact eq_add_of_sub_eq' (h1_shift.unique h2_smul)

private lemma exp_add_of_commute_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  Matrix.exp_add_of_commute A B hAB

private lemma exp_involutive_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X * X = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • X) =
      (Complex.cos θ) • (1 : Matrix ι ι ℂ) - (Complex.I * Complex.sin θ) • X := by
  let P : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + X)
  let Q : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) - X)
  have hP : P * P = P := by
    simp only [P, smul_mul_smul_comm, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hX]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hQ : Q * Q = Q := by
    simp only [Q, smul_mul_smul_comm, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hX]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPQ : P * Q = 0 := by
    simp only [P, Q, smul_mul_smul_comm, mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul, hX]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hQP : Q * P = 0 := by
    simp only [P, Q, smul_mul_smul_comm, mul_add, sub_mul, Matrix.mul_one, Matrix.one_mul, hX]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hXeq : X = P - Q := by
    ext i j; simp only [P, Q, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-Complex.I * (θ : ℂ)) • P) ((Complex.I * (θ : ℂ)) • Q) := by
    change ((-Complex.I * (θ : ℂ)) • P) * ((Complex.I * (θ : ℂ)) • Q) =
      ((Complex.I * (θ : ℂ)) • Q) * ((-Complex.I * (θ : ℂ)) • P)
    simp [hPQ, hQP]
  have hsplit : (-Complex.I * (θ : ℂ)) • X =
      (-Complex.I * (θ : ℂ)) • P + (Complex.I * (θ : ℂ)) • Q := by
    rw [hXeq, smul_sub, sub_eq_add_neg, ← neg_smul, neg_mul, neg_neg]
  rw [hsplit, exp_add_of_commute_matrix hcomm, exp_idempotent hP, exp_idempotent hQ]
  have hcos : Complex.cos θ = (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2 := by
    rw [Complex.cos]
    congr 1; ring_nf
  have hsin : Complex.I * Complex.sin θ =
      (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) / 2 := by
    rw [Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    simp [Complex.I_sq]
  simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, hPQ, smul_zero,
    add_zero]
  ext i j
  simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hcos, hsin]
  ring

/-- `2π`-periodicity of the target-projector phase gate `exp(-i γ H_w)`. -/
theorem exp_targetProj_add_int_mul_two_pi (n : ℕ) (w : BitString n) (γ : ℝ) (m : ℤ) :
    NormedSpace.exp ((-Complex.I * ((γ + m * (2 * Real.pi) : ℝ) : ℂ)) • targetProjMatrix n w) =
      NormedSpace.exp ((-Complex.I * (γ : ℂ)) • targetProjMatrix n w) := by
  rw [exp_idempotent (targetProjMatrix_mul_self n w),
    exp_idempotent (targetProjMatrix_mul_self n w)]
  congr 2
  have hexp : Complex.exp (-Complex.I * ((γ + m * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (γ : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    push_cast; ring
  rw [hexp]

/-- `π`-periodicity (up to global sign `(-1)^{m n}`) of the mixer gate `exp(-i β H_x)`. -/
theorem exp_mixer_add_int_mul_pi (n : ℕ) (β : ℝ) (m : ℤ) :
    NormedSpace.exp ((-Complex.I * ((β + m * Real.pi : ℝ) : ℂ)) • mixerMatrix n) =
      (((-1 : ℂ) ^ m) ^ n) •
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix n) := by
  have hsingle : ∀ j : Fin n,
      NormedSpace.exp ((-Complex.I * ((β + m * Real.pi : ℝ) : ℂ)) • pauliXAt n j) =
        ((-1 : ℂ) ^ m) • NormedSpace.exp ((-Complex.I * (β : ℂ)) • pauliXAt n j) := by
    intro j
    rw [exp_involutive_matrix (pauliXAt_mul_self n j),
      exp_involutive_matrix (pauliXAt_mul_self n j)]
    have hcos : Complex.cos ((β + m * Real.pi : ℝ) : ℂ) = ((-1 : ℂ) ^ m) * Complex.cos β := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Real.cos_add_int_mul_pi]
      push_cast; ring
    have hsin : Complex.sin ((β + m * Real.pi : ℝ) : ℂ) = ((-1 : ℂ) ^ m) * Complex.sin β := by
      rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.sin_add_int_mul_pi]
      push_cast; ring
    rw [hcos, hsin, smul_sub, smul_smul, smul_smul]
    congr 2
    ring
  have hfin : ∀ s : Finset (Fin n),
      NormedSpace.exp ((-Complex.I * ((β + m * Real.pi : ℝ) : ℂ)) • ∑ j ∈ s, pauliXAt n j) =
        (((-1 : ℂ) ^ m) ^ s.card) •
          NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ j ∈ s, pauliXAt n j) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [NormedSpace.exp_zero]
    | insert a s ha ih =>
      have hcomm : ∀ θ : ℝ,
          Commute ((-Complex.I * (θ : ℂ)) • pauliXAt n a)
            ((-Complex.I * (θ : ℂ)) • ∑ j ∈ s, pauliXAt n j) := by
        intro θ
        have hsum : Commute (pauliXAt n a) (∑ j ∈ s, pauliXAt n j) :=
          Commute.sum_right s (fun j ↦ pauliXAt n j) (pauliXAt n a)
            (fun j _ ↦ pauliXAt_commute n a j)
        exact (hsum.smul_left _).smul_right _
      rw [Finset.sum_insert ha, smul_add, exp_add_of_commute_matrix (hcomm _),
        smul_add, exp_add_of_commute_matrix (hcomm _), hsingle a, ih,
        Finset.card_insert_of_notMem ha, pow_succ', smul_mul_smul_comm]
  simpa [mixerMatrix] using hfin Finset.univ

/-- Any real QAOA angle schedule `(γ, β)` can be reduced modulo `2π` and `π` into
`γ'_k ∈ [0, 2π)` and `β'_k ∈ [0, π)` without changing the target overlap (Section II.B). -/
theorem exists_reduced_qaoa_angles (n : ℕ) (w : BitString n) (p : ℕ) (γ β : Fin p → ℝ) :
    ∃ (γ' β' : Fin p → ℝ),
      (∀ k, γ' k ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ k, β' k ∈ Set.Ico 0 Real.pi) ∧
      qaoaOverlap n w p γ' β' = qaoaOverlap n w p γ β := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  let mγ : Fin p → ℤ := fun k ↦ ⌊γ k / (2 * Real.pi)⌋
  let mβ : Fin p → ℤ := fun k ↦ ⌊β k / Real.pi⌋
  let γ' : Fin p → ℝ := fun k ↦ γ k - (mγ k : ℝ) * (2 * Real.pi)
  let β' : Fin p → ℝ := fun k ↦ β k - (mβ k : ℝ) * Real.pi
  refine ⟨γ', β', ?_, ?_, ?_⟩
  · intro k
    constructor
    · have hle : (mγ k : ℝ) ≤ γ k / (2 * Real.pi) := Int.floor_le _
      have h1 := (le_div_iff₀ h2pi).mp hle
      linarith
    · have hlt : γ k / (2 * Real.pi) < (mγ k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 := (div_lt_iff₀ h2pi).mp hlt
      linarith
  · intro k
    constructor
    · have hle : (mβ k : ℝ) ≤ β k / Real.pi := Int.floor_le _
      have h1 := (le_div_iff₀ hpi).mp hle
      linarith
    · have hlt : β k / Real.pi < (mβ k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 := (div_lt_iff₀ hpi).mp hlt
      linarith
  · have hlayer : ∀ k : Fin p,
        qaoaLayer n w (γ' k) (β' k) =
          (((-1 : ℂ) ^ (-mβ k)) ^ n) • qaoaLayer n w (γ k) (β k) := by
      intro k
      have hγeq : γ' k = γ k + ((-mγ k : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [γ', Int.cast_neg]; ring
      have hβeq : β' k = β k + ((-mβ k : ℤ) : ℝ) * Real.pi := by
        simp only [β', Int.cast_neg]; ring
      rw [qaoaLayer, qaoaLayer, hγeq, hβeq, exp_targetProj_add_int_mul_two_pi,
        exp_mixer_add_int_mul_pi, Matrix.smul_mul]
    have hlist : ∀ (L : List (ℂ × Matrix (BitString n) (BitString n) ℂ)),
        (L.map fun x ↦ x.1 • x.2).prod = (L.map Prod.fst).prod • (L.map Prod.snd).prod := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        simp only [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_comm]
    let c : Fin p → ℂ := fun k ↦ ((-1 : ℂ) ^ (-mβ k)) ^ n
    have hc_norm : ∀ k, ‖c k‖ = 1 := by
      intro k
      simp [c]
    let C : ℂ := (List.ofFn c).prod
    have hC_norm : ‖C‖ = 1 := by
      have hnorm_prod : ∀ (L : List ℂ), (∀ z ∈ L, ‖z‖ = 1) → ‖L.prod‖ = 1 := by
        intro L hL
        induction L with
        | nil => simp
        | cons z L ih =>
          rw [List.prod_cons, norm_mul, hL z List.mem_cons_self, one_mul,
            ih (fun u hu ↦ hL u (List.mem_cons_of_mem z hu))]
      refine hnorm_prod _ fun z hz ↦ ?_
      rw [List.mem_ofFn] at hz
      rcases hz with ⟨k, rfl⟩
      exact hc_norm k
    have hU : qaoaUnitary n w p γ' β' = C • qaoaUnitary n w p γ β := by
      rw [qaoaUnitary, qaoaUnitary]
      have h1 : (List.ofFn fun k : Fin p ↦ qaoaLayer n w (γ' k) (β' k)) =
          ((List.ofFn fun k : Fin p ↦ (c k, qaoaLayer n w (γ k) (β k))).map
            fun x ↦ x.1 • x.2) := by
        rw [List.map_ofFn]
        congr 1; funext k; exact hlayer k
      rw [h1, hlist]
      simp [C, List.map_ofFn, Function.comp_def]
    have hS : qaoaState n w p γ' β' = C • qaoaState n w p γ β := by
      rw [qaoaState, qaoaState, hU, map_smul, smul_apply]
    rw [qaoaOverlap, qaoaOverlap, hS, inner_smul_right, norm_mul, hC_norm, one_mul]

/-! ### Binomial probabilities and optimal CTQW parameters (Section II.A, Appendix A) -/

/-- The binomial probability `P_k = C(n, k) / 2^n` (Appendix A). -/
noncomputable def binomProb (n k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) / (2 : ℝ) ^ n

/-- Formula for `binomProb`. -/
lemma binomProb_eq (n k : ℕ) : binomProb n k = (Nat.choose n k : ℝ) / (2 : ℝ) ^ n := by rfl

/-- The optimal CTQW parameter `α* = (1/2) ∑_{k=1}^n P_k / k` (Appendix A, Eq. A10). -/
noncomputable def alphaStar (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ)

/-- Formula for `alphaStar`. -/
lemma alphaStar_eq (n : ℕ) :
    alphaStar n = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ) := by rfl

/-- The optimal CTQW evolution time `t* = (π / 2) √(2^n)` (Section II.A, line 168). -/
noncomputable def tStar (n : ℕ) : ℝ :=
  (Real.pi / 2) * Real.sqrt ((2 : ℝ) ^ n)

/-- Formula for `tStar`. -/
lemma tStar_eq (n : ℕ) : tStar n = (Real.pi / 2) * Real.sqrt ((2 : ℝ) ^ n) := by rfl

/-- Every binomial probability `P_k` is nonnegative. -/
lemma binomProb_nonneg (n k : ℕ) : 0 ≤ binomProb n k := by
  unfold binomProb
  positivity

/-- For `k ≤ n`, `P_k > 0`. -/
lemma binomProb_pos {n k : ℕ} (hk : k ≤ n) : 0 < binomProb n k := by
  unfold binomProb
  have hchoose : 0 < Nat.choose n k := Nat.choose_pos hk
  positivity

/-- The binomial probabilities sum to `1`: `∑_{k=0}^n P_k = 1`. -/
theorem sum_binomProb (n : ℕ) : ∑ k ∈ Finset.range (n + 1), binomProb n k = 1 := by
  unfold binomProb
  rw [← Finset.sum_div]
  have h : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h, div_self (by positivity)]

/-- For `n ≥ 1`, `α*(n) > 0`. -/
theorem alphaStar_pos {n : ℕ} (hn : 1 ≤ n) : 0 < alphaStar n := by
  unfold alphaStar
  have hsum : 0 < ∑ k ∈ Finset.Icc 1 n, binomProb n k / (k : ℝ) := by
    refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    rw [Finset.mem_Icc] at hk
    have hp := binomProb_pos hk.2
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    exact div_pos hp hkpos
  linarith

/-- For all `n`, `t*(n) > 0`. -/
theorem tStar_pos (n : ℕ) : 0 < tStar n := by
  unfold tStar
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  positivity

end Papers.arxiv_2403_15540
