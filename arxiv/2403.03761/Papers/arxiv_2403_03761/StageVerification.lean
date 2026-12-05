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

public import Papers.arxiv_2403_03761.PauliAndGates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stage-by-Stage Statevector Verification for `C_IV` (`SU(2)`)

This module formalizes the Appendix B stage-by-stage statevector analysis of the 4-query
3-ancilla qubit-unitary inversion circuit `C_IV(g)` (`arXiv:2403.03761v2`, Eq. (7) and Appendix B,
`main.tex:613-722`) under standard Lean axioms:

1. **Stage definitions**: `psiIn`, `linComb23`, `psiI`, `psiII`, `psiIII`, `psiIV`, residual
   two-qubit ancilla state `chi23` (`chi23_norm`, `chi23_angle_eq`), and `psiOut`.
2. **Stage transitions**: `stage_I_eq`, `stage_II_eq`, `stage_III_eq`, `stage_IV_eq`, and
   composition `stages_to_psiIV`.
3. **Final `SU(2)` output statevector**: `circuitC4Of_su2_mulVec` and
   `circuitC4Of_su2_angle_mulVec` (corrected Eq. (7), `main.tex:301-307, 718-722`).

All declarations live in `namespace Papers.«arxiv-2403.03761»`.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_03761

/-! ### 1. Stage Definitions and Gate Action Helpers -/

section StageDefs

/-- Four-qubit initialized state `|Ψ_in⟩ = |000⟩₁₂₃ ⊗ |φ⟩₄`. -/
def psiIn (φ : Fin 2 → ℂ) : Qubit4 → ℂ := kronVec ket000 φ

theorem psiIn_def (φ : Fin 2 → ℂ) : psiIn φ = kronVec ket000 φ := by rfl

/-- Four-qubit linear combination `|a⟩₁ ⊗ (|00⟩v₀₀ + |01⟩v₀₁ + |10⟩v₁₀ + |11⟩v₁₁)₂₃₄`. -/
def linComb23 (a v00 v01 v10 v11 : Fin 2 → ℂ) : Qubit4 → ℂ :=
  kronVec (kronVec a ket00) v00 + kronVec (kronVec a ket01) v01 +
    kronVec (kronVec a ket10) v10 + kronVec (kronVec a ket11) v11

theorem linComb23_def (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    linComb23 a v00 v01 v10 v11 =
      kronVec (kronVec a ket00) v00 + kronVec (kronVec a ket01) v01 +
        kronVec (kronVec a ket10) v10 + kronVec (kronVec a ket11) v11 := by rfl

private lemma mulVec_linComb23_of_smul (c : ℂ) (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    c • linComb23 a v00 v01 v10 v11 =
      linComb23 a (c • v00) (c • v01) (c • v10) (c • v11) := by
  simp only [linComb23_def, smul_add, kronVec_smul_right]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h2, one_div]

private lemma hh_mulVec_ket00 :
    (hadamardH ⊗ₖ hadamardH) *ᵥ ket00 = (1 / 2 : ℂ) • (ket00 + ket01 + ket10 + ket11) := by
  rw [ket00_def, kronecker_mulVec_kronVec, hadamardH_mulVec_ket0, ketPlus_def,
    kronVec_smul_left, kronVec_smul_right, smul_smul, inv_sqrt_two_mul_self]
  simp only [kronVec_add_left, kronVec_add_right, ← ket00_def, ← ket01_def, ← ket10_def,
    ← ket11_def]
  congr 1; abel

private lemma hh_mulVec_ket01 :
    (hadamardH ⊗ₖ hadamardH) *ᵥ ket01 = (1 / 2 : ℂ) • (ket00 - ket01 + ket10 - ket11) := by
  rw [ket01_def, kronecker_mulVec_kronVec, hadamardH_mulVec_ket0, hadamardH_mulVec_ket1,
    ketPlus_def, kronVec_smul_left, kronVec_smul_right, smul_smul, inv_sqrt_two_mul_self]
  simp only [kronVec_add_left, kronVec_sub_right, ← ket00_def, ← ket01_def, ← ket10_def,
    ← ket11_def]
  congr 1; abel

private lemma hh_mulVec_ket10 :
    (hadamardH ⊗ₖ hadamardH) *ᵥ ket10 = (1 / 2 : ℂ) • (ket00 + ket01 - ket10 - ket11) := by
  rw [ket10_def, kronecker_mulVec_kronVec, hadamardH_mulVec_ket1, hadamardH_mulVec_ket0,
    ketPlus_def, kronVec_smul_left, kronVec_smul_right, smul_smul, inv_sqrt_two_mul_self]
  simp only [kronVec_sub_left, kronVec_add_right, ← ket00_def, ← ket01_def, ← ket10_def,
    ← ket11_def]
  congr 1; abel

private lemma hh_mulVec_ket11 :
    (hadamardH ⊗ₖ hadamardH) *ᵥ ket11 = (1 / 2 : ℂ) • (ket00 - ket01 - ket10 + ket11) := by
  rw [ket11_def, kronecker_mulVec_kronVec, hadamardH_mulVec_ket1,
    kronVec_smul_left, kronVec_smul_right, smul_smul, inv_sqrt_two_mul_self]
  simp only [kronVec_sub_left, kronVec_sub_right, ← ket00_def, ← ket01_def, ← ket10_def,
    ← ket11_def]
  congr 1; abel

private lemma gateH23_mulVec_psiIn (φ : Fin 2 → ℂ) :
    gateH23 *ᵥ psiIn φ = (1 / 2 : ℂ) • linComb23 ket0 φ φ φ φ := by
  rw [gateH23_def, psiIn_def, ket000_def, kronecker_mulVec_kronVec, kronecker_mulVec_kronVec,
    Matrix.one_mulVec, Matrix.one_mulVec, hh_mulVec_ket00, kronVec_smul_right,
    kronVec_smul_left]
  simp only [kronVec_add_right, kronVec_add_left, linComb23_def, smul_add, add_assoc]

/-- Action of `gateH23` on a `linComb23` state vector. -/
theorem gateH23_mulVec_linComb23 (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    gateH23 *ᵥ linComb23 a v00 v01 v10 v11 =
      (1 / 2 : ℂ) • linComb23 a (v00 + v01 + v10 + v11) (v00 - v01 + v10 - v11)
        (v00 + v01 - v10 - v11) (v00 - v01 - v10 + v11) := by
  simp only [linComb23_def, gateH23_def, Matrix.mulVec_add, kronecker_mulVec_kronVec,
    Matrix.one_mulVec, hh_mulVec_ket00, hh_mulVec_ket01, hh_mulVec_ket10, hh_mulVec_ket11,
    kronVec_smul_right, kronVec_smul_left]
  ext ⟨⟨q1, q2, q3⟩, q4⟩
  fin_cases q2 <;> fin_cases q3 <;> simp <;> ring

/-- Action of `gateQU U` on a `linComb23` state vector. -/
theorem gateQU_mulVec_linComb23 (U : Matrix (Fin 2) (Fin 2) ℂ)
    (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    gateQU U *ᵥ linComb23 a v00 v01 v10 v11 =
      linComb23 a (U *ᵥ v00) ((pauliX * U * pauliX) *ᵥ v01)
        ((pauliY * U * pauliY) *ᵥ v10) ((pauliZ * U * pauliZ) *ᵥ v11) := by
  simp only [linComb23_def, Matrix.mulVec_add, gateQU_mulVec_ket00, gateQU_mulVec_ket01,
    gateQU_mulVec_ket10, gateQU_mulVec_ket11]

private lemma ctrl0NegZ_mulVec_ket00 : ctrl0NegZ *ᵥ ket00 = -ket00 := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]
private lemma ctrl0NegZ_mulVec_ket01 : ctrl0NegZ *ᵥ ket01 = ket01 := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]
private lemma ctrl0NegZ_mulVec_ket10 : ctrl0NegZ *ᵥ ket10 = ket10 := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]
private lemma ctrl0NegZ_mulVec_ket11 : ctrl0NegZ *ᵥ ket11 = ket11 := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]

private lemma gateC0NegZ4_mulVec_linComb23 (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    gateC0NegZ4 *ᵥ linComb23 a v00 v01 v10 v11 =
      linComb23 a (-v00) v01 v10 v11 := by
  simp only [linComb23_def, gateC0NegZ4_def, Matrix.mulVec_add, kronecker_mulVec_kronVec,
    Matrix.one_mulVec, ctrl0NegZ_mulVec_ket00, ctrl0NegZ_mulVec_ket01, ctrl0NegZ_mulVec_ket10,
    ctrl0NegZ_mulVec_ket11, kronVec_neg_right, kronVec_neg_left]

private lemma gateX1_mulVec_kronVec (a : Fin 2 → ℂ) (k : Fin 2 × Fin 2 → ℂ) (φ : Fin 2 → ℂ) :
    gateX1 *ᵥ kronVec (kronVec a k) φ = kronVec (kronVec (pauliX *ᵥ a) k) φ := by
  rw [gateX1_def, kronecker_mulVec_kronVec, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    Matrix.one_mulVec]

private lemma gateO4_mulVec_linComb23 (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) : Matrix Qubit4 Qubit4 ℂ) *ᵥ
        linComb23 a v00 v01 v10 v11 =
      (1 / 2 : ℂ) • linComb23 a (v00 - v01 - v10 - v11) (-v00 + v01 - v10 - v11)
        (-v00 - v01 + v10 - v11) (-v00 - v01 - v10 + v11) := by
  simp only [linComb23_def, Matrix.mulVec_add, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    gateO_mulVec_ket00, gateO_mulVec_ket01, gateO_mulVec_ket10, gateO_mulVec_ket11,
    kronVec_smul_right, kronVec_smul_left]
  ext ⟨⟨q1, q2, q3⟩, q4⟩
  fin_cases q2 <;> fin_cases q3 <;> simp <;> ring

private lemma gateG4_mulVec_linComb23_ket0
    {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hF0 : F *ᵥ ket00 = ket0Perp)
    (v00 v01 v10 v11 : Fin 2 → ℂ) :
    gateG4 F *ᵥ linComb23 ket0 v00 v01 v10 v11 =
      kronVec (kronVec ket1 ket0Perp) ((1 / 2 : ℂ) • (v00 - v01 - v10 - v11)) +
        kronVec (kronVec ket0 ket01) ((1 / 2 : ℂ) • (-v00 + v01 - v10 - v11)) +
        kronVec (kronVec ket0 ket10) ((1 / 2 : ℂ) • (-v00 - v01 + v10 - v11)) +
        kronVec (kronVec ket0 ket11) ((1 / 2 : ℂ) • (-v00 - v01 - v10 + v11)) := by
  have hg4 : gateG4 F =
      ((ctrl1F F ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (antiToffoli1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [gateG4_def, gateG_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one]
  rw [hg4, ← Matrix.mulVec_mulVec, gateO4_mulVec_linComb23, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, linComb23_def]
  simp only [Matrix.mulVec_add, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    antiToffoli1_mulVec_kronVec_ket00, antiToffoli1_mulVec_kronVec_ket01,
    antiToffoli1_mulVec_kronVec_ket10, antiToffoli1_mulVec_kronVec_ket11, pauliX_mulVec_ket0,
    ctrl1F_mulVec_kronVec_ket1, ctrl1F_mulVec_kronVec_ket0, hF0, smul_add, kronVec_smul_right]
  ext p
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, kronVec_apply]
  ring

private lemma gateG4_conjTranspose_mulVec
    {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (w00 w01 w10 w11 : Fin 2 → ℂ) :
    (gateG4 F)ᴴ *ᵥ
        (kronVec (kronVec ket1 ket0Perp) w00 + kronVec (kronVec ket0 ket01) w01 +
          kronVec (kronVec ket0 ket10) w10 + kronVec (kronVec ket0 ket11) w11) =
      (1 / 2 : ℂ) • linComb23 ket0 (w00 - w01 - w10 - w11) (-w00 + w01 - w10 - w11)
        (-w00 - w01 + w10 - w11) (-w00 - w01 - w10 + w11) := by
  have hFdag : Fᴴ *ᵥ ket0Perp = ket00 := by
    have hFu : Fᴴ * F = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hF
    rw [← hF0, Matrix.mulVec_mulVec, hFu, Matrix.one_mulVec]
  have hg4d : (gateG4 F)ᴴ =
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((antiToffoli1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (ctrl1F Fᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [gateG4_conjTranspose, gateG_conjTranspose]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, mul_assoc]
  rw [hg4d, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_add, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    ctrl1F_mulVec_kronVec_ket1, ctrl1F_mulVec_kronVec_ket0, hFdag,
    antiToffoli1_mulVec_kronVec_ket00, antiToffoli1_mulVec_kronVec_ket01,
    antiToffoli1_mulVec_kronVec_ket10, antiToffoli1_mulVec_kronVec_ket11, pauliX_mulVec_ket1,
    gateO_mulVec_ket00, gateO_mulVec_ket01, gateO_mulVec_ket10, gateO_mulVec_ket11,
    kronVec_smul_right, kronVec_smul_left, linComb23_def]
  ext ⟨⟨q1, q2, q3⟩, q4⟩
  fin_cases q1 <;> fin_cases q2 <;> fin_cases q3 <;> simp <;> ring

private lemma ctrl34Y_mulVec_linComb23 (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    ctrl34Y *ᵥ linComb23 a v00 v01 v10 v11 =
      linComb23 a v00 (pauliY *ᵥ v01) v10 (pauliY *ᵥ v11) := by
  simp only [linComb23_def, Matrix.mulVec_add, ctrl34Y_mulVec_ket00, ctrl34Y_mulVec_ket01,
    ctrl34Y_mulVec_ket10, ctrl34Y_mulVec_ket11]

private lemma ctrl24X_mulVec_linComb23 (a v00 v01 v10 v11 : Fin 2 → ℂ) :
    ctrl24X *ᵥ linComb23 a v00 v01 v10 v11 =
      linComb23 a v00 v01 (pauliX *ᵥ v10) (pauliX *ᵥ v11) := by
  simp only [linComb23_def, Matrix.mulVec_add, ctrl24X_mulVec_ket00, ctrl24X_mulVec_ket01,
    ctrl24X_mulVec_ket10, ctrl24X_mulVec_ket11]

end StageDefs

/-! ### 2. `SU(2)` Matrix Algebraic Identities for Stages I–IV -/

section StageAlgebra

private lemma conj_pauli_conj (P Q R U : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (hc : -(c * c) = 1) (hPQ : P * Q = c • R) (hQP : Q * P = (-c) • R) :
    P * (Q * (U * (Q * P))) = R * U * R := by
  calc P * (Q * (U * (Q * P))) = (P * Q) * U * (Q * P) := by simp only [mul_assoc]
    _ = (-(c * c)) • (R * U * R) := by
      rw [hPQ, hQP, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, neg_mul, mul_assoc]
    _ = R * U * R := by rw [hc, one_smul]

private lemma su2_pauli_conj_o_identity (g : TauCeti.SU2) :
    let U := (g : Matrix (Fin 2) (Fin 2) ℂ);
    let Uinv := U⁻¹;
    (U - pauliX * U * pauliX - pauliY * U * pauliY - pauliZ * U * pauliZ = -(2 : ℂ) • Uinv) ∧
    (-U + pauliX * U * pauliX - pauliY * U * pauliY - pauliZ * U * pauliZ =
      -(2 : ℂ) • (pauliX * Uinv * pauliX)) ∧
    (-U - pauliX * U * pauliX + pauliY * U * pauliY - pauliZ * U * pauliZ =
      -(2 : ℂ) • (pauliY * Uinv * pauliY)) ∧
    (-U - pauliX * U * pauliX - pauliY * U * pauliY + pauliZ * U * pauliZ =
      -(2 : ℂ) • (pauliZ * Uinv * pauliZ)) := by
  intro U Uinv
  have h1 : (2 : ℂ) • Uinv =
      pauliX * U * pauliX + pauliY * U * pauliY + pauliZ * U * pauliZ - U :=
    two_inv_eq_pauli_conj g
  have hI : -(Complex.I * Complex.I) = 1 := by rw [Complex.I_mul_I, neg_neg]
  have hmI : -((-Complex.I) * (-Complex.I)) = 1 := by
    rw [neg_mul_neg, Complex.I_mul_I, neg_neg]
  have h00 : U - pauliX * U * pauliX - pauliY * U * pauliY - pauliZ * U * pauliZ =
      -(2 : ℂ) • Uinv := by
    rw [neg_smul, h1]; module
  have hX : -U + pauliX * U * pauliX - pauliY * U * pauliY - pauliZ * U * pauliZ =
      -(2 : ℂ) • (pauliX * Uinv * pauliX) := by
    have hc := congrArg (fun M ↦ pauliX * M * pauliX) h1
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc] at hc
    rw [show pauliX * (pauliX * (U * (pauliX * pauliX))) = U by
      rw [pauliX_mul_self, mul_one, ← mul_assoc, pauliX_mul_self, one_mul]] at hc
    rw [conj_pauli_conj pauliX pauliY pauliZ U Complex.I hI pauliX_mul_pauliY pauliY_mul_pauliX,
      conj_pauli_conj pauliX pauliZ pauliY U (-Complex.I) hmI pauliX_mul_pauliZ
        (by rw [pauliZ_mul_pauliX, neg_neg])] at hc
    rw [← mul_assoc pauliX Uinv pauliX, ← mul_assoc pauliX U pauliX] at hc
    rw [neg_smul, hc]; module
  have hY : -U - pauliX * U * pauliX + pauliY * U * pauliY - pauliZ * U * pauliZ =
      -(2 : ℂ) • (pauliY * Uinv * pauliY) := by
    have hc := congrArg (fun M ↦ pauliY * M * pauliY) h1
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc] at hc
    rw [show pauliY * (pauliY * (U * (pauliY * pauliY))) = U by
      rw [pauliY_mul_self, mul_one, ← mul_assoc, pauliY_mul_self, one_mul]] at hc
    rw [conj_pauli_conj pauliY pauliX pauliZ U (-Complex.I) hmI pauliY_mul_pauliX
        (by rw [pauliX_mul_pauliY, neg_neg]),
      conj_pauli_conj pauliY pauliZ pauliX U Complex.I hI pauliY_mul_pauliZ
        pauliZ_mul_pauliY] at hc
    rw [← mul_assoc pauliY Uinv pauliY, ← mul_assoc pauliY U pauliY] at hc
    rw [neg_smul, hc]; module
  have hZ : -U - pauliX * U * pauliX - pauliY * U * pauliY + pauliZ * U * pauliZ =
      -(2 : ℂ) • (pauliZ * Uinv * pauliZ) := by
    have hc := congrArg (fun M ↦ pauliZ * M * pauliZ) h1
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc] at hc
    rw [show pauliZ * (pauliZ * (U * (pauliZ * pauliZ))) = U by
      rw [pauliZ_mul_self, mul_one, ← mul_assoc, pauliZ_mul_self, one_mul]] at hc
    rw [conj_pauli_conj pauliZ pauliX pauliY U Complex.I hI pauliZ_mul_pauliX pauliX_mul_pauliZ,
      conj_pauli_conj pauliZ pauliY pauliX U (-Complex.I) hmI pauliZ_mul_pauliY
        (by rw [pauliY_mul_pauliZ, neg_neg])] at hc
    rw [← mul_assoc pauliZ Uinv pauliZ, ← mul_assoc pauliZ U pauliZ] at hc
    rw [neg_smul, hc]; module
  exact ⟨h00, hX, hY, hZ⟩

/-- Right-inverse identity `g * g⁻¹ = 1` for `g ∈ SU(2)`. -/
theorem su2_mul_inv_self (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
  rw [su2_inv_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)

private lemma pauli_conj_mul_conj_inv (P U Uinv : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P * P = 1) (hU : U * Uinv = 1) :
    (P * U * P) * (P * Uinv * P) = 1 := by
  calc
    (P * U * P) * (P * Uinv * P) = P * U * (P * P) * Uinv * P := by simp only [mul_assoc]
    _ = P * (U * Uinv) * P := by rw [hP, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hU, mul_one, hP]

private lemma su2_stage_II_aux (g : TauCeti.SU2) :
    let U := (g : Matrix (Fin 2) (Fin 2) ℂ);
    let Uinv := U⁻¹;
    ((3 : ℂ) • 1 - pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv -
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • ((Uinv - U) * Uinv)) ∧
    (-(3 : ℂ) • 1 + pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv -
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • ((U + pauliX * Uinv * pauliX) * Uinv)) ∧
    (-(3 : ℂ) • 1 - pauliX * U * pauliX * Uinv + pauliY * U * pauliY * Uinv -
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • ((U + pauliY * Uinv * pauliY) * Uinv)) ∧
    (-(3 : ℂ) • 1 - pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv +
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • ((U + pauliZ * Uinv * pauliZ) * Uinv)) := by
  intro U Uinv
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = U * Uinv := (su2_mul_inv_self g).symm
  obtain ⟨h00, hX, hY, hZ⟩ := su2_pauli_conj_o_identity g
  have h00' := congrArg (fun M ↦ M * Uinv) h00
  have hX' := congrArg (fun M ↦ M * Uinv) hX
  have hY' := congrArg (fun M ↦ M * Uinv) hY
  have hZ' := congrArg (fun M ↦ M * Uinv) hZ
  simp only [sub_mul, add_mul, neg_mul, smul_mul_assoc] at h00' hX' hY' hZ'
  dsimp only [U, Uinv] at h00' hX' hY' hZ' ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; calc
      (3 : ℂ) • (U * Uinv) - pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv -
          pauliZ * U * pauliZ * Uinv
          = (2 : ℂ) • (U * Uinv) + (U * Uinv - pauliX * U * pauliX * Uinv -
            pauliY * U * pauliY * Uinv - pauliZ * U * pauliZ * Uinv) := by module
      _ = (2 : ℂ) • (U * Uinv) + (-(2 : ℂ) • (Uinv * Uinv)) := by rw [h00']
      _ = -(2 : ℂ) • ((Uinv - U) * Uinv) := by rw [sub_mul]; module
  · rw [h1]; calc
      -(3 : ℂ) • (U * Uinv) + pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv -
          pauliZ * U * pauliZ * Uinv
          = -(2 : ℂ) • (U * Uinv) + (-(U * Uinv) + pauliX * U * pauliX * Uinv -
            pauliY * U * pauliY * Uinv - pauliZ * U * pauliZ * Uinv) := by module
      _ = -(2 : ℂ) • (U * Uinv) + (-(2 : ℂ) • (pauliX * Uinv * pauliX * Uinv)) := by rw [hX']
      _ = -(2 : ℂ) • ((U + pauliX * Uinv * pauliX) * Uinv) := by rw [add_mul]; module
  · rw [h1]; calc
      -(3 : ℂ) • (U * Uinv) - pauliX * U * pauliX * Uinv + pauliY * U * pauliY * Uinv -
          pauliZ * U * pauliZ * Uinv
          = -(2 : ℂ) • (U * Uinv) + (-(U * Uinv) - pauliX * U * pauliX * Uinv +
            pauliY * U * pauliY * Uinv - pauliZ * U * pauliZ * Uinv) := by module
      _ = -(2 : ℂ) • (U * Uinv) + (-(2 : ℂ) • (pauliY * Uinv * pauliY * Uinv)) := by rw [hY']
      _ = -(2 : ℂ) • ((U + pauliY * Uinv * pauliY) * Uinv) := by rw [add_mul]; module
  · rw [h1]; calc
      -(3 : ℂ) • (U * Uinv) - pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv +
          pauliZ * U * pauliZ * Uinv
          = -(2 : ℂ) • (U * Uinv) + (-(U * Uinv) - pauliX * U * pauliX * Uinv -
            pauliY * U * pauliY * Uinv + pauliZ * U * pauliZ * Uinv) := by module
      _ = -(2 : ℂ) • (U * Uinv) + (-(2 : ℂ) • (pauliZ * Uinv * pauliZ * Uinv)) := by rw [hZ']
      _ = -(2 : ℂ) • ((U + pauliZ * Uinv * pauliZ) * Uinv) := by rw [add_mul]; module

private lemma su2_stage_III_aux (g : TauCeti.SU2) :
    let U := (g : Matrix (Fin 2) (Fin 2) ℂ);
    let Uinv := U⁻¹;
    ((U - Uinv) - (Uinv + pauliX * U * pauliX) - (Uinv + pauliY * U * pauliY) -
        (Uinv + pauliZ * U * pauliZ) = -(2 : ℂ) • ((3 : ℂ) • Uinv)) ∧
    (-(U - Uinv) + (Uinv + pauliX * U * pauliX) - (Uinv + pauliY * U * pauliY) -
        (Uinv + pauliZ * U * pauliZ) = -(2 : ℂ) • (pauliX * Uinv * pauliX)) ∧
    (-(U - Uinv) - (Uinv + pauliX * U * pauliX) + (Uinv + pauliY * U * pauliY) -
        (Uinv + pauliZ * U * pauliZ) = -(2 : ℂ) • (pauliY * Uinv * pauliY)) ∧
    (-(U - Uinv) - (Uinv + pauliX * U * pauliX) - (Uinv + pauliY * U * pauliY) +
        (Uinv + pauliZ * U * pauliZ) = -(2 : ℂ) • (pauliZ * Uinv * pauliZ)) := by
  intro U Uinv
  obtain ⟨h00, hX, hY, hZ⟩ := su2_pauli_conj_o_identity g
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U - Uinv) - (Uinv + pauliX * U * pauliX) - (Uinv + pauliY * U * pauliY) -
          (Uinv + pauliZ * U * pauliZ)
        = (U - pauliX * U * pauliX - pauliY * U * pauliY - pauliZ * U * pauliZ) -
          (4 : ℂ) • Uinv := by module
      _ = -(2 : ℂ) • Uinv - (4 : ℂ) • Uinv := by rw [h00]
      _ = -(2 : ℂ) • ((3 : ℂ) • Uinv) := by module
  · calc -(U - Uinv) + (Uinv + pauliX * U * pauliX) - (Uinv + pauliY * U * pauliY) -
          (Uinv + pauliZ * U * pauliZ)
        = (-U + pauliX * U * pauliX - pauliY * U * pauliY - pauliZ * U * pauliZ) := by module
      _ = -(2 : ℂ) • (pauliX * Uinv * pauliX) := hX
  · calc -(U - Uinv) - (Uinv + pauliX * U * pauliX) + (Uinv + pauliY * U * pauliY) -
          (Uinv + pauliZ * U * pauliZ)
        = (-U - pauliX * U * pauliX + pauliY * U * pauliY - pauliZ * U * pauliZ) := by module
      _ = -(2 : ℂ) • (pauliY * Uinv * pauliY) := hY
  · calc -(U - Uinv) - (Uinv + pauliX * U * pauliX) - (Uinv + pauliY * U * pauliY) +
          (Uinv + pauliZ * U * pauliZ)
        = (-U - pauliX * U * pauliX - pauliY * U * pauliY + pauliZ * U * pauliZ) := by module
      _ = -(2 : ℂ) • (pauliZ * Uinv * pauliZ) := hZ

private lemma su2_stage_IV_aux (g : TauCeti.SU2) :
    let U := (g : Matrix (Fin 2) (Fin 2) ℂ);
    let Uinv := U⁻¹;
    (1 - pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv -
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • (Uinv * Uinv)) ∧
    (-1 + pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv -
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • (pauliX * Uinv * pauliX * Uinv)) ∧
    (-1 - pauliX * U * pauliX * Uinv + pauliY * U * pauliY * Uinv -
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • (pauliY * Uinv * pauliY * Uinv)) ∧
    (-1 - pauliX * U * pauliX * Uinv - pauliY * U * pauliY * Uinv +
        pauliZ * U * pauliZ * Uinv = -(2 : ℂ) • (pauliZ * Uinv * pauliZ * Uinv)) := by
  intro U Uinv
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = U * Uinv := (su2_mul_inv_self g).symm
  obtain ⟨h00, hX, hY, hZ⟩ := su2_pauli_conj_o_identity g
  have h00' := congrArg (fun M ↦ M * Uinv) h00
  have hX' := congrArg (fun M ↦ M * Uinv) hX
  have hY' := congrArg (fun M ↦ M * Uinv) hY
  have hZ' := congrArg (fun M ↦ M * Uinv) hZ
  simp only [sub_mul, add_mul, neg_mul, smul_mul_assoc] at h00' hX' hY' hZ'
  rw [h1]
  exact ⟨h00', hX', hY', hZ'⟩

end StageAlgebra

/-! ### 3. Stage Vectors `psiI`–`psiOut`, Stage Transitions, and `C_IV` Output -/

section StageVerification

/-- Stage-I state vector `|Ψ_I⟩` of `C_IV(g)` and `C_V(g)` for `g ∈ SU(2)`. -/
def psiI (g : TauCeti.SU2) (φ : Fin 2 → ℂ) : Qubit4 → ℂ :=
  let Uinv := (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹;
  -(1 / 2 : ℂ) •
    (kronVec (kronVec ket1 ket0Perp) (Uinv *ᵥ φ) +
      kronVec (kronVec ket0 ket01) ((pauliX * Uinv * pauliX) *ᵥ φ) +
      kronVec (kronVec ket0 ket10) ((pauliY * Uinv * pauliY) *ᵥ φ) +
      kronVec (kronVec ket0 ket11) ((pauliZ * Uinv * pauliZ) *ᵥ φ))

/-- Stage-II state vector `|Ψ_II⟩` of `C_IV(g)` and `C_V(g)` for `g ∈ SU(2)`. -/
def psiII (g : TauCeti.SU2) (φ : Fin 2 → ℂ) : Qubit4 → ℂ :=
  let U := (g : Matrix (Fin 2) (Fin 2) ℂ);
  let Uinv := U⁻¹;
  ((1 / (2 * Real.sqrt 3) : ℂ)) •
    linComb23 ket0 (((Uinv - U) * Uinv) *ᵥ φ)
      (((U + pauliX * Uinv * pauliX) * Uinv) *ᵥ φ)
      (((U + pauliY * Uinv * pauliY) * Uinv) *ᵥ φ)
      (((U + pauliZ * Uinv * pauliZ) * Uinv) *ᵥ φ)

/-- Stage-III state vector `|Ψ_III⟩` of `C_IV(g)` and `C_V(g)` for `g ∈ SU(2)`. -/
def psiIII (g : TauCeti.SU2) (φ : Fin 2 → ℂ) : Qubit4 → ℂ :=
  let Uinv := (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹;
  -(Real.sqrt 3 / 2 : ℂ) • kronVec (kronVec ket1 ket0Perp) (Uinv *ᵥ φ) -
    (1 / (2 * Real.sqrt 3) : ℂ) •
      (kronVec (kronVec ket0 ket01) ((pauliX * Uinv * pauliX) *ᵥ φ) +
        kronVec (kronVec ket0 ket10) ((pauliY * Uinv * pauliY) *ᵥ φ) +
        kronVec (kronVec ket0 ket11) ((pauliZ * Uinv * pauliZ) *ᵥ φ))

/-- Stage-IV state vector `|Ψ_IV⟩` (with the corrected normalization factor `1/2`). -/
def psiIV (g : TauCeti.SU2) (φ : Fin 2 → ℂ) : Qubit4 → ℂ :=
  let Uinv := (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹;
  (1 / 2 : ℂ) •
    linComb23 ket0 ((Uinv * Uinv) *ᵥ φ) ((pauliX * Uinv * pauliX * Uinv) *ᵥ φ)
      ((pauliY * Uinv * pauliY * Uinv) *ᵥ φ) ((pauliZ * Uinv * pauliZ * Uinv) *ᵥ φ)

/-- Two-qubit residual state `χ₂₃(g)` on ancillas `(2, 3)` at the output of `C_IV(g)`. -/
def chi23 (g : TauCeti.SU2) : (Fin 2 × Fin 2) → ℂ :=
  (su2ScalarPart g : ℂ) • ket00 +
    (Complex.I * (su2PauliVec g 1 : ℂ)) • ket01 +
    (Complex.I * (su2PauliVec g 0 : ℂ)) • ket10 +
    (-(su2PauliVec g 2 : ℂ)) • ket11

/-- Corrected output state `|Ψ_OUT⟩ = |0⟩₁ ⊗ |χ₂₃(g)⟩₂₃ ⊗ g⁻¹|φ⟩₄` of `C_IV(g)`. -/
def psiOut (g : TauCeti.SU2) (φ : Fin 2 → ℂ) : Qubit4 → ℂ :=
  kronVec (kronVec ket0 (chi23 g)) ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ)

theorem psiI_def (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    psiI g φ =
      -(1 / 2 : ℂ) •
        (kronVec (kronVec ket1 ket0Perp) ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ) +
          kronVec (kronVec ket0 ket01)
            ((pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX) *ᵥ φ) +
          kronVec (kronVec ket0 ket10)
            ((pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY) *ᵥ φ) +
          kronVec (kronVec ket0 ket11)
            ((pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ) *ᵥ φ)) := by rfl

theorem psiII_def (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    psiII g φ =
      ((1 / (2 * Real.sqrt 3) : ℂ)) •
        linComb23 ket0
          ((((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ - (g : Matrix (Fin 2) (Fin 2) ℂ)) *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ)
          ((((g : Matrix (Fin 2) (Fin 2) ℂ) +
            pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX) *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ)
          ((((g : Matrix (Fin 2) (Fin 2) ℂ) +
            pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY) *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ)
          ((((g : Matrix (Fin 2) (Fin 2) ℂ) +
            pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ) *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) := by rfl

theorem psiIII_def (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    psiIII g φ =
      -(Real.sqrt 3 / 2 : ℂ) •
          kronVec (kronVec ket1 ket0Perp) ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ) -
        (1 / (2 * Real.sqrt 3) : ℂ) •
          (kronVec (kronVec ket0 ket01)
              ((pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX) *ᵥ φ) +
            kronVec (kronVec ket0 ket10)
              ((pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY) *ᵥ φ) +
            kronVec (kronVec ket0 ket11)
              ((pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ) *ᵥ φ)) := by rfl

theorem psiIV_def (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    psiIV g φ =
      (1 / 2 : ℂ) •
        linComb23 ket0 (((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ)
          ((pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ)
          ((pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ)
          ((pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) := by rfl

theorem chi23_def (g : TauCeti.SU2) :
    chi23 g =
      (su2ScalarPart g : ℂ) • ket00 +
        (Complex.I * (su2PauliVec g 1 : ℂ)) • ket01 +
        (Complex.I * (su2PauliVec g 0 : ℂ)) • ket10 +
        (-(su2PauliVec g 2 : ℂ)) • ket11 := by rfl

theorem psiOut_def (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    psiOut g φ = kronVec (kronVec ket0 (chi23 g)) ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ) := by
  rfl

/-- The residual two-qubit state `chi23 g` has unit norm for every `g ∈ SU(2)`. -/
theorem chi23_norm (g : TauCeti.SU2) :
    ∑ p : Fin 2 × Fin 2, chi23 g p * star (chi23 g p) = 1 := by
  have hnorm := su2_sq_add_dot_eq_one g
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, chi23_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ket00_apply, ket01_apply, ket10_apply, ket11_apply, Prod.mk.injEq, Fin.isValue,
    and_self, ↓reduceIte, one_ne_zero, and_false, false_and, zero_ne_one, mul_zero,
    add_zero, zero_add, mul_one]
  have hs : star (su2ScalarPart g : ℂ) = (su2ScalarPart g : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hv0 : star (su2PauliVec g 0 : ℂ) = (su2PauliVec g 0 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hv1 : star (su2PauliVec g 1 : ℂ) = (su2PauliVec g 1 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hv2 : star (su2PauliVec g 2 : ℂ) = (su2PauliVec g 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul', star_neg, hs, hv0, hv1, hv2, Complex.star_def, Complex.conj_I]
  have hdot : su2ScalarPart g ^ 2 +
      (su2PauliVec g 0 ^ 2 + su2PauliVec g 1 ^ 2 + su2PauliVec g 2 ^ 2) = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hnorm
  have hdotC : ((su2ScalarPart g : ℂ) ^ 2 + ((su2PauliVec g 0 : ℂ) ^ 2 +
      (su2PauliVec g 1 : ℂ) ^ 2 + (su2PauliVec g 2 : ℂ) ^ 2)) = 1 := by
    exact_mod_cast hdot
  linear_combination hdotC -
    ((su2PauliVec g 0 : ℂ) ^ 2 + (su2PauliVec g 1 : ℂ) ^ 2) * Complex.I_mul_I

/-- Angle-axis expression of `chi23 g` (corrected Eq. (7), `main.tex:301-307, 718-722`)
for any `(θ, n)` satisfying `g = cos(θ/2) I - i sin(θ/2) (n · σ)`. -/
theorem chi23_angle_eq (g : TauCeti.SU2) (θ : ℝ) (n : Fin 3 → ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • TauCeti.pauli n) :
    chi23 g =
      (Real.cos (θ / 2) : ℂ) • ket00 +
        (Complex.I * (Real.sin (θ / 2) : ℂ) * (n 1 : ℂ)) • ket01 +
        (Complex.I * (Real.sin (θ / 2) : ℂ) * (n 0 : ℂ)) • ket10 -
        ((Real.sin (θ / 2) : ℂ) * (n 2 : ℂ)) • ket11 := by
  have htr_p : (TauCeti.pauli n).trace = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, TauCeti.pauli_apply]
  have htr : (g : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 * Real.cos (θ / 2) : ℂ) := by
    rw [hg, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, htr_p]
    simp [mul_comm]
  have hsc : su2ScalarPart g = Real.cos (θ / 2) := by
    rw [su2ScalarPart_def, htr]
    have hre : (2 * (Real.cos (θ / 2) : ℂ)).re = 2 * Real.cos (θ / 2) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
    ring
  have hdecomp := su2_eq_pauli_decomp g
  rw [hg, hsc] at hdecomp
  have hp_smul : Complex.I • TauCeti.pauli (su2PauliVec g) =
      Complex.I • TauCeti.pauli (Real.sin (θ / 2) • n) := by
    have h1 := sub_right_inj.mp hdecomp.symm
    rw [map_smul]
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h1
    simpa [Complex.real_smul, mul_assoc] using hij
  have hvec : su2PauliVec g = Real.sin (θ / 2) • n :=
    TauCeti.pauli_injective (smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by simp) hp_smul)
  have h0 : su2PauliVec g 0 = Real.sin (θ / 2) * n 0 := congrFun hvec 0
  have h1 : su2PauliVec g 1 = Real.sin (θ / 2) * n 1 := congrFun hvec 1
  have h2 : su2PauliVec g 2 = Real.sin (θ / 2) * n 2 := congrFun hvec 2
  rw [chi23_def, hsc, h0, h1, h2]
  simp only [Complex.ofReal_mul, neg_smul, ← mul_assoc, sub_eq_add_neg]

/-- Stage I verification: `gateG4 F * gateQU g * gateH23 *ᵥ psiIn φ = psiI g φ`. -/
theorem stage_I_eq {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF0 : F *ᵥ ket00 = ket0Perp) (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    (gateG4 F * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateH23) *ᵥ psiIn φ = psiI g φ := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gateH23_mulVec_psiIn,
    Matrix.mulVec_smul, gateQU_mulVec_linComb23, Matrix.mulVec_smul,
    gateG4_mulVec_linComb23_ket0 hF0]
  obtain ⟨h00, hX, hY, hZ⟩ := su2_pauli_conj_o_identity g
  have hm : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
      M = -(2 : ℂ) • N → M *ᵥ φ = -(2 : ℂ) • (N *ᵥ φ) := fun M N h ↦ by
    rw [h, Matrix.smul_mulVec]
  have hv00 := hm _ _ h00
  have hvX := hm _ _ hX
  have hvY := hm _ _ hY
  have hvZ := hm _ _ hZ
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec] at hv00 hvX hvY hvZ
  rw [hv00, hvX, hvY, hvZ]
  simp only [smul_smul, kronVec_smul_right, smul_add, psiI_def]
  have hc : (1 / 2 : ℂ) * ((1 / 2 : ℂ) * -(2 : ℂ)) = -(1 / 2 : ℂ) := by norm_num
  rw [hc]

/-- Stage II verification from `psiI g φ` to `psiII g φ`. -/
theorem stage_II_eq {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    ((gateG4 F)ᴴ * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateX1) *ᵥ psiI g φ =
      psiII g φ := by
  let U := (g : Matrix (Fin 2) (Fin 2) ℂ)
  let Uinv := U⁻¹
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hG4d_in : gateX1 *ᵥ psiI g φ =
      -(1 / 2 : ℂ) •
        (kronVec (kronVec ket0 ket0Perp) (Uinv *ᵥ φ) +
          kronVec (kronVec ket1 ket01) ((pauliX * Uinv * pauliX) *ᵥ φ) +
          kronVec (kronVec ket1 ket10) ((pauliY * Uinv * pauliY) *ᵥ φ) +
          kronVec (kronVec ket1 ket11) ((pauliZ * Uinv * pauliZ) *ᵥ φ)) := by
    rw [psiI_def, Matrix.mulVec_smul]
    congr 1
    simp only [Matrix.mulVec_add, gateX1_mulVec_kronVec, pauliX_mulVec_ket0, pauliX_mulVec_ket1]
    dsimp only [Uinv]
  have hQU_in : gateQU U *ᵥ (gateX1 *ᵥ psiI g φ) =
      -(1 / (2 * Real.sqrt 3) : ℂ) •
        (kronVec (kronVec ket1 ket0Perp) ((3 : ℂ) • φ) +
          kronVec (kronVec ket0 ket01) ((pauliX * U * pauliX * Uinv) *ᵥ φ) +
          kronVec (kronVec ket0 ket10) ((pauliY * U * pauliY * Uinv) *ᵥ φ) +
          kronVec (kronVec ket0 ket11) ((pauliZ * U * pauliZ * Uinv) *ᵥ φ)) := by
    rw [hG4d_in, Matrix.mulVec_smul]
    have hPerp : gateQU U *ᵥ kronVec (kronVec ket0 ket0Perp) (Uinv *ᵥ φ) =
        (Real.sqrt 3 : ℂ)⁻¹ •
          (kronVec (kronVec ket0 ket01) ((pauliX * U * pauliX * Uinv) *ᵥ φ) +
            kronVec (kronVec ket0 ket10) ((pauliY * U * pauliY * Uinv) *ᵥ φ) +
            kronVec (kronVec ket0 ket11) ((pauliZ * U * pauliZ * Uinv) *ᵥ φ)) := by
      rw [ket0Perp_def, kronVec_smul_right, kronVec_smul_left, Matrix.mulVec_smul]
      congr 1
      simp only [kronVec_add_right, kronVec_add_left, Matrix.mulVec_add,
        gateQU_mulVec_ket01, gateQU_mulVec_ket10, gateQU_mulVec_ket11, Matrix.mulVec_mulVec]
    have h11 : gateQU U *ᵥ kronVec (kronVec ket1 ket01) ((pauliX * Uinv * pauliX) *ᵥ φ) =
        kronVec (kronVec ket1 ket01) φ := by
      rw [gateQU_mulVec_ket01, Matrix.mulVec_mulVec,
        pauli_conj_mul_conj_inv pauliX U Uinv pauliX_mul_self (su2_mul_inv_self g),
        Matrix.one_mulVec]
    have h12 : gateQU U *ᵥ kronVec (kronVec ket1 ket10) ((pauliY * Uinv * pauliY) *ᵥ φ) =
        kronVec (kronVec ket1 ket10) φ := by
      rw [gateQU_mulVec_ket10, Matrix.mulVec_mulVec,
        pauli_conj_mul_conj_inv pauliY U Uinv pauliY_mul_self (su2_mul_inv_self g),
        Matrix.one_mulVec]
    have h13 : gateQU U *ᵥ kronVec (kronVec ket1 ket11) ((pauliZ * Uinv * pauliZ) *ᵥ φ) =
        kronVec (kronVec ket1 ket11) φ := by
      rw [gateQU_mulVec_ket11, Matrix.mulVec_mulVec,
        pauli_conj_mul_conj_inv pauliZ U Uinv pauliZ_mul_self (su2_mul_inv_self g),
        Matrix.one_mulVec]
    simp only [Matrix.mulVec_add, hPerp, h11, h12, h13]
    have h1P : kronVec (kronVec ket1 ket0Perp) ((3 : ℂ) • φ) =
        (Real.sqrt 3 : ℂ) •
          (kronVec (kronVec ket1 ket01) φ + kronVec (kronVec ket1 ket10) φ +
            kronVec (kronVec ket1 ket11) φ) := by
      rw [ket0Perp_def, kronVec_smul_right, kronVec_smul_right, kronVec_smul_left, smul_smul]
      rw [show (3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = Real.sqrt 3 by
        have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
          exact_mod_cast Real.mul_self_sqrt (by norm_num)
        rw [← hsq, mul_assoc, mul_inv_cancel₀ hsqrt3, mul_one]]
      simp only [kronVec_add_right, kronVec_add_left, smul_add]
    ext p
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1P]
    field_simp [hsqrt3]
    ring
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQU_in, Matrix.mulVec_smul,
    gateG4_conjTranspose_mulVec hF hF0]
  obtain ⟨h00, hX, hY, hZ⟩ := su2_stage_II_aux g
  have hm : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
      M = -(2 : ℂ) • N → M *ᵥ φ = -(2 : ℂ) • (N *ᵥ φ) := fun M N h ↦ by
    rw [h, Matrix.smul_mulVec]
  have hv00 : ((3 : ℂ) • φ - (pauliX * U * pauliX * Uinv) *ᵥ φ -
      (pauliY * U * pauliY * Uinv) *ᵥ φ - (pauliZ * U * pauliZ * Uinv) *ᵥ φ) =
      -(2 : ℂ) • (((Uinv - U) * Uinv) *ᵥ φ) := by
    have := hm _ _ h00
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using this
  have hv01 : (-((3 : ℂ) • φ) + (pauliX * U * pauliX * Uinv) *ᵥ φ -
      (pauliY * U * pauliY * Uinv) *ᵥ φ - (pauliZ * U * pauliZ * Uinv) *ᵥ φ) =
      -(2 : ℂ) • (((U + pauliX * Uinv * pauliX) * Uinv) *ᵥ φ) := by
    have := hm _ _ hX
    simpa only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, neg_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec] using this
  have hv10 : (-((3 : ℂ) • φ) - (pauliX * U * pauliX * Uinv) *ᵥ φ +
      (pauliY * U * pauliY * Uinv) *ᵥ φ - (pauliZ * U * pauliZ * Uinv) *ᵥ φ) =
      -(2 : ℂ) • (((U + pauliY * Uinv * pauliY) * Uinv) *ᵥ φ) := by
    have := hm _ _ hY
    simpa only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, neg_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec] using this
  have hv11 : (-((3 : ℂ) • φ) - (pauliX * U * pauliX * Uinv) *ᵥ φ -
      (pauliY * U * pauliY * Uinv) *ᵥ φ + (pauliZ * U * pauliZ * Uinv) *ᵥ φ) =
      -(2 : ℂ) • (((U + pauliZ * Uinv * pauliZ) * Uinv) *ᵥ φ) := by
    have := hm _ _ hZ
    simpa only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, neg_smul,
      Matrix.smul_mulVec, Matrix.one_mulVec] using this
  rw [hv00, hv01, hv10, hv11, ← mulVec_linComb23_of_smul, smul_smul, smul_smul]
  rw [show -(1 / (2 * Real.sqrt 3) : ℂ) * (1 / 2 : ℂ) * -(2 : ℂ) =
      (1 / (2 * Real.sqrt 3) : ℂ) by ring, psiII_def]

/-- Stage III verification from `psiII g φ` to `psiIII g φ`. -/
theorem stage_III_eq {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF0 : F *ᵥ ket00 = ket0Perp) (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    (gateG4 F * gateC0NegZ4 * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ psiII g φ =
      psiIII g φ := by
  let U := (g : Matrix (Fin 2) (Fin 2) ℂ)
  let Uinv := U⁻¹
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hconj (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P * P = 1) :
      P * U * P * ((U + P * Uinv * P) * Uinv) = Uinv + P * U * P := by
    calc
      P * U * P * ((U + P * Uinv * P) * Uinv)
          = P * U * P * (U * Uinv) + P * U * P * (P * Uinv * P) * Uinv := by
            rw [add_mul, mul_add]; simp only [mul_assoc]
      _ = P * U * P + Uinv := by
            rw [su2_mul_inv_self g, mul_one, pauli_conj_mul_conj_inv P U Uinv hP
              (su2_mul_inv_self g), one_mul]
      _ = Uinv + P * U * P := add_comm _ _
  have h00_mul : U * ((Uinv - U) * Uinv) = Uinv - U := by
    rw [sub_mul, mul_sub, ← mul_assoc U Uinv Uinv, su2_mul_inv_self g, one_mul, mul_one]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstep1 : gateC0NegZ4 *ᵥ (gateQU U *ᵥ psiII g φ) =
      ((1 / (2 * Real.sqrt 3) : ℂ)) •
        linComb23 ket0 ((U - Uinv) *ᵥ φ) ((Uinv + pauliX * U * pauliX) *ᵥ φ)
          ((Uinv + pauliY * U * pauliY) *ᵥ φ) ((Uinv + pauliZ * U * pauliZ) *ᵥ φ) := by
    rw [psiII_def, Matrix.mulVec_smul, gateQU_mulVec_linComb23]
    simp only [Matrix.mulVec_mulVec]
    dsimp only [U, Uinv]
    rw [h00_mul, hconj pauliX pauliX_mul_self, hconj pauliY pauliY_mul_self,
      hconj pauliZ pauliZ_mul_self, Matrix.mulVec_smul, gateC0NegZ4_mulVec_linComb23,
      ← Matrix.neg_mulVec, neg_sub]
  rw [hstep1, Matrix.mulVec_smul, gateG4_mulVec_linComb23_ket0 hF0]
  obtain ⟨s00, sX, sY, sZ⟩ := su2_stage_III_aux g
  have hm : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
      M = -(2 : ℂ) • N → M *ᵥ φ = -(2 : ℂ) • (N *ᵥ φ) := fun M N h ↦ by
    rw [h, Matrix.smul_mulVec]
  have hv00 := hm _ _ s00
  have hv01 := hm _ _ sX
  have hv10 := hm _ _ sY
  have hv11 := hm _ _ sZ
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec] at hv00 hv01 hv10 hv11
  dsimp only [U, Uinv]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec]
  rw [hv00, hv01, hv10, hv11]
  simp only [smul_smul]
  have hc1 : (1 / 2 : ℂ) * (-(2 : ℂ) * (3 : ℂ)) = -(3 : ℂ) := by norm_num
  have hc2 : (1 / 2 : ℂ) * -(2 : ℂ) = -(1 : ℂ) := by norm_num
  rw [hc1, hc2]
  simp only [neg_smul, one_smul]
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  ext p
  simp only [psiIII_def, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
    kronVec_apply]
  field_simp [hsqrt3]
  rw [show ((Real.sqrt 3 : ℂ) ^ 2) = 3 by rw [sq, hsq]]
  ring

/-- Stage IV verification from `psiIII g φ` to `psiIV g φ`. -/
theorem stage_IV_eq {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    ((gateG4 F)ᴴ * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateX1) *ᵥ psiIII g φ =
      psiIV g φ := by
  let U := (g : Matrix (Fin 2) (Fin 2) ℂ)
  let Uinv := U⁻¹
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hX1 : gateX1 *ᵥ psiIII g φ =
      -(Real.sqrt 3 / 2 : ℂ) • kronVec (kronVec ket0 ket0Perp) (Uinv *ᵥ φ) -
        (1 / (2 * Real.sqrt 3) : ℂ) •
          (kronVec (kronVec ket1 ket01) ((pauliX * Uinv * pauliX) *ᵥ φ) +
            kronVec (kronVec ket1 ket10) ((pauliY * Uinv * pauliY) *ᵥ φ) +
            kronVec (kronVec ket1 ket11) ((pauliZ * Uinv * pauliZ) *ᵥ φ)) := by
    simp only [psiIII_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add,
      gateX1_mulVec_kronVec, pauliX_mulVec_ket0, pauliX_mulVec_ket1]
    dsimp only [Uinv]
  have hQU : gateQU U *ᵥ (gateX1 *ᵥ psiIII g φ) =
      -(1 / 2 : ℂ) •
        (kronVec (kronVec ket1 ket0Perp) φ +
          kronVec (kronVec ket0 ket01) ((pauliX * U * pauliX * Uinv) *ᵥ φ) +
          kronVec (kronVec ket0 ket10) ((pauliY * U * pauliY * Uinv) *ᵥ φ) +
          kronVec (kronVec ket0 ket11) ((pauliZ * U * pauliZ * Uinv) *ᵥ φ)) := by
    rw [hX1]
    have hPerp : gateQU U *ᵥ kronVec (kronVec ket0 ket0Perp) (Uinv *ᵥ φ) =
        (Real.sqrt 3 : ℂ)⁻¹ •
          (kronVec (kronVec ket0 ket01) ((pauliX * U * pauliX * Uinv) *ᵥ φ) +
            kronVec (kronVec ket0 ket10) ((pauliY * U * pauliY * Uinv) *ᵥ φ) +
            kronVec (kronVec ket0 ket11) ((pauliZ * U * pauliZ * Uinv) *ᵥ φ)) := by
      rw [ket0Perp_def, kronVec_smul_right, kronVec_smul_left, Matrix.mulVec_smul]
      congr 1
      simp only [kronVec_add_right, kronVec_add_left, Matrix.mulVec_add,
        gateQU_mulVec_ket01, gateQU_mulVec_ket10, gateQU_mulVec_ket11, Matrix.mulVec_mulVec]
    have h11 : gateQU U *ᵥ kronVec (kronVec ket1 ket01) ((pauliX * Uinv * pauliX) *ᵥ φ) =
        kronVec (kronVec ket1 ket01) φ := by
      rw [gateQU_mulVec_ket01, Matrix.mulVec_mulVec,
        pauli_conj_mul_conj_inv pauliX U Uinv pauliX_mul_self (su2_mul_inv_self g),
        Matrix.one_mulVec]
    have h12 : gateQU U *ᵥ kronVec (kronVec ket1 ket10) ((pauliY * Uinv * pauliY) *ᵥ φ) =
        kronVec (kronVec ket1 ket10) φ := by
      rw [gateQU_mulVec_ket10, Matrix.mulVec_mulVec,
        pauli_conj_mul_conj_inv pauliY U Uinv pauliY_mul_self (su2_mul_inv_self g),
        Matrix.one_mulVec]
    have h13 : gateQU U *ᵥ kronVec (kronVec ket1 ket11) ((pauliZ * Uinv * pauliZ) *ᵥ φ) =
        kronVec (kronVec ket1 ket11) φ := by
      rw [gateQU_mulVec_ket11, Matrix.mulVec_mulVec,
        pauli_conj_mul_conj_inv pauliZ U Uinv pauliZ_mul_self (su2_mul_inv_self g),
        Matrix.one_mulVec]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, hPerp, h11, h12, h13]
    have h1P : kronVec (kronVec ket1 ket0Perp) φ =
        (Real.sqrt 3 : ℂ)⁻¹ •
          (kronVec (kronVec ket1 ket01) φ + kronVec (kronVec ket1 ket10) φ +
            kronVec (kronVec ket1 ket11) φ) := by
      rw [ket0Perp_def, kronVec_smul_right, kronVec_smul_left]
      simp only [kronVec_add_right, kronVec_add_left]
    ext p
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1P]
    field_simp [hsqrt3]
    ring
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQU, Matrix.mulVec_smul,
    gateG4_conjTranspose_mulVec hF hF0]
  obtain ⟨h00, hX, hY, hZ⟩ := su2_stage_IV_aux g
  have hm : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
      M = -(2 : ℂ) • N → M *ᵥ φ = -(2 : ℂ) • (N *ᵥ φ) := fun M N h ↦ by
    rw [h, Matrix.smul_mulVec]
  have hv00 := hm _ _ h00
  have hv01 := hm _ _ hX
  have hv10 := hm _ _ hY
  have hv11 := hm _ _ hZ
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
    Matrix.one_mulVec] at hv00 hv01 hv10 hv11
  dsimp only [U, Uinv]
  rw [hv00, hv01, hv10, hv11, ← mulVec_linComb23_of_smul, smul_smul, smul_smul]
  rw [show -(1 / 2 : ℂ) * (1 / 2 : ℂ) * -(2 : ℂ) = (1 / 2 : ℂ) by norm_num, psiIV_def]

/-- Composition of stages I–IV reaches `psiIV g φ`. -/
theorem stages_to_psiIV {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    ((gateG4 F)ᴴ * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateX1 *
      gateG4 F * gateC0NegZ4 * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) *
      (gateG4 F)ᴴ * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateX1 *
      gateG4 F * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateH23) *ᵥ psiIn φ =
      psiIV g φ := by
  have h1 : (gateG4 F * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateH23) *ᵥ psiIn φ =
      psiI g φ := stage_I_eq hF0 g φ
  have h2 : ((gateG4 F)ᴴ * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateX1) *ᵥ psiI g φ =
      psiII g φ := stage_II_eq hF hF0 g φ
  have h3 : (gateG4 F * gateC0NegZ4 * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ psiII g φ =
      psiIII g φ := stage_III_eq hF0 g φ
  have h4 : ((gateG4 F)ᴴ * gateQU (g : Matrix (Fin 2) (Fin 2) ℂ) * gateX1) *ᵥ psiIII g φ =
      psiIV g φ := stage_IV_eq hF hF0 g φ
  rw [← h4, ← h3, ← h2, ← h1]
  simp only [Matrix.mulVec_mulVec, mul_assoc]

private lemma pauli_conj_diff_terms (g : TauCeti.SU2) :
    let Uinv := (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹;
    (Uinv + pauliX * Uinv * pauliX + pauliY * Uinv * pauliY + pauliZ * Uinv * pauliZ =
      (4 * (su2ScalarPart g : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (Uinv - pauliX * Uinv * pauliX + pauliY * Uinv * pauliY - pauliZ * Uinv * pauliZ =
      (4 * Complex.I * (su2PauliVec g 1 : ℂ)) • pauliY) ∧
    (Uinv + pauliX * Uinv * pauliX - pauliY * Uinv * pauliY - pauliZ * Uinv * pauliZ =
      (4 * Complex.I * (su2PauliVec g 0 : ℂ)) • pauliX) ∧
    (Uinv - pauliX * Uinv * pauliX - pauliY * Uinv * pauliY + pauliZ * Uinv * pauliZ =
      (4 * Complex.I * (su2PauliVec g 2 : ℂ)) • pauliZ) := by
  intro Uinv
  let s : ℂ := (su2ScalarPart g : ℂ)
  let v := su2PauliVec g
  have hlin : TauCeti.pauli v =
      (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ := by
    have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext k; fin_cases k <;> simp [v]
    nth_rw 1 [hv]
    simp only [map_add, map_smul, ← pauliX_def, ← pauliY_def, ← pauliZ_def]
    ext i j
    simp [Complex.real_smul]
  have hdecomp : Uinv =
      s • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (v 0 : ℂ)) • pauliX +
        (Complex.I * (v 1 : ℂ)) • pauliY +
        (Complex.I * (v 2 : ℂ)) • pauliZ := by
    rw [show Uinv = (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ from rfl, su2_inv_eq_pauli_decomp g, hlin]
    simp only [smul_add, smul_smul, add_assoc, s]
  have hX : pauliX * Uinv * pauliX =
      s • 1 + (Complex.I * (v 0 : ℂ)) • pauliX - (Complex.I * (v 1 : ℂ)) • pauliY -
        (Complex.I * (v 2 : ℂ)) • pauliZ := by
    nth_rw 1 [hdecomp]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, pauliX_mul_self,
      one_mul, pauliX_mul_pauliY_mul_pauliX, pauliX_mul_pauliZ_mul_pauliX, smul_neg]
    module
  have hY : pauliY * Uinv * pauliY =
      s • 1 - (Complex.I * (v 0 : ℂ)) • pauliX + (Complex.I * (v 1 : ℂ)) • pauliY -
        (Complex.I * (v 2 : ℂ)) • pauliZ := by
    nth_rw 1 [hdecomp]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, pauliY_mul_self,
      one_mul, pauliY_mul_pauliX_mul_pauliY, pauliY_mul_pauliZ_mul_pauliY, smul_neg]
    module
  have hZ : pauliZ * Uinv * pauliZ =
      s • 1 - (Complex.I * (v 0 : ℂ)) • pauliX - (Complex.I * (v 1 : ℂ)) • pauliY +
        (Complex.I * (v 2 : ℂ)) • pauliZ := by
    nth_rw 1 [hdecomp]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, pauliZ_mul_self,
      one_mul, pauliZ_mul_pauliX_mul_pauliZ, pauliZ_mul_pauliY_mul_pauliZ, smul_neg]
    module
  rw [hX, hY, hZ, hdecomp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

/-- Output statevector of `circuitC4Of F` on `g ∈ SU(2)` equals `psiOut g φ`. -/
theorem circuitC4Of_su2_mulVec {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (g : TauCeti.SU2) (φ : Fin 2 → ℂ) :
    circuitC4Of F (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn φ = psiOut g φ := by
  have hIV : circuitC4Of F (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn φ =
      (ctrl24X * ctrl34Y * gateH23) *ᵥ psiIV g φ := by
    rw [circuitC4Of_def, ← stages_to_psiIV hF hF0 g φ]
    simp only [Matrix.mulVec_mulVec, mul_assoc]
  rw [hIV, psiIV_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul, gateH23_mulVec_linComb23]
  obtain ⟨c00, c01, c10, c11⟩ := pauli_conj_diff_terms g
  have hfac :
      (((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ +
          (pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ +
          (pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ +
          (pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) =
        (4 * (su2ScalarPart g : ℂ)) • ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ) := by
    simpa only [← Matrix.add_mulVec, add_mul, smul_mul_assoc, one_mul, Matrix.smul_mulVec] using
      congrArg (fun M ↦ (M * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) c00
  have h01 :
      (((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ -
          (pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ +
          (pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ -
          (pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) =
        (4 * Complex.I * (su2PauliVec g 1 : ℂ)) •
          (pauliY *ᵥ ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ)) := by
    simpa only [← Matrix.add_mulVec, ← Matrix.sub_mulVec, add_mul, sub_mul, smul_mul_assoc,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec] using
      congrArg (fun M ↦ (M * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) c01
  have h10 :
      (((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ +
          (pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ -
          (pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ -
          (pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) =
        (4 * Complex.I * (su2PauliVec g 0 : ℂ)) •
          (pauliX *ᵥ ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ)) := by
    simpa only [← Matrix.add_mulVec, ← Matrix.sub_mulVec, add_mul, sub_mul, smul_mul_assoc,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec] using
      congrArg (fun M ↦ (M * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) c10
  have h11 :
      (((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ -
          (pauliX * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ -
          (pauliY * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliY *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ +
          (pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliZ *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) =
        (4 * Complex.I * (su2PauliVec g 2 : ℂ)) •
          (pauliZ *ᵥ ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ)) := by
    simpa only [← Matrix.add_mulVec, ← Matrix.sub_mulVec, add_mul, sub_mul, smul_mul_assoc,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec] using
      congrArg (fun M ↦ (M * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) *ᵥ φ) c11
  rw [hfac, h01, h10, h11]
  simp only [Matrix.mulVec_smul]
  rw [ctrl34Y_mulVec_linComb23, Matrix.mulVec_smul, ctrl24X_mulVec_linComb23]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mul_assoc, pauliY_mul_self,
    pauliX_mul_self, one_mul, smul_smul]
  have hXYZ :
      pauliX * pauliY * pauliZ * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        Complex.I • (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
    rw [pauliX_mul_pauliY, smul_mul_assoc, pauliZ_mul_self, smul_mul_assoc, one_mul]
  rw [hXYZ, Matrix.smul_mulVec, linComb23_def, smul_add, smul_add, smul_add]
  simp only [kronVec_smul_right, smul_smul]
  have hf1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) * (4 * (su2ScalarPart g : ℂ)) =
      (su2ScalarPart g : ℂ) := by ring
  have hf2 : (1 / 2 : ℂ) * (1 / 2 : ℂ) * (4 * Complex.I * (su2PauliVec g 1 : ℂ)) =
      Complex.I * (su2PauliVec g 1 : ℂ) := by ring
  have hf3 : (1 / 2 : ℂ) * (1 / 2 : ℂ) * (4 * Complex.I * (su2PauliVec g 0 : ℂ)) =
      Complex.I * (su2PauliVec g 0 : ℂ) := by ring
  have hf4 :
      (1 / 2 : ℂ) * (1 / 2 : ℂ) * (4 * Complex.I * (su2PauliVec g 2 : ℂ) * Complex.I) =
        -(su2PauliVec g 2 : ℂ) := by
    calc (1 / 2 : ℂ) * (1 / 2 : ℂ) * (4 * Complex.I * (su2PauliVec g 2 : ℂ) * Complex.I)
        = (Complex.I * Complex.I) * (su2PauliVec g 2 : ℂ) := by ring
      _ = -(su2PauliVec g 2 : ℂ) := by rw [Complex.I_mul_I, neg_one_mul]
  rw [hf1, hf2, hf3, hf4, psiOut_def, chi23_def]
  simp only [kronVec_add_left, kronVec_add_right, kronVec_smul_left, kronVec_smul_right]

/-- Corrected Eq. (7) (`main.tex:301-307, 718-722`) in angle-axis form for
`g = cos(θ/2) I - i sin(θ/2) (n · σ)`. -/
theorem circuitC4Of_su2_angle_mulVec {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (g : TauCeti.SU2) (θ : ℝ) (n : Fin 3 → ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • TauCeti.pauli n)
    (φ : Fin 2 → ℂ) :
    circuitC4Of F (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn φ =
      kronVec (kronVec ket0 ((Real.cos (θ / 2) : ℂ) • ket00 +
        (Complex.I * (Real.sin (θ / 2) : ℂ) * (n 1 : ℂ)) • ket01 +
        (Complex.I * (Real.sin (θ / 2) : ℂ) * (n 0 : ℂ)) • ket10 -
        ((Real.sin (θ / 2) : ℂ) * (n 2 : ℂ)) • ket11))
        ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ) := by
  rw [circuitC4Of_su2_mulVec hF hF0 g φ, psiOut_def, chi23_angle_eq g θ n hg]

end StageVerification

end Papers.arxiv_2403_03761

end

end
