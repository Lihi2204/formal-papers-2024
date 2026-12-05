module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03109.Defs
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Pauli Quantum Computing: Measurement Identities

This module formalizes Section 2.5 and Eq. `\label{hle}` of Section 3.2 of Zhong-Xia Shang,
*"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"* (`arXiv:2412.03109`).

## Main definitions

* `braKet0110`, `swapOp`, `regroupAux`: operators and index regrouping for the two-copy operator
  expectation identity Eq. `\label{expect}` (`main.tex:170-171`).

## Main results

* `trace_pauliXPow`, `trace_pauliXPow_mul`, `trace_pauliXPow_mul_pauliEncode`,
  `trace_conjTranspose_pauliEncode_mul`: trace orthogonality of $Q_\alpha$ and Hilbert-Schmidt
  inner product $\mathrm{Tr}(S^\dagger S_1) = \langle \psi_S | \psi_{S_1} \rangle$
  (`main.tex:168, 478`).
* `trace_swap_expectation`: $\mathrm{Tr}((|01\rangle\langle 10| \otimes \mathrm{SWAP}_n)
  (\rho_S \otimes \rho_{S_1})) = \gamma^2 \eta \langle \psi_S | P | \psi_S \rangle$
  (Eq. `\label{expect}`, `main.tex:170-171`).
* `trace_pauliX_pauliXPow_mul_ndme`, `trace_pauliY_pauliXPow_mul_ndme`,
  `trace_neg_pauliY_pauliXPow_mul_ndme`, `pauliY_measurement_sign_counterexample`: amplitude
  extraction formulas (Eq. `\label{ampp}`, `main.tex:178-179`) and formalization note for the
  $Y$-measurement sign.
* `purification_expect_pauliX`, `purification_expect_neg_pauliY`: purification expectation
  identities for Heisenberg-limit amplitude estimation (Eq. `\label{hle}`, `main.tex:212-213`).
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-- Trace of $Q_\alpha$: $\mathrm{Tr}(Q_\alpha) = 2^n$ if $\alpha = 0$ and $0$ otherwise. -/
theorem trace_pauliXPow {n : ℕ} (α : Fin n → Bool) :
    (pauliXPow α).trace = if α = 0 then (2 ^ n : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pauliXPow_apply]
  have hcond (y : Fin n → Bool) : (y = y + α) ↔ (α = 0) := by
    constructor
    · intro h
      have := congrArg (y + ·) h
      simpa [Cslib.BitString.add_self, Cslib.BitString.add_cancel_left] using this.symm
    · rintro rfl; simp
  simp_rw [hcond]
  by_cases hα : α = 0
  · subst hα
    simp [Fintype.card_bool, Fintype.card_fin]
  · simp [hα]

/-- Orthogonality of $Q_\alpha$: $\mathrm{Tr}(Q_\alpha Q_\beta) = 2^n \delta_{\alpha, \beta}$. -/
theorem trace_pauliXPow_mul {n : ℕ} (α β : Fin n → Bool) :
    (pauliXPow α * pauliXPow β).trace = if α = β then (2 ^ n : ℂ) else 0 := by
  rw [pauliXPow_mul, trace_pauliXPow]
  have hiff : (α + β = 0) ↔ (α = β) := by
    constructor
    · intro h
      have := congrArg (· + β) h
      simpa [Cslib.BitString.add_cancel_right] using this
    · rintro rfl; exact Cslib.BitString.add_self α
  simp [hiff]

/-- Extracting an amplitude from $S(\psi)$: $2^{-n/2}\mathrm{Tr}(Q_\alpha S(\psi)) = \psi_\alpha$
(`main.tex:478`). -/
theorem trace_pauliXPow_mul_pauliEncode {n : ℕ} (α : Fin n → Bool) (ψ : Qubits n) :
    (pauliXPow α * pauliEncode ψ).trace = ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ψ.ofLp α := by
  rw [pauliEncode_eq_sum, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliXPow_mul, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]
  simp only [↓reduceIte]
  have hsq : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) = (2 ^ n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  rw [← hsq]
  calc
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp α * (((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)))
      = ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)) *
          (((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ψ.ofLp α) := by ring
    _ = ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ψ.ofLp α := by
      rw [mul_comm (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ), sqrt_two_pow_mul_inv, one_mul]

/-- Hilbert-Schmidt inner product of Pauli-encoded states equals the state inner product
(`main.tex:168`): $\mathrm{Tr}(S(\psi)^\dagger S(\varphi)) = \langle \psi | \varphi \rangle$. -/
theorem trace_conjTranspose_pauliEncode_mul {n : ℕ} (ψ φ : Qubits n) :
    ((pauliEncode ψ)ᴴ * pauliEncode φ).trace = inner ℂ ψ φ := by
  rw [PiLp.inner_apply, pauliEncode_eq_sum ψ, conjTranspose_smul, conjTranspose_sum,
    Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hterm (α : Fin n → Bool) :
      ((ψ.ofLp α • pauliXPow α)ᴴ * pauliEncode φ).trace =
        ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * (star (ψ.ofLp α) * φ.ofLp α) := by
    rw [conjTranspose_smul, (pauliXPow_isHermitian α).eq, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, trace_pauliXPow_mul_pauliEncode]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ), sqrt_two_pow_mul_inv, one_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [RCLike.inner_apply, Complex.star_def]
  ring

/-- The assistant-qubit operator $|01\rangle\langle 10|$ on two assistant qubits
(Eq. `\label{expect}`, `main.tex:170`). -/
def braKet0110 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.single (false, true) (true, false) 1

/-- The $n$-qubit SWAP operator $\mathrm{SWAP}_n$ exchanging two $n$-qubit registers
(Eq. `\label{expect}`, `main.tex:171`). -/
def swapOp (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Regrouping equivalence between two $(1+n)$-qubit systems `(Bool × Reg) × (Bool × Reg)` and
`(Bool × Bool) × (Reg × Reg)` (assistant qubits grouped first, encoding registers second). -/
def regroupAux (ι : Type*) : (Bool × ι) × (Bool × ι) ≃ (Bool × Bool) × (ι × ι) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Operator expectation measurement identity** (Eq. `\label{expect}`, `main.tex:170-171`):
if $\rho_S$ is a $\gamma$-NDME of $S(\psi)$ and $\rho_{S_1}$ is a $(\gamma\eta)$-NDME of
$S(P\psi)$, then
$\mathrm{Tr}((|01\rangle\langle 10| \otimes \mathrm{SWAP}_n)(\rho_S \otimes \rho_{S_1})) =
\gamma^2 \eta \langle \psi | P | \psi \rangle$. -/
theorem trace_swap_expectation {n : ℕ}
    {ρS ρS1 : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ}
    {ψ : Qubits n} {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {γ η : ℝ}
    (hS : IsNDME ρS (pauliEncode ψ) γ)
    (hS1 : IsNDME ρS1 (pauliEncode (WithLp.toLp 2 (P *ᵥ ψ.ofLp))) (γ * η)) :
    ((braKet0110 ⊗ₖ swapOp n) *
        (ρS ⊗ₖ ρS1).submatrix (regroupAux _).symm (regroupAux _).symm).trace =
      ((γ ^ 2 * η : ℝ) : ℂ) * inner ℂ ψ (WithLp.toLp 2 (P *ᵥ ψ.ofLp)) := by
  have htr :
      ((braKet0110 ⊗ₖ swapOp n) *
          (ρS ⊗ₖ ρS1).submatrix (regroupAux _).symm (regroupAux _).symm).trace =
        (lowerLeftBlock ρS * upperRightBlock ρS1).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, kroneckerMap_apply, braKet0110, Matrix.single, swapOp,
      Matrix.submatrix_apply, regroupAux, Equiv.coe_fn_symm_mk, lowerLeftBlock_apply,
      upperRightBlock_apply, Matrix.of_apply, Prod.mk.injEq]
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_mul, ite_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y (fun u _ hu => by
      rw [Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]]) (by simp)]
    rw [Finset.sum_eq_single x (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    simp
  rw [htr, lowerLeftBlock_of_isNDME hS, hS1.upperRight_eq, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    trace_conjTranspose_pauliEncode_mul]
  push_cast
  ring

/-- **Amplitude real-part measurement identity** (Eq. `\label{ampp}`, `main.tex:178`):
$\mathrm{Tr}((X \otimes Q_\alpha)\,\rho_S) = 2^{n/2+1}\gamma\,\mathrm{Re}[\psi_\alpha]$. -/
theorem trace_pauliX_pauliXPow_mul_ndme {n : ℕ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n} {γ : ℝ}
    (h : IsNDME ρ (pauliEncode ψ) γ) (α : Fin n → Bool) :
    ((pauliX ⊗ₖ pauliXPow α) * ρ).trace =
      ((2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).re : ℝ) : ℂ) := by
  have htr :
      ((pauliX ⊗ₖ pauliXPow α) * ρ).trace =
        (pauliXPow α * upperRightBlock ρ).trace + (pauliXPow α * lowerLeftBlock ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, pauliX_apply, lowerLeftBlock_apply, upperRightBlock_apply,
      Fintype.sum_bool]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_mul]
  have hconj : (pauliXPow α * (pauliEncode ψ)ᴴ).trace =
      star (pauliXPow α * pauliEncode ψ).trace := by
    have h1 : (pauliXPow α * (pauliEncode ψ)ᴴ) = (pauliEncode ψ * pauliXPow α)ᴴ := by
      rw [conjTranspose_mul, (pauliXPow_isHermitian α).eq]
    rw [h1, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rw [htr, lowerLeftBlock_of_isNDME h, h.upperRight_eq, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hconj,
    trace_pauliXPow_mul_pauliEncode, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hadd : (ψ.ofLp α + starRingEnd ℂ (ψ.ofLp α)) = 2 * ((ψ.ofLp α).re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    rfl
  push_cast
  linear_combination (γ : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * hadd

/-- **Amplitude imaginary-part measurement identity** (sharp sign repair of Eq. `\label{ampp}`,
`main.tex:179`): with $Y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$,
$\mathrm{Tr}((Y \otimes Q_\alpha)\,\rho_S) = -2^{n/2+1}\gamma\,\mathrm{Im}[\psi_\alpha]$. -/
theorem trace_pauliY_pauliXPow_mul_ndme {n : ℕ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n} {γ : ℝ}
    (h : IsNDME ρ (pauliEncode ψ) γ) (α : Fin n → Bool) :
    ((pauliY ⊗ₖ pauliXPow α) * ρ).trace =
      -((2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).im : ℝ) : ℂ) := by
  have htr :
      ((pauliY ⊗ₖ pauliXPow α) * ρ).trace =
        Complex.I * (pauliXPow α * upperRightBlock ρ).trace +
          (-Complex.I) * (pauliXPow α * lowerLeftBlock ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, pauliY_apply, lowerLeftBlock_apply, upperRightBlock_apply,
      Fintype.sum_bool]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hconj : (pauliXPow α * (pauliEncode ψ)ᴴ).trace =
      star (pauliXPow α * pauliEncode ψ).trace := by
    have h1 : (pauliXPow α * (pauliEncode ψ)ᴴ) = (pauliEncode ψ * pauliXPow α)ᴴ := by
      rw [conjTranspose_mul, (pauliXPow_isHermitian α).eq]
    rw [h1, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rw [htr, lowerLeftBlock_of_isNDME h, h.upperRight_eq, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hconj,
    trace_pauliXPow_mul_pauliEncode, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsub : ψ.ofLp α - starRingEnd ℂ (ψ.ofLp α) = 2 * ((ψ.ofLp α).im : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
    push_cast
    rfl
  push_cast
  linear_combination
    Complex.I * (γ : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * hsub +
      2 * (γ : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((ψ.ofLp α).im : ℂ) * Complex.I_sq

/-- Measuring $(-Y) \otimes Q_\alpha$ recovers the positive imaginary part
$+2^{n/2+1}\gamma\,\mathrm{Im}[\psi_\alpha]$. -/
theorem trace_neg_pauliY_pauliXPow_mul_ndme {n : ℕ}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {ψ : Qubits n} {γ : ℝ}
    (h : IsNDME ρ (pauliEncode ψ) γ) (α : Fin n → Bool) :
    (((-pauliY) ⊗ₖ pauliXPow α) * ρ).trace =
      ((2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).im : ℝ) : ℂ) := by
  have hneg : ((-pauliY) ⊗ₖ pauliXPow α) = -(pauliY ⊗ₖ pauliXPow α) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp [kroneckerMap_apply]
  rw [hneg, Matrix.neg_mul, Matrix.trace_neg, trace_pauliY_pauliXPow_mul_ndme h, neg_neg]

/-- Formalization note (`main.tex:179, 213`): concrete counterexample to the literal positive sign
$\mathrm{Tr}((Y \otimes Q_\alpha)\rho_S) = +2^{n/2+1}\gamma\,\mathrm{Im}[\psi_\alpha]$ on a
genuine 1-qubit $\frac{1}{2}$-NDME with $n = 1$, $|\psi_S\rangle = i|+\rangle$ (unit vector),
where $\mathrm{Tr}((Y \otimes I)\rho_S) = -1$ whereas $+2^{1/2+1}\gamma\,\mathrm{Im}[\psi_0] =
+1$. -/
theorem pauliY_measurement_sign_counterexample :
    ∃ (ρ : Matrix (Bool × (Fin 1 → Bool)) (Bool × (Fin 1 → Bool)) ℂ)
      (ψ : Qubits 1) (γ : ℝ) (α : Fin 1 → Bool),
      ‖ψ‖ = 1 ∧ IsNDME ρ (pauliEncode ψ) γ ∧
      ((pauliY ⊗ₖ pauliXPow α) * ρ).trace ≠
        ((2 * Real.sqrt (2 ^ 1) * γ * (ψ.ofLp α).im : ℝ) : ℂ) := by
  let vAnc : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 fun b => if b then (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let vFull : EuclideanSpace ℂ (Bool × (Fin 1 → Bool)) :=
    WithLp.toLp 2 fun p => vAnc.ofLp p.1 * (plusState 1).ofLp p.2
  let ψ : Qubits 1 := Complex.I • plusState 1
  have hvAnc : ‖vAnc‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_bool]
    simp only [vAnc, ↓reduceIte, Bool.false_eq_true, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hvFull : ‖vFull‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    have hsum : ∑ b : Bool, ∑ x : Fin 1 → Bool, ‖vAnc.ofLp b * (plusState 1).ofLp x‖ ^ 2 =
        (∑ b : Bool, ‖vAnc.ofLp b‖ ^ 2) * ∑ x : Fin 1 → Bool, ‖(plusState 1).ofLp x‖ ^ 2 := by
      simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show (∑ b : Bool, ∑ x : Fin 1 → Bool, ‖vFull.ofLp (b, x)‖ ^ 2) =
        (∑ b : Bool, ‖vAnc.ofLp b‖ ^ 2) * ∑ x : Fin 1 → Bool, ‖(plusState 1).ofLp x‖ ^ 2
      from hsum, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
      hvAnc, norm_plusState 1]
    norm_num
  have hψ : ‖ψ‖ = 1 := by
    simp [ψ, norm_smul, norm_plusState 1]
  have hndme : IsNDME (pureState vFull) (pauliEncode ψ) (1 / 2) := by
    refine ⟨isDensityMatrix_pureState hvFull, by norm_num, ?_⟩
    ext y z
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hplus_conj : star ((plusState 1).ofLp z) = (plusState 1).ofLp z := by
      simp [plusState_apply, Complex.conj_ofReal]
    simp only [upperRightBlock_apply, pureState_apply, vFull, vAnc, ψ, pauliEncode_smul,
      pauliEncode_plusState, Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte,
      star_mul', star_neg, hplus_conj, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      neg_neg]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (plusState 1).ofLp y *
          ((Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (plusState 1).ofLp z)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (Complex.I * ((plusState 1).ofLp y * (plusState 1).ofLp z)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * (Complex.I * ((plusState 1).ofLp y * (plusState 1).ofLp z)) := by
        rw [h2]; push_cast; rfl
  refine ⟨pureState vFull, ψ, 1 / 2, 0, hψ, hndme, ?_⟩
  rw [trace_pauliY_pauliXPow_mul_ndme hndme 0]
  have him : (ψ.ofLp 0).im = (Real.sqrt 2)⁻¹ := by
    simp only [ψ, PiLp.smul_apply, smul_eq_mul, plusState_apply, pow_one, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
      zero_add]
  rw [him]
  have hval : (2 * Real.sqrt (2 ^ 1) * (1 / 2) * (Real.sqrt 2)⁻¹ : ℝ) = 1 := by
    have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp only [pow_one]
    field_simp [hpos]
  rw [hval]
  norm_num

/-- Expectation of `I_e ⊗ O` on a purification `|P_S⟩` of `ρ_S` equals `Tr(O ρ_S)`. -/
theorem purification_expect_eq_trace {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq E]
    (P : EuclideanSpace ℂ (E × ι)) (ρ : Matrix ι ι ℂ) (hpur : partialTraceLeft (pureState P) = ρ)
    (O : Matrix ι ι ℂ) :
    star P.ofLp ⬝ᵥ (((1 : Matrix E E ℂ) ⊗ₖ O) *ᵥ P.ofLp) = (O * ρ).trace := by
  calc
    star P.ofLp ⬝ᵥ (((1 : Matrix E E ℂ) ⊗ₖ O) *ᵥ P.ofLp)
      = (((1 : Matrix E E ℂ) ⊗ₖ O) * pureState P).trace := by
        have hp : pureState P = Matrix.vecMulVec P.ofLp (star P.ofLp) := by
          ext i j; exact pureState_apply P i j
        rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    _ = (O * partialTraceLeft (pureState P)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply, ite_mul, one_mul, zero_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hstep (e : E) :
            ∑ e' : E, ∑ j : ι,
                (if e = e' then O i j * pureState P (e', j) (e, i) else 0) =
              ∑ j : ι, O i j * pureState P (e, j) (e, i) := by
          rw [Finset.sum_eq_single e (fun e' _ he' => by
            rw [Finset.sum_eq_zero fun j _ => by simp [Ne.symm he']]) (by simp)]
          simp only [↓reduceIte]
        simp_rw [hstep]
        rw [Finset.sum_comm]
    _ = (O * ρ).trace := by rw [hpur]

private theorem posSemidef_add_one_of_invol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hAH : A.IsHermitian) (hA2 : A * A = 1) : (A + 1).PosSemidef := by
  have hpos : (((2⁻¹ : ℂ) • (A + 1))ᴴ * ((2⁻¹ : ℂ) • (A + 1))).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  have h2 : (A + 1) = (2 : ℝ) • (((2⁻¹ : ℂ) • (A + 1))ᴴ * ((2⁻¹ : ℂ) • (A + 1))) := by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hAH.eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.one_mul, hA2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar]
    push_cast
    ring
  rw [h2]
  exact hpos.smul (by norm_num : (0 : ℝ) ≤ 2)

/-- **Purification expectation identity for $X \otimes Q_\alpha + I$** (Eq. `\label{hle}`,
`main.tex:212`): for any purification $|P_S\rangle$ of $\rho_S$,
$\langle P_S | I_e \otimes (X \otimes Q_\alpha + I) | P_S \rangle =
1 + 2^{n/2+1}\gamma\,\mathrm{Re}[\psi_\alpha] \ge 0$. -/
theorem purification_expect_pauliX {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {P : EuclideanSpace ℂ (E × (Bool × (Fin n → Bool)))}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ}
    {ψ : Qubits n} {γ : ℝ}
    (hpur : partialTraceLeft (pureState P) = ρ) (hndme : IsNDME ρ (pauliEncode ψ) γ)
    (α : Fin n → Bool) :
    star P.ofLp ⬝ᵥ
        (((1 : Matrix E E ℂ) ⊗ₖ (pauliX ⊗ₖ pauliXPow α + 1)) *ᵥ P.ofLp) =
      ((1 + 2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).re : ℝ) : ℂ) ∧
    0 ≤ 1 + 2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).re := by
  have heq :
      star P.ofLp ⬝ᵥ (((1 : Matrix E E ℂ) ⊗ₖ (pauliX ⊗ₖ pauliXPow α + 1)) *ᵥ P.ofLp) =
        ((1 + 2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).re : ℝ) : ℂ) := by
    rw [purification_expect_eq_trace P ρ hpur, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add,
      trace_pauliX_pauliXPow_mul_ndme hndme α, hndme.density.trace_eq_one]
    push_cast
    ring
  refine ⟨heq, ?_⟩
  have hAH : (pauliX ⊗ₖ pauliXPow α).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, pauliX_isHermitian.eq, (pauliXPow_isHermitian α).eq]
  have hA2 : (pauliX ⊗ₖ pauliXPow α) * (pauliX ⊗ₖ pauliXPow α) = 1 := by
    rw [← mul_kronecker_mul, pauliX_mul_self, pauliXPow_mul_self, one_kronecker_one]
  have hpsd := posSemidef_add_one_of_invol hAH hA2
  have hkr : ((1 : Matrix E E ℂ) ⊗ₖ (pauliX ⊗ₖ pauliXPow α + 1)).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hpsd
  have hnn : 0 ≤ star P.ofLp ⬝ᵥ
      (((1 : Matrix E E ℂ) ⊗ₖ (pauliX ⊗ₖ pauliXPow α + 1)) *ᵥ P.ofLp) :=
    hkr.dotProduct_mulVec_nonneg P.ofLp
  rw [heq] at hnn
  exact (Complex.nonneg_iff.mp hnn).1

/-- **Purification expectation identity for $(-Y) \otimes Q_\alpha + I$** (sharp sign repair of
Eq. `\label{hle}`, `main.tex:213`):
$\langle P_S | I_e \otimes ((-Y) \otimes Q_\alpha + I) | P_S \rangle =
1 + 2^{n/2+1}\gamma\,\mathrm{Im}[\psi_\alpha] \ge 0$. -/
theorem purification_expect_neg_pauliY {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {P : EuclideanSpace ℂ (E × (Bool × (Fin n → Bool)))}
    {ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ}
    {ψ : Qubits n} {γ : ℝ}
    (hpur : partialTraceLeft (pureState P) = ρ) (hndme : IsNDME ρ (pauliEncode ψ) γ)
    (α : Fin n → Bool) :
    star P.ofLp ⬝ᵥ
        (((1 : Matrix E E ℂ) ⊗ₖ ((-pauliY) ⊗ₖ pauliXPow α + 1)) *ᵥ P.ofLp) =
      ((1 + 2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).im : ℝ) : ℂ) ∧
    0 ≤ 1 + 2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).im := by
  have heq :
      star P.ofLp ⬝ᵥ (((1 : Matrix E E ℂ) ⊗ₖ ((-pauliY) ⊗ₖ pauliXPow α + 1)) *ᵥ P.ofLp) =
        ((1 + 2 * Real.sqrt (2 ^ n) * γ * (ψ.ofLp α).im : ℝ) : ℂ) := by
    rw [purification_expect_eq_trace P ρ hpur, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add,
      trace_neg_pauliY_pauliXPow_mul_ndme hndme α, hndme.density.trace_eq_one]
    push_cast
    ring
  refine ⟨heq, ?_⟩
  have hAH : ((-pauliY) ⊗ₖ pauliXPow α).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_neg, pauliY_isHermitian.eq,
      (pauliXPow_isHermitian α).eq]
  have hA2 : ((-pauliY) ⊗ₖ pauliXPow α) * ((-pauliY) ⊗ₖ pauliXPow α) = 1 := by
    rw [← mul_kronecker_mul, neg_mul_neg, pauliY_mul_self, pauliXPow_mul_self, one_kronecker_one]
  have hpsd := posSemidef_add_one_of_invol hAH hA2
  have hkr : ((1 : Matrix E E ℂ) ⊗ₖ ((-pauliY) ⊗ₖ pauliXPow α + 1)).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hpsd
  have hnn : 0 ≤ star P.ofLp ⬝ᵥ
      (((1 : Matrix E E ℂ) ⊗ₖ ((-pauliY) ⊗ₖ pauliXPow α + 1)) *ᵥ P.ofLp) :=
    hkr.dotProduct_mulVec_nonneg P.ofLp
  rw [heq] at hnn
  exact (Complex.nonneg_iff.mp hnn).1

end Papers.arxiv_2412_03109
