module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapaswini Mohanty, Vikas Srivastava, Sumit
   Kumar Debnath, Debasish Roy, Kouichi Sakurai, Sourav Mukhopadhyay, "An Experimentally
   Validated Feasible Quantum Protocol for Identity-Based Signature with Application to Secure
   Email Communication", arXiv:2403.18247, https://arxiv.org/abs/2403.18247v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai,
Sourav Mukhopadhyay.
Title: "An Experimentally Validated Feasible Quantum Protocol for Identity-Based Signature with
Application to Secure Email Communication"
Source: arXiv:2403.18247 (v1), https://arxiv.org/abs/2403.18247v1
Copyright © 2024 Tapaswini Mohanty et al. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided "AS IS" without warranty of any kind; see Section 5 of the
CC BY 4.0 Legal Code.
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
preprint above.
Non-endorsement notice: Nothing in this adaptation constitutes or implies permission to assert or
imply that the original authors or Licensor are connected with, sponsor, endorse, or grant official
status to this formalization.
-/

public import PaperLib.InformationTheory.Quantum.PauliString
public import PaperLib.LinearAlgebra.QuantumInformation.OneTimePad

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Preliminaries, QIBS Protocol Definitions, and Correctness

This module formalizes Sections 3, 4, and 5 of Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar
Debnath, Debasish Roy, Kouichi Sakurai, and Sourav Mukhopadhyay, *"An Experimentally Validated
Feasible Quantum Protocol for Identity-Based Signature with Application to Secure Email
Communication"* (`arXiv:2403.18247v1`), built on the canonical Hilbert space
`QuantumInformation.QubitSpace m` and the Boykin–Roychowdhury Quantum One-Time Pad in
`PaperLib.LinearAlgebra.QuantumInformation.OneTimePad`:

1. **Section 3.1: Quantum One-Time Pad Key Interfaces and Recalls**:
   - `ValidKeyLength` ($\kappa \ge 2n$), `FlatKey`, `flatKeyEquiv`, `truncateKey`, and direct
     recalls of the Boykin–Roychowdhury QOTP security theorems (`qibs_qotp_security`,
     `qibs_qotp_indistinguishable`).
2. **Section 3.2: Parameterized $U$-Gate**:
   - The three-parameter single-qubit unitary gate $U(\theta, \phi, \lambda)$ (`uGateMat`), its
     unitarity and determinant, the specialized gate $U(\pi/2, \phi, 0)$ (`uGateSpecialMat`), and
     the $m$-qubit tensor power $U(\pi/2, \phi, 0)^{\otimes m}$ (`uGateTensorOp`,
     `uGateTensorInvOp`, `uGateTensorLinearIsometryEquiv`).
3. **Section 4 (`Proposed Quantum Identity-Based Signature`, Figures 1–3)**:
   - Initializing phase keys (`IsValidPhase` for $\phi \in (0, 2\pi)$, `QIBSKeys`), Signing phase
     (`encodeIdentity`, `qibsSignOp`, `qibsSignState`, `QIBSSignature`, `qibsSign`), and
     Verification phase (`verifierEncryptPair`, `skgDecryptPair`, `skgRecoverMessage`,
     `skgEncryptResponse`, `verifierDecryptResponse`, `qibsVerify`).
4. **Section 5 (`Correctness`)**:
   - Step-by-step decryption recovery (`skgDecryptPair_verifierEncryptPair`,
     `skgRecoverMessage_qibsSignState`, `verifierDecryptResponse_skgEncryptResponse`), protocol
     correctness (`qibs_correctness`, `qibsVerify_qibsSign`), and non-vacuity of the standing
     hypotheses (`qibs_standing_hypotheses_nonvacuous`).

## Main declarations

- `Papers.arxiv_2403_18247.ValidKeyLength`, `Papers.arxiv_2403_18247.FlatKey`,
  `Papers.arxiv_2403_18247.flatKeyEquiv`, `Papers.arxiv_2403_18247.truncateKey`:
  QOTP key-length validity and key-format conversions.
- `Papers.arxiv_2403_18247.uGateMat`, `Papers.arxiv_2403_18247.uGateMat_mem_unitaryGroup`,
  `Papers.arxiv_2403_18247.uGateSpecialMat`, `Papers.arxiv_2403_18247.uGateMat_pi_div_two_zero`,
  `Papers.arxiv_2403_18247.uGateTensorOp`, `Papers.arxiv_2403_18247.uGateTensorInvOp`,
  `Papers.arxiv_2403_18247.uGateTensorLinearIsometryEquiv`:
  parameterized $U(\theta, \phi, \lambda)$ gate, specialization $U(\pi/2, \phi, 0)$, and tensor
  power.
- `Papers.arxiv_2403_18247.IsValidPhase`, `Papers.arxiv_2403_18247.QIBSKeys`,
  `Papers.arxiv_2403_18247.QIBSSignature`, `Papers.arxiv_2403_18247.encodeIdentity`,
  `Papers.arxiv_2403_18247.qibsSignOp`, `Papers.arxiv_2403_18247.qibsSignState`,
  `Papers.arxiv_2403_18247.qibsSign`, `Papers.arxiv_2403_18247.qibsVerify`:
  QIBS protocol structures and operators.
- `Papers.arxiv_2403_18247.qibs_correctness`, `Papers.arxiv_2403_18247.qibsVerify_qibsSign`,
  `Papers.arxiv_2403_18247.qibs_standing_hypotheses_nonvacuous`:
  protocol correctness and non-vacuity.

## Source correspondence

- `main.tex` (`arXiv:2403.18247v1`):
  - Section 3.1 (`\label{qotp}`, lines 97–125): `ValidKeyLength`, `FlatKey`, `flatKeyEquiv`,
    `truncateKey`, `qibs_qotp_security`, `qibs_qotp_indistinguishable`.
  - Section 3.2 (`\label{ugate}`, lines 126–134): `uGateMat`, `uGateMat_mem_unitaryGroup`,
    `uGateMat_det`, `uGateSpecialMat`, `uGateMat_pi_div_two_zero`, `uGateTensorOp`,
    `uGateTensorInvOp`, `uGateTensorLinearIsometryEquiv`.
  - Section 4 (lines 135–336, Figures 1–3): `IsValidPhase`, `QIBSKeys`, `QIBSSignature`,
    `encodeIdentity`, `qibsSignOp`, `qibsSignState`, `qibsSign`, `verifierEncryptPair`,
    `skgDecryptPair`, `skgRecoverMessage`, `skgEncryptResponse`, `verifierDecryptResponse`,
    `qibsVerify`.
  - Section 5 (lines 338–341): `skgDecryptPair_verifierEncryptPair`,
    `skgRecoverMessage_qibsSignState`, `verifierDecryptResponse_skgEncryptResponse`,
    `qibs_correctness`, `qibsVerify_qibsSign`.
-/

public section

open scoped BigOperators InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2403_18247

section QOTPKeys

variable {n : ℕ}

/-- Key-generation length condition $\kappa \ge 2n$ for encrypting an $n$-qubit quantum message in
$\mathsf{KeyGen}(n)$ (Section 3.1, lines 104–107). -/
def ValidKeyLength (n κ : ℕ) : Prop :=
  2 * n ≤ κ

/-- Unfolding characterization of `ValidKeyLength`: $2n \le \kappa$. -/
@[simp, grind =]
lemma validKeyLength_iff (n κ : ℕ) : ValidKeyLength n κ ↔ 2 * n ≤ κ := by
  rfl

/-- A flat $2n$-bit string key $K : \mathrm{Fin}(2n) \to \mathrm{Bool}$. -/
abbrev FlatKey (n : ℕ) : Type :=
  Fin (2 * n) → Bool

/-- Canonical bijection between a flat $2n$-bit string key `FlatKey n` and the qubit-indexed key
pair family `QOTPKey n`, associating index $2i$ ($1$-indexed $2i-1$) with the $Z$-bit and index
$2i+1$ ($1$-indexed $2i$) with the $X$-bit of qubit $i$. -/
def flatKeyEquiv (n : ℕ) : FlatKey n ≃ QOTPKey n where
  toFun K i :=
    (K ⟨2 * i.val, by omega⟩, K ⟨2 * i.val + 1, by omega⟩)
  invFun K j :=
    if j.val % 2 = 0 then
      (K ⟨j.val / 2, by omega⟩).1
    else
      (K ⟨j.val / 2, by omega⟩).2
  left_inv K := by
    funext j
    rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
    · simp only [h0, ↓reduceIte]
      apply congrArg K
      ext
      dsimp
      omega
    · have hne : j.val % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      apply congrArg K
      ext
      dsimp
      omega
  right_inv K := by
    funext i
    have h0 : (2 * i.val) % 2 = 0 := by omega
    have hd0 : (2 * i.val) / 2 = i.val := by omega
    have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
    ext <;> simp [h0, hd0, hd1]

/-- Evaluation of `flatKeyEquiv` on qubit $i$ extracts bits $2i$ and $2i+1$. -/
@[simp, grind =]
lemma flatKeyEquiv_apply (K : FlatKey n) (i : Fin n) :
    flatKeyEquiv n K i = (K ⟨2 * i.val, by omega⟩, K ⟨2 * i.val + 1, by omega⟩) := by
  rfl

/-- Extract an $n$-qubit `QOTPKey n` from any QKD key of length $\kappa \ge 2n$
(Section 3.1, line 106; Section 4, lines 147–148). -/
def truncateKey {κ : ℕ} (hκ : ValidKeyLength n κ) (K : Fin κ → Bool) : QOTPKey n :=
  flatKeyEquiv n fun j ↦ K ⟨j.val, lt_of_lt_of_le j.isLt hκ⟩

/-- Evaluation of `truncateKey` at qubit $i$. -/
@[simp, grind =]
lemma truncateKey_apply {κ : ℕ} (hκ : ValidKeyLength n κ) (K : Fin κ → Bool) (i : Fin n) :
    truncateKey hκ K i =
      (K ⟨2 * i.val, by have := i.isLt; rw [validKeyLength_iff] at hκ; omega⟩,
       K ⟨2 * i.val + 1, by have := i.isLt; rw [validKeyLength_iff] at hκ; omega⟩) := by
  rfl

/-- Direct recall of Boykin–Roychowdhury QOTP information-theoretic security (Section 3.1,
lines 100, 124). -/
theorem qibs_qotp_security (ρ : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ((4 : ℂ) ^ n)⁻¹ • (∑ K : QOTPKey n, (qotpEnc K).comp (ρ.comp (qotpDec K))) =
      (((2 : ℂ) ^ n)⁻¹ * LinearMap.trace ℂ (QubitSpace n) ρ) • LinearMap.id :=
  qotp_information_theoretic_security ρ

/-- Direct recall of QOTP density-operator indistinguishability (Section 3.1, lines 100, 124). -/
theorem qibs_qotp_indistinguishable {ρ₁ ρ₂ : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hρ₁ : IsDensityOperator ρ₁) (hρ₂ : IsDensityOperator ρ₂) :
    ((4 : ℂ) ^ n)⁻¹ • (∑ K : QOTPKey n, (qotpEnc K).comp (ρ₁.comp (qotpDec K))) =
      ((4 : ℂ) ^ n)⁻¹ • (∑ K : QOTPKey n, (qotpEnc K).comp (ρ₂.comp (qotpDec K))) :=
  qotp_indistinguishable_of_isDensityOperator hρ₁ hρ₂

end QOTPKeys

section ParameterizedUGate

/-- The parameterized single-qubit quantum gate
$U(\theta, \phi, \lambda) = \begin{pmatrix} \cos(\theta/2) & -e^{i\lambda}\sin(\theta/2) \\
e^{i\phi}\sin(\theta/2) & e^{i(\phi+\lambda)}\cos(\theta/2) \end{pmatrix} \in
\mathrm{Mat}_{2\times 2}(\mathbb{C})$ (Section 3.2, lines 128–130). -/
noncomputable def uGateMat (θ ϕ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => (Real.cos (θ / 2) : ℂ)
    | 0, 1 => -Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ)
    | 1, 0 => Complex.exp (Complex.I * (ϕ : ℂ)) * (Real.sin (θ / 2) : ℂ)
    | 1, 1 => Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ)

/-- The $(0, 0)$ entry of `uGateMat θ ϕ lam` is $\cos(\theta/2)$. -/
@[simp, grind =]
lemma uGateMat_apply_zero_zero (θ ϕ lam : ℝ) :
    uGateMat θ ϕ lam 0 0 = (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- The $(0, 1)$ entry of `uGateMat θ ϕ lam` is $-e^{i\lambda}\sin(\theta/2)$. -/
@[simp, grind =]
lemma uGateMat_apply_zero_one (θ ϕ lam : ℝ) :
    uGateMat θ ϕ lam 0 1 = -Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
  rfl

/-- The $(1, 0)$ entry of `uGateMat θ ϕ lam` is $e^{i\phi}\sin(\theta/2)$. -/
@[simp, grind =]
lemma uGateMat_apply_one_zero (θ ϕ lam : ℝ) :
    uGateMat θ ϕ lam 1 0 = Complex.exp (Complex.I * (ϕ : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
  rfl

/-- The $(1, 1)$ entry of `uGateMat θ ϕ lam` is $e^{i(\phi+\lambda)}\cos(\theta/2)$. -/
@[simp, grind =]
lemma uGateMat_apply_one_one (θ ϕ lam : ℝ) :
    uGateMat θ ϕ lam 1 1 =
      Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ) := by
  rfl

private lemma star_exp_I_mul_ofReal (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) =
      Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma star_exp_I_mul_add_ofReal (x y : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * ((x : ℂ) + (y : ℂ)))) =
      Complex.exp (-Complex.I * ((x : ℂ) + (y : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal]

private lemma exp_neg_I_mul_exp_I (z : ℂ) :
    Complex.exp (-Complex.I * z) * Complex.exp (Complex.I * z) = 1 := by
  rw [← Complex.exp_add]
  have h : -Complex.I * z + Complex.I * z = 0 := by ring
  rw [h, Complex.exp_zero]

private lemma cos_sq_add_sin_sq_complex (x : ℝ) :
    (Real.cos x : ℂ) * (Real.cos x : ℂ) + (Real.sin x : ℂ) * (Real.sin x : ℂ) = 1 := by
  have h : (Real.cos x * Real.cos x + Real.sin x * Real.sin x : ℝ) = 1 := by
    linear_combination Real.cos_sq_add_sin_sq x
  exact_mod_cast h

/-- Left unitarity of $U(\theta, \phi, \lambda)$:
$U(\theta, \phi, \lambda)^\dagger U(\theta, \phi, \lambda) = I_2$. -/
@[simp]
theorem uGateMat_conjTranspose_mul_self (θ ϕ lam : ℝ) :
    (uGateMat θ ϕ lam).conjTranspose * uGateMat θ ϕ lam = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      RCLike.star_def, uGateMat_apply_zero_zero, Complex.conj_ofReal,
      uGateMat_apply_one_zero, map_mul, star_exp_I_mul_ofReal, Matrix.one_apply_eq]
    calc
      (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          Complex.exp (-Complex.I * (ϕ : ℂ)) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (Complex.I * (ϕ : ℂ)) * (Real.sin (θ / 2) : ℂ))
        = (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
            (Complex.exp (-Complex.I * (ϕ : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ))) *
              ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) := by ring
      _ = 1 := by rw [exp_neg_I_mul_exp_I, one_mul, cos_sq_add_sin_sq_complex]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, RCLike.star_def, uGateMat_apply_zero_zero, Complex.conj_ofReal,
      uGateMat_apply_zero_one, uGateMat_apply_one_zero, map_mul, star_exp_I_mul_ofReal,
      uGateMat_apply_one_one]
    rw [Matrix.one_apply_ne (by decide)]
    have hexp :
        Complex.exp (-Complex.I * (ϕ : ℂ)) * Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) =
          Complex.exp (Complex.I * (lam : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      (Real.cos (θ / 2) : ℂ) * (-Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ)) +
          Complex.exp (-Complex.I * (ϕ : ℂ)) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ))
        = (-Complex.exp (Complex.I * (lam : ℂ)) +
            Complex.exp (-Complex.I * (ϕ : ℂ)) *
              Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ)))) *
            ((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) := by ring
      _ = 0 := by rw [hexp, neg_add_cancel, zero_mul]
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, RCLike.star_def, uGateMat_apply_zero_one, map_mul, map_neg,
      star_exp_I_mul_ofReal, Complex.conj_ofReal, uGateMat_apply_zero_zero,
      uGateMat_apply_one_one, star_exp_I_mul_add_ofReal, uGateMat_apply_one_zero]
    rw [Matrix.one_apply_ne (by decide)]
    have hexp :
        Complex.exp (-Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * Complex.exp (Complex.I * (ϕ : ℂ)) =
          Complex.exp (-Complex.I * (lam : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      -Complex.exp (-Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          Complex.exp (-Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ) *
            (Complex.exp (Complex.I * (ϕ : ℂ)) * (Real.sin (θ / 2) : ℂ))
        = (-Complex.exp (-Complex.I * (lam : ℂ)) +
            Complex.exp (-Complex.I * ((ϕ : ℂ) + (lam : ℂ))) *
              Complex.exp (Complex.I * (ϕ : ℂ))) *
            ((Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) := by ring
      _ = 0 := by rw [hexp, neg_add_cancel, zero_mul]
  · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      RCLike.star_def, uGateMat_apply_zero_one, map_mul, map_neg,
      star_exp_I_mul_ofReal, Complex.conj_ofReal, uGateMat_apply_one_one,
      star_exp_I_mul_add_ofReal, Matrix.one_apply_eq]
    calc
      -Complex.exp (-Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ) *
          (-Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ)) +
        Complex.exp (-Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ) *
          (Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ))
        = (Complex.exp (-Complex.I * ((ϕ : ℂ) + (lam : ℂ))) *
            Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ)))) *
            ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) +
          (Complex.exp (-Complex.I * (lam : ℂ)) * Complex.exp (Complex.I * (lam : ℂ))) *
            ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) := by ring
      _ = 1 := by
        rw [exp_neg_I_mul_exp_I, exp_neg_I_mul_exp_I, one_mul, one_mul,
          cos_sq_add_sin_sq_complex]

/-- Right unitarity of $U(\theta, \phi, \lambda)$:
$U(\theta, \phi, \lambda) U(\theta, \phi, \lambda)^\dagger = I_2$. -/
@[simp]
theorem uGateMat_mul_conjTranspose_self (θ ϕ lam : ℝ) :
    uGateMat θ ϕ lam * (uGateMat θ ϕ lam).conjTranspose = 1 :=
  mul_eq_one_comm.mpr (uGateMat_conjTranspose_mul_self θ ϕ lam)

/-- For all real parameters $\theta, \phi, \lambda \in \mathbb{R}$, $U(\theta, \phi, \lambda)$
belongs to $\mathrm{U}(2)$. -/
theorem uGateMat_mem_unitaryGroup (θ ϕ lam : ℝ) :
    uGateMat θ ϕ lam ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    uGateMat_mul_conjTranspose_self]

/-- The determinant of $U(\theta, \phi, \lambda)$ equals $e^{i(\phi+\lambda)}$. -/
theorem uGateMat_det (θ ϕ lam : ℝ) :
    (uGateMat θ ϕ lam).det = Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) := by
  rw [Matrix.det_fin_two]
  simp only [uGateMat_apply_zero_zero, uGateMat_apply_one_one, uGateMat_apply_zero_one,
    uGateMat_apply_one_zero]
  have hexp :
      Complex.exp (Complex.I * (lam : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ)) =
        Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    (Real.cos (θ / 2) : ℂ) *
        (Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) * (Real.cos (θ / 2) : ℂ)) -
      -Complex.exp (Complex.I * (lam : ℂ)) * (Real.sin (θ / 2) : ℂ) *
        (Complex.exp (Complex.I * (ϕ : ℂ)) * (Real.sin (θ / 2) : ℂ))
      = Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) *
          ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) +
        (Complex.exp (Complex.I * (lam : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ))) *
          ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) := by ring
    _ = Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) *
          ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
            (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) := by
      rw [hexp]
      ring
    _ = Complex.exp (Complex.I * ((ϕ : ℂ) + (lam : ℂ))) := by
      rw [cos_sq_add_sin_sq_complex, mul_one]

/-- The specialized single-qubit gate
$U(\pi/2, \phi, 0) = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ e^{i\phi} & e^{i\phi}
\end{pmatrix}$ used in the QIBS protocol (Section 3.2, lines 131–133). -/
noncomputable def uGateSpecialMat (ϕ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 0 => Complex.exp (Complex.I * (ϕ : ℂ))
    | 1, 1 => Complex.exp (Complex.I * (ϕ : ℂ))

/-- The $(0, 0)$ entry of `uGateSpecialMat ϕ` is $1/\sqrt{2}$. -/
@[simp, grind =]
lemma uGateSpecialMat_apply_zero_zero (ϕ : ℝ) :
    uGateSpecialMat ϕ 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [uGateSpecialMat]

/-- The $(0, 1)$ entry of `uGateSpecialMat ϕ` is $-1/\sqrt{2}$. -/
@[simp, grind =]
lemma uGateSpecialMat_apply_zero_one (ϕ : ℝ) :
    uGateSpecialMat ϕ 0 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [uGateSpecialMat]

/-- The $(1, 0)$ entry of `uGateSpecialMat ϕ` is $e^{i\phi}/\sqrt{2}$. -/
@[simp, grind =]
lemma uGateSpecialMat_apply_one_zero (ϕ : ℝ) :
    uGateSpecialMat ϕ 1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (ϕ : ℂ)) := by
  simp [uGateSpecialMat]

/-- The $(1, 1)$ entry of `uGateSpecialMat ϕ` is $e^{i\phi}/\sqrt{2}$. -/
@[simp, grind =]
lemma uGateSpecialMat_apply_one_one (ϕ : ℝ) :
    uGateSpecialMat ϕ 1 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (ϕ : ℂ)) := by
  simp [uGateSpecialMat]

private lemma inv_sqrt_two_eq_sqrt_two_div_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    apply mul_right_cancel₀ h2
    rw [inv_mul_cancel₀ h2, div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num),
      div_self (by norm_num)]
  exact_mod_cast h

/-- **Specialization Identity** (Section 3.2, line 131): setting $\theta = \pi/2$ and
$\lambda = 0$ in $U(\theta, \phi, \lambda)$ gives `uGateSpecialMat ϕ`. -/
theorem uGateMat_pi_div_two_zero (ϕ : ℝ) :
    uGateMat (Real.pi / 2) ϕ 0 = uGateSpecialMat ϕ := by
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hdiv, Real.cos_pi_div_four, Real.sin_pi_div_four,
      inv_sqrt_two_eq_sqrt_two_div_two, mul_comm]

/-- Left unitarity of `uGateSpecialMat ϕ`. -/
@[simp]
theorem uGateSpecialMat_conjTranspose_mul_self (ϕ : ℝ) :
    (uGateSpecialMat ϕ).conjTranspose * uGateSpecialMat ϕ = 1 := by
  rw [← uGateMat_pi_div_two_zero, uGateMat_conjTranspose_mul_self]

/-- Right unitarity of `uGateSpecialMat ϕ`. -/
@[simp]
theorem uGateSpecialMat_mul_conjTranspose_self (ϕ : ℝ) :
    uGateSpecialMat ϕ * (uGateSpecialMat ϕ).conjTranspose = 1 := by
  rw [← uGateMat_pi_div_two_zero, uGateMat_mul_conjTranspose_self]

/-- Every specialized gate `uGateSpecialMat ϕ` belongs to $\mathrm{U}(2)$. -/
theorem uGateSpecialMat_mem_unitaryGroup (ϕ : ℝ) :
    uGateSpecialMat ϕ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [← uGateMat_pi_div_two_zero]
  exact uGateMat_mem_unitaryGroup (Real.pi / 2) ϕ 0

/-- The determinant of `uGateSpecialMat ϕ` equals $e^{i\phi}$. -/
theorem uGateSpecialMat_det (ϕ : ℝ) :
    (uGateSpecialMat ϕ).det = Complex.exp (Complex.I * (ϕ : ℂ)) := by
  rw [← uGateMat_pi_div_two_zero, uGateMat_det]
  simp

/-- At $\phi = \pi$, `uGateSpecialMat Real.pi` is Hermitian
(Section 9.1.3, lines 611–618). -/
@[simp]
theorem uGateSpecialMat_pi_conjTranspose :
    (uGateSpecialMat Real.pi).conjTranspose = uGateSpecialMat Real.pi := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_comm Complex.I, Complex.exp_pi_mul_I]

/-- At $\phi = \pi$, `uGateSpecialMat Real.pi` is an involution. -/
@[simp]
theorem uGateSpecialMat_pi_mul_self :
    uGateSpecialMat Real.pi * uGateSpecialMat Real.pi = 1 := by
  calc
    uGateSpecialMat Real.pi * uGateSpecialMat Real.pi
      = (uGateSpecialMat Real.pi).conjTranspose * uGateSpecialMat Real.pi := by
        rw [uGateSpecialMat_pi_conjTranspose]
    _ = 1 := uGateSpecialMat_conjTranspose_mul_self Real.pi

variable {m : ℕ}

/-- The $m$-qubit tensor power $U(\pi/2, \phi, 0)^{\otimes m}$ acting on `QubitSpace m`
(Section 4, Signing Phase step 1). -/
noncomputable def uGateTensorOp (ϕ : ℝ) : QubitSpace m →ₗ[ℂ] QubitSpace m :=
  qubitKronOp fun _ : Fin m ↦ uGateSpecialMat ϕ

/-- Definitional expansion of `uGateTensorOp`. -/
lemma uGateTensorOp_def (ϕ : ℝ) :
    uGateTensorOp (m := m) ϕ = qubitKronOp fun _ : Fin m ↦ uGateSpecialMat ϕ := by
  rfl

/-- The $m$-qubit inverse / adjoint $(U(\pi/2, \phi, 0)^\dagger)^{\otimes m}$ acting on
`QubitSpace m` (Section 4, Verification Phase step 2). -/
noncomputable def uGateTensorInvOp (ϕ : ℝ) : QubitSpace m →ₗ[ℂ] QubitSpace m :=
  qubitKronOp fun _ : Fin m ↦ (uGateSpecialMat ϕ).conjTranspose

/-- Definitional expansion of `uGateTensorInvOp`. -/
lemma uGateTensorInvOp_def (ϕ : ℝ) :
    uGateTensorInvOp (m := m) ϕ =
      qubitKronOp fun _ : Fin m ↦ (uGateSpecialMat ϕ).conjTranspose := by
  rfl

/-- The Hilbert-space adjoint of `uGateTensorOp ϕ` is `uGateTensorInvOp ϕ`. -/
@[simp]
theorem adjoint_uGateTensorOp (ϕ : ℝ) :
    LinearMap.adjoint (uGateTensorOp (m := m) ϕ) = uGateTensorInvOp ϕ := by
  rw [uGateTensorOp_def, uGateTensorInvOp_def, adjoint_qubitKronOp]

/-- The Hilbert-space adjoint of `uGateTensorInvOp ϕ` is `uGateTensorOp ϕ`. -/
@[simp]
theorem adjoint_uGateTensorInvOp (ϕ : ℝ) :
    LinearMap.adjoint (uGateTensorInvOp (m := m) ϕ) = uGateTensorOp ϕ := by
  rw [← adjoint_uGateTensorOp, LinearMap.adjoint_adjoint]

/-- Left operator inversion: $(U^\dagger)^{\otimes m} \circ U^{\otimes m} = \mathrm{id}$. -/
@[simp]
theorem uGateTensorInvOp_comp_uGateTensorOp (ϕ : ℝ) :
    (uGateTensorInvOp (m := m) ϕ).comp (uGateTensorOp ϕ) = LinearMap.id := by
  rw [uGateTensorInvOp_def, uGateTensorOp_def, qubitKronOp_comp]
  simp

/-- Right operator inversion: $U^{\otimes m} \circ (U^\dagger)^{\otimes m} = \mathrm{id}$. -/
@[simp]
theorem uGateTensorOp_comp_uGateTensorInvOp (ϕ : ℝ) :
    (uGateTensorOp (m := m) ϕ).comp (uGateTensorInvOp ϕ) = LinearMap.id := by
  rw [uGateTensorOp_def, uGateTensorInvOp_def, qubitKronOp_comp]
  simp

/-- Pointwise left inversion of `uGateTensorOp ϕ`. -/
@[simp]
theorem uGateTensorInvOp_uGateTensorOp (ϕ : ℝ) (ψ : QubitSpace m) :
    uGateTensorInvOp ϕ (uGateTensorOp ϕ ψ) = ψ :=
  DFunLike.congr_fun (uGateTensorInvOp_comp_uGateTensorOp ϕ) ψ

/-- Pointwise right inversion of `uGateTensorOp ϕ`. -/
@[simp]
theorem uGateTensorOp_uGateTensorInvOp (ϕ : ℝ) (ψ : QubitSpace m) :
    uGateTensorOp ϕ (uGateTensorInvOp ϕ ψ) = ψ :=
  DFunLike.congr_fun (uGateTensorOp_comp_uGateTensorInvOp ϕ) ψ

/-- `uGateTensorOp ϕ` preserves the $\ell^2$ norm on `QubitSpace m`. -/
@[simp]
theorem norm_uGateTensorOp (ϕ : ℝ) (ψ : QubitSpace m) :
    ‖uGateTensorOp ϕ ψ‖ = ‖ψ‖ :=
  norm_qubitKronOp_of_mem_unitaryGroup (fun _ ↦ uGateSpecialMat_mem_unitaryGroup ϕ) ψ

/-- `uGateTensorInvOp ϕ` preserves the $\ell^2$ norm on `QubitSpace m`. -/
@[simp]
theorem norm_uGateTensorInvOp (ϕ : ℝ) (ψ : QubitSpace m) :
    ‖uGateTensorInvOp ϕ ψ‖ = ‖ψ‖ := by
  have h := norm_uGateTensorOp ϕ (uGateTensorInvOp ϕ ψ)
  rw [uGateTensorOp_uGateTensorInvOp] at h
  exact h.symm

/-- `uGateTensorOp ϕ ψ` is normalized if and only if $\psi$ is normalized. -/
lemma isNormalizedState_uGateTensorOp_iff (ϕ : ℝ) (ψ : QubitSpace m) :
    IsNormalizedState (uGateTensorOp ϕ ψ) ↔ IsNormalizedState ψ := by
  simp [isNormalizedState_iff]

/-- `uGateTensorInvOp ϕ ψ` is normalized if and only if $\psi$ is normalized. -/
lemma isNormalizedState_uGateTensorInvOp_iff (ϕ : ℝ) (ψ : QubitSpace m) :
    IsNormalizedState (uGateTensorInvOp ϕ ψ) ↔ IsNormalizedState ψ := by
  simp [isNormalizedState_iff]

/-- $U(\pi/2, \phi, 0)^{\otimes m}$ bundled as a $\mathbb{C}$-linear isometric equivalence. -/
noncomputable def uGateTensorLinearIsometryEquiv (ϕ : ℝ) :
    QubitSpace m ≃ₗᵢ[ℂ] QubitSpace m where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (uGateTensorOp ϕ) (uGateTensorInvOp ϕ)
      (uGateTensorOp_comp_uGateTensorInvOp ϕ) (uGateTensorInvOp_comp_uGateTensorOp ϕ)
  norm_map' := norm_uGateTensorOp ϕ

/-- Applying `uGateTensorLinearIsometryEquiv ϕ` evaluates `uGateTensorOp ϕ`. -/
@[simp, grind =]
lemma uGateTensorLinearIsometryEquiv_apply (ϕ : ℝ) (ψ : QubitSpace m) :
    uGateTensorLinearIsometryEquiv ϕ ψ = uGateTensorOp ϕ ψ := by
  rfl

/-- Applying `(uGateTensorLinearIsometryEquiv ϕ).symm` evaluates `uGateTensorInvOp ϕ`. -/
@[simp, grind =]
lemma uGateTensorLinearIsometryEquiv_symm_apply (ϕ : ℝ) (ψ : QubitSpace m) :
    (uGateTensorLinearIsometryEquiv ϕ).symm ψ = uGateTensorInvOp ϕ ψ := by
  rfl

/-- At $\phi = \pi$, `uGateTensorInvOp Real.pi = uGateTensorOp Real.pi`. -/
@[simp]
theorem uGateTensorInvOp_pi :
    uGateTensorInvOp (m := m) Real.pi = uGateTensorOp Real.pi := by
  rw [uGateTensorInvOp_def, uGateTensorOp_def]
  simp

end ParameterizedUGate

section ProtocolAndCorrectness

variable {m : ℕ}

/-- Validity condition $\phi \in (0, 2\pi)$ for the secret phase parameter shared between the
signer and SKG in Step 3 of the Initializing Phase (Section 4, line 149). -/
def IsValidPhase (ϕ : ℝ) : Prop :=
  0 < ϕ ∧ ϕ < 2 * Real.pi

/-- Unfolding characterization of `IsValidPhase`: $0 < \phi < 2\pi$. -/
@[simp, grind =]
lemma isValidPhase_iff (ϕ : ℝ) : IsValidPhase ϕ ↔ 0 < ϕ ∧ ϕ < 2 * Real.pi := by
  rfl

/-- Concrete witness: $\phi = \pi$ (used in Sections 8 and 9) satisfies $\phi \in (0, 2\pi)$. -/
theorem isValidPhase_pi : IsValidPhase Real.pi := by
  rw [isValidPhase_iff]
  exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩

/-- Concrete witness: $\phi = \pi/2$ satisfies $\phi \in (0, 2\pi)$. -/
theorem isValidPhase_pi_div_two : IsValidPhase (Real.pi / 2) := by
  rw [isValidPhase_iff]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Concrete witness: $\phi = 3\pi/2$ satisfies $\phi \in (0, 2\pi)$. -/
theorem isValidPhase_three_pi_div_two : IsValidPhase (3 * Real.pi / 2) := by
  rw [isValidPhase_iff]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Initializing Phase key assignment (Section 4, lines 143–152, Figure 1 `\label{initia}`):
- `idBits`: the $m$-bit identity $ID_i = (id_i^1, \dots, id_i^m) \in \{0, 1\}^m$ of signer
  $\mathrm{Alice}_i$,
- `signerKey`: the $2m$-bit secret key $T_i$ shared between SKG and $\mathrm{Alice}_i$ via QKD,
- `verifierKey`: the $2m$-bit secret key $T_u$ shared between Bob and SKG via QKD,
- `ϕ`: the secret angle $\phi \in (0, 2\pi)$ shared between $\mathrm{Alice}_i$ and SKG. -/
@[ext]
structure QIBSKeys (m : ℕ) where
  /-- The $m$-bit identity $ID_i \in \{0, 1\}^m$ of the signer $\mathrm{Alice}_i$. -/
  idBits : Fin m → Bool
  /-- The shared QOTP secret key $T_i$ between SKG and $\mathrm{Alice}_i$. -/
  signerKey : QOTPKey m
  /-- The shared QOTP secret key $T_u$ between verifier Bob and SKG. -/
  verifierKey : QOTPKey m
  /-- The shared secret phase parameter $\phi$ between $\mathrm{Alice}_i$ and SKG. -/
  ϕ : ℝ

/-- Step 3 of the Signing Phase (Section 4, line 212): encoding the signer's identity bitstring
$ID_i = (id_i^1, \dots, id_i^m)$ into $|ID_i\rangle = \bigotimes_{j=1}^m |id_i^j\rangle$. -/
noncomputable def encodeIdentity (idBits : Fin m → Bool) : QubitSpace m :=
  ket idBits

/-- Definitional expansion of `encodeIdentity`. -/
lemma encodeIdentity_def (idBits : Fin m → Bool) :
    encodeIdentity idBits = ket idBits := by
  rfl

/-- Every encoded identity state $|ID_i\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_encodeIdentity (idBits : Fin m → Bool) :
    IsNormalizedState (encodeIdentity idBits) :=
  isNormalizedState_ket idBits

/-- The identity encoding map $ID_i \mapsto |ID_i\rangle$ is injective. -/
theorem encodeIdentity_injective : Function.Injective (encodeIdentity (m := m)) :=
  ket_injective

/-- Linear operator $E_{T_i} \circ U(\pi/2, \phi, 0)^{\otimes m}$ mapping a quantum message
$|P\rangle$ to its signature state $|S\rangle$ (Section 4, lines 208–210). -/
noncomputable def qibsSignOp (T_i : QOTPKey m) (ϕ : ℝ) : QubitSpace m →ₗ[ℂ] QubitSpace m :=
  (qotpEnc T_i).comp (uGateTensorOp ϕ)

/-- Definitional expansion of `qibsSignOp`. -/
lemma qibsSignOp_def (T_i : QOTPKey m) (ϕ : ℝ) :
    qibsSignOp T_i ϕ = (qotpEnc T_i).comp (uGateTensorOp ϕ) := by
  rfl

/-- Kronecker-product representation of `qibsSignOp T_i ϕ`. -/
theorem qibsSignOp_eq_qubitKronOp (T_i : QOTPKey m) (ϕ : ℝ) :
    qibsSignOp T_i ϕ =
      qubitKronOp (fun r ↦ qotpSingleMat (T_i r).1 (T_i r).2 * uGateSpecialMat ϕ) := by
  rw [qibsSignOp_def, qotpEnc_eq_qubitKronOp, uGateTensorOp_def, qubitKronOp_comp]

/-- Steps 1 and 2 of the Signing Phase (Section 4, lines 208–210, Figure 2 `\label{sign}`):
$|S\rangle = E_{T_i}(U(\pi/2, \phi, 0)^{\otimes m}|P\rangle)$. -/
noncomputable def qibsSignState (T_i : QOTPKey m) (ϕ : ℝ) (P : QubitSpace m) : QubitSpace m :=
  qibsSignOp T_i ϕ P

/-- Definitional expansion of `qibsSignState`. -/
lemma qibsSignState_def (T_i : QOTPKey m) (ϕ : ℝ) (P : QubitSpace m) :
    qibsSignState T_i ϕ P = qotpEnc T_i (uGateTensorOp ϕ P) := by
  rfl

/-- Evaluation of `qibsSignOp T_i ϕ` on $P$ equals `qibsSignState T_i ϕ P`. -/
@[simp, grind =]
lemma qibsSignOp_apply (T_i : QOTPKey m) (ϕ : ℝ) (P : QubitSpace m) :
    qibsSignOp T_i ϕ P = qibsSignState T_i ϕ P := by
  rfl

/-- `qibsSignState T_i ϕ` agrees with the multi-qubit Kronecker product of
$X^{T_{i,2r}} Z^{T_{i,2r-1}} U(\pi/2, \phi, 0)$. -/
theorem qibsSignState_eq_qubitKronOp (T_i : QOTPKey m) (ϕ : ℝ) (P : QubitSpace m) :
    qibsSignState T_i ϕ P =
      qubitKronOp (fun r ↦ qotpSingleMat (T_i r).1 (T_i r).2 * uGateSpecialMat ϕ) P := by
  rw [← qibsSignOp_apply, qibsSignOp_eq_qubitKronOp]

/-- The signature state $|S\rangle$ preserves the $\ell^2$ norm of $|P\rangle$. -/
@[simp]
theorem norm_qibsSignState (T_i : QOTPKey m) (ϕ : ℝ) (P : QubitSpace m) :
    ‖qibsSignState T_i ϕ P‖ = ‖P‖ := by
  rw [qibsSignState_def, norm_qotpEnc, norm_uGateTensorOp]

/-- The signature state $|S\rangle$ is normalized if and only if $|P\rangle$ is normalized. -/
lemma isNormalizedState_qibsSignState_iff (T_i : QOTPKey m) (ϕ : ℝ) (P : QubitSpace m) :
    IsNormalizedState (qibsSignState T_i ϕ P) ↔ IsNormalizedState P := by
  simp [isNormalizedState_iff]

/-- The message-signature triple $(|P\rangle, |S\rangle, |ID_i\rangle)$ output by the signer
$\mathrm{Alice}_i$ at the end of the Signing Phase (Section 4, line 215,
Figure 2 `\label{sign}`). -/
@[ext]
structure QIBSSignature (m : ℕ) where
  /-- The $m$-qubit quantum message state $|P\rangle$. -/
  message : QubitSpace m
  /-- The $m$-qubit quantum signature state $|S\rangle$. -/
  signature : QubitSpace m
  /-- The $m$-qubit quantum identity state $|ID_i\rangle$. -/
  identityState : QubitSpace m

/-- Full Signing Phase operator outputting $(|P\rangle, |S\rangle, |ID_i\rangle)$ for message
$|P\rangle$ under `keys` (Section 4, lines 202–215). -/
noncomputable def qibsSign (keys : QIBSKeys m) (P : QubitSpace m) : QIBSSignature m where
  message := P
  signature := qibsSignState keys.signerKey keys.ϕ P
  identityState := encodeIdentity keys.idBits

/-- The message component of `qibsSign keys P` is $P$. -/
@[simp, grind =]
lemma qibsSign_message (keys : QIBSKeys m) (P : QubitSpace m) :
    (qibsSign keys P).message = P := by
  rfl

/-- The signature component of `qibsSign keys P` is
`qibsSignState keys.signerKey keys.ϕ P`. -/
@[simp, grind =]
lemma qibsSign_signature (keys : QIBSKeys m) (P : QubitSpace m) :
    (qibsSign keys P).signature = qibsSignState keys.signerKey keys.ϕ P := by
  rfl

/-- The identity component of `qibsSign keys P` is `encodeIdentity keys.idBits`. -/
@[simp, grind =]
lemma qibsSign_identityState (keys : QIBSKeys m) (P : QubitSpace m) :
    (qibsSign keys P).identityState = encodeIdentity keys.idBits := by
  rfl

/-- Verification Phase, Step 1 (Section 4, line 275, Figure 3 `\label{veri}`):
Bob encrypts $(|S\rangle, |ID_i\rangle)$ with secret key $T_u$. -/
def verifierEncryptPair (T_u : QOTPKey m) (S ID : QubitSpace m) :
    QubitSpace m × QubitSpace m :=
  (qotpEnc T_u S, qotpEnc T_u ID)

/-- Definitional expansion of `verifierEncryptPair`. -/
lemma verifierEncryptPair_def (T_u : QOTPKey m) (S ID : QubitSpace m) :
    verifierEncryptPair T_u S ID = (qotpEnc T_u S, qotpEnc T_u ID) := by
  rfl

/-- Verification Phase, Step 2a (Section 4, line 278, Figure 3 `\label{veri}`):
SKG decrypts $E_{T_u}(|S\rangle, |ID_i\rangle)$ with secret key $T_u$. -/
def skgDecryptPair (T_u : QOTPKey m) (encPair : QubitSpace m × QubitSpace m) :
    QubitSpace m × QubitSpace m :=
  (qotpDec T_u encPair.1, qotpDec T_u encPair.2)

/-- Definitional expansion of `skgDecryptPair`. -/
lemma skgDecryptPair_def (T_u : QOTPKey m) (encPair : QubitSpace m × QubitSpace m) :
    skgDecryptPair T_u encPair = (qotpDec T_u encPair.1, qotpDec T_u encPair.2) := by
  rfl

/-- SKG's decryption with $T_u$ recovers $(|S\rangle, |ID_i\rangle)$ (Section 5, line 340). -/
@[simp]
theorem skgDecryptPair_verifierEncryptPair (T_u : QOTPKey m) (S ID : QubitSpace m) :
    skgDecryptPair T_u (verifierEncryptPair T_u S ID) = (S, ID) := by
  simp [skgDecryptPair_def, verifierEncryptPair_def]

/-- Verification Phase, Step 2b (Section 4, line 278, Figure 3 `\label{veri}`):
SKG retrieves $|P\rangle$ via $D_{T_i}$ followed by $(U(\pi/2, \phi, 0)^\dagger)^{\otimes m}$. -/
noncomputable def skgRecoverMessage (T_i : QOTPKey m) (ϕ : ℝ) (S : QubitSpace m) :
    QubitSpace m :=
  uGateTensorInvOp ϕ (qotpDec T_i S)

/-- Definitional expansion of `skgRecoverMessage`. -/
lemma skgRecoverMessage_def (T_i : QOTPKey m) (ϕ : ℝ) (S : QubitSpace m) :
    skgRecoverMessage T_i ϕ S = uGateTensorInvOp ϕ (qotpDec T_i S) := by
  rfl

/-- `skgRecoverMessage T_i ϕ` agrees with the multi-qubit Kronecker product of
$U(\pi/2, \phi, 0)^\dagger Z^{T_{i,2r-1}} X^{T_{i,2r}}$. -/
theorem skgRecoverMessage_eq_qubitKronOp (T_i : QOTPKey m) (ϕ : ℝ) (S : QubitSpace m) :
    skgRecoverMessage T_i ϕ S =
      qubitKronOp (fun r ↦
        (uGateSpecialMat ϕ).conjTranspose * qotpSingleDecMat (T_i r).1 (T_i r).2) S := by
  rw [skgRecoverMessage_def, uGateTensorInvOp_def, qotpDec_eq_qubitKronOp,
    qubitKronOp_qubitKronOp]

/-- SKG's message recovery operator inverts `qibsSignState` (Section 5, line 340). -/
@[simp]
theorem skgRecoverMessage_qibsSignState (T_i : QOTPKey m) (ϕ : ℝ) (P : QubitSpace m) :
    skgRecoverMessage T_i ϕ (qibsSignState T_i ϕ P) = P := by
  rw [skgRecoverMessage_def, qibsSignState_def, qotpDec_qotpEnc, uGateTensorInvOp_uGateTensorOp]

/-- `qibsSignState` inverts `skgRecoverMessage`. -/
@[simp]
theorem qibsSignState_skgRecoverMessage (T_i : QOTPKey m) (ϕ : ℝ) (S : QubitSpace m) :
    qibsSignState T_i ϕ (skgRecoverMessage T_i ϕ S) = S := by
  rw [qibsSignState_def, skgRecoverMessage_def, uGateTensorOp_uGateTensorInvOp, qotpEnc_qotpDec]

/-- `skgRecoverMessage` preserves the $\ell^2$ norm. -/
@[simp]
theorem norm_skgRecoverMessage (T_i : QOTPKey m) (ϕ : ℝ) (S : QubitSpace m) :
    ‖skgRecoverMessage T_i ϕ S‖ = ‖S‖ := by
  rw [skgRecoverMessage_def, norm_uGateTensorInvOp, norm_qotpDec]

/-- Verification Phase, Step 2c (Section 4, line 278, Figure 3 `\label{veri}`):
SKG encrypts the recovered message state using $T_u$ and sends $|R\rangle = E_{T_u}(|P\rangle)$
to Bob. -/
noncomputable def skgEncryptResponse (T_u T_i : QOTPKey m) (ϕ : ℝ)
    (encPair : QubitSpace m × QubitSpace m) : QubitSpace m :=
  qotpEnc T_u (skgRecoverMessage T_i ϕ (skgDecryptPair T_u encPair).1)

/-- Definitional expansion of `skgEncryptResponse`. -/
lemma skgEncryptResponse_def (T_u T_i : QOTPKey m) (ϕ : ℝ)
    (encPair : QubitSpace m × QubitSpace m) :
    skgEncryptResponse T_u T_i ϕ encPair =
      qotpEnc T_u (skgRecoverMessage T_i ϕ (skgDecryptPair T_u encPair).1) := by
  rfl

/-- Evaluation of `skgEncryptResponse` on Bob's encrypted transmission. -/
@[simp]
theorem skgEncryptResponse_verifierEncryptPair (T_u T_i : QOTPKey m) (ϕ : ℝ)
    (S ID : QubitSpace m) :
    skgEncryptResponse T_u T_i ϕ (verifierEncryptPair T_u S ID) =
      qotpEnc T_u (skgRecoverMessage T_i ϕ S) := by
  rw [skgEncryptResponse_def, skgDecryptPair_verifierEncryptPair]

/-- Verification Phase, Step 3 (Section 4, line 281, Figure 3 `\label{veri}`):
Bob decrypts $|R\rangle$ using $T_u$ to obtain $D_{T_u}(|R\rangle)$. -/
def verifierDecryptResponse (T_u : QOTPKey m) (R : QubitSpace m) : QubitSpace m :=
  qotpDec T_u R

/-- Definitional expansion of `verifierDecryptResponse`. -/
lemma verifierDecryptResponse_def (T_u : QOTPKey m) (R : QubitSpace m) :
    verifierDecryptResponse T_u R = qotpDec T_u R := by
  rfl

/-- Decrypting $E_{T_u}(|P\rangle)$ with $T_u$ recovers $|P\rangle$. -/
@[simp]
theorem verifierDecryptResponse_qotpEnc (T_u : QOTPKey m) (P : QubitSpace m) :
    verifierDecryptResponse T_u (qotpEnc T_u P) = P :=
  qotpDec_qotpEnc T_u P

/-- Bob's decrypted state $D_{T_u}(|R\rangle)$ equals `skgRecoverMessage T_i ϕ S`
(Section 5, line 340). -/
theorem verifierDecryptResponse_skgEncryptResponse (T_u T_i : QOTPKey m) (ϕ : ℝ)
    (S ID : QubitSpace m) :
    verifierDecryptResponse T_u
        (skgEncryptResponse T_u T_i ϕ (verifierEncryptPair T_u S ID)) =
      skgRecoverMessage T_i ϕ S := by
  rw [skgEncryptResponse_verifierEncryptPair, verifierDecryptResponse_qotpEnc]

/-- Full QIBS verification predicate (Section 4, lines 271–283): Bob and SKG accept
`sig = (|P⟩, |S⟩, |ID⟩)` under `keys` when SKG's decrypted identity matches $|ID_i\rangle$ and
Bob's decrypted response $D_{T_u}(|R\rangle)$ equals $|P\rangle$. -/
def qibsVerify (keys : QIBSKeys m) (sig : QIBSSignature m) : Prop :=
  (skgDecryptPair keys.verifierKey
      (verifierEncryptPair keys.verifierKey sig.signature sig.identityState)).2 =
    encodeIdentity keys.idBits ∧
  verifierDecryptResponse keys.verifierKey
      (skgEncryptResponse keys.verifierKey keys.signerKey keys.ϕ
        (verifierEncryptPair keys.verifierKey sig.signature sig.identityState)) =
    sig.message

/-- Simplified characterization of `qibsVerify`. -/
@[simp, grind =]
theorem qibsVerify_iff (keys : QIBSKeys m) (sig : QIBSSignature m) :
    qibsVerify keys sig ↔
      sig.identityState = encodeIdentity keys.idBits ∧
        skgRecoverMessage keys.signerKey keys.ϕ sig.signature = sig.message := by
  simp [qibsVerify]

/-- **Protocol Correctness Theorem** (Section 5, lines 338–341): for any `keys` and any $m$-qubit
quantum message $|P\rangle \in \mathrm{QubitSpace}(m)$, signing followed by verification recovers
$D_{T_u}(|R\rangle) = |P\rangle$. -/
theorem qibs_correctness (keys : QIBSKeys m) (P : QubitSpace m) :
    verifierDecryptResponse keys.verifierKey
        (skgEncryptResponse keys.verifierKey keys.signerKey keys.ϕ
          (verifierEncryptPair keys.verifierKey (qibsSign keys P).signature
            (qibsSign keys P).identityState)) = P := by
  simp

/-- Every honestly signed triple `qibsSign keys P` is accepted by `qibsVerify`
(Section 5, lines 338–341). -/
theorem qibsVerify_qibsSign (keys : QIBSKeys m) (P : QubitSpace m) :
    qibsVerify keys (qibsSign keys P) := by
  simp

/-- **Standing-Hypothesis Non-Vacuity Witness**: there exist nontrivial $3$-qubit keys satisfying
`IsValidPhase keys.ϕ`, `keys.signerKey ≠ keys.verifierKey`, a normalized product quantum message
$|P\rangle$, and valid verification `qibsVerify keys (qibsSign keys P)`. -/
theorem qibs_standing_hypotheses_nonvacuous :
    ∃ (keys : QIBSKeys 3) (P : QubitSpace 3),
      IsValidPhase keys.ϕ ∧
      keys.signerKey ≠ keys.verifierKey ∧
      IsNormalizedState P ∧
      qibsVerify keys (qibsSign keys P) := by
  refine ⟨⟨![false, true, true],
           ![(false, true), (false, true), (true, false)],
           ![(true, false), (false, true), (false, true)],
           Real.pi / 4⟩,
          ket ![false, true, false],
          ?_, ?_, isNormalizedState_ket _, qibsVerify_qibsSign _ _⟩
  · rw [isValidPhase_iff]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0

end ProtocolAndCorrectness

end Papers.arxiv_2403_18247

end
