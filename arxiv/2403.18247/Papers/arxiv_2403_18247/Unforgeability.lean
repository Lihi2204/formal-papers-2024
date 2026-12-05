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

public import Papers.arxiv_2403_18247.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 6, Theorem 1: Undeniability and Unforgeability

This module formalizes Section 6, Theorem 1 (lines 344–364) of Tapaswini Mohanty, Vikas Srivastava,
Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai, and Sourav Mukhopadhyay, *"An Experimentally
Validated Feasible Quantum Protocol for Identity-Based Signature with Application to Secure Email
Communication"* (`arXiv:2403.18247v1`), proved under standard Lean axioms on
`QuantumInformation.QubitSpace m`:

1. **Undeniability** (`qibs_undeniability_iff`, `qibs_undeniability_unique_signature`):
   a candidate signature state $|S\rangle$ with identity $|ID_i\rangle$ passes verification if and
   only if $|S\rangle = E_{T_i}(U(\pi/2, \phi, 0)^{\otimes m}|P\rangle)$.
2. **Phase-Shift Identity and Concrete Counterexamples** to the literal deterministic claim in
   lines 352–356 (all with valid phases $\phi \in (0, 2\pi)$):
   - `unforgeability_phase_shift_counterexample` ($\phi = \pi/2, \phi' = 3\pi/2$, $Z$-bit flip),
   - `unforgeability_same_phase_xBit_counterexample` ($\phi = \pi$, $X$-bit flip),
   - `unforgeability_same_phase_xzBit_counterexample` ($m = 2$, $\phi = \pi/2$, $XZ$-bit flip),
   - `unforgeability_same_key_minus_state_counterexample` ($T_j = T_i$, $|-\rangle^{\otimes m}$).
3. **Operator-Level Unforgeability Classification** (`singleSignMat_eq_smul_iff`,
   `qibsSignOp_ne_smul_of_not_phaseShift`, `qibs_unforgeability_exists_msg_rejected`):
   classifies equality of signing operators up to arbitrary nonzero global phase.
4. **Sharp Computational-Basis Unforgeability** (`qibs_unforgeability_ket_of_key_eq_phase_ne`,
   `qibs_unforgeability_ket_of_zBit_ne`, `qibs_unforgeability_ket_of_xBit_ne`,
   `qibs_unforgeability_ket_of_key_ne`).
5. **Boykin–Roychowdhury Information-Theoretic Unforgeability**
   (`sum_norm_sq_inner_skgRecoverMessage_eq`, `qibs_expected_forgery_fidelity_eq_inv_two_pow`,
   `qibs_exact_forgery_prob_le_inv_two_pow`): expected verification fidelity $2^{-m}$ and exact
   forgery probability bound $\le 2^{-m}$.

## Source correspondence

- `main.tex` (`arXiv:2403.18247v1`), Section 6, Theorem 1
  (lines 344–364).
-/

public section

open scoped BigOperators InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2403_18247

variable {m : ℕ}

section Helpers

@[simp] private lemma finTwoEquiv_symm_false : finTwoEquiv.symm false = 0 := rfl
@[simp] private lemma finTwoEquiv_symm_true : finTwoEquiv.symm true = 1 := rfl
@[simp] private lemma pauliZMatC_zero_zero : pauliZMatC 0 0 = 1 := by simp [pauliZMatC_def]
@[simp] private lemma pauliZMatC_zero_one : pauliZMatC 0 1 = 0 := by simp [pauliZMatC_def]
@[simp] private lemma pauliZMatC_one_zero : pauliZMatC 1 0 = 0 := by simp [pauliZMatC_def]
@[simp] private lemma pauliXMatC_zero_zero : pauliXMatC 0 0 = 0 := by simp [pauliXMatC_def]
@[simp] private lemma pauliXMatC_zero_one : pauliXMatC 0 1 = 1 := by simp [pauliXMatC_def]
@[simp] private lemma pauliXMatC_one_zero : pauliXMatC 1 0 = 1 := by simp [pauliXMatC_def]
@[simp] private lemma pauliXMatC_one_one : pauliXMatC 1 1 = 0 := by simp [pauliXMatC_def]

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private lemma inv_sqrt_two_complex_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

private lemma star_exp_I_mul (ϕ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (ϕ : ℂ))) =
      Complex.exp (-(Complex.I * (ϕ : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma exp_neg_I_mul_mul_exp_I_mul (ϕ : ℝ) :
    Complex.exp (-(Complex.I * (ϕ : ℂ))) * Complex.exp (Complex.I * (ϕ : ℂ)) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma inv_sqrt_two_mul_self_mul_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = 1 := by
  rw [inv_sqrt_two_mul_inv_sqrt_two]; norm_num

private lemma exp_I_mul_re (ϕ : ℝ) : (Complex.exp (Complex.I * (ϕ : ℂ))).re = Real.cos ϕ := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma exp_I_mul_im (ϕ : ℝ) : (Complex.exp (Complex.I * (ϕ : ℂ))).im = Real.sin ϕ := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

private lemma exp_neg_I_mul_re (ϕ : ℝ) :
    (Complex.exp (-(Complex.I * (ϕ : ℂ)))).re = Real.cos ϕ := by
  have h : -(Complex.I * (ϕ : ℂ)) = ((-ϕ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma exp_neg_I_mul_im (ϕ : ℝ) :
    (Complex.exp (-(Complex.I * (ϕ : ℂ)))).im = -Real.sin ϕ := by
  have h : -(Complex.I * (ϕ : ℂ)) = ((-ϕ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

private lemma exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
  rw [mul_comm, Complex.exp_pi_div_two_mul_I]

end Helpers

section Undeniability

/-- **Theorem 1, Part A — Undeniability** (Section 6, lines 344–348, 357–360):
for any `keys` and message $|P\rangle$, a candidate signature state $|S\rangle$ with identity
$|ID_i\rangle$ passes verification if and only if
$|S\rangle = E_{T_i}(U(\pi/2, \phi, 0)^{\otimes m}|P\rangle)$. -/
theorem qibs_undeniability_iff (keys : QIBSKeys m) (P S : QubitSpace m) :
    qibsVerify keys ⟨P, S, encodeIdentity keys.idBits⟩ ↔
      S = qibsSignState keys.signerKey keys.ϕ P := by
  rw [qibsVerify_iff]
  simp only [true_and]
  constructor
  · intro h
    rw [← h, qibsSignState_skgRecoverMessage]
  · rintro rfl
    exact skgRecoverMessage_qibsSignState keys.signerKey keys.ϕ P

/-- **Uniqueness of Valid Signature Triple (Undeniability)**: any message-signature triple `sig`
that passes `qibsVerify keys` equals the honest signature triple `qibsSign keys sig.message`. -/
theorem qibs_undeniability_unique_signature (keys : QIBSKeys m) (sig : QIBSSignature m)
    (hV : qibsVerify keys sig) :
    sig = qibsSign keys sig.message := by
  rw [qibsVerify_iff] at hV
  ext <;> simp [← hV.2, hV.1]

end Undeniability

section PhaseShiftAndCounterexamples

/-- **Phase-Shift Pauli-$Z$ Absorption Identity**: left-multiplying $U(\pi/2, \phi + \pi, 0)$ by
$Z_{\mathbb{C}} = \mathrm{diag}(1, -1)$ yields $U(\pi/2, \phi, 0)$ for every $\phi \in \mathbb{R}$,
because $e^{i(\phi+\pi)} = -e^{i\phi}$ negates the bottom row. -/
theorem pauliZMatC_mul_uGateSpecialMat_add_pi (ϕ : ℝ) :
    pauliZMatC * uGateSpecialMat (ϕ + Real.pi) = uGateSpecialMat ϕ := by
  have hexp :
      Complex.exp (Complex.I * ((ϕ : ℂ) + (Real.pi : ℂ))) =
        -Complex.exp (Complex.I * (ϕ : ℂ)) := by
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
      mul_neg_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hexp]

/-- Flipping the $Z$-bit $a \mapsto !a$ of a single-qubit QOTP key while shifting
$\phi \mapsto \phi + \pi$ leaves $X^b Z^a U(\pi/2, \phi, 0)$ invariant. -/
theorem qotpSingleMat_not_zBit_mul_uGateSpecialMat_add_pi (zBit xBit : Bool) (ϕ : ℝ) :
    qotpSingleMat (!zBit) xBit * uGateSpecialMat (ϕ + Real.pi) =
      qotpSingleMat zBit xBit * uGateSpecialMat ϕ := by
  cases zBit
  · simp only [Bool.not_false, qotpSingleMat_def, ↓reduceIte, Bool.false_eq_true, mul_one,
      mul_assoc, pauliZMatC_mul_uGateSpecialMat_add_pi]
  · simp only [Bool.not_true, qotpSingleMat_def, ↓reduceIte, Bool.false_eq_true, mul_one]
    calc
      (if xBit = true then pauliXMatC else 1) * uGateSpecialMat (ϕ + Real.pi)
        = (if xBit = true then pauliXMatC else 1) * (pauliZMatC * pauliZMatC) *
            uGateSpecialMat (ϕ + Real.pi) := by rw [pauliZMatC_mul_self, mul_one]
      _ = (if xBit = true then pauliXMatC else 1) * pauliZMatC *
            (pauliZMatC * uGateSpecialMat (ϕ + Real.pi)) := by simp only [mul_assoc]
      _ = (if xBit = true then pauliXMatC else 1) * pauliZMatC * uGateSpecialMat ϕ := by
          rw [pauliZMatC_mul_uGateSpecialMat_add_pi]

/-- Flipping the $Z$-encryption bit on every qubit of an $m$-qubit QOTP key $T$. -/
def flipZBitsKey (T : QOTPKey m) : QOTPKey m :=
  fun r ↦ (!(T r).1, (T r).2)

/-- Evaluation of `flipZBitsKey T` at qubit $r$. -/
@[simp, grind =]
lemma flipZBitsKey_apply (T : QOTPKey m) (r : Fin m) :
    flipZBitsKey T r = (!(T r).1, (T r).2) := by
  rfl

/-- For $m \ge 1$, `flipZBitsKey T` is strictly distinct from $T$. -/
lemma flipZBitsKey_ne_self [NeZero m] (T : QOTPKey m) : flipZBitsKey T ≠ T := by
  intro h
  have h0 := congrArg Prod.fst (congrFun h 0)
  rw [flipZBitsKey_apply] at h0
  cases h1 : (T 0).1 <;> rw [h1] at h0 <;> contradiction

/-- **Counterexample 1 — Phase-Shift Forgery** (Section 6, Theorem 1, lines 352–356):
for $\phi = \pi/2, \phi' = 3\pi/2 \in (0, 2\pi)$ and $T_j = \mathrm{flipZBitsKey}(T_i) \ne T_i$
($m \ge 1$), every message $|P\rangle$ yields $|S'\rangle = |S\rangle$ and recovers $|P\rangle$. -/
theorem unforgeability_phase_shift_counterexample [NeZero m] (T_i : QOTPKey m)
    (P : QubitSpace m) :
    let ϕ := Real.pi / 2
    let ϕ' := 3 * Real.pi / 2
    let T_j := flipZBitsKey T_i
    IsValidPhase ϕ ∧ IsValidPhase ϕ' ∧ ϕ' ≠ ϕ ∧ T_j ≠ T_i ∧
      qibsSignState T_j ϕ' P = qibsSignState T_i ϕ P ∧
      skgRecoverMessage T_i ϕ (qibsSignState T_j ϕ' P) = P := by
  dsimp
  have hphi_add : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hsign :
      qibsSignState (flipZBitsKey T_i) (3 * Real.pi / 2) P =
        qibsSignState T_i (Real.pi / 2) P := by
    rw [qibsSignState_eq_qubitKronOp, qibsSignState_eq_qubitKronOp, hphi_add]
    congr 2
    funext r
    exact qotpSingleMat_not_zBit_mul_uGateSpecialMat_add_pi (T_i r).1 (T_i r).2 (Real.pi / 2)
  exact ⟨isValidPhase_pi_div_two, isValidPhase_three_pi_div_two, by linarith [Real.pi_pos],
    flipZBitsKey_ne_self T_i, hsign, by rw [hsign, skgRecoverMessage_qibsSignState]⟩

private lemma singleRecoverMat_pi_xBit_flip_apply (a b y : Bool) :
    ((uGateSpecialMat Real.pi).conjTranspose * qotpSingleDecMat a b *
      (qotpSingleMat a (!b) * uGateSpecialMat Real.pi))
      (finTwoEquiv.symm y) (finTwoEquiv.symm (!a)) =
      if y = !a then 1 else 0 := by
  cases a <;> cases b <;> cases y <;>
    simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
      exp_I_mul_pi, inv_sqrt_two_mul_inv_sqrt_two] <;>
    norm_num

/-- **Counterexample 2 — Same-Phase $X$-Bit Flip at $\phi = \pi$** (Section 6, Theorem 1,
lines 352–356): at $\phi = \pi \in (0, 2\pi)$ and any key $T_i$ ($m \ge 1$), flipping all $X$-bits
to $T_j(r) = ((T_i r).1, !(T_i r).2) \ne T_i$ fixes the normalized computational basis state
$|P\rangle = \bigotimes_r |!(T_i r).1\rangle$. -/
theorem unforgeability_same_phase_xBit_counterexample [NeZero m] (T_i : QOTPKey m) :
    let T_j : QOTPKey m := fun r ↦ ((T_i r).1, !(T_i r).2)
    let P : QubitSpace m := ket (fun r : Fin m ↦ !(T_i r).1)
    IsValidPhase Real.pi ∧ T_j ≠ T_i ∧ IsNormalizedState P ∧
      skgRecoverMessage T_i Real.pi (qibsSignState T_j Real.pi P) = P := by
  dsimp
  refine ⟨isValidPhase_pi, ?_, isNormalizedState_ket _, ?_⟩
  · intro h
    have h0 := congrArg Prod.snd (congrFun h 0)
    cases h1 : (T_i 0).2 <;> rw [h1] at h0 <;> contradiction
  · rw [skgRecoverMessage_eq_qubitKronOp, qibsSignState_eq_qubitKronOp, qubitKronOp_qubitKronOp]
    ext x
    rw [qubitKronOp_ket_apply, ket_apply]
    simp_rw [singleRecoverMat_pi_xBit_flip_apply]
    by_cases hx : x = fun r ↦ !(T_i r).1
    · subst hx; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      have ⟨r, hr⟩ : ∃ r : Fin m, x r ≠ !(T_i r).1 := Function.ne_iff.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right_iff.mpr fun h ↦ (hr h).elim)

private lemma singleRecoverMat_pi_div_two_xz_apply (y c : Bool) :
    ((uGateSpecialMat (Real.pi / 2)).conjTranspose * qotpSingleDecMat false false *
      (qotpSingleMat true true * uGateSpecialMat (Real.pi / 2)))
      (finTwoEquiv.symm y) (finTwoEquiv.symm c) =
      if y = c then (if c then Complex.I else -Complex.I) else 0 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, inv_sqrt_two_mul_inv_sqrt_two]
  cases y <;> cases c <;>
    simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
      exp_I_mul_pi_div_two]
  · linear_combination (norm := ring) (-2 * Complex.I) * hsq
  · ring
  · ring
  · linear_combination (norm := ring) (2 * Complex.I) * hsq

/-- **Counterexample 3 — Same-Phase $XZ$-Bit Flip at $\phi = \pi/2$** (Section 6, Theorem 1,
lines 352–356): on $m = 2$ qubits at $\phi = \pi/2 \in (0, 2\pi)$, flipping both bits on both
qubits yields single-qubit recovery matrix $-i Z$, whose eigenvalues $-i$ and $+i$ multiply to $+1$
on $|P\rangle = |01\rangle$. -/
theorem unforgeability_same_phase_xzBit_counterexample :
    let T_i : QOTPKey 2 := fun _ ↦ (false, false)
    let T_j : QOTPKey 2 := fun _ ↦ (true, true)
    let P : QubitSpace 2 := ket ![false, true]
    IsValidPhase (Real.pi / 2) ∧ T_j ≠ T_i ∧ IsNormalizedState P ∧
      skgRecoverMessage T_i (Real.pi / 2) (qibsSignState T_j (Real.pi / 2) P) = P := by
  dsimp
  refine ⟨isValidPhase_pi_div_two, fun h ↦ by simpa using congrFun h 0, isNormalizedState_ket _, ?_⟩
  rw [skgRecoverMessage_eq_qubitKronOp, qibsSignState_eq_qubitKronOp, qubitKronOp_qubitKronOp]
  ext x
  rw [qubitKronOp_ket_apply, ket_apply, Fin.prod_univ_two]
  simp only [singleRecoverMat_pi_div_two_xz_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte]
  by_cases hx : x = ![false, true]
  · subst hx; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    have hne : x 0 ≠ false ∨ x 1 ≠ true := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma uGateSpecialMat_mulVec_minus (ϕ : ℝ) :
    (uGateSpecialMat ϕ).mulVec
      ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹] = ![1, 0] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (norm := ring) inv_sqrt_two_mul_self_mul_two
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Counterexample 4 — Same-Key Phase-Invariant Minus State** (Section 6, Theorem 1,
lines 352–356): for any key $T_i$ and any phases $\phi, \phi' \in \mathbb{R}$, the normalized
product state $|P\rangle = |-\rangle^{\otimes m}$ satisfies
$U(\pi/2, \phi, 0)|-\rangle = |0\rangle$ independently of $\phi$, so $|S'\rangle = |S\rangle$ and
SKG recovers $|P\rangle$. -/
theorem unforgeability_same_key_minus_state_counterexample (T_i : QOTPKey m) (ϕ ϕ' : ℝ) :
    let P : QubitSpace m :=
      productState (fun _ : Fin m ↦
        ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹])
    IsNormalizedState P ∧
      qibsSignState T_i ϕ' P = qibsSignState T_i ϕ P ∧
      skgRecoverMessage T_i ϕ (qibsSignState T_i ϕ' P) = P := by
  dsimp
  have hnorm :
      IsNormalizedState
        (productState (fun _ : Fin m ↦
          ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹])) := by
    refine isNormalizedState_productState fun _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, sq_sqrt_two]
    norm_num
  have hsign :
      qibsSignState T_i ϕ'
        (productState (fun _ : Fin m ↦
          ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹])) =
      qibsSignState T_i ϕ
        (productState (fun _ : Fin m ↦
          ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹])) := by
    rw [qibsSignState_def, qibsSignState_def, uGateTensorOp_def, uGateTensorOp_def,
      qubitKronOp_productState, qubitKronOp_productState]
    simp_rw [uGateSpecialMat_mulVec_minus]
  exact ⟨hnorm, hsign, by rw [hsign, skgRecoverMessage_qibsSignState]⟩

/-- Concrete valid-phase witness for `unforgeability_same_key_minus_state_counterexample` at
$\phi = \pi/2$ and $\phi' = \pi$ in $(0, 2\pi)$. -/
theorem unforgeability_same_key_minus_state_valid_counterexample (T_i : QOTPKey m) :
    let ϕ := Real.pi / 2
    let ϕ' := Real.pi
    let P : QubitSpace m :=
      productState (fun _ : Fin m ↦
        ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹])
    IsValidPhase ϕ ∧ IsValidPhase ϕ' ∧ ϕ' ≠ ϕ ∧ IsNormalizedState P ∧
      qibsSignState T_i ϕ' P = qibsSignState T_i ϕ P ∧
      skgRecoverMessage T_i ϕ (qibsSignState T_i ϕ' P) = P := by
  dsimp
  obtain ⟨hnorm, hsign, hrec⟩ :=
    unforgeability_same_key_minus_state_counterexample T_i (Real.pi / 2) Real.pi
  exact ⟨isValidPhase_pi_div_two, isValidPhase_pi, by linarith [Real.pi_pos], hnorm, hsign, hrec⟩

end PhaseShiftAndCounterexamples

section OperatorClassification

/-- For every valid phase $\phi \in (0, 2\pi)$, $e^{i\phi} \ne 1$. -/
theorem exp_I_mul_ne_one_of_isValidPhase {ϕ : ℝ} (hϕ : IsValidPhase ϕ) :
    Complex.exp (Complex.I * (ϕ : ℂ)) ≠ 1 := by
  rw [isValidPhase_iff] at hϕ
  rcases hϕ with ⟨hpos, hlt⟩
  intro h
  rcases lt_trichotomy ϕ Real.pi with h1 | rfl | h2
  · have hsin : 0 < Real.sin ϕ := Real.sin_pos_of_pos_of_lt_pi hpos h1
    have him := congrArg Complex.im h
    rw [exp_I_mul_im, Complex.one_im] at him
    linarith
  · rw [mul_comm, Complex.exp_pi_mul_I] at h
    norm_num at h
  · have hsin : 0 < Real.sin (ϕ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hsin
    have him := congrArg Complex.im h
    rw [exp_I_mul_im, Complex.one_im] at him
    linarith

/-- For every valid phase $\phi \in (0, 2\pi)$ with $\phi \ne \pi$, $\sin\phi \ne 0$. -/
theorem sin_ne_zero_of_isValidPhase_of_ne_pi {ϕ : ℝ} (hϕ : IsValidPhase ϕ) (hne : ϕ ≠ Real.pi) :
    Real.sin ϕ ≠ 0 := by
  rw [isValidPhase_iff] at hϕ
  rcases hϕ with ⟨hpos, hlt⟩
  rcases lt_trichotomy ϕ Real.pi with h1 | rfl | h2
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos h1)
  · exact (hne rfl).elim
  · have hsin : 0 < Real.sin (ϕ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hsin
    linarith

/-- For every valid phase $\phi \in (0, 2\pi)$ with $\phi \ne \pi$, $e^{i\phi} \ne -1$. -/
theorem exp_I_mul_ne_neg_one_of_isValidPhase {ϕ : ℝ} (hϕ : IsValidPhase ϕ) (hne : ϕ ≠ Real.pi) :
    Complex.exp (Complex.I * (ϕ : ℂ)) ≠ -1 := by
  intro h
  have him := congrArg Complex.im h
  rw [exp_I_mul_im, Complex.neg_im, Complex.one_im, neg_zero] at him
  exact sin_ne_zero_of_isValidPhase_of_ne_pi hϕ hne him

/-- For any two distinct valid phases $\phi, \phi' \in (0, 2\pi)$ with $\phi' \ne \phi$,
$e^{i\phi'} \ne e^{i\phi}$. -/
theorem exp_I_mul_ne_of_isValidPhase_of_ne {ϕ ϕ' : ℝ} (hϕ : IsValidPhase ϕ)
    (hϕ' : IsValidPhase ϕ') (hne : ϕ' ≠ ϕ) :
    Complex.exp (Complex.I * (ϕ' : ℂ)) ≠ Complex.exp (Complex.I * (ϕ : ℂ)) := by
  wlog hlt : ϕ < ϕ' generalizing ϕ ϕ'
  · exact (this hϕ' hϕ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)).symm
  rw [isValidPhase_iff] at hϕ hϕ'
  intro h
  have hdiff : IsValidPhase (ϕ' - ϕ) := by
    rw [isValidPhase_iff]; exact ⟨by linarith, by linarith⟩
  have hmul :
      Complex.exp (Complex.I * ((ϕ' - ϕ : ℝ) : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ)) =
        1 * Complex.exp (Complex.I * (ϕ : ℂ)) := by
    rw [one_mul, ← Complex.exp_add]
    push_cast
    rw [← h]
    congr 1
    ring
  exact exp_I_mul_ne_one_of_isValidPhase hdiff (mul_right_cancel₀ (Complex.exp_ne_zero _) hmul)

private lemma exp_I_mul_add_pi (ϕ : ℝ) :
    Complex.exp (Complex.I * ((ϕ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * (ϕ : ℂ)) := by
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg_one]

private lemma exp_I_mul_eq_neg_exp_I_mul_iff {ϕ ϕ' : ℝ} (hϕ : IsValidPhase ϕ)
    (hϕ' : IsValidPhase ϕ') :
    Complex.exp (Complex.I * (ϕ' : ℂ)) = -Complex.exp (Complex.I * (ϕ : ℂ)) ↔
      ϕ' = ϕ + Real.pi ∨ ϕ = ϕ' + Real.pi := by
  constructor
  · intro h
    have hϕv := (isValidPhase_iff ϕ).mp hϕ
    have hϕ'v := (isValidPhase_iff ϕ').mp hϕ'
    rcases lt_trichotomy ϕ Real.pi with hlt | rfl | hgt
    · left
      have hvalid : IsValidPhase (ϕ + Real.pi) :=
        (isValidPhase_iff _).mpr ⟨by linarith, by linarith⟩
      exact by_contra fun hne ↦
        exp_I_mul_ne_of_isValidPhase_of_ne hvalid hϕ' hne (by rw [exp_I_mul_add_pi, h])
    · rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, neg_neg] at h
      exact (exp_I_mul_ne_one_of_isValidPhase hϕ' h).elim
    · right
      have hvalid : IsValidPhase (ϕ - Real.pi) :=
        (isValidPhase_iff _).mpr ⟨by linarith, by linarith⟩
      have hsub : ϕ' = ϕ - Real.pi := by_contra fun hne ↦
        exp_I_mul_ne_of_isValidPhase_of_ne hvalid hϕ' hne (by
          have := exp_I_mul_add_pi (ϕ - Real.pi)
          rw [sub_add_cancel] at this
          rw [h, this, neg_neg])
      linarith
  · rintro (rfl | rfl)
    · exact exp_I_mul_add_pi ϕ
    · rw [exp_I_mul_add_pi, neg_neg]

private lemma singleSignMat_false_entries (a : Bool) (ϕ : ℝ) :
    let M := qotpSingleMat a false * uGateSpecialMat ϕ
    M 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    M 0 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    M 1 0 = (bitSpin a : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (ϕ : ℂ))) ∧
    M 1 1 = (bitSpin a : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (ϕ : ℂ))) := by
  cases a <;> simp [qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma singleSignMat_true_entries (a : Bool) (ϕ : ℝ) :
    let M := qotpSingleMat a true * uGateSpecialMat ϕ
    M 0 0 = (bitSpin a : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (ϕ : ℂ))) ∧
    M 0 1 = (bitSpin a : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (ϕ : ℂ))) ∧
    M 1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    M 1 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma singleSignMat_apply_zero_zero_ne_zero (a b : Bool) (ϕ : ℝ) :
    (qotpSingleMat a b * uGateSpecialMat ϕ) 0 0 ≠ 0 := by
  cases a <;> cases b <;>
    simp [qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_ne_zero]

/-- **Single-Qubit Signing Operator Classification up to Global Phase**:
for valid phases $\phi, \phi' \in (0, 2\pi)$ and QOTP key bits $(a, b), (a', b')$, the
single-qubit signing matrices $X^{b'} Z^{a'} U(\pi/2, \phi', 0)$ and
$X^b Z^a U(\pi/2, \phi, 0)$ agree up to a nonzero scalar $c$ if and only if $b' = b$ and either
$(a' = a \wedge \phi' = \phi)$ or $(a' = !a \wedge (\phi' = \phi + \pi \vee \phi = \phi' + \pi))$.
-/
theorem singleSignMat_eq_smul_iff {ϕ ϕ' : ℝ} (hϕ : IsValidPhase ϕ) (hϕ' : IsValidPhase ϕ')
    (a b a' b' : Bool) :
    (∃ c : ℂ, c ≠ 0 ∧
      qotpSingleMat a' b' * uGateSpecialMat ϕ' =
        c • (qotpSingleMat a b * uGateSpecialMat ϕ)) ↔
      (b' = b ∧ ((a' = a ∧ ϕ' = ϕ) ∨
        (a' = !a ∧ (ϕ' = ϕ + Real.pi ∨ ϕ = ϕ' + Real.pi)))) := by
  constructor
  · rintro ⟨c, hc, hEq⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hEq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hEq
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hEq
    simp only [Matrix.smul_apply, smul_eq_mul] at h00 h01 h10
    have hinv := inv_sqrt_two_complex_ne_zero
    have hexp := Complex.exp_ne_zero (Complex.I * (ϕ : ℂ))
    have hexp' := Complex.exp_ne_zero (Complex.I * (ϕ' : ℂ))
    have hspin : ∀ x : Bool, (bitSpin x : ℂ) ≠ 0 :=
      fun x ↦ Complex.ofReal_ne_zero.mpr (bitSpin_ne_zero x)
    have hphase :
        (bitSpin a' : ℂ) * Complex.exp (Complex.I * (ϕ' : ℂ)) =
          (bitSpin a : ℂ) * Complex.exp (Complex.I * (ϕ : ℂ)) →
        (a' = a ∧ ϕ' = ϕ) ∨ (a' = !a ∧ (ϕ' = ϕ + Real.pi ∨ ϕ = ϕ' + Real.pi)) := by
      intro h
      cases a <;> cases a' <;>
        simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
          one_mul, neg_mul] at h
      · exact Or.inl ⟨rfl, by_contra fun hne ↦ exp_I_mul_ne_of_isValidPhase_of_ne hϕ hϕ' hne h⟩
      · exact Or.inr ⟨rfl, (exp_I_mul_eq_neg_exp_I_mul_iff hϕ hϕ').mp (by linear_combination -h)⟩
      · exact Or.inr ⟨rfl, (exp_I_mul_eq_neg_exp_I_mul_iff hϕ hϕ').mp h⟩
      · exact Or.inl ⟨rfl, by_contra fun hne ↦
          exp_I_mul_ne_of_isValidPhase_of_ne hϕ hϕ' hne (by linear_combination -h)⟩
    cases b <;> cases b'
    · obtain ⟨e00, _, e10, _⟩ := singleSignMat_false_entries a ϕ
      obtain ⟨e00', _, e10', _⟩ := singleSignMat_false_entries a' ϕ'
      rw [e00', e00] at h00; rw [e10', e10] at h10
      have hc1 : c = 1 := mul_right_cancel₀ hinv (by rw [one_mul, ← h00])
      subst hc1
      exact ⟨rfl, hphase (mul_left_cancel₀ hinv (by linear_combination h10))⟩
    · exfalso
      obtain ⟨e00, e01, _, _⟩ := singleSignMat_false_entries a ϕ
      obtain ⟨e00', e01', _, _⟩ := singleSignMat_true_entries a' ϕ'
      rw [e00', e00] at h00; rw [e01', e01] at h01
      have h0 : (2 : ℂ) * ((bitSpin a' : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (ϕ' : ℂ)))) = 0 := by linear_combination h00 + h01
      exact mul_ne_zero (by norm_num) (mul_ne_zero (hspin a') (mul_ne_zero hinv hexp')) h0
    · exfalso
      obtain ⟨e00, e01, _, _⟩ := singleSignMat_true_entries a ϕ
      obtain ⟨e00', e01', _, _⟩ := singleSignMat_false_entries a' ϕ'
      rw [e00', e00] at h00; rw [e01', e01] at h01
      have h0 : c * ((2 : ℂ) * ((bitSpin a : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (ϕ : ℂ))))) = 0 := by linear_combination -(h00 + h01)
      exact mul_ne_zero hc (mul_ne_zero (by norm_num)
        (mul_ne_zero (hspin a) (mul_ne_zero hinv hexp))) h0
    · obtain ⟨e00, _, e10, _⟩ := singleSignMat_true_entries a ϕ
      obtain ⟨e00', _, e10', _⟩ := singleSignMat_true_entries a' ϕ'
      rw [e10', e10] at h10; rw [e00', e00] at h00
      have hc1 : c = 1 := mul_right_cancel₀ hinv (by rw [one_mul, ← h10])
      subst hc1
      exact ⟨rfl, hphase (mul_left_cancel₀ hinv (by linear_combination h00))⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
    · exact ⟨1, one_ne_zero, by simp⟩
    · exact ⟨1, one_ne_zero, by rw [one_smul, qotpSingleMat_not_zBit_mul_uGateSpecialMat_add_pi]⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul, ← qotpSingleMat_not_zBit_mul_uGateSpecialMat_add_pi (!a) b' ϕ', Bool.not_not]

/-- **Multi-Qubit Signing Operator Unforgeability up to Global Phase** (Section 6, Theorem 1):
for $m \ge 1$ and valid phases $\phi, \phi' \in (0, 2\pi)$, unless $(T_j, \phi') = (T_i, \phi)$
or $(T_j, \phi') = (\mathrm{flipZBitsKey}(T_i), \phi \pm \pi)$, `qibsSignOp T_j ϕ'` is not a
complex scalar multiple of `qibsSignOp T_i ϕ`. -/
theorem qibsSignOp_ne_smul_of_not_phaseShift [NeZero m] {T_i T_j : QOTPKey m} {ϕ ϕ' : ℝ}
    (hϕ : IsValidPhase ϕ) (hϕ' : IsValidPhase ϕ')
    (hne : ¬(T_j = T_i ∧ ϕ' = ϕ))
    (hshift : ¬(T_j = flipZBitsKey T_i ∧ (ϕ' = ϕ + Real.pi ∨ ϕ = ϕ' + Real.pi)))
    (c : ℂ) :
    qibsSignOp T_j ϕ' ≠ c • qibsSignOp T_i ϕ := by
  intro hEq
  have hc : c ≠ 0 := by
    rintro rfl
    have hv := DFunLike.congr_fun hEq (ket (fun _ : Fin m ↦ false))
    simp only [qibsSignOp_apply, LinearMap.zero_apply, zero_smul] at hv
    have hnorm := congrArg norm hv
    rw [norm_qibsSignState, norm_ket, norm_zero] at hnorm
    norm_num at hnorm
  let A : Fin m → Matrix (Fin 2) (Fin 2) ℂ :=
    fun r ↦ qotpSingleMat (T_i r).1 (T_i r).2 * uGateSpecialMat ϕ
  let B : Fin m → Matrix (Fin 2) (Fin 2) ℂ :=
    fun r ↦ qotpSingleMat (T_j r).1 (T_j r).2 * uGateSpecialMat ϕ'
  have hkron : qubitKronOp B = c • qubitKronOp A := by
    simpa [A, B, qibsSignOp_eq_qubitKronOp] using hEq
  have hfactor : ∀ r : Fin m, ∃ cr : ℂ, cr ≠ 0 ∧ B r = cr • A r := by
    intro r
    let PA : ℂ := ∏ i ∈ Finset.univ.erase r, A i 0 0
    let PB : ℂ := ∏ i ∈ Finset.univ.erase r, B i 0 0
    have hPA : PA ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ singleSignMat_apply_zero_zero_ne_zero _ _ _
    have hPB : PB ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ singleSignMat_apply_zero_zero_ne_zero _ _ _
    refine ⟨c * PA * PB⁻¹, mul_ne_zero (mul_ne_zero hc hPA) (inv_ne_zero hPB), ?_⟩
    ext u v
    let x : Fin m → Bool := Function.update (fun _ ↦ false) r (finTwoEquiv u)
    let y : Fin m → Bool := Function.update (fun _ ↦ false) r (finTwoEquiv v)
    have hxy := congrArg (fun ψ : QubitSpace m ↦ ψ.ofLp x) (DFunLike.congr_fun hkron (ket y))
    rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, qubitKronOp_ket_apply,
      qubitKronOp_ket_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)] at hxy
    have hx_r : x r = finTwoEquiv u := by simp [x]
    have hy_r : y r = finTwoEquiv v := by simp [y]
    have hprod : ∀ M : Fin m → Matrix (Fin 2) (Fin 2) ℂ,
        (∏ i ∈ Finset.univ.erase r, M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) =
          ∏ i ∈ Finset.univ.erase r, M i 0 0 := fun M ↦
      Finset.prod_congr rfl fun i hi ↦ by simp [x, y, Finset.ne_of_mem_erase hi]
    rw [hx_r, hy_r, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hprod B, hprod A] at hxy
    rw [Matrix.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hPB
    calc
      B r u v * PB = c * (A r u v * PA) := hxy
      _ = c * PA * (PB⁻¹ * PB) * A r u v := by rw [inv_mul_cancel₀ hPB]; ring
      _ = c * PA * PB⁻¹ * A r u v * PB := by ring
  have hclass : ∀ r : Fin m,
      (T_j r).2 = (T_i r).2 ∧
        (((T_j r).1 = (T_i r).1 ∧ ϕ' = ϕ) ∨
          ((T_j r).1 = !(T_i r).1 ∧ (ϕ' = ϕ + Real.pi ∨ ϕ = ϕ' + Real.pi))) := fun r ↦
    (singleSignMat_eq_smul_iff hϕ hϕ' (T_i r).1 (T_i r).2 (T_j r).1 (T_j r).2).mp (hfactor r)
  by_cases hphi : ϕ' = ϕ
  · apply hne
    refine ⟨funext fun r ↦ ?_, hphi⟩
    rcases hclass r with ⟨hx, ⟨hz, _⟩ | ⟨_, hpi | hpi⟩⟩
    · exact Prod.ext hz hx
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  · apply hshift
    have hpi : ϕ' = ϕ + Real.pi ∨ ϕ = ϕ' + Real.pi := by
      rcases (hclass 0).2 with ⟨_, hEqPhi⟩ | ⟨_, hpi⟩
      · exact (hphi hEqPhi).elim
      · exact hpi
    refine ⟨funext fun r ↦ ?_, hpi⟩
    rcases hclass r with ⟨hx, ⟨_, hEqPhi⟩ | ⟨hz, _⟩⟩
    · exact (hphi hEqPhi).elim
    · exact Prod.ext hz hx

/-- **Existence of a Rejected Normalized Quantum Message** (Section 6, Theorem 1):
for $m \ge 1$ and valid phases $\phi, \phi' \in (0, 2\pi)$, unless $(T_j, \phi') = (T_i, \phi)$
or $(T_j, \phi') = (\mathrm{flipZBitsKey}(T_i), \phi \pm \pi)$, there exists a normalized quantum
message $|P\rangle$ strictly rejected by SKG's recovery procedure. -/
theorem qibs_unforgeability_exists_msg_rejected [NeZero m] {T_i T_j : QOTPKey m} {ϕ ϕ' : ℝ}
    (hϕ : IsValidPhase ϕ) (hϕ' : IsValidPhase ϕ')
    (hne : ¬(T_j = T_i ∧ ϕ' = ϕ))
    (hshift : ¬(T_j = flipZBitsKey T_i ∧ (ϕ' = ϕ + Real.pi ∨ ϕ = ϕ' + Real.pi))) :
    ∃ P : QubitSpace m, IsNormalizedState P ∧
      skgRecoverMessage T_i ϕ (qibsSignState T_j ϕ' P) ≠ P := by
  by_contra hall
  push Not at hall
  have hket : ∀ y : Fin m → Bool, qibsSignOp T_j ϕ' (ket y) = qibsSignOp T_i ϕ (ket y) := by
    intro y
    have hsig := congrArg (qibsSignState T_i ϕ) (hall (ket y) (isNormalizedState_ket y))
    rw [qibsSignState_skgRecoverMessage] at hsig
    simpa only [qibsSignOp_apply] using hsig
  have hOp : qibsSignOp T_j ϕ' = (1 : ℂ) • qibsSignOp T_i ϕ := by
    rw [one_smul, qibsSignOp_eq_qubitKronOp, qibsSignOp_eq_qubitKronOp]
    ext ψ x
    rw [qubitKronOp_apply, qubitKronOp_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy := congrArg (fun v : QubitSpace m ↦ v.ofLp x) (hket y)
    rw [qibsSignOp_eq_qubitKronOp, qibsSignOp_eq_qubitKronOp, qubitKronOp_ket_apply,
      qubitKronOp_ket_apply] at hy
    rw [hy]
  exact qibsSignOp_ne_smul_of_not_phaseShift hϕ hϕ' hne hshift 1 hOp

end OperatorClassification

section ComputationalBasisUnforgeability

/-- **Master Off-Diagonal Non-Recovery Criterion**: if $M : \mathrm{Fin}\,m \to
\mathrm{Mat}_{2\times 2}(\mathbb{C})$ has a nonzero off-diagonal entry $M_r(!x_r, x_r) \ne 0$ at
some qubit $r \in \mathrm{Fin}\,m$, then $\mathrm{qubitKronOp}\ M\ (\mathrm{ket}\,x) \ne
\mathrm{ket}\,x$. -/
theorem qubitKronOp_ket_ne_self_of_offDiag_ne_zero (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin m → Bool) (r : Fin m)
    (hoff : M r (finTwoEquiv.symm (!x r)) (finTwoEquiv.symm (x r)) ≠ 0) :
    qubitKronOp M (ket x) ≠ ket x := by
  intro hEq
  have hx := congrArg (fun ψ : QubitSpace m ↦ ψ.ofLp x) hEq
  rw [qubitKronOp_ket_apply, ket_apply] at hx
  simp only [↓reduceIte] at hx
  have hdiag_ne : ∀ i : Fin m, M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i)) ≠ 0 := by
    have hprod_ne :
        (∏ i : Fin m, M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i))) ≠ 0 := by
      rw [hx]; exact one_ne_zero
    exact fun i ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have hflip := congrArg (fun ψ : QubitSpace m ↦ ψ.ofLp (bitFlip r x)) hEq
  rw [qubitKronOp_ket_apply, ket_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), bitFlip_same] at hflip
  simp only [bitFlip_ne_self r x, ↓reduceIte] at hflip
  have hrest :
      (∏ i ∈ Finset.univ.erase r,
        M i (finTwoEquiv.symm (bitFlip r x i)) (finTwoEquiv.symm (x i))) =
      (∏ i ∈ Finset.univ.erase r,
        M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i))) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [bitFlip_ne x (Finset.ne_of_mem_erase hi)]
  rw [hrest] at hflip
  exact mul_ne_zero hoff (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag_ne i) hflip

/-- Kronecker product representation of SKG's message recovery applied to a forged signature
$|S'\rangle = \mathrm{qibsSignState}\ T_j\ \phi'\ P$. -/
theorem skgRecoverMessage_qibsSignState_eq_qubitKronOp (T_i T_j : QOTPKey m) (ϕ ϕ' : ℝ)
    (P : QubitSpace m) :
    skgRecoverMessage T_i ϕ (qibsSignState T_j ϕ' P) =
      qubitKronOp (fun r ↦
        (uGateSpecialMat ϕ).conjTranspose * qotpSingleDecMat (T_i r).1 (T_i r).2 *
          (qotpSingleMat (T_j r).1 (T_j r).2 * uGateSpecialMat ϕ')) P := by
  rw [skgRecoverMessage_eq_qubitKronOp, qibsSignState_eq_qubitKronOp, qubitKronOp_qubitKronOp]

private lemma uGateSpecialMat_conjTranspose_mul_offDiag (ϕ ϕ' : ℝ) (c : Bool) :
    ((uGateSpecialMat ϕ).conjTranspose * uGateSpecialMat ϕ')
      (finTwoEquiv.symm (!c)) (finTwoEquiv.symm c) =
      (2 : ℂ)⁻¹ * Complex.exp (-Complex.I * (ϕ : ℂ)) *
        (Complex.exp (Complex.I * (ϕ' : ℂ)) - Complex.exp (Complex.I * (ϕ : ℂ))) := by
  have hexp := exp_neg_I_mul_mul_exp_I_mul ϕ
  rw [neg_mul]
  cases c <;>
    simp only [Bool.not_false, Bool.not_true, finTwoEquiv_symm_false, finTwoEquiv_symm_true,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, RCLike.star_def,
      uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
      uGateSpecialMat_apply_one_zero, uGateSpecialMat_apply_one_one, map_neg, map_inv₀,
      Complex.conj_ofReal, map_mul, star_exp_I_mul] <;>
  linear_combination (norm := ring)
    (Complex.exp (-(Complex.I * (ϕ : ℂ))) * Complex.exp (Complex.I * (ϕ' : ℂ)) - 1) *
      inv_sqrt_two_mul_inv_sqrt_two + (2 : ℂ)⁻¹ * hexp

/-- **Repaired Unforgeability for Distinct Phase Angles** (Section 6, Theorem 1, lines 352–356):
for $m \ge 1$, if $T_j = T_i$ and $\phi, \phi' \in (0, 2\pi)$ with $\phi' \ne \phi$, then for
every computational basis message $\mathrm{ket}\,x$,
$\mathrm{skgRecoverMessage}\ T_i\ \phi\ (\mathrm{qibsSignState}\ T_i\ \phi'\ (\mathrm{ket}\,x))
\ne \mathrm{ket}\,x$. -/
theorem qibs_unforgeability_ket_of_key_eq_phase_ne [NeZero m] (T_i : QOTPKey m)
    {ϕ ϕ' : ℝ} (hϕ : IsValidPhase ϕ) (hϕ' : IsValidPhase ϕ') (hne : ϕ' ≠ ϕ)
    (x : Fin m → Bool) :
    skgRecoverMessage T_i ϕ (qibsSignState T_i ϕ' (ket x)) ≠ ket x := by
  rw [skgRecoverMessage_qibsSignState_eq_qubitKronOp]
  refine qubitKronOp_ket_ne_self_of_offDiag_ne_zero _ x 0 ?_
  rw [mul_assoc ((uGateSpecialMat ϕ).conjTranspose),
    ← mul_assoc (qotpSingleDecMat _ _), qotpSingleDecMat_mul_qotpSingleMat, one_mul,
    uGateSpecialMat_conjTranspose_mul_offDiag]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    (sub_ne_zero.mpr (exp_I_mul_ne_of_isValidPhase_of_ne hϕ hϕ' hne))

private lemma singleQubitRecoverMat_offDiag_of_zBit_ne (a a' b : Bool) (ha : a' ≠ a) (ϕ : ℝ)
    (c : Bool) :
    ((uGateSpecialMat ϕ).conjTranspose * qotpSingleDecMat a b *
      (qotpSingleMat a' b * uGateSpecialMat ϕ))
      (finTwoEquiv.symm (!c)) (finTwoEquiv.symm c) = -1 := by
  have hexp := exp_neg_I_mul_mul_exp_I_mul ϕ
  cases a <;> cases a' <;> try contradiction
  all_goals
    cases b <;> cases c <;>
      simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
        star_exp_I_mul] <;>
    linear_combination (norm := ring)
      -inv_sqrt_two_mul_self_mul_two -
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hexp

/-- **Repaired Unforgeability for Distinct $Z$-Key Bit** (Section 6, Theorem 1, lines 352–356):
if $T_j$ differs from $T_i$ on some qubit $r$ in the $Z$-bit with equal $X$-bit at phase $\phi$,
then $\mathrm{skgRecoverMessage}\ T_i\ \phi\ (\mathrm{qibsSignState}\ T_j\ \phi\ (\mathrm{ket}\,x))
\ne \mathrm{ket}\,x$ for every $x$ and every $\phi \in \mathbb{R}$. -/
theorem qibs_unforgeability_ket_of_zBit_ne (T_i T_j : QOTPKey m) (ϕ : ℝ) (r : Fin m)
    (hz : (T_j r).1 ≠ (T_i r).1) (hx : (T_j r).2 = (T_i r).2) (x : Fin m → Bool) :
    skgRecoverMessage T_i ϕ (qibsSignState T_j ϕ (ket x)) ≠ ket x := by
  rw [skgRecoverMessage_qibsSignState_eq_qubitKronOp]
  refine qubitKronOp_ket_ne_self_of_offDiag_ne_zero _ x r ?_
  rw [hx, singleQubitRecoverMat_offDiag_of_zBit_ne (T_i r).1 (T_j r).1 (T_i r).2 hz ϕ (x r)]
  norm_num

private lemma singleQubitRecoverMat_offDiag_im_of_xBit_ne (a b b' : Bool) (hb : b' ≠ b) (ϕ : ℝ)
    (c : Bool) :
    (((uGateSpecialMat ϕ).conjTranspose * qotpSingleDecMat a b *
      (qotpSingleMat a b' * uGateSpecialMat ϕ))
      (finTwoEquiv.symm (!c)) (finTwoEquiv.symm c)).im =
      bitSpin a * (-bitSpin c) * Real.sin ϕ := by
  have h :
      bitSpin a * (-bitSpin c) *
        (((uGateSpecialMat ϕ).conjTranspose * qotpSingleDecMat a b *
          (qotpSingleMat a b' * uGateSpecialMat ϕ))
          (finTwoEquiv.symm (!c)) (finTwoEquiv.symm c)).im = Real.sin ϕ := by
    cases b <;> cases b' <;> try contradiction
    all_goals
      cases a <;> cases c <;>
        simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
          star_exp_I_mul, exp_I_mul_im, exp_neg_I_mul_im] <;>
      linear_combination (norm := ring) (1 / 2 * Real.sin ϕ) * sq_sqrt_two
  rw [← h]
  cases a <;> cases c <;> simp

/-- **Repaired Unforgeability for Distinct $X$-Key Bit** (Section 6, Theorem 1, lines 352–356):
if $T_j$ differs from $T_i$ on some qubit $r$ in the $X$-bit with equal $Z$-bit at phase
$\phi \in (0, 2\pi) \setminus \{\pi\}$, then
$\mathrm{skgRecoverMessage}\ T_i\ \phi\ (\mathrm{qibsSignState}\ T_j\ \phi\ (\mathrm{ket}\,x))
\ne \mathrm{ket}\,x$. -/
theorem qibs_unforgeability_ket_of_xBit_ne (T_i T_j : QOTPKey m) {ϕ : ℝ}
    (hϕ : IsValidPhase ϕ) (hne_pi : ϕ ≠ Real.pi) (r : Fin m)
    (hz : (T_j r).1 = (T_i r).1) (hx : (T_j r).2 ≠ (T_i r).2) (x : Fin m → Bool) :
    skgRecoverMessage T_i ϕ (qibsSignState T_j ϕ (ket x)) ≠ ket x := by
  rw [skgRecoverMessage_qibsSignState_eq_qubitKronOp]
  refine qubitKronOp_ket_ne_self_of_offDiag_ne_zero _ x r ?_
  intro hzero
  have him := congrArg Complex.im hzero
  rw [hz, singleQubitRecoverMat_offDiag_im_of_xBit_ne (T_i r).1 (T_i r).2 (T_j r).2 hx ϕ (x r),
    Complex.zero_im] at him
  exact mul_ne_zero (mul_ne_zero (bitSpin_ne_zero _) (neg_ne_zero.mpr (bitSpin_ne_zero _)))
    (sin_ne_zero_of_isValidPhase_of_ne_pi hϕ hne_pi) him

private lemma singleQubitRecoverMat_offDiag_re_of_both_ne (a a' b b' : Bool)
    (ha : a' ≠ a) (hb : b' ≠ b) (ϕ : ℝ) (c : Bool) :
    (((uGateSpecialMat ϕ).conjTranspose * qotpSingleDecMat a b *
      (qotpSingleMat a' b' * uGateSpecialMat ϕ))
      (finTwoEquiv.symm (!c)) (finTwoEquiv.symm c)).re =
      bitSpin a' * (-bitSpin c) * Real.cos ϕ := by
  have h :
      bitSpin a' * (-bitSpin c) *
        (((uGateSpecialMat ϕ).conjTranspose * qotpSingleDecMat a b *
          (qotpSingleMat a' b' * uGateSpecialMat ϕ))
          (finTwoEquiv.symm (!c)) (finTwoEquiv.symm c)).re = Real.cos ϕ := by
    cases a <;> cases a' <;> try contradiction
    all_goals
      cases b <;> cases b' <;> try contradiction
      all_goals
        cases c <;>
          simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
            star_exp_I_mul, exp_I_mul_re, exp_neg_I_mul_re] <;>
        linear_combination (norm := ring) (1 / 2 * Real.cos ϕ) * sq_sqrt_two
  rw [← h]
  cases a' <;> cases c <;> simp

/-- **Repaired Deterministic Unforgeability for Distinct Keys** (Section 6, Theorem 1,
lines 352–356): for any phase $\phi$ with $\sin\phi \ne 0$ and $\cos\phi \ne 0$ and any distinct
keys $T_j \ne T_i$, every computational basis message $\mathrm{ket}\,x$ satisfies
$\mathrm{skgRecoverMessage}\ T_i\ \phi\ (\mathrm{qibsSignState}\ T_j\ \phi\ (\mathrm{ket}\,x))
\ne \mathrm{ket}\,x$. -/
theorem qibs_unforgeability_ket_of_key_ne {T_i T_j : QOTPKey m} (hT : T_j ≠ T_i)
    {ϕ : ℝ} (hsin : Real.sin ϕ ≠ 0) (hcos : Real.cos ϕ ≠ 0) (x : Fin m → Bool) :
    skgRecoverMessage T_i ϕ (qibsSignState T_j ϕ (ket x)) ≠ ket x := by
  have ⟨r, hr⟩ : ∃ r : Fin m, T_j r ≠ T_i r := Function.ne_iff.mp hT
  by_cases hz : (T_j r).1 = (T_i r).1
  · have hx : (T_j r).2 ≠ (T_i r).2 := fun hx ↦ hr (Prod.ext hz hx)
    rw [skgRecoverMessage_qibsSignState_eq_qubitKronOp]
    refine qubitKronOp_ket_ne_self_of_offDiag_ne_zero _ x r ?_
    intro hzero
    have him := congrArg Complex.im hzero
    rw [hz, singleQubitRecoverMat_offDiag_im_of_xBit_ne (T_i r).1 (T_i r).2 (T_j r).2 hx ϕ (x r),
      Complex.zero_im] at him
    exact mul_ne_zero (mul_ne_zero (bitSpin_ne_zero _) (neg_ne_zero.mpr (bitSpin_ne_zero _)))
      hsin him
  · by_cases hx : (T_j r).2 = (T_i r).2
    · exact qibs_unforgeability_ket_of_zBit_ne T_i T_j ϕ r hz hx x
    · rw [skgRecoverMessage_qibsSignState_eq_qubitKronOp]
      refine qubitKronOp_ket_ne_self_of_offDiag_ne_zero _ x r ?_
      intro hzero
      have hre := congrArg Complex.re hzero
      rw [singleQubitRecoverMat_offDiag_re_of_both_ne (T_i r).1 (T_j r).1 (T_i r).2 (T_j r).2
        hz hx ϕ (x r), Complex.zero_re] at hre
      exact mul_ne_zero (mul_ne_zero (bitSpin_ne_zero _) (neg_ne_zero.mpr (bitSpin_ne_zero _)))
        hcos hre

end ComputationalBasisUnforgeability

section BoykinRoychowdhuryUnforgeability

private lemma re_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re :=
  map_sum Complex.reAddGroupHom f s

/-- **Information-Theoretic QOTP Unforgeability Sum Identity** (Section 6, Theorem 1,
lines 344–348): by the Boykin–Roychowdhury QOTP security theorem, summing
$\|\langle P, \mathrm{skgRecoverMessage}\ T_i\ \phi\ S' \rangle_{\mathbb{C}}\|^2$ over all $4^m$
keys $T_i \in \mathrm{QOTPKey}(m)$ yields $2^m\,\|P\|^2\,\|S'\|^2$. -/
theorem sum_norm_sq_inner_skgRecoverMessage_eq (ϕ : ℝ) (P S' : QubitSpace m) :
    (∑ T_i : QOTPKey m, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2) =
      (2 : ℝ) ^ m * ‖P‖ ^ 2 * ‖S'‖ ^ 2 := by
  let P_tilde : QubitSpace m := uGateTensorOp ϕ P
  let ρ : QubitSpace m →ₗ[ℂ] QubitSpace m :=
    (InnerProductSpace.rankOne ℂ P_tilde P_tilde : QubitSpace m →ₗ[ℂ] QubitSpace m)
  have hterm : ∀ T_i : QOTPKey m,
      ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2 =
        (⟪S', ((qotpEnc T_i).comp (ρ.comp (qotpDec T_i))) S'⟫_ℂ).re := by
    intro T_i
    rw [skgRecoverMessage_def, ← adjoint_uGateTensorOp, LinearMap.adjoint_inner_right]
    change ‖⟪P_tilde, qotpDec T_i S'⟫_ℂ‖ ^ 2 = _
    simp only [LinearMap.comp_apply, ρ, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, map_smul, inner_smul_right,
      ← adjoint_qotpDec, LinearMap.adjoint_inner_right]
    rw [← inner_conj_symm (qotpDec T_i S') P_tilde, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp_rw [hterm]
  rw [← re_finset_sum, ← inner_sum, ← LinearMap.sum_apply, sum_qotpEnc_comp_qotpDec_eq_smul_id,
    LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
    trace_rankOne_self_eq_norm_sq P_tilde, norm_uGateTensorOp]
  have h2 : (2 : ℂ) ^ m * (‖P‖ : ℂ) ^ 2 = (((2 : ℝ) ^ m * ‖P‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hS : (⟪S', S'⟫_ℂ).re = ‖S'‖ ^ 2 := @inner_self_eq_norm_sq ℂ _ _ _ _ S'
  rw [h2, Complex.re_ofReal_mul, hS]

/-- **Boykin–Roychowdhury Expected Forgery Fidelity Theorem** (Section 6, Theorem 1,
lines 344–348): for any normalized quantum message $|P\rangle$ and normalized candidate forgery
state $|S'\rangle$, the expected verification fidelity across all $4^m$ keys $T_i$ equals
$2^{-m}$. -/
theorem qibs_expected_forgery_fidelity_eq_inv_two_pow (ϕ : ℝ) {P S' : QubitSpace m}
    (hP : IsNormalizedState P) (hS' : IsNormalizedState S') :
    ((4 : ℝ) ^ m)⁻¹ * (∑ T_i : QOTPKey m, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2) =
      ((2 : ℝ) ^ m)⁻¹ := by
  have hPn : ‖P‖ = 1 := (isNormalizedState_iff P).mp hP
  have hSn : ‖S'‖ = 1 := (isNormalizedState_iff S').mp hS'
  rw [sum_norm_sq_inner_skgRecoverMessage_eq, hPn, hSn, one_pow, mul_one, mul_one]
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]

/-- **Boykin–Roychowdhury Exact Forgery Acceptance Probability Bound** (Section 6, Theorem 1,
lines 344–348): for any normalized quantum message $|P\rangle$ and any normalized candidate
forgery state $|S'\rangle$, the fraction of keys $T_i \in \mathrm{QOTPKey}(m)$ under which SKG
recovers $|P\rangle$ exactly is at most $2^{-m}$. -/
theorem qibs_exact_forgery_prob_le_inv_two_pow (ϕ : ℝ) {P S' : QubitSpace m}
    (hP : IsNormalizedState P) (hS' : IsNormalizedState S')
    [DecidablePred (fun T_i : QOTPKey m ↦ skgRecoverMessage T_i ϕ S' = P)] :
    ((Finset.univ.filter (fun T_i : QOTPKey m ↦ skgRecoverMessage T_i ϕ S' = P)).card : ℝ) /
      (4 : ℝ) ^ m ≤ ((2 : ℝ) ^ m)⁻¹ := by
  set s := Finset.univ.filter (fun T_i : QOTPKey m ↦ skgRecoverMessage T_i ϕ S' = P)
  have hPn : ‖P‖ = 1 := (isNormalizedState_iff P).mp hP
  have hcard_le :
      (s.card : ℝ) ≤ ∑ T_i : QOTPKey m, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2 := by
    have hsum_eq :
        (s.card : ℝ) = ∑ T_i ∈ s, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2 := by
      calc
        (s.card : ℝ) = ∑ _T_i ∈ s, (1 : ℝ) := by simp
        _ = ∑ T_i ∈ s, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun T_i hT ↦ ?_
          rw [(Finset.mem_filter.mp hT).2, inner_self_eq_norm_sq_to_K, hPn]
          norm_num
    rw [hsum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  calc
    (s.card : ℝ) / (4 : ℝ) ^ m
      ≤ (∑ T_i : QOTPKey m, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2) / (4 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hcard_le h4pos.le
    _ = ((4 : ℝ) ^ m)⁻¹ * (∑ T_i : QOTPKey m, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2) :=
        div_eq_inv_mul _ _
    _ = ((2 : ℝ) ^ m)⁻¹ := qibs_expected_forgery_fidelity_eq_inv_two_pow ϕ hP hS'

end BoykinRoychowdhuryUnforgeability

end Papers.arxiv_2403_18247

end
