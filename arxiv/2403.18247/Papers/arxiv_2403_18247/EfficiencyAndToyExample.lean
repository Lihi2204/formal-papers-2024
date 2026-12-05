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
public import Papers.arxiv_2403_18247.Unforgeability
public import Papers.arxiv_2403_18247.PauliAttack

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Efficiency Analysis, 3-Qubit Toy Example, and Secure Email Application

This module formalizes Sections 7–10 of Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath,
Debasish Roy, Kouichi Sakurai, and Sourav Mukhopadhyay, *"An Experimentally Validated Feasible
Quantum Protocol for Identity-Based Signature with Application to Secure Email Communication"*
(`arXiv:2403.18247v1`), proved under standard Lean axioms only:

1. **Section 7 — Efficiency Analysis**:
   - Quantum communication cost breakdown across the Initialization phase ($4m + 2n$ qubits) and
     Signing/Verification phases ($6m$ qubits), totaling $10m + 2n$ qubits (`totalCommQubits`),
     with quantitative comparisons against Table 1 (`tab:comp`, lines 375–420) schemes of
     Xin et al. (2019, $11m + 8l$ qubits), Xin et al. (2020, $8m + l$ qubits for $l \gg m$), and
     Chen et al. (2018, $5m + L_2 u w$ qubits).
   - Quantum computation cost breakdown in terms of single-qubit basic measurement cost $\delta$
     and classical-bit-to-qubit preparation cost $\beta$: $(4m + 3n)\delta$ in Initialization,
     $19m\delta$ in encryption/decryption, and $(3m + n)\beta$ in bit-to-qubit preparation,
     totaling $(23m + 3n)\delta + (3m + n)\beta$ (`totalCompCost`), together with Table 1
     comparisons against Xin et al. (2019) and Chen et al. (2018).
2. **Sections 8 & 9 — Performance Analysis and 3-Qubit Toy Example**:
   - The concrete 3-qubit instance used in the IBM Qiskit Aer simulation and IBM Q Lima 5-qubit
     hardware experiment (Section 8, lines 444–486) and worked out in Section 9 (lines 487–677):
     signer identity $ID_A = 011$, verifier identity $ID_B = 100$, quantum message
     $|P\rangle = |010\rangle$, signer-SKG QOTP key $T_i = 010110$
     ($E_{T_i} = X \otimes X \otimes Z$), verifier-SKG QOTP key $T_u = 100101$
     ($E_{T_u} = Z \otimes X \otimes X$), and phase $\phi = \pi$ ($U = U(\pi/2, \pi, 0)$).
   - Verification of the standalone QOTP toy example (lines 489–506), single-qubit $U$-gate
     actions (lines 509–533), basis actions of $E_{T_i}$ and $E_{T_u}$ on all 8 computational
     basis states (lines 550–558 and 574–581), explicit 8-amplitude formulas for
     $U^{\otimes 3}|P\rangle$, $|S\rangle = E_{T_i} U^{\otimes 3}|P\rangle$, and
     $E_{T_u}|S\rangle$ (lines 539–559 and 582–586, tracking the exact global $-1$ sign from
     $U|1\rangle = -|+\rangle$), verifier/SKG encryption and decryption steps, end-to-end
     verification acceptance `qibsVerify toyParams (qibsSign toyParams toyMessageState)`, and
     explicit instantiation of the Theorem 2 Pauli-$Y$ attack on `toyParams`
     (`toy_pauliY_attack_succeeds`).
3. **Section 10 — Application of Proposed Quantum IBS for Secure Email**:
   - Email authenticity and spoofing prevention (`qibs_email_spoofing_rejected_of_key_ne`,
     `qibs_email_spoofing_rejected_of_zBit_ne`, `qibs_email_spoofing_expected_fidelity`,
     `qibs_email_spoofing_exact_prob_le`).
   - Email integrity and tampering detection (`qibs_email_message_tampering_rejected`,
     `qibs_email_signature_tampering_rejected`, `qibs_email_identity_tampering_rejected`).
-/

public section

open scoped BigOperators InnerProductSpace Matrix
open Matrix QuantumInformation

namespace Papers.arxiv_2403_18247

section EfficiencyAnalysis

/-- Quantum communication cost during the Initializing phase (Section 7, line 379):
$4m$ qubits for transmitting the keys and identity states plus $2n$ qubits when the phase $\phi$
is represented by an $n$-bit string in quantum authentication, totaling $4m + 2n$ qubits. -/
def initCommQubits (m n : ℕ) : ℕ := 4 * m + 2 * n

/-- Definitional unfolding of `initCommQubits`. -/
lemma initCommQubits_def (m n : ℕ) : initCommQubits m n = 4 * m + 2 * n := by
  rfl

/-- Quantum communication cost during the Signing and Verification phases (Section 7, line 379):
$6m$ qubits ($3m$ qubits for $(|P\rangle, |S\rangle, |ID_i\rangle)$ from Alice to Bob, $2m$ qubits
for $(|S'\rangle, |ID'\rangle)$ from Bob to SKG, and $m$ qubits for $|R\rangle$ from SKG to Bob).
-/
def signVerifyCommQubits (m : ℕ) : ℕ := 6 * m

/-- Definitional unfolding of `signVerifyCommQubits`. -/
lemma signVerifyCommQubits_def (m : ℕ) : signVerifyCommQubits m = 6 * m := by
  rfl

/-- Total quantum communication cost of the proposed QIBS protocol (Section 7, line 379, Table 1):
$10m + 2n$ qubits for an $m$-qubit message and an $n$-bit quantum authentication string. -/
def totalCommQubits (m n : ℕ) : ℕ := 10 * m + 2 * n

/-- Definitional unfolding of `totalCommQubits`. -/
lemma totalCommQubits_def (m n : ℕ) : totalCommQubits m n = 10 * m + 2 * n := by
  rfl

/-- The total quantum communication cost $10m + 2n$ equals the sum of the Initializing phase
communication cost ($4m + 2n$) and the Signing/Verification communication cost ($6m$)
(Section 7, line 379). -/
theorem initCommQubits_add_signVerifyCommQubits (m n : ℕ) :
    initCommQubits m n + signVerifyCommQubits m = totalCommQubits m n := by
  rw [initCommQubits_def, signVerifyCommQubits_def, totalCommQubits_def]
  omega

/-- Number of basic single-qubit measurements ($\delta$) performed during the Initializing phase
(Section 7, line 380): $4m + 3n$. -/
def initMeasCount (m n : ℕ) : ℕ := 4 * m + 3 * n

/-- Definitional unfolding of `initMeasCount`. -/
lemma initMeasCount_def (m n : ℕ) : initMeasCount m n = 4 * m + 3 * n := by
  rfl

/-- Number of basic single-qubit measurements/gate operations ($\delta$) performed during
encryption and decryption across Signing and Verification (Section 7, line 380): $19m$. -/
def encDecMeasCount (m : ℕ) : ℕ := 19 * m

/-- Definitional unfolding of `encDecMeasCount`. -/
lemma encDecMeasCount_def (m : ℕ) : encDecMeasCount m = 19 * m := by
  rfl

/-- Number of classical-bit-to-qubit conversions ($\beta$) performed in the protocol
(Section 7, line 380): $3m + n$. -/
def bitToQubitCount (m n : ℕ) : ℕ := 3 * m + n

/-- Definitional unfolding of `bitToQubitCount`. -/
lemma bitToQubitCount_def (m n : ℕ) : bitToQubitCount m n = 3 * m + n := by
  rfl

/-- Total quantum computational expense of the proposed QIBS protocol (Section 7, line 380,
Table 1): $(23m + 3n)\delta + (3m + n)\beta$, where $\delta$ is the cost of one basic measurement
and $\beta$ is the cost of converting one classical bit to a qubit. -/
def totalCompCost (m n : ℕ) (δ β : ℝ) : ℝ :=
  ((23 * m + 3 * n : ℕ) : ℝ) * δ + ((3 * m + n : ℕ) : ℝ) * β

/-- Definitional unfolding of `totalCompCost`. -/
lemma totalCompCost_def (m n : ℕ) (δ β : ℝ) :
    totalCompCost m n δ β = ((23 * m + 3 * n : ℕ) : ℝ) * δ + ((3 * m + n : ℕ) : ℝ) * β := by
  rfl

/-- The total computational cost $(23m + 3n)\delta + (3m + n)\beta$ decomposes as the sum of the
Initializing phase measurement cost $(4m + 3n)\delta$, the encryption/decryption cost $19m\delta$,
and the classical-to-quantum bit conversion cost $(3m + n)\beta$ (Section 7, line 380). -/
theorem totalCompCost_eq_phase_sum (m n : ℕ) (δ β : ℝ) :
    ((initMeasCount m n : ℕ) : ℝ) * δ + ((encDecMeasCount m : ℕ) : ℝ) * δ +
      ((bitToQubitCount m n : ℕ) : ℝ) * β = totalCompCost m n δ β := by
  rw [initMeasCount_def, encDecMeasCount_def, bitToQubitCount_def, totalCompCost_def]
  push_cast
  ring

/-- Quantum communication cost of Xin et al. (2019) (`\cite{xin2019identity}`, Table 1, line 395):
$11m + 8l$ qubits, where $l$ is the number of decoy particles. -/
def xin2019CommQubits (m l : ℕ) : ℕ := 11 * m + 8 * l

/-- Definitional unfolding of `xin2019CommQubits`. -/
lemma xin2019CommQubits_def (m l : ℕ) : xin2019CommQubits m l = 11 * m + 8 * l := by
  rfl

/-- Quantum communication cost of Xin et al. (2020) (`\cite{xin2020identity}`, Table 1, line 397):
$8m + l$ qubits, where $l \gg m$ is the number of decoy particles. -/
def xin2020aCommQubits (m l : ℕ) : ℕ := 8 * m + l

/-- Definitional unfolding of `xin2020aCommQubits`. -/
lemma xin2020aCommQubits_def (m l : ℕ) : xin2020aCommQubits m l = 8 * m + l := by
  rfl

/-- Quantum communication cost of Chen et al. (2018) (`\cite{chen2018public}`, Table 1, line 394):
$5m + L_2 u w$ qubits, where $L_2$ is the qubit length of the quantum digest, $u$ is the maximum
number of recipients, and $w$ is the acceptance threshold parameter. -/
def chen2018CommQubits (m L₂ u w : ℕ) : ℕ := 5 * m + L₂ * u * w

/-- Definitional unfolding of `chen2018CommQubits`. -/
lemma chen2018CommQubits_def (m L₂ u w : ℕ) :
    chen2018CommQubits m L₂ u w = 5 * m + L₂ * u * w := by
  rfl

/-- **Communication Efficiency Comparison with Xin et al. (2019)** (Section 7, Table 1, line 405):
whenever $2n < m + 8l$ (for instance when $n \le 4l$ and $m \ge 1$), the proposed scheme's quantum
communication cost $10m + 2n$ is strictly lower than the $11m + 8l$ qubits of Xin et al. (2019). -/
theorem totalCommQubits_lt_xin2019 {m n l : ℕ} (h : 2 * n < m + 8 * l) :
    totalCommQubits m n < xin2019CommQubits m l := by
  rw [totalCommQubits_def, xin2019CommQubits_def]
  omega

/-- **Communication Efficiency Comparison with Xin et al. (2020)** (Section 7, Table 1, line 405):
in the decoy-particle regime $l > 2m + 2n$ ($l \gg m$, Table 1 footnote line 403), the proposed
scheme's quantum communication cost $10m + 2n$ is strictly lower than the $8m + l$ qubits of
Xin et al. (2020). -/
theorem totalCommQubits_lt_xin2020a {m n l : ℕ} (h : 2 * m + 2 * n < l) :
    totalCommQubits m n < xin2020aCommQubits m l := by
  rw [totalCommQubits_def, xin2020aCommQubits_def]
  omega

/-- **Communication Efficiency Comparison with Chen et al. (2018)** (Section 7, Table 1, line 413):
whenever $5m + 2n < L_2 u w$, the proposed scheme's quantum communication cost $10m + 2n$ is
strictly lower than the $5m + L_2 u w$ qubits of Chen et al. (2018). -/
theorem totalCommQubits_lt_chen2018 {m n L₂ u w : ℕ} (h : 5 * m + 2 * n < L₂ * u * w) :
    totalCommQubits m n < chen2018CommQubits m L₂ u w := by
  rw [totalCommQubits_def, chen2018CommQubits_def]
  omega

/-- Quantum computation cost of Xin et al. (2019) (`\cite{xin2019identity}`, Table 1, line 395):
$21m\delta + 3m\beta + 8l(\beta + \delta) = (21m + 8l)\delta + (3m + 8l)\beta$. -/
def xin2019CompCost (m l : ℕ) (δ β : ℝ) : ℝ :=
  ((21 * m + 8 * l : ℕ) : ℝ) * δ + ((3 * m + 8 * l : ℕ) : ℝ) * β

/-- Definitional unfolding of `xin2019CompCost`. -/
lemma xin2019CompCost_def (m l : ℕ) (δ β : ℝ) :
    xin2019CompCost m l δ β =
      ((21 * m + 8 * l : ℕ) : ℝ) * δ + ((3 * m + 8 * l : ℕ) : ℝ) * β := by
  rfl

/-- **Computation Efficiency Comparison with Xin et al. (2019)** (Section 7, Table 1, line 405):
when $\delta > 0$, $\beta \ge 0$, $2m + 3n < 8l$, and $n \le 8l$, the proposed scheme's quantum
computational cost $(23m + 3n)\delta + (3m + n)\beta$ is strictly lower than that of
Xin et al. (2019). -/
theorem totalCompCost_lt_xin2019 {m n l : ℕ} {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β)
    (h1 : 2 * m + 3 * n < 8 * l) (h2 : n ≤ 8 * l) :
    totalCompCost m n δ β < xin2019CompCost m l δ β := by
  rw [totalCompCost_def, xin2019CompCost_def]
  have h1' : ((2 * m + 3 * n : ℕ) : ℝ) < ((8 * l : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ ((8 * l : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2' ⊢
  nlinarith

/-- Quantum computation cost of Chen et al. (2018) (`\cite{chen2018public}`, Table 1, line 394):
$14m\delta + uw\gamma_q + w\gamma_q + uw\delta + w\delta =
(14m + uw + w)\delta + (uw + w)\gamma_q$. -/
def chen2018CompCost (m u w : ℕ) (δ γ_q : ℝ) : ℝ :=
  ((14 * m + u * w + w : ℕ) : ℝ) * δ + ((u * w + w : ℕ) : ℝ) * γ_q

/-- Definitional unfolding of `chen2018CompCost`. -/
lemma chen2018CompCost_def (m u w : ℕ) (δ γ_q : ℝ) :
    chen2018CompCost m u w δ γ_q =
      ((14 * m + u * w + w : ℕ) : ℝ) * δ + ((u * w + w : ℕ) : ℝ) * γ_q := by
  rfl

/-- **Computation Efficiency Comparison with Chen et al. (2018)** (Section 7, Table 1, line 405):
whenever $(9m + 3n)\delta + (3m + n)\beta < (uw + w)(\delta + \gamma_q)$, the proposed scheme's
quantum computational cost $(23m + 3n)\delta + (3m + n)\beta$ is strictly lower than that of
Chen et al. (2018). -/
theorem totalCompCost_lt_chen2018 {m n u w : ℕ} {δ β γ_q : ℝ}
    (h : ((9 * m + 3 * n : ℕ) : ℝ) * δ + ((3 * m + n : ℕ) : ℝ) * β <
      ((u * w + w : ℕ) : ℝ) * (δ + γ_q)) :
    totalCompCost m n δ β < chen2018CompCost m u w δ γ_q := by
  rw [totalCompCost_def, chen2018CompCost_def]
  push_cast at h ⊢
  linarith

end EfficiencyAnalysis

section ToyExample

/-- Helper converting three Booleans $(b_0, b_1, b_2)$ into a 3-qubit computational basis index
`Fin 3 → Bool`. -/
def bits3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool :=
  ![b₀, b₁, b₂]

/-- Evaluation of `bits3` at index `0`. -/
@[simp, grind =]
lemma bits3_zero (b₀ b₁ b₂ : Bool) : bits3 b₀ b₁ b₂ 0 = b₀ := by
  rfl

/-- Evaluation of `bits3` at index `1`. -/
@[simp, grind =]
lemma bits3_one (b₀ b₁ b₂ : Bool) : bits3 b₀ b₁ b₂ 1 = b₁ := by
  rfl

/-- Evaluation of `bits3` at index `2`. -/
@[simp, grind =]
lemma bits3_two (b₀ b₁ b₂ : Bool) : bits3 b₀ b₁ b₂ 2 = b₂ := by
  rfl

/-- Signer Alice's 3-bit identity $ID_A = 011$ in the Section 8/9 toy example
(lines 444, 509). -/
def toyIdA : Fin 3 → Bool := bits3 false true true

/-- Definitional unfolding of `toyIdA`. -/
lemma toyIdA_def : toyIdA = bits3 false true true := by
  rfl

/-- Verifier Bob's 3-bit identity $ID_B = 100$ in the Section 9.1 toy example (line 509). -/
def toyIdB : Fin 3 → Bool := bits3 true false false

/-- Definitional unfolding of `toyIdB`. -/
lemma toyIdB_def : toyIdB = bits3 true false false := by
  rfl

/-- Classical bitstring $010$ of the 3-qubit message $|P\rangle = |010\rangle$ in the Section 8/9
toy example (lines 444, 495, 509). -/
def toyMessageBits : Fin 3 → Bool := bits3 false true false

/-- Definitional unfolding of `toyMessageBits`. -/
lemma toyMessageBits_def : toyMessageBits = bits3 false true false := by
  rfl

/-- The 3-qubit quantum message state $|P\rangle = |010\rangle \in \mathrm{QubitSpace}(3)$
in the Section 8/9 toy example (lines 444, 509). -/
noncomputable def toyMessageState : QubitSpace 3 := ket toyMessageBits

/-- Definitional unfolding of `toyMessageState`. -/
lemma toyMessageState_def : toyMessageState = ket toyMessageBits := by
  rfl

/-- The toy quantum message $|P\rangle = |010\rangle$ is a normalized quantum state. -/
theorem isNormalizedState_toyMessageState : IsNormalizedState toyMessageState :=
  isNormalizedState_ket toyMessageBits

/-- Signer Alice's 6-bit QOTP key $T_i = 010110$ (three $(Z, X)$ bit-pairs
$(k_1, k_2) = (0, 1)$, $(k_3, k_4) = (0, 1)$, $(k_5, k_6) = (1, 0)$, corresponding to
$E_{T_i} = X \otimes X \otimes Z$, Section 8/9, lines 444, 492–494, 509). -/
def toySignerKey : QOTPKey 3 :=
  ![(false, true), (false, true), (true, false)]

/-- Evaluation of `toySignerKey` at qubit `0`: $(k_1, k_2) = (0, 1)$ ($X^1 Z^0 = X$). -/
@[simp, grind =]
lemma toySignerKey_zero : toySignerKey 0 = (false, true) := by
  rfl

/-- Evaluation of `toySignerKey` at qubit `1`: $(k_3, k_4) = (0, 1)$ ($X^1 Z^0 = X$). -/
@[simp, grind =]
lemma toySignerKey_one : toySignerKey 1 = (false, true) := by
  rfl

/-- Evaluation of `toySignerKey` at qubit `2`: $(k_5, k_6) = (1, 0)$ ($X^0 Z^1 = Z$). -/
@[simp, grind =]
lemma toySignerKey_two : toySignerKey 2 = (true, false) := by
  rfl

/-- Verifier Bob's 6-bit QOTP key $T_u = 100101$ (three $(Z, X)$ bit-pairs
$(k_1, k_2) = (1, 0)$, $(k_3, k_4) = (0, 1)$, $(k_5, k_6) = (0, 1)$, corresponding to
$E_{T_u} = Z \otimes X \otimes X$, Section 8/9, lines 444, 509, 570–572). -/
def toyVerifierKey : QOTPKey 3 :=
  ![(true, false), (false, true), (false, true)]

/-- Evaluation of `toyVerifierKey` at qubit `0`: $(k_1, k_2) = (1, 0)$ ($X^0 Z^1 = Z$). -/
@[simp, grind =]
lemma toyVerifierKey_zero : toyVerifierKey 0 = (true, false) := by
  rfl

/-- Evaluation of `toyVerifierKey` at qubit `1`: $(k_3, k_4) = (0, 1)$ ($X^1 Z^0 = X$). -/
@[simp, grind =]
lemma toyVerifierKey_one : toyVerifierKey 1 = (false, true) := by
  rfl

/-- Evaluation of `toyVerifierKey` at qubit `2`: $(k_5, k_6) = (0, 1)$ ($X^1 Z^0 = X$). -/
@[simp, grind =]
lemma toyVerifierKey_two : toyVerifierKey 2 = (false, true) := by
  rfl

/-- Complete initialization keys `toyParams : QIBSKeys 3` for the 3-qubit instance of
Sections 8 and 9.1 ($ID_A = 011$, $T_i = 010110$, $T_u = 100101$, $\phi = \pi$). -/
noncomputable def toyParams : QIBSKeys 3 where
  idBits := toyIdA
  signerKey := toySignerKey
  verifierKey := toyVerifierKey
  ϕ := Real.pi

/-- The identity bitstring of `toyParams` is `toyIdA`. -/
@[simp, grind =]
lemma toyParams_idBits : toyParams.idBits = toyIdA := by
  rfl

/-- The signer key of `toyParams` is `toySignerKey`. -/
@[simp, grind =]
lemma toyParams_signerKey : toyParams.signerKey = toySignerKey := by
  rfl

/-- The verifier key of `toyParams` is `toyVerifierKey`. -/
@[simp, grind =]
lemma toyParams_verifierKey : toyParams.verifierKey = toyVerifierKey := by
  rfl

/-- The phase parameter of `toyParams` is $\pi$. -/
@[simp, grind =]
lemma toyParams_ϕ : toyParams.ϕ = Real.pi := by
  rfl

/-- The phase parameter of `toyParams` is $\pi \in (0, 2\pi)$. -/
theorem isValidPhase_toyParams : IsValidPhase toyParams.ϕ :=
  isValidPhase_pi

private lemma fin3_bit_eq {x y : Fin 3 → Bool}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]

private lemma inv_sqrt_two_cube :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [← mul_inv, ← mul_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]

/-- **QOTP Encryption in the Toy Example** (Section 9, lines 491–497):
encrypting $|P\rangle = |010\rangle$ under $T_i = 010110$ ($E_{T_i} = X \otimes X \otimes Z$)
yields $|100\rangle$. -/
theorem toy_qotpEnc_message :
    qotpEnc toySignerKey (ket (bits3 false true false)) = ket (bits3 true false false) := by
  rw [qotpEnc_ket]
  have hspin : (∏ i : Fin 3, bitSpin ((toySignerKey i).1 && bits3 false true false i)) = 1 := by
    simp [Fin.prod_univ_three]
  have hbits :
      (fun i : Fin 3 ↦ xor (bits3 false true false i) (toySignerKey i).2) =
        bits3 true false false := by
    exact fin3_bit_eq rfl rfl rfl
  rw [hspin, hbits, Complex.ofReal_one, one_smul]

/-- **QOTP Decryption in the Toy Example** (Section 9, lines 498–506):
decrypting $|e\rangle = |100\rangle$ under $T_i = 010110$ ($D_{T_i} = X \otimes X \otimes Z$)
recovers $|010\rangle = |P\rangle$. -/
theorem toy_qotpDec_encrypted :
    qotpDec toySignerKey (ket (bits3 true false false)) = ket (bits3 false true false) := by
  rw [← toy_qotpEnc_message, qotpDec_qotpEnc]

/-- At $\phi = \pi$, the single-qubit $U$-gate matrix $U(\pi/2, \pi, 0)$ equals
$\frac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix}$
(Section 9.1.1, lines 509–517). -/
theorem uGateSpecialMat_pi_eq :
    uGateSpecialMat Real.pi =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), -1; -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exp_I_mul_pi]

/-- Action of $U(\pi/2, \pi, 0)$ on the single-qubit basis vector $|0\rangle = \begin{bmatrix} 1 \\
0 \end{bmatrix}$: $U(\pi/2, \pi, 0)|0\rangle = \frac{1}{\sqrt{2}}\begin{bmatrix} 1 \\ -1
\end{bmatrix} = |-\rangle$ (Section 9.1.1, lines 518–525). -/
theorem uGateSpecialMat_pi_mulVec_ket0 :
    (uGateSpecialMat Real.pi).mulVec ![1, 0] =
      ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exp_I_mul_pi]

/-- Action of $U(\pi/2, \pi, 0)$ on the single-qubit basis vector $|1\rangle = \begin{bmatrix} 0 \\
1 \end{bmatrix}$: $U(\pi/2, \pi, 0)|1\rangle = \frac{1}{\sqrt{2}}\begin{bmatrix} -1 \\ -1
\end{bmatrix} = -|+\rangle$ (Section 9.1.1, lines 526–533; note that line 533 computes the column
vector $\frac{1}{\sqrt{2}}\begin{bmatrix} -1 \\ -1 \end{bmatrix}$ and writes $= |+\rangle$, omitting
the overall $-1$ sign). -/
theorem uGateSpecialMat_pi_mulVec_ket1 :
    (uGateSpecialMat Real.pi).mulVec ![0, 1] =
      ![-((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exp_I_mul_pi]

/-- Action of $E_{T_i}$ ($T_i = 010110$, $E_{T_i} = X \otimes X \otimes Z$) on all 8 computational
basis states $|b_0 b_1 b_2\rangle$ of `QubitSpace 3` (Section 9.1.2, lines 550–558):
- $E_{T_i}|000\rangle = |110\rangle$ (line 550)
- $E_{T_i}|100\rangle = |010\rangle$ (line 551)
- $E_{T_i}|010\rangle = |100\rangle$ (line 552)
- $E_{T_i}|110\rangle = |000\rangle$ (line 553)
- $E_{T_i}|001\rangle = -|111\rangle$ (line 554)
- $E_{T_i}|101\rangle = -|011\rangle$ (line 555)
- $E_{T_i}|011\rangle = -|101\rangle$ (line 556)
- $E_{T_i}|111\rangle = -|001\rangle$ (line 557). -/
theorem toy_qotpEnc_signer_basis :
    qotpEnc toySignerKey (ket (bits3 false false false)) = ket (bits3 true true false) ∧
    qotpEnc toySignerKey (ket (bits3 true false false)) = ket (bits3 false true false) ∧
    qotpEnc toySignerKey (ket (bits3 false true false)) = ket (bits3 true false false) ∧
    qotpEnc toySignerKey (ket (bits3 true true false)) = ket (bits3 false false false) ∧
    qotpEnc toySignerKey (ket (bits3 false false true)) = -ket (bits3 true true true) ∧
    qotpEnc toySignerKey (ket (bits3 true false true)) = -ket (bits3 false true true) ∧
    qotpEnc toySignerKey (ket (bits3 false true true)) = -ket (bits3 true false true) ∧
    qotpEnc toySignerKey (ket (bits3 true true true)) = -ket (bits3 false false true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [qotpEnc_ket]
    simp only [Fin.prod_univ_three, toySignerKey_zero, toySignerKey_one, toySignerKey_two,
      bits3_zero, bits3_one, bits3_two, Bool.and_self, Bool.and_false, Bool.false_and,
      bitSpin_false, bitSpin_true, mul_one, mul_neg, Complex.ofReal_one, Complex.ofReal_neg,
      one_smul, neg_one_smul]
    first
    | (congr 1; exact fin3_bit_eq rfl rfl rfl)
    | (congr 2; exact fin3_bit_eq rfl rfl rfl)

/-- Action of $E_{T_u}$ ($T_u = 100101$, $E_{T_u} = Z \otimes X \otimes X$) on all 8 computational
basis states $|b_0 b_1 b_2\rangle$ of `QubitSpace 3` (Section 9.1.3, Step 1, lines 574–581):
- $E_{T_u}|110\rangle = -|101\rangle$ (line 574)
- $E_{T_u}|010\rangle = |001\rangle$ (line 575)
- $E_{T_u}|100\rangle = -|111\rangle$ (line 576)
- $E_{T_u}|000\rangle = |011\rangle$ (line 577)
- $E_{T_u}|111\rangle = -|100\rangle$ (line 578)
- $E_{T_u}|011\rangle = |000\rangle$ (line 579)
- $E_{T_u}|101\rangle = -|110\rangle$ (line 580)
- $E_{T_u}|001\rangle = |010\rangle$ (line 581). -/
theorem toy_qotpEnc_verifier_basis :
    qotpEnc toyVerifierKey (ket (bits3 true true false)) = -ket (bits3 true false true) ∧
    qotpEnc toyVerifierKey (ket (bits3 false true false)) = ket (bits3 false false true) ∧
    qotpEnc toyVerifierKey (ket (bits3 true false false)) = -ket (bits3 true true true) ∧
    qotpEnc toyVerifierKey (ket (bits3 false false false)) = ket (bits3 false true true) ∧
    qotpEnc toyVerifierKey (ket (bits3 true true true)) = -ket (bits3 true false false) ∧
    qotpEnc toyVerifierKey (ket (bits3 false true true)) = ket (bits3 false false false) ∧
    qotpEnc toyVerifierKey (ket (bits3 true false true)) = -ket (bits3 true true false) ∧
    qotpEnc toyVerifierKey (ket (bits3 false false true)) = ket (bits3 false true false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [qotpEnc_ket]
    simp only [Fin.prod_univ_three, toyVerifierKey_zero, toyVerifierKey_one, toyVerifierKey_two,
      bits3_zero, bits3_one, bits3_two, Bool.and_self, Bool.and_false, Bool.false_and,
      bitSpin_false, bitSpin_true, mul_one, Complex.ofReal_one,
      Complex.ofReal_neg, one_smul, neg_one_smul]
    first
    | (congr 1; exact fin3_bit_eq rfl rfl rfl)
    | (congr 2; exact fin3_bit_eq rfl rfl rfl)

/-- **Exact 8-Amplitude Formula for $U(\pi/2, \pi, 0)^{\otimes 3}|010\rangle$**
(Section 9.1.2, lines 539–546): for every computational basis state $x \in \{0, 1\}^3$,
$(U(\pi/2, \pi, 0)^{\otimes 3}|010\rangle)_x = -\frac{1}{2\sqrt{2}}(-1)^{x_0 + x_2}$.
Note the exact overall $-1$ sign coming from $U|1\rangle = -|+\rangle$ (line 533), which is omitted
in lines 542–546 of the source. -/
theorem toy_uGateTensorOp_message_apply (x : Fin 3 → Bool) :
    (uGateTensorOp Real.pi toyMessageState).ofLp x =
      -(((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (bitSpin (x 0) : ℂ) * (bitSpin (x 2) : ℂ)) := by
  rw [toyMessageState_def, toyMessageBits_def, uGateTensorOp_def, qubitKronOp_ket_apply,
    Fin.prod_univ_three]
  simp only [bits3_zero, bits3_one, bits3_two]
  have h0 : finTwoEquiv.symm false = 0 := rfl
  have h1 : finTwoEquiv.symm true = 1 := rfl
  cases h_x0 : x 0 <;> cases h_x1 : x 1 <;> cases h_x2 : x 2 <;>
    simp only [h0, h1, uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
      uGateSpecialMat_apply_one_zero, uGateSpecialMat_apply_one_one, exp_I_mul_pi,
      bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg] <;>
    · rw [← inv_sqrt_two_cube]
      ring

/-- **Exact 8-Amplitude Formula for the Toy Signature State $|S\rangle$**
(Section 9.1.2, lines 539–559): for every computational basis state $x \in \{0, 1\}^3$,
$|S\rangle_x = (E_{T_i} U(\pi/2, \pi, 0)^{\otimes 3}|010\rangle)_x =
\frac{1}{2\sqrt{2}}(-1)^{x_0}$.
Because of the overall $-1$ sign from $U|1\rangle = -|+\rangle$ omitted on line 533, every
amplitude has the opposite global sign to the display on line 559. -/
theorem toy_qibsSignState_apply (x : Fin 3 → Bool) :
    (qibsSignState toySignerKey Real.pi toyMessageState).ofLp x =
      ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (bitSpin (x 0) : ℂ) := by
  rw [qibsSignState_def, qotpEnc_apply, toy_uGateTensorOp_message_apply, Fin.prod_univ_three]
  simp only [toySignerKey_zero, toySignerKey_one, toySignerKey_two, Bool.false_and, Bool.true_and,
    Bool.xor_false, Bool.xor_true, bitSpin_false, one_mul, Complex.ofReal_mul]
  cases x 0 <;> cases x 2 <;> simp

/-- **Exact 8-Amplitude Formula for Bob's Encrypted Signature $E_{T_u}|S\rangle$**
(Section 9.1.3, Step 1, lines 582–586): for every computational basis state $x \in \{0, 1\}^3$,
$(E_{T_u}|S\rangle)_x = \frac{1}{2\sqrt{2}}$, i.e. the exact uniform superposition
$+\frac{1}{2\sqrt{2}}\sum_{x \in \{0,1\}^3} |x\rangle$ (opposite global sign to line 583 due to
line 533). -/
theorem toy_verifier_encrypt_signature_apply (x : Fin 3 → Bool) :
    (qotpEnc toyVerifierKey (qibsSignState toySignerKey Real.pi toyMessageState)).ofLp x =
      ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [qotpEnc_apply, toy_qibsSignState_apply, Fin.prod_univ_three]
  simp only [toyVerifierKey_zero, toyVerifierKey_one, toyVerifierKey_two, Bool.false_and,
    Bool.true_and, Bool.xor_false, bitSpin_false, mul_one]
  cases x 0 <;> simp

/-- **Verifier Encryption of Signer Identity $|ID_A\rangle$ in Step 1** (Section 9.1.3, line 584):
encrypting $|ID_A\rangle = |011\rangle$ under Bob's secret key $T_u = 100101$ yields
$|EID_A\rangle = |000\rangle$. -/
theorem toy_verifier_encrypt_identity :
    qotpEnc toyVerifierKey (encodeIdentity toyIdA) = ket (bits3 false false false) := by
  rw [encodeIdentity_def, toyIdA_def]
  exact toy_qotpEnc_verifier_basis.2.2.2.2.2.1

/-- **SKG Decryption of Encrypted Identity $|EID_A\rangle$ in Step 2** (Section 9.1.3, line 597):
decrypting $|EID_A\rangle = |000\rangle$ under $D_{T_u}$ recovers $|ID_A\rangle = |011\rangle$. -/
theorem toy_skg_decrypt_identity :
    qotpDec toyVerifierKey (ket (bits3 false false false)) = encodeIdentity toyIdA := by
  rw [← toy_verifier_encrypt_identity, qotpDec_qotpEnc]

/-- **SKG Message Recovery in Step 2** (Section 9.1.3, lines 608–669):
applying `skgRecoverMessage toySignerKey Real.pi` to the toy signature state
$|S\rangle = \mathrm{qibsSignState}\ T_i\ \pi\ |010\rangle$ recovers $|P\rangle = |010\rangle$. -/
theorem toy_skg_recover_message :
    skgRecoverMessage toySignerKey Real.pi
      (qibsSignState toySignerKey Real.pi toyMessageState) = toyMessageState :=
  skgRecoverMessage_qibsSignState toySignerKey Real.pi toyMessageState

/-- **SKG Encrypted Response $|R\rangle$ in Step 2** (Section 9.1.3, line 672):
encrypting $|P\rangle = |010\rangle$ under $T_u = 100101$ yields $|R\rangle = |001\rangle$. -/
theorem toy_skg_encrypted_response :
    qotpEnc toyVerifierKey toyMessageState = ket (bits3 false false true) :=
  toy_qotpEnc_verifier_basis.2.1

/-- **Verifier Decryption of $|R\rangle$ in Step 3** (Section 9.1.3, line 674):
decrypting $|R\rangle = |001\rangle$ under $D_{T_u}$ yields $|010\rangle = |P\rangle$. -/
theorem toy_verifier_decrypt_response :
    qotpDec toyVerifierKey (ket (bits3 false false true)) = toyMessageState := by
  rw [← toy_skg_encrypted_response, qotpDec_qotpEnc]

/-- **End-to-End Toy Example Verification Theorem** (Sections 8 & 9.1, lines 444–451, 509–677):
on the 3-qubit toy instance `toyParams` ($ID_A = 011$, $T_i = 010110$, $T_u = 100101$, $\phi = \pi$)
and message $|P\rangle = |010\rangle$, the verifier's decrypted response equals $|P\rangle$ and
`qibsVerify toyParams (qibsSign toyParams toyMessageState)` holds. -/
theorem toy_qibs_end_to_end_verified :
    verifierDecryptResponse toyParams.verifierKey
      (skgEncryptResponse toyParams.verifierKey toyParams.signerKey toyParams.ϕ
        (verifierEncryptPair toyParams.verifierKey
          (qibsSign toyParams toyMessageState).signature
          (qibsSign toyParams toyMessageState).identityState)) = toyMessageState ∧
    qibsVerify toyParams (qibsSign toyParams toyMessageState) :=
  ⟨qibs_correctness toyParams toyMessageState, qibsVerify_qibsSign toyParams toyMessageState⟩

/-- **Pauli-$Y$ Attack Succeeds on the Section 8/9 Toy Instance** (Section 6, Theorem 2; Sections
8–9, lines 444–677): on the paper's own hardware-tested 3-qubit instance `toyParams` ($\phi = \pi$,
$T_i = 010110$, where $(T_i)_r.1 \ne (T_i)_r.2$ for every $r \in \mathrm{Fin}\,3$) and message
$|P\rangle = |010\rangle$, replacing $(|P\rangle, |S\rangle)$ by
$(Y^{\otimes 3}|P\rangle, Y^{\otimes 3}|S\rangle)$ produces a distinct message state
$Y^{\otimes 3}|P\rangle \ne |P\rangle$ that nevertheless passes exact verification
`qibsVerify toyParams`. -/
theorem toy_pauliY_attack_succeeds :
    qibsVerify toyParams
      ⟨pauliStringOp (constPauliString .Y) toyMessageState,
       pauliStringOp (constPauliString .Y) (qibsSign toyParams toyMessageState).signature,
       (qibsSign toyParams toyMessageState).identityState⟩ ∧
    pauliStringOp (constPauliString .Y) toyMessageState ≠ toyMessageState := by
  have hT : ∀ r : Fin 3, (toySignerKey r).1 ≠ (toySignerKey r).2 := by
    intro r
    fin_cases r <;> decide
  obtain ⟨_, _, hrec⟩ := pauliAttack_counterexample_at_pi toySignerKey hT toyMessageState
  refine ⟨?_, ?_⟩
  · simp only [qibsVerify_iff, qibsSign_identityState, qibsSign_signature,
      toyParams_signerKey, toyParams_ϕ, true_and]
    exact hrec
  · intro hEq
    have h0 := congrArg (fun ψ : QubitSpace 3 ↦ ψ.ofLp toyMessageBits) hEq
    rw [toyMessageState_def, pauliStringOp_const, qubitKronOp_ket_apply, ket_apply,
      Fin.prod_univ_three] at h0
    simp only [↓reduceIte, singlePauliMat_Y, toyMessageBits_def, bits3_zero, bits3_one,
      bits3_two] at h0
    have hf : finTwoEquiv.symm false = 0 := rfl
    have ht : finTwoEquiv.symm true = 1 := rfl
    rw [hf, ht, pauliYMat_apply_zero_zero, zero_mul, zero_mul] at h0
    exact zero_ne_one h0

end ToyExample

section SecureEmailApplication

variable {m : ℕ}

/-- **Secure Email Spoofing Prevention (Computational-Basis Unforgeability)**
(Section 10, lines 683–685, Figure 7): if an email sender has secret QOTP key $T_i$ and phase
$\phi$ with $\sin\phi \ne 0$ and $\cos\phi \ne 0$, then any email spoofing attempt generated
using a distinct key $T_j \ne T_i$ for a computational basis email message
$|P\rangle = \mathrm{ket}\,x$ produces an invalid signature tuple rejected by `qibsVerify`. -/
theorem qibs_email_spoofing_rejected_of_key_ne (params : QIBSKeys m)
    (T_j : QOTPKey m) (hkey : T_j ≠ params.signerKey)
    (hsin : Real.sin params.ϕ ≠ 0) (hcos : Real.cos params.ϕ ≠ 0) (x : Fin m → Bool) :
    ¬ qibsVerify params
      { message := ket x
        signature := qibsSignState T_j params.ϕ (ket x)
        identityState := encodeIdentity params.idBits } := by
  rw [qibsVerify_iff]
  intro ⟨_, hrec⟩
  exact qibs_unforgeability_ket_of_key_ne hkey hsin hcos x hrec

/-- **Secure Email Spoofing Prevention for All Phases under $Z$-Bit Mismatch**
(Section 10, lines 683–685): for EVERY phase $\phi \in \mathbb{R}$ (including $\phi = \pi$), any
spoofing key $T_j$ that differs from `params.signerKey` on the $Z$-bit of some qubit $r$ with
matching $X$-bit on qubit $r$ is strictly rejected by `qibsVerify` on every computational basis
email message $|P\rangle = \mathrm{ket}\,x$. -/
theorem qibs_email_spoofing_rejected_of_zBit_ne (params : QIBSKeys m)
    (T_j : QOTPKey m) (r : Fin m)
    (hz : (T_j r).1 ≠ (params.signerKey r).1) (hx : (T_j r).2 = (params.signerKey r).2)
    (x : Fin m → Bool) :
    ¬ qibsVerify params
      { message := ket x
        signature := qibsSignState T_j params.ϕ (ket x)
        identityState := encodeIdentity params.idBits } := by
  rw [qibsVerify_iff]
  intro ⟨_, hrec⟩
  exact qibs_unforgeability_ket_of_zBit_ne params.signerKey T_j params.ϕ r hz hx x hrec

/-- **Secure Email Spoofing Prevention (Information-Theoretic Expected Forgery Fidelity)**
(Section 10, lines 683–685): for any normalized quantum email message $|P\rangle$ and any candidate
spoofed signature state $|S'\rangle$ chosen without knowledge of the sender's uniform random QOTP
key $T_i \in \mathrm{QOTPKey}(m)$, the expected verification fidelity across all $4^m$ keys is
$\frac{1}{2^m}$. -/
theorem qibs_email_spoofing_expected_fidelity (ϕ : ℝ) {P S' : QubitSpace m}
    (hP : IsNormalizedState P) (hS' : IsNormalizedState S') :
    ((4 : ℝ) ^ m)⁻¹ * (∑ T_i : QOTPKey m, ‖⟪P, skgRecoverMessage T_i ϕ S'⟫_ℂ‖ ^ 2) =
      ((2 : ℝ) ^ m)⁻¹ :=
  qibs_expected_forgery_fidelity_eq_inv_two_pow ϕ hP hS'

/-- **Secure Email Spoofing Prevention (Exact Forgery Probability Bound)**
(Section 10, lines 683–685): for any normalized quantum email message $|P\rangle$ and any
normalized candidate spoofed signature state $|S'\rangle$ chosen without knowledge of the sender's
uniform random QOTP key $T_i \in \mathrm{QOTPKey}(m)$, the fraction of keys under which SKG
recovers $|P\rangle$ exactly is at most $\frac{1}{2^m}$. -/
theorem qibs_email_spoofing_exact_prob_le (ϕ : ℝ) {P S' : QubitSpace m}
    (hP : IsNormalizedState P) (hS' : IsNormalizedState S')
    [DecidablePred (fun T_i : QOTPKey m ↦ skgRecoverMessage T_i ϕ S' = P)] :
    ((Finset.univ.filter (fun T_i : QOTPKey m ↦ skgRecoverMessage T_i ϕ S' = P)).card : ℝ) /
      (4 : ℝ) ^ m ≤ ((2 : ℝ) ^ m)⁻¹ :=
  qibs_exact_forgery_prob_le_inv_two_pow ϕ hP hS'

/-- **Secure Email Message Tampering Detection** (Section 10, lines 685–686):
when an email message $|P\rangle$ is honestly signed as
`(P, S, ID_i) = qibsSign params P`, any unauthorized modification of the email content during
transit to $P' \ne P$ invalidates the signature upon verification (`¬ qibsVerify params`). -/
theorem qibs_email_message_tampering_rejected (params : QIBSKeys m)
    (P P' : QubitSpace m) (hP : P' ≠ P) :
    ¬ qibsVerify params
      { (qibsSign params P) with message := P' } := by
  rw [qibsVerify_iff]
  intro ⟨_, hrec⟩
  simp only [qibsSign_signature, skgRecoverMessage_qibsSignState] at hrec
  exact hP hrec.symm

/-- **Secure Email Signature Tampering Detection** (Section 10, lines 685–686):
for any email message $|P\rangle$, the honest signature state
$S = \mathrm{qibsSignState}\ T_i\ \phi\ P$ is unique; any modification of the signature state
in transit to $S' \ne S$ is rejected by `qibsVerify params`. -/
theorem qibs_email_signature_tampering_rejected (params : QIBSKeys m)
    (P S' : QubitSpace m) (hS : S' ≠ (qibsSign params P).signature) :
    ¬ qibsVerify params
      { (qibsSign params P) with signature := S' } := by
  intro hver
  simp only [qibsSign_message, qibsSign_identityState] at hver
  rw [qibsSign_signature] at hS
  exact hS ((qibs_undeniability_iff params P S').mp hver)

/-- **Secure Email Sender-Identity Tampering Detection** (Section 10, lines 683–686):
any modification of the sender's identity state in transit to $ID' \ne |ID_i\rangle$ is rejected
by `qibsVerify params`. -/
theorem qibs_email_identity_tampering_rejected (params : QIBSKeys m)
    (P ID' : QubitSpace m) (hID : ID' ≠ encodeIdentity params.idBits) :
    ¬ qibsVerify params
      { (qibsSign params P) with identityState := ID' } := by
  rw [qibsVerify_iff]
  intro ⟨hid, _⟩
  exact hID hid

end SecureEmailApplication

end Papers.arxiv_2403_18247

end
