# An Experimentally Validated Feasible Quantum Protocol for Identity-Based Signature with Application to Secure Email Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai, Sourav Mukhopadhyay
- **Source**: `arXiv:2403.18247v1` ([https://arxiv.org/abs/2403.18247](https://arxiv.org/abs/2403.18247))
- **Namespace**: `Papers.arxiv_2403_18247`

## Overview and Scope

This directory contains a Lean 4 formalization of `arXiv:2403.18247v1` proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems. The
formalization builds on the canonical multi-qubit Hilbert space `QuantumInformation.QubitSpace m`
(`EuclideanSpace ℂ (Fin m → Bool)`), canonical Pauli-string carriers
`QuantumInformation.SinglePauli` and `QuantumInformation.PauliString`, and the shared
Boykin–Roychowdhury Quantum One-Time Pad module
`PaperLib.LinearAlgebra.QuantumInformation.OneTimePad`.

All mathematical definitions, protocol stages, correctness theorems, security analyses (including
explicit counterexamples to edge cases in Theorems 1 and 2 together with their sharp operator-level,
computational-basis, and information-theoretic repairs; see `## Formalization Notes`), Table 1 efficiency
comparisons, the exact 3-qubit circuit instance from Sections 8–9, and the Section 10 secure email
authenticity and integrity properties are formalized. Empirical simulator and hardware benchmark
plots reported in Section 8 (10,000 QASM runs and 89.2% success rate over 1,024 runs on IBM Q Lima)
are experimental statistics rather than mathematical theorems; the underlying 3-qubit circuit instance
is verified algebraically in `EfficiencyAndToyExample.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1: Quantum One-Time Pad (shared foundation) | `PaperLib/LinearAlgebra/QuantumInformation/OneTimePad.lean` | `qubitKronOp`, `productState`, `QOTPKey`, `qotpSingleMat`, `qotpSingleDecMat`, `qotpEnc`, `qotpDec`, `qotpLinearIsometryEquiv`, `sum_qotpEnc_comp_qotpDec_eq_smul_id`, `qotp_information_theoretic_security`, `qotp_indistinguishable_of_isDensityOperator` |
| Sections 3–5: QOTP Key Interfaces, $U$-Gate, QIBS Protocol & Correctness | `Papers/arxiv_2403_18247/Defs.lean` | `ValidKeyLength`, `FlatKey`, `flatKeyEquiv`, `truncateKey`, `qibs_qotp_security`, `qibs_qotp_indistinguishable`, `uGateMat`, `uGateMat_mem_unitaryGroup`, `uGateMat_det`, `uGateSpecialMat`, `uGateMat_pi_div_two_zero`, `uGateTensorOp`, `uGateTensorInvOp`, `uGateTensorLinearIsometryEquiv`, `IsValidPhase`, `QIBSKeys`, `encodeIdentity`, `qibsSignOp`, `qibsSignState`, `QIBSSignature`, `qibsSign`, `verifierEncryptPair`, `skgDecryptPair`, `skgRecoverMessage`, `skgEncryptResponse`, `verifierDecryptResponse`, `qibsVerify`, `qibs_correctness`, `qibsVerify_qibsSign`, `qibs_standing_hypotheses_nonvacuous` |
| Section 6, Theorem 1: Undeniability & Unforgeability | `Papers/arxiv_2403_18247/Unforgeability.lean` | `qibs_undeniability_iff`, `qibs_undeniability_unique_signature`, `pauliZMatC_mul_uGateSpecialMat_add_pi`, `unforgeability_phase_shift_counterexample`, `unforgeability_same_phase_xBit_counterexample`, `unforgeability_same_phase_xzBit_counterexample`, `unforgeability_same_key_minus_state_counterexample`, `unforgeability_same_key_minus_state_valid_counterexample`, `singleSignMat_eq_smul_iff`, `qibsSignOp_ne_smul_of_not_phaseShift`, `qibs_unforgeability_exists_msg_rejected`, `qibs_unforgeability_ket_of_key_eq_phase_ne`, `qibs_unforgeability_ket_of_zBit_ne`, `qibs_unforgeability_ket_of_xBit_ne`, `qibs_unforgeability_ket_of_key_ne`, `sum_norm_sq_inner_skgRecoverMessage_eq`, `qibs_expected_forgery_fidelity_eq_inv_two_pow`, `qibs_exact_forgery_prob_le_inv_two_pow` |
| Section 6, Theorem 2: Communicative Pauli Operator Attack | `Papers/arxiv_2403_18247/PauliAttack.lean` | `singlePauliMat`, `constPauliString`, `pauliStringOp`, `singlePauli_toOp_eq_qubitKronOp`, `pauliStringOp_eq_foldr_singlePauli_toOp`, `singlePauli_mul_uGateSpecialMat_ne`, `pauliYMat_mul_uGateSpecialMat_zero_comm`, `pauliYMat_mul_uGateSpecialMat_pi`, `pauliAttack_counterexample_at_pi`, `pauliAttack_X_counterexample_at_pi_div_two`, `pauliAttack_XZ_ne_smul_all_phase`, `pauliAttack_repaired_ne_smul_of_ne_pi`, `pauliStringAttack_operator_ne_smul_of_ne_pi`, `qibs_pauliStringAttack_ket_rejected_of_hasZ`, `qibs_pauliStringAttack_ket_rejected_of_hasY_ne_pi`, `qibs_pauliStringAttack_ket_rejected_of_hasX_cos_ne_zero`, `qibs_pauliZAttack_ket_rejected`, `qibs_pauliYAttack_ket_rejected_of_ne_pi`, `qibs_pauliXAttack_ket_rejected_of_cos_ne_zero` |
| Sections 7–10: Efficiency Analysis, 3-Qubit Toy Example & Secure Email | `Papers/arxiv_2403_18247/EfficiencyAndToyExample.lean` | `initCommQubits`, `signVerifyCommQubits`, `totalCommQubits`, `initCommQubits_add_signVerifyCommQubits`, `totalCompCost`, `totalCompCost_eq_phase_sum`, `totalCommQubits_lt_xin2019`, `totalCommQubits_lt_xin2020a`, `totalCommQubits_lt_chen2018`, `totalCompCost_lt_xin2019`, `totalCompCost_lt_chen2018`, `toyParams`, `toy_qotpEnc_message`, `toy_qotpDec_encrypted`, `uGateSpecialMat_pi_mulVec_ket0`, `uGateSpecialMat_pi_mulVec_ket1`, `toy_uGateTensorOp_message_apply`, `toy_qibsSignState_apply`, `toy_verifier_encrypt_signature_apply`, `toy_qotpEnc_signer_basis`, `toy_qotpEnc_verifier_basis`, `toy_qibs_end_to_end_verified`, `toy_pauliY_attack_succeeds`, `qibs_email_spoofing_rejected_of_key_ne`, `qibs_email_spoofing_rejected_of_zBit_ne`, `qibs_email_spoofing_expected_fidelity`, `qibs_email_spoofing_exact_prob_le`, `qibs_email_message_tampering_rejected`, `qibs_email_signature_tampering_rejected`, `qibs_email_identity_tampering_rejected` |

## Formalization Notes

The notes below record statement and calculation discrepancies identified in the compiled source of
`arXiv:2403.18247v1` (*"An Experimentally Validated Feasible Quantum Protocol for Identity-Based
Signature with Application to Secure Email Communication"* by Tapaswini Mohanty, Vikas Srivastava,
Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai, and Sourav Mukhopadhyay), together with the
corresponding standard-Lean-axioms counterexamples and sharp amended theorems in
`namespace Papers.arxiv_2403_18247`.

---

### 1. Section 6, Theorem 1 (`main.tex:352–356`): Edge Cases in the Deterministic Unforgeability Step

- **Source location (`arXiv:2403.18247v1`)**: Section 6 (*Security Analysis*), Theorem 1
  (*Unforgeability*), `main.tex:352–356`:
  > *"$Alice_j$ is having $T_j$ as the shared key and $\phi^{'}$ as the shared secret value
  > between him and SKG. He has to use $T_j$ and $\phi^{'}$ to encrypt $|P\rangle$ which yields
  > $|S'\rangle = E_{T_j}((U(\pi/2,\phi^{'},0))^{\otimes m}|P\rangle)$. ... Now the decryption of
  > $|S'\rangle$ using $T_i$ and $\phi$ will produce a value $|P'\rangle$ which is not equal to
  > $|P\rangle$ since $|S'\rangle$ was encrypted using $T_j$ and $\phi^{'}$."*
  (Note also the minor typographical slip on line 354 writing $\phi'$ instead of $\phi$ in "uses
  $T_i$ associated to $|ID_i\rangle$ and $\phi'$ for decrypting $|S'\rangle$", immediately
  corrected in the next sentence to "$T_i$ and $\phi$".)
- **Mathematical observation**:
  While Theorem 1's information-theoretic security conclusion (via Boykin and Roychowdhury, 2003)
  holds unconditionally over uniformly random unknown keys $T_i \in \{0,1\}^{2m}$, the literal
  deterministic assertion that every distinct parameter pair $(T_j, \phi') \ne (T_i, \phi)$ yields
  $|P'\rangle \ne |P\rangle$ on every message $|P\rangle$ admits four exact counterexample families
  inside the valid phase domain $\phi, \phi' \in (0, 2\pi)$:
  1. **Phase shift compensated by $Z$-key flip**: since
     $Z \cdot U(\pi/2, \phi + \pi, 0) = U(\pi/2, \phi, 0)$, choosing $\phi = \pi/2$,
     $\phi' = 3\pi/2$, and $T_j = \mathrm{flipZBitsKey}(T_i)$ gives
     $E_{T_j} U(\pi/2, \phi', 0)^{\otimes m} = E_{T_i} U(\pi/2, \phi, 0)^{\otimes m}$ identically
     on all $m$-qubit messages $|P\rangle$.
  2. **Same-phase $X$-key flip at $\phi = \pi$**: at $\phi = \pi \in (0, 2\pi)$, flipping all
     $X$-bits fixes the computational basis state $\bigotimes_r |!(T_i)_r.1\rangle$.
  3. **Same-phase $XZ$-key flip at $\phi = \pi/2$**: on $m = 2$ qubits at $\phi = \pi/2$, flipping
     both bits on both qubits yields single-qubit recovery matrix $-iZ$, whose eigenvalues
     $(-i)(+i) = 1$ fix $|01\rangle$.
  4. **Same-key phase-invariant minus state**: $U(\pi/2, \phi, 0)|-\rangle = |0\rangle$ is
     independent of $\phi$, so $|P\rangle = |-\rangle^{\otimes m}$ yields identical signatures for
     every pair of valid phases $\phi, \phi' \in (0, 2\pi)$ when $T_j = T_i$.
- **Lean 4 counterexamples (`Papers/arxiv_2403_18247/Unforgeability.lean`)**:
  - `pauliZMatC_mul_uGateSpecialMat_add_pi`, `qotpSingleMat_not_zBit_mul_uGateSpecialMat_add_pi`,
    `unforgeability_phase_shift_counterexample`
  - `unforgeability_same_phase_xBit_counterexample`
  - `unforgeability_same_phase_xzBit_counterexample`
  - `unforgeability_same_key_minus_state_counterexample`,
    `unforgeability_same_key_minus_state_valid_counterexample`
- **Lean 4 sharp amended theorems (`Papers/arxiv_2403_18247/Unforgeability.lean`)**:
  - **Exact operator-level classification up to global phase**: `singleSignMat_eq_smul_iff`,
    `qibsSignOp_ne_smul_of_not_phaseShift`, `qibs_unforgeability_exists_msg_rejected` — for
    $m \ge 1$ and $\phi, \phi' \in (0, 2\pi)$, unless $(T_j, \phi') = (T_i, \phi)$ or
    $(T_j, \phi') = (\mathrm{flipZBitsKey}(T_i), \phi \pm \pi)$, the signing operators are not
    scalar multiples and there exists a normalized message $|P\rangle$ strictly rejected by SKG.
  - **Sharp computational-basis unforgeability**:
    - `qibs_unforgeability_ket_of_key_eq_phase_ne` ($T_j = T_i$, $\phi' \ne \phi$ in $(0, 2\pi)$),
    - `qibs_unforgeability_ket_of_zBit_ne` ($Z$-bit differs with equal $X$-bit, all $\phi \in \mathbb{R}$),
    - `qibs_unforgeability_ket_of_xBit_ne` ($X$-bit differs with equal $Z$-bit, $\phi \in (0, 2\pi) \setminus \{\pi\}$),
    - `qibs_unforgeability_ket_of_key_ne` (any $T_j \ne T_i$ when $\sin\phi \ne 0$ and $\cos\phi \ne 0$).
  - **Boykin–Roychowdhury information-theoretic security**:
    - `sum_norm_sq_inner_skgRecoverMessage_eq` and `qibs_expected_forgery_fidelity_eq_inv_two_pow`
      (expected verification fidelity across all $4^m$ keys is exactly $2^{-m}$),
    - `qibs_exact_forgery_prob_le_inv_two_pow` (exact forgery acceptance probability is $\le 2^{-m}$).

---

### 2. Section 6, Theorem 2 (`main.tex:365–372`): Pauli-$Y$ Attack at $\phi = \pi$ and Pauli-$X$ Attack at $\phi = \pi/2$

- **Source location (`arXiv:2403.18247v1`)**: Section 6 (*Security Analysis*), Theorem 2
  (*Resistance to communicative Pauli operator attack*), `main.tex:365–372`:
  > *"Suppose an attacker wants to forge the signature pair $(|P\rangle, |S\rangle, |ID_i\rangle)$
  > using the Pauli operator, then he applies a non-trivial Pauli operator $V$ (says), then the
  > signature changes to $(V|P\rangle, V|S\rangle, |ID_i\rangle)$. But
  > $V|S\rangle \equiv E_{T_u} V U(|P\rangle) \neq E_{T_u} U(V(|P\rangle))$. Thus, this signature
  > pair is invalid."*
  (Note also the minor key-index typo writing $T_u$ instead of the signer's key $T_i$ on lines
  369–370.)
- **Mathematical observation**:
  1. At the gate level, $V \cdot U(\pi/2, \phi, 0) \ne U(\pi/2, \phi, 0) \cdot V$ holds for all
     $V \in \{X, Y, Z\}$ and all $\phi \in (0, 2\pi)$ (`singlePauli_mul_uGateSpecialMat_ne`).
  2. However, at $\phi = \pi \in (0, 2\pi)$ (the exact phase used in the paper's Sections 8–9
     instance), $Y \cdot U(\pi/2, \pi, 0) = -U(\pi/2, \pi, 0) \cdot Y$ anticommutes. On every qubit
     where $(T_i)_r.1 \ne (T_i)_r.2$ ($E_{(T_i)_r} \in \{X, Z\}$, which holds on all three qubits of
     the Section 9 toy key $T_i = 010110$), $Y$ also anticommutes with $E_{(T_i)_r}$; the two sign
     flips cancel so $Y^{\otimes m}$ commutes identically with $E_{T_i} U(\pi/2, \pi, 0)^{\otimes m}$,
     and $(Y^{\otimes m}|P\rangle, Y^{\otimes m}|S\rangle, |ID_i\rangle)$ passes exact verification.
  3. At $\phi = \pi/2 \in (0, 2\pi)$ (where $\cos\phi = 0$), with $m = 2$, $T_i = 0$, and
     $|P\rangle = |01\rangle$, $U^\dagger X U = -Y$ produces opposite phases $(-i)(+i) = 1$ on
     $|0\rangle$ and $|1\rangle$, so $(X^{\otimes 2}|01\rangle, X^{\otimes 2}|S\rangle, |ID_i\rangle)$
     passes exact verification while $X^{\otimes 2}|01\rangle \ne |01\rangle$.
- **Lean 4 counterexamples (`Papers/arxiv_2403_18247/PauliAttack.lean`, `EfficiencyAndToyExample.lean`)**:
  - `pauliYMat_mul_uGateSpecialMat_pi`, `pauliAttack_counterexample_at_pi`
  - `toy_pauliY_attack_succeeds` (direct instantiation on the paper's own Section 8/9 toy instance)
  - `pauliAttack_X_counterexample_at_pi_div_two`
- **Lean 4 sharp amended theorems (`Papers/arxiv_2403_18247/PauliAttack.lean`)**:
  - **Projective operator non-commutation up to arbitrary global scalar $c \in \mathbb{C}$**:
    - `pauliAttack_XZ_ne_smul_all_phase` ($V \in \{X, Z\}$, all $\phi \in \mathbb{R}$, all $c \in \mathbb{C}$),
    - `pauliAttack_repaired_ne_smul_of_ne_pi` (all $V \ne I$, all $\phi \in (0, 2\pi) \setminus \{\pi\}$, all $c \in \mathbb{C}$),
    - `pauliStringAttack_operator_ne_smul_of_ne_pi` (any nontrivial multi-qubit Pauli string
      `p : PauliString (Fin m)`, all $\phi \in (0, 2\pi) \setminus \{\pi\}$, all $c \in \mathbb{C}$).
  - **Multi-qubit computational-basis rejection**:
    - `qibs_pauliStringAttack_ket_rejected_of_hasZ` (and `qibs_pauliZAttack_ket_rejected`, all $\phi \in \mathbb{R}$),
    - `qibs_pauliStringAttack_ket_rejected_of_hasY_ne_pi` (and `qibs_pauliYAttack_ket_rejected_of_ne_pi`, $\phi \in (0, 2\pi) \setminus \{\pi\}$),
    - `qibs_pauliStringAttack_ket_rejected_of_hasX_cos_ne_zero` (and `qibs_pauliXAttack_ket_rejected_of_cos_ne_zero`, $\cos\phi \ne 0$).

---

### 3. Section 9.1 (`main.tex:533, 545–546, 552–554, 559, 583, 610, 635, 664`): Intermediate Sign and Display Slips in the 3-Qubit Toy Example

- **Source location (`arXiv:2403.18247v1`)**: Section 9.1 (*Toy Example — QIBS*), `main.tex`:
  1. **Line 533 (propagating to lines 545–546, 559, 583, 664)**:
     $U(\pi/2, \pi, 0)|1\rangle = \frac{1}{\sqrt{2}}\begin{bmatrix} -1 \\ -1 \end{bmatrix} = -|+\rangle$
     is written as $|+\rangle$, dropping an overall $-1$ global phase. Consequently, the true
     intermediate states $U^{\otimes 3}|010\rangle$, $|S\rangle = E_{T_i} U^{\otimes 3}|010\rangle$,
     and $|T\rangle = E_{T_u}|S\rangle$ carry the opposite overall sign from the displays on lines
     545–546, 559, and 583 (in particular $|T\rangle = +\frac{1}{2\sqrt{2}}\sum_x |x\rangle$),
     while the matrix-vector product on lines 639–664 using the paper's unsigned $|v\rangle$
     evaluates to $-|010\rangle$ rather than $+|010\rangle$ (with the exact signed $|S\rangle$,
     SKG recovers $+|010\rangle$ directly).
  2. **Lines 552 and 554**: the intermediate tensor expressions for $E_{T_i}|010\rangle$ and
     $E_{T_i}|001\rangle$ swap the second and third qubit inputs
     ($X|0\rangle \otimes X|0\rangle \otimes Z|1\rangle$), although the resulting kets $|100\rangle$
     and $-|111\rangle$ match the true action of $X \otimes X \otimes Z$.
  3. **Line 610**: writes $\bigotimes_{i=1}^3 Z^{k_{2i-1}} X^{k_{2i}} = X \otimes Z \otimes Z$ for
     $T_i = 010110$, whereas $(k_1,k_2)=(0,1)$, $(k_3,k_4)=(0,1)$, $(k_5,k_6)=(1,0)$ yields
     $X \otimes X \otimes Z$.
  4. **Line 635**: the last term of $|v\rangle$ is written $-\ket{111}$ instead of $+\ket{111}$
     (the column vector on line 657 correctly has $+1$).
- **Lean 4 verification (`Papers/arxiv_2403_18247/EfficiencyAndToyExample.lean`)**:
  - `uGateSpecialMat_pi_mulVec_ket0`, `uGateSpecialMat_pi_mulVec_ket1`
  - `toy_uGateTensorOp_message_apply`, `toy_qibsSignState_apply`,
    `toy_verifier_encrypt_signature_apply`
  - `toy_qotpEnc_signer_basis`, `toy_qotpEnc_verifier_basis`
  - `toy_skg_recover_message`, `toy_qibs_end_to_end_verified`

## Source & Attribution

- **Title**: *An Experimentally Validated Feasible Quantum Protocol for Identity-Based Signature with Application to Secure Email Communication*
- **Authors**: Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai, and Sourav Mukhopadhyay
- **Source**: [https://arxiv.org/abs/2403.18247](https://arxiv.org/abs/2403.18247) (`arXiv:2403.18247v1`, submitted 27 March 2024)
- **Copyright**: Copyright © 2024 Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai, and Sourav Mukhopadhyay. Retained under the license below.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical summary: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  - Full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the `CC BY 4.0` Legal Code, the original work and this adaptation are provided "AS IS" and "AS AVAILABLE", without representations or warranties of any kind.
- **Modification and Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2403_18247/` (and `Papers/arxiv_2403_18247.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:2403.18247v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or may be construed as permission to assert or imply that the original authors or Licensor are connected with, sponsor, endorse, or grant official status to this adaptation.
