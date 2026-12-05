# Quantum-Enhanced Secure Approval Voting Protocol (`arXiv:2406.19730`)

Lean 4 (`v4.36.0`) formalization of Saiyam Sakhuja and S. Balakrishnan,
*"Quantum-Enhanced Secure Approval Voting Protocol"* (`arXiv:2406.19730`). All formalized
theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Quantum-Enhanced Secure Approval Voting Protocol*
- **Author(s)**: Saiyam Sakhuja, S. Balakrishnan
- **Copyright**: Copyright © 2024 Saiyam Sakhuja, S. Balakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19730 (`arXiv:2406.19730`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, quantum-circuit constructions, protocol
mechanics, security properties, and theoretical readout-noise susceptibility arguments in Sections
1–6 of `main.tex`, built on canonical `Mathlib`, `Cslib`,
`CslibFrontier`, and `PaperLib` carriers (`EuclideanSpace ℂ`, `Matrix.unitaryGroup`,
`Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad`,
`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`,
`CslibFrontier.Crypto.Protocols.Quantum.OneTimePad`,
`CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound`,
`PaperLib.LinearAlgebra.Matrix.Pauli`,
`PaperLib.LinearAlgebra.Matrix.WalshHadamard`, `PaperLib.LinearAlgebra.Matrix.Permutative.Grover`,
and `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`). Amplitude encoding requires a nonempty
approval set (`IsValidBallot`) so `1 / √|S_v|` is well-defined, and the qubit-count requirement is
formalized as `requiredQubits N := Nat.clog 2 N` (matching `n ≥ log₂ N` in `main.tex:122, 164,
178`). Experimental IBM Quantum hardware measurements and Qiskit simulation plots in Sections 6–7
(`ibm_nairobi`, `ibm_perth`, `ibm_lagos`) are empirical hardware runs rather than mathematical
claims and are outside the scope of formal proof, while the paper's theoretical measurement-error
susceptibility analysis (`main.tex:211`) is formalized in full.

## Module Overview

- `Papers/arxiv_2406_19730/Defs.lean`: approval voting ballots, tallies, and winners; qubit count
  `requiredQubits N = ⌈log₂ N⌉`; `n`-qubit Hilbert space `QubitState n`; computational basis kets;
  gate action; Born probabilities; `amplitudeEncode`; and single- and two-qubit quantum gates.
- `Papers/arxiv_2406_19730/AmplitudeEncoding.lean`: amplitude encoding normalization, support,
  Born-rule probabilities, phase-invariant injectivity, overlap formula, general unitary
  signature/entanglement roundtrip recovery, four-candidate Table 1 & Eq. (1), two-qubit
  entanglement criterion, and single-copy measurement bounds.
- `Papers/arxiv_2406_19730/GroverSearch.lean`: Grover search operator (`Matrix.groverMatrix`),
  exact `k`-iteration rotation formula `G^k |s⟩ = sin((2k+1)θ)|w⟩ + cos((2k+1)θ)|s_⊥⟩`, and exact
  probability-`1` single-iteration search on a `4`-entry database.
- `Papers/arxiv_2406_19730/CryptoLedger.lean`: QRNG binary one-time pad encryption (`K_{AB}`,
  `K_{AC}`) with exact recovery and Shannon perfect secrecy, plus hash-linked `BlockNode` ledger
  validity and tamper-evidence under collision-free hashing.
- `Papers/arxiv_2406_19730/ProtocolSecurity.lean`: three-party protocol state machine
  (`initVoter`, `submitAndScrutinize`, `tallyVote`), inductive invariants, formal theorems for all
  six security properties of Section 3, Quantum One-Time Pad (Pauli twirling over `PauliOp`) vs.
  four-Bell encryption analysis, and an unconditional concrete end-to-end non-vacuity witness.
- `Papers/arxiv_2406_19730/NoiseAnalysis.lean`: independent symmetric bit-flip readout channel,
  exact `|10⟩` noise-state transition formula for Alice's `'1101'` vote, strict susceptibility
  inequality (`|00⟩`, `|11⟩` vs. `|01⟩`), strict monotonicity, and linear-regime error bound.
- `Papers/arxiv_2406_19730.lean`: root re-export umbrella module.

## Main Results Correspondence

| Paper section (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2406_19730` |
| :--- | :--- |
| §1 Approval voting (`main.tex:87, 145`) | `ApprovalBallot`, `approvalTally`, `IsApprovalWinner`, `approvalTally_comp_equiv`, `exists_approvalWinner` |
| §2.2 / §4 / §5.1 Qubit count (`main.tex:122, 164, 178`) | `requiredQubits`, `le_two_pow_requiredQubits`, `requiredQubits_le_iff`, `logb_two_le_requiredQubits`, `lt_logb_two_of_lt_requiredQubits`, `requiredQubits_four` |
| §2.2 / §5.1 Amplitude encoding (`main.tex:123, 180`) | `amplitudeEncode`, `amplitudeEncode_support_iff`, `norm_amplitudeEncode`, `bornProb_amplitudeEncode_candidate`, `sum_bornProb_amplitudeEncode`, `amplitudeEncode_injective_up_to_phase` |
| §2.2–§2.3 Unitary signing & entanglement (`main.tex:124–144`) | `quantum_vote_roundtrip`, `tampered_state_recovery_iff` |
| §2.1–§2.3 QRNG keys `K_{AB}, K_{AC}` (`main.tex:114, 125–126, 142–144`) | `otpEncrypt`, `otpDecrypt`, `otpDecrypt_otpEncrypt`, `otpEncrypt_perfect_secrecy`, `otpEncrypt_plaintext_indistinguishable`, `qrngKeyScheme`, `qrngKeyScheme_ciphertextDist_uniform`, `qrngKeyScheme_perfectlySecret` |
| §2.3 Grover database search (`main.tex:138`) | `groverIterate`, `groverIterate_mem_unitaryGroup`, `groverIterate_pow_uniform`, `grover_success_prob`, `grover_four_exact_one_iteration`, `grover_database_query_prob`, `grover_database_search_success` |
| §2.3 Quantum blockchain (`main.tex:139–141`) | `BlockNode`, `IsValidChain`, `isValidChain_append_node`, `validChain_unique_of_injective_hash`, `validChain_tamper_changes_tip` |
| §3 Six security properties (`main.tex:149–160`) | `protocol_eligibility`, `protocol_non_reusability`, `protocol_verifiability`, `protocol_binding_honest_recovery`, `protocol_fairness_ledger_blindness`, `protocol_anonymity_and_tallyman_linkability`, `pauliTwirlDensity_eq_maximally_mixed`, `quantum_otp_decrypt_encrypt`, `quantum_otp_perfect_hiding`, `no_four_key_private_quantum_channel_two_qubits` |
| §4–§5 Table 1 & Eq. (1) (`main.tex:164, 180–205`) | `aliceFourCandidateBallot`, `table1_basis_correspondence`, `aliceFourCandidate_eq1`, `aliceFourCandidate_bornProbs`, `aliceFourCandidate_bell_signature_roundtrip`, `aliceFourCandidate_bell_entangled` |
| §6 Readout-noise susceptibility (`main.tex:211`) | `readoutTransitionProb`, `sum_readoutTransitionProb_eq_one`, `noise10_00_11_strictly_more_susceptible_than_01`, `noisyOutcomeProb_alice_10`, `noisyOutcomeProb_alice_10_strictMono`, `noisyOutcomeProb_alice_10_linear_approx` |
| End-to-end non-vacuity witness | `protocol_nonvacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2406.19730` (`main.tex`), three
mathematical claims in the prose required sharper conditions or clarification, each backed by
compiling Lean witness theorems proved under standard Lean axioms:

1. **Bell-state preparation does not entangle every approval ballot (`main.tex:164, 207`)**:
   Section 4 states that after amplitude encoding, Alice prepares a Bell state to induce
   entanglement. While `bellCircuit = CNOT (H ⊗ I)` produces a genuinely entangled state on Alice's
   `'1101'` example (`Papers.arxiv_2406_19730.aliceFourCandidate_bell_entangled`) and on all four
   computational basis states (`Papers.arxiv_2406_19730.bellState_not_isProductState2`), applying
   `bellCircuit` to the valid approval ballot `'1100'` yields the separable product state
   `|+⟩ ⊗ |+⟩`, witnessed by `Papers.arxiv_2406_19730.bellCircuit_not_always_entangling`.
2. **Single-copy measurement obstruction (`main.tex:144, 164`)**: Section 4 describes Bob measuring
   the two recovered qubits to obtain Alice's approval vote. Because `N = 4` candidates admit `15`
   valid nonempty approval ballots while a single `2`-qubit computational-basis measurement has
   only `4` outcomes, no single-shot deterministic decoder can recover all valid ballots
   (`Papers.arxiv_2406_19730.single_shot_no_deterministic_decoder_four`), and any two ballots
   sharing an approved candidate are non-orthogonal
   (`Papers.arxiv_2406_19730.overlapping_ballots_not_orthogonal`). Faithful ballot recovery
   therefore requires repeated independent copies/shots (matching the 1024-shot Qiskit experiment
   of Section 6).
3. **Trust and blinding boundaries for anonymity and pre-key-release fairness (`main.tex:112–114, 142–145, 153, 158, 164`)**:
   - Hashing unique IDs hides voter identities from the public blockchain and scrutineer
     `Charlie_i`, but because tallyman Bob assigns unique IDs, knows the hash function, shares
     `K_{AB}`, and decrypts Alice's qubits, Bob retains exact identity linkage
     (`Papers.arxiv_2406_19730.protocol_anonymity_and_tallyman_linkability`).
   - Prior to Alice releasing her decryption key, encrypting the quantum ballot with a uniformly
     random `n`-qubit Pauli operator (`PauliOp` / `CslibFrontier` `OneTimePad`) twirls every state
     to the maximally mixed state `(Tr ρ / 2^n) I`
     (`Papers.arxiv_2406_19730.pauliTwirlDensity_eq_maximally_mixed`,
     `Papers.arxiv_2406_19730.quantum_otp_perfect_hiding`), whereas averaging over only the four
     Bell circuits `bellEntangleGate a b` does not hide the ballot: `'1000'` and `'1100'` yield
     distinct averaged density matrices
     (`Papers.arxiv_2406_19730.bellTwirlDensity_not_blind_witness`), and more generally by the
     Ambainis–Mosca–Tapp–de Wolf `4^n`-key lower bound no `4`-key ensemble can form a private
     quantum channel on `2` qubits
     (`Papers.arxiv_2406_19730.no_four_key_private_quantum_channel_two_qubits`).
