# Quantum Secure Anonymous Communication Networks (`arXiv:2405.06126`)

Lean 4 (`v4.36.0`) formalization of *Quantum Secure Anonymous Communication Networks* by
Mohammad Saidur Rahman, Stephen DiAdamo, Miralem Mehic, and Charles Fleming (`arXiv:2405.06126`).
Every declaration lives under `namespace Papers.arxiv_2405_06126`, exported via
`Papers/arxiv_2405_06126.lean`, and is proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Secure Anonymous Communication Networks*
- **Author(s)**: Mohammad Saidur Rahman, Stephen DiAdamo, Miralem Mehic, Charles Fleming
- **Copyright**: Copyright © 2024 Mohammad Saidur Rahman, Stephen DiAdamo, Miralem Mehic, Charles Fleming (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06126 (`arXiv:2405.06126`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proposes integrating Quantum Key Distribution (QKD) and a passive wavelength-multiplexed
quantum relay into the three-hop Tor anonymous communication architecture to replace RSA and
Diffie-Hellman key establishment without introducing trusted QKD relay nodes. This formalization
models the quantum threat context, BB84 eavesdropper and active-relay detection, three-layer
one-time-pad (OTP) onion routing, passive vs. trusted quantum relays, and the three-stage QKD-Tor
key-exchange protocol with full-protocol information-theoretic anonymity.

## Module Structure

- `Papers/arxiv_2405_06126.lean` — Public umbrella re-exporting all five modules.
- `Papers/arxiv_2405_06126/Defs.lean` — `TorCircuit`, identity-decoupled `KeyStore` (KMS),
  information-theoretic secrecy (`HidesSecret`), multi-round fresh OTP (`vecOTP`), and direct
  upstream recalls of Grover's quadratic search speedup and classical RSA/Diffie-Hellman
  computational key-exchange assumptions.
- `Papers/arxiv_2405_06126/BB84.lean` — BB84 qubit states on `EuclideanSpace ℂ Bool`, matching and
  mismatched basis statistics, exact `1 / 4` random intercept-resend QBER, asymptotic detection
  `1 - (3 / 4)ᵐ → 1`, and the Active-Relay No-Disturbance Theorem showing that any zero-error
  projective relay measurement `{P, 1 - P}` must be trivial (`P = 0 ∨ P = 1`).
- `Papers/arxiv_2405_06126/OnionRouting.lean` — Three-layer OTP onion wrapping and peeling,
  per-node and external-eavesdropper secrecy, cascading key-compromise analysis, trusted
  key-forwarding impossibility at Entry, OTP key-reuse breakage (`dist = 1`), and Shannon's
  multi-round key-size lower bound (`2 ^ (r * l) ≤ Nat.card K`).
- `Papers/arxiv_2405_06126/QuantumRelay.lean` — Unique-frequency channel capacity bound,
  multi-client passive quantum relay permutation invariance and `1 / k` posterior anonymity, and
  deterministic full-circuit reconstruction by a trusted quantum relay.
- `Papers/arxiv_2405_06126/KeyExchange.lean` — Stage 2 and Stage 3 key-exchange protocol
  correctness, per-stage and full-protocol joint anonymity across Stages 1--3 and the onion data
  phase, cleartext-frequency sharpness, and concrete non-degenerate 8-bit multi-client witnesses.

## Mapping to Source Paper

| Source section (`main.tex`) | Formalized Lean declaration(s) |
| :--- | :--- |
| §I Onion routing (`main.tex:87-98`) | `TorCircuit`, `OnionLayer1`, `OnionLayer2`, `OnionLayer3`, `wrapOnion`, `peelExit_peelMiddle_peelEntry_wrapOnion` |
| §I--II RSA/DH & Grover threats (`main.tex:98-113`) | `rsa_keyExchange_security_iff_oneWay`, `dh_keyExchange_security_of_ddh`, `grover_symmetric_key_halving`, `grover_even_key_halving` |
| §II Cascading decryption (`main.tex:128`) | `qpa_layer_compromise_cascade`, `entryOnionView_hides_exit_dest_msg`, `externalOnionView_hides_circuit_and_msg` |
| §III.A KMS unique key IDs (`main.tex:151-152`) | `KeyStore`, `KeyStore.lookup_singleton_self`, `KeyStore.not_hasKey_singleton_of_ne` |
| §III.A--B BB84 & active-relay detection (`main.tex:149, 168`) | `bb84State`, `bb84MeasureProb_same_basis`, `bb84MeasureProb_diff_basis`, `bb84_randomInterceptResend_qber`, `bb84_eavesdropper_detection_tendsto`, `bb84_no_nontrivial_undisturbing_relay_measurement`, `bb84_undisturbing_relay_learns_nothing`, `bb84_computational_relay_measurement_detected` |
| §III.B, §IV Passive relay & frequency scaling (`main.tex:165-168, 214, 221`) | `FrequencyAssignment.card_le`, `passiveRelayObs_perm_invariant`, `passiveRelay_hides_client_assignment`, `passiveRelay_posterior_eq_prior`, `passiveRelay_uniform_client_circuit_prob` |
| §III.B, §III.D Trusted-node impossibilities (`main.tex:71, 176, 214`) | `trusted_entry_keyForwarding_reveals_exit`, `trusted_entry_keyForwarding_dist_eq_one`, `trustedRelay_reconstructs_full_circuit` |
| §III.C, §IV OTP non-reuse & key length (`main.tex:200, 212, 223`) | `otp_single_perfectlySecret`, `vecOTP_perfectlySecret`, `otp_reuse_leaks_xor`, `otp_reuse_dist_eq_one`, `perfectlySecret_multiRound_keySpace_lower_bound` |
| §III.C Stage 2 key exchange (`main.tex:196-200`) | `Stage2Syn`, `Stage2Ack`, `stage2_protocol_correct`, `stage2_middle_hides_client` |
| §III.C Stage 3 key exchange (`main.tex:202-206`) | `Stage3Syn`, `Stage3AckToMiddle`, `Stage3AckToEntry`, `stage3_protocol_correct`, `stage3_exit_hides_client_and_entry`, `stage3_middle_hides_client`, `stage3_entry_hides_exit_and_ack`, `stage3_cleartext_freq_dist_eq_one` |
| §III.A, §III.D Full-protocol joint anonymity (`main.tex:145, 208-215`) | `fullProtocol_entry_hides_exit_dest_msg`, `fullProtocol_middle_hides_client_dest_msg`, `fullProtocol_exit_hides_client_entry`, `fullProtocol_qpa_hides_all_encrypted_fields`, `witnessNetwork_joint_nonvacuity` |

## Upstream Declarations Reused

- **Cslib**: `Cslib.Crypto.Protocols.PerfectSecrecy.{EncScheme, otp, otp_perfectlySecret, EncScheme.perfectlySecret_iff_ciphertextIndist, EncScheme.perfectlySecret_keySpace_ge}`, `Cslib.Probability.PMF.{uniformOfFintype, uniformOfFintype_map_equiv, posteriorDist, posteriorDist_eq_prior_of_outputIndist}`, and `Cslib.Probability.PMF.dist_eq_one_of_disjoint_support`.
- **CslibFrontier**: `Cslib.Quantum.{ket, measureProb, IsDensityMatrix, pureState, isDensityMatrix_pureState, grover, grover_success}`, `Cslib.Crypto.{rsaKeyExchange, rsaKeyExchange_anonKESecure_iff_rsaOneWay}`, and `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhKeyExchange_eavSecure_ideal`.

## Formalization Notes

- `arXiv:2405.06126` is a protocol and network-architecture paper whose security, anonymity, and
  impossibility claims are presented in prose rather than numbered theorem environments. Each
  formalized theorem states a direct mathematical realization of the corresponding prose claim in
  `main.tex` under standard Lean axioms.
- Following the paper's explicit one-time-pad non-reuse remark (`main.tex:200`), multi-round
  synchronization and post-processing exchanges are modeled with independent fresh `BitVec` key
  segments per round (`vecOTP`), paired with negative theorems (`otp_reuse_leaks_xor`,
  `otp_reuse_dist_eq_one`) showing why key reuse breaks secrecy.
- In Stage 3 (`main.tex:204-206`), Middle locks both Exit's identity and Exit's Ack payload under
  fresh segments of `K₂` before forwarding to Entry. The sharpness theorem
  `stage3_cleartext_freq_dist_eq_one` records why this locking is necessary when each Tor node is
  assigned a unique frequency (`main.tex:194, 221`): sending Exit's frequency in cleartext would
  allow Entry to distinguish distinct Exit nodes with statistical distance `1`.
- For the onion data phase at the Exit node, `exitOnionViewDist` directly models the post-peeling
  Layer-3 view `(middle, dest, msg)` via `PMF.pure`, so `exitOnionView_hides_client_entry` holds
  by `hidesSecret_const` (while `fullProtocol_exit_hides_client_entry` additionally models the
  Stage 3 key-exchange transcript that information-theoretically masks `(client, entry)` under
  fresh OTP keys).
- In `Papers/arxiv_2405_06126/BB84.lean`, `bb84_eavesdropper_detection_tendsto` states the
  real-analytic limit `1 - (3 / 4) ^ m → 1` as `m → ∞` rather than constructing an explicit
  `m`-qubit `PMF` experiment.
- Qualitative implementation discussions in Section IV (fiber distance estimates, hardware key
  rates, and multi-switch optical loss trade-offs) and Section II timeline projections are
  engineering context rather than formal mathematical theorems and are not formalized beyond the
  frequency-channel capacity bound (`FrequencyAssignment.card_le`) and OTP key-space bound
  (`perfectlySecret_multiRound_keySpace_lower_bound`).
