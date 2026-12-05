# A Formal, Symbolic Analysis of the Matrix Cryptographic Protocol Suite (`arXiv:2408.12743v1`)

Lean 4 (`v4.36.0`) formalization of the symbolic Dolev-Yao cryptographic models, security proofs,
mechanized attacks, Megolm ratchet complexity analysis, and comparative post-compromise security
results from Jacob Ginesin and Cristina Nita-Rotaru's paper *"A Formal, Symbolic Analysis of the
Matrix Cryptographic Protocol Suite"* (`arXiv:2408.12743v1`; later retitled *"The Matrix Reloaded:
A Mechanized Formal Analysis of the Matrix Cryptographic Suite"* on arXiv).

All definitions, transition systems, security proofs, attack constructions, and complexity bounds
are formalized inside `namespace Papers.arxiv_2408_12743` and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom or megatheorem axioms.

## Source & Attribution

- **Title**: *A Formal, Symbolic Analysis of the Matrix Cryptographic Protocol Suite* (`arXiv:2408.12743v1`; later retitled *The Matrix Reloaded: A Mechanized Formal Analysis of the Matrix Cryptographic Suite* on arXiv)
- **Author(s)**: Jacob Ginesin, Cristina Nita-Rotaru
- **Copyright**: Copyright © 2024 Jacob Ginesin, Cristina Nita-Rotaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12743 (`arXiv:2408.12743v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds on `Mathlib` and reuses `Cslib.Foundations.Semantics.LTS.Basic`
(`Cslib.LTS`) for protocol and ratchet labeled transition systems (`DYState` /
`dyKnowledgeSafe_not_derives_of_canReach` in `DolevYao.lean` and `megolmRatchetLTS` /
`megolmRatchetLTS_mTr_iff` in `MegolmRatchet.lean`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2408_12743.lean` | Root umbrella re-exporting all seven submodules. |
| `Papers/arxiv_2408_12743/DolevYao.lean` | Symbolic term algebra `Term Atom`, Diffie-Hellman equational theory `DHEquiv` (`≈ᵈ`), Dolev-Yao intruder derivation `Derives`, authentication predicates (`SignVerif`, `AeadAccepts`, `MacVerif`), recursive `Safe` / `ForbiddenSpec` invariant engine, and `Cslib.LTS` integration. |
| `Papers/arxiv_2408_12743/ThreeDH.lean` | Verifpal Triple Diffie-Hellman example (`fig:3dh`, `main.tex:319-365`): honest agreement, message confidentiality, unauthenticated `ENC`/`DEC` attack, AEAD comparison, and signed-prekey extension. |
| `Papers/arxiv_2408_12743/Olm.lean` | Olm 3DH + Double Ratchet model (`main.tex:242-265,394-400,416,427-443`): session-key confidentiality, message confidentiality and authentication, forward secrecy, symmetric-chain forward secrecy, post-compromise security and self-healing, unknown key-share attack, and unsigned-prekey identity-compromise attack. |
| `Papers/arxiv_2408_12743/MegolmRatchet.lean` | Four-component Megolm ratchet (`main.tex:267,404,423-425,528-567`): exact recurrence, `Cslib.LTS` reachability, fast-forward advancement (`≤ 1023` upper bound and free-algebra `≥ 1023` lower bound), compromise propagation, and four-component ratchet forward secrecy. |
| `Papers/arxiv_2408_12743/Megolm.lean` | Megolm group protocol and Olm+Megolm composition (`main.tex:267-286,402-476`): confidentiality and authentication, full-transcript forward secrecy, session compromise, unknown key-share propagation, sender-key injection, unsigned-prekey Olm identity compromise breaking Megolm, and Section 4.4 multi-epoch and multi-peer impact theorems. |
| `Papers/arxiv_2408_12743/SignalSenderKeys.lean` | Signal X3DH handshake and Sender Keys group protocol (`main.tex:221-231,445-447,461-462`): honest agreement, signed-prekey authenticity, X3DH forward secrecy, unknown key-share without out-of-band verification, Sender Keys confidentiality/authentication/forward secrecy, sender-key injection, and immunity to Signal identity key compromise. |
| `Papers/arxiv_2408_12743/SenderKeysPlus.lean` | Balbas et al.'s Sender Keys+ extension (`main.tex:295,449`) with ratcheted signing keys and chain-key-hashed MACs (confidentiality, authentication, and authentication forward secrecy), plus the master comparative theorems separating unsigned Olm+Megolm from Signal+Sender Keys and establishing parity when Olm pre-keys are signed (`main.tex:167,453,476`). |

## Claim-by-Claim Formalization Map

All Lean declarations below live in `namespace Papers.arxiv_2408_12743`.

| Paper section (`main.tex`) | Claim / Construction | Lean declaration(s) |
| :--- | :--- | :--- |
| §2.1 (`221–225`) | Signal X3DH handshake agreement, forward secrecy, and UKS without OOB | `signal_x3dh_honest_agreement`, `signal_signed_prekey_authentic`, `signal_x3dh_forward_secrecy`, `signal_x3dh_unknown_key_share_without_oob` |
| §2.1 (`227–231`) | Sender Keys confidentiality, authentication, and forward secrecy | `senderKeys_confidentiality_and_authentication`, `senderKeys_forward_secrecy` |
| §2.2 (`242–265`) | Olm 3DH + Double Ratchet honest agreement | `olm_honest_key_agreement`, `olm_signed_prekey_authentic` |
| §3.1 Fig. 1 (`319–365`) | Verifpal 3DH confidentiality (Query 1) and authentication violation (Query 2) | `threeDH_honest_key_agreement`, `threeDH_sessionKey_confidentiality`, `threeDH_confidentiality`, `threeDH_unauthenticated_enc_attack`, `threeDH_aead_authenticated_with_guarded_ids` |
| §3.4 & §4.1 (`394,416`) | Olm message confidentiality and authentication (signed pre-keys) | `olm_message_confidentiality_and_authentication` |
| §3.4 & §4.1 (`396,416`) | Olm session-key confidentiality | `olm_session_key_confidentiality` |
| §3.4 & §4.1 (`398,416`) | Olm forward secrecy (signed pre-keys) and symmetric-chain FS | `olm_forward_secrecy`, `olm_symChain_forward_secrecy` |
| §3.4 & §4.1 (`400,416`) | Olm post-compromise security | `olm_post_compromise_security` |
| §3.4 & §4.1 (`402,416`) | Megolm message confidentiality and authentication | `megolm_message_confidentiality_and_authentication` |
| §3.4 & §4.1 (`404,416`) | Megolm forward secrecy (ratchet and full transcript) | `megolmRatchet_forward_secrecy`, `megolm_forward_secrecy` |
| §4.2.1 (`423–425`) | Compromising a Megolm session compromises all subsequent messages | `megolmRatchet_compromise_future`, `megolm_session_compromise_attack` |
| §4.2.2 (`427–430`) | Unknown key-share attack in Olm | `olm_unknown_key_share_attack` |
| §4.2.3 (`432–435`) | Unknown key-share attack propagated through Megolm | `megolm_unknown_key_share_attack` |
| §4.2.4 (`437–439`) | Olm identity key compromise without pre-key signing breaks initial messages; heals after ratchet step | `olm_unsigned_prekey_compromise_attack`, `olm_unsigned_prekey_compromise_attack_prose_3dh`, `olm_heals_after_ratchet_advancement` |
| §4.2.5 (`441–443`) | Olm identity key compromise with pre-key signing preserves security | `olm_signed_prekey_preserves_pcs` |
| §4.2.6 (`445–447`) | Megolm & Sender Keys message injection after sender key compromise | `megolm_sender_key_injection_attack`, `senderKeys_injection_after_sender_key_compromise` |
| §2.3 & §4.2.7 (`295,449`) | Sender Keys+ (Balbas et al.) confidentiality, authentication, and authentication forward secrecy | `senderKeysPlus_confidentiality_and_authentication`, `senderKeysPlus_authentication_forward_secrecy` |
| §4.3.1 (`455–460`) | Olm identity key compromise without pre-key signing breaks reliant Megolm session (past and future messages) | `olm_id_compromise_without_signing_breaks_megolm` |
| §4.3.2 (`461–462`) | Signal identity key compromise does not compromise reliant Sender Keys session | `signal_id_compromise_preserves_senderKeys` |
| §1 & §4.3 (`167,453,476`) | Comparative separation (unsigned Olm+Megolm vs Signal+Sender Keys) and parity (signed Olm+Megolm) | `olm_megolm_unsigned_strictly_weaker_than_signal_senderKeys`, `olm_megolm_signed_matches_signal_senderKeys` |
| §4.4 (`464–476`) | Multi-epoch self-healing, multi-peer shared identity impact, newly joining vs existing peers, and Matrix signed-prekey immunity | `megolm_only_first_epoch_compromised`, `megolm_multi_peer_shared_id_impact`, `megolm_new_joiner_vs_existing_peer`, `matrix_signed_prekeys_unaffected` |
| §8.1 (`267,528–567`) | Four-component Megolm ratchet recurrence, LTS reachability, and fast-forward hash complexity | `megolmRatchet_eq_paper_recurrence`, `megolmRatchetLTS_mTr_iff`, `megolmFastAdvance_eq`, `megolmFastAdvanceCost_le_1023`, `megolm_advance_lower_bound_1023`, `megolm_advance_not_le_1020` |
| All modules | Concrete intended-domain non-vacuity witnesses over `ℕ` | `dolevYao_nonvacuity_witness`, `threeDH_nonvacuity_witness`, `olm_nonvacuity_witness`, `megolmRatchet_nonvacuity_witness`, `megolm_nonvacuity_witness`, `signalSenderKeys_nonvacuity_witness`, `senderKeysPlus_nonvacuity_witness` |

## Formalization Notes

1. **Appendix §8.1 (`main.tex:267,534-566`, `arXiv:2408.12743v1`) — Megolm ratchet worst-case hash count (`1023` vs `1020`) and reseed indices**:
   The text states that the four-component Megolm ratchet can be advanced arbitrarily far in at most
   `1020` hash computations (`4 × 255`). Under the exact four-component recurrence specified in
   Appendix Section 8.1 (`R_{2^{24}n, c} = H_c(R_{2^{24}(n-1), 0})` for `c ∈ {0, 1, 2, 3}`, and
   similarly at `2^{16}` and `2^8` boundaries), advancing from `k = 0` to `j = 2^{32} - 1` requires
   `255` evaluations of `H_0` together with `256` evaluations each of `H_1, H_2, H_3` (one reseed
   hash from the next slower component plus `255` in-block advances), for a total of `1023` hash
   evaluations. In `MegolmRatchet.lean`, we prove both the sharp upper bound `≤ 1023` for every
   `0 ≤ k ≤ j < 2^{32}` (`Papers.arxiv_2408_12743.megolmFastAdvanceCost_le_1023`,
   `Papers.arxiv_2408_12743.megolmFastAdvanceCost_max`) and a free-algebra lower bound showing no
   straight-line hash program computes `R_{2^{32}-1}` from `R_0` in `≤ 1020` hash calls
   (`Papers.arxiv_2408_12743.megolm_advance_lower_bound_1023`,
   `Papers.arxiv_2408_12743.megolm_advance_not_le_1020`). Note also that at reseed boundaries
   `2^8 ∣ i` (respectively `2^{16} ∣ i`, `2^{24} ∣ i`), the source component is the pre-boundary
   value `R_{i - 2^8, 2}` (which equals `R_{i - 1, 2}` because component `2` is constant across
   the preceding block), as verified in `Papers.arxiv_2408_12743.megolmRatchet_eq_paper_recurrence`.

2. **Figure 1 (`main.tex:319-365`, `arXiv:2408.12743v1`) — Verifpal 3DH example primitives and caption phrasing**:
   In Figure 1 (`fig:3dh`), the caption writes "brackets around the transmitted private keys" when
   referring to the bracketed transmitted public keys `[alice_public]` and `[bob_public]`, and
   attributes the failure of Query 2 (`authentication? Bob -> Alice: e`) to the absence of pre-key
   signing. For the literal unauthenticated `ENC`/`DEC` primitives in Figure 1, authentication
   indeed fails (`Papers.arxiv_2408_12743.threeDH_unauthenticated_enc_attack`); if `ENC`/`DEC` is
   upgraded to `AEAD_ENC`/`AEAD_DEC` while long-term identity keys remain guarded and unleaked,
   the long-term DH term `k1 = A ^ b` already ensures authentication without pre-key signing
   (`Papers.arxiv_2408_12743.threeDH_aead_authenticated_with_guarded_ids`).

3. **Sections 2.2 vs 4.2.4 and 4.3.1 (`main.tex:246` vs `main.tex:439,459`, `arXiv:2408.12743v1`) — Olm 3DH triple ordering**:
   Section 2.2 (`main.tex:246`) defines Olm's 3DH agreement via `(A ^ e_B, E_A ^ b, E_A ^ e_B)`
   (matching the Olm specification), whereas the attack descriptions in Sections 4.2.4 and 4.3.1
   (`main.tex:439,459`) enumerate `(A ^ b, A ^ e_B, E_A ^ b)`. Our `Olm.lean` model follows the
   Section 2.2 specification and additionally verifies that the unsigned-prekey identity-compromise
   attack succeeds under both variants (`Papers.arxiv_2408_12743.olm_unsigned_prekey_compromise_attack`
   and `Papers.arxiv_2408_12743.olm_unsigned_prekey_compromise_attack_prose_3dh`).

4. **Appendix §8.2 (`main.tex:571-575`, `arXiv:2408.12743v1`) — Omitted appendix diagrams**:
   In the staged `arXiv:2408.12743v1` TeX source (`main.tex`), Section 8.2
   (`Protocol Handshakes`) contains no figure environments, so `fig:olm-handshake`, `fig:megolm-sk`,
   `fig:signal`, `fig:olm-pcs-vis`, and `fig:megolm-pcs-vis` referenced in prose are absent. All
   protocol handshakes and attack sequences are faithfully formalized directly from the prose
   specifications in Sections 2–4 and Figure 1.
