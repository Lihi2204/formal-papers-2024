# Lean 4 Formalization of *An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the protocol specification, security and privacy analysis, and structural
resource-accounting claims of Leonardo Perugini and Andrea Vesco, *An Efficient TLS 1.3 Handshake
Protocol with VC Certificate Type* (`arXiv:2407.12536`, DOI
`10.1109/CCNC54725.2025.10975914`), in Lean 4 (`v4.36.0`) under standard Lean axioms.

Because the source paper is an applied protocol-design, security/privacy analysis, OpenSSL
implementation, and empirical evaluation article without numbered theorem environments, this
formalization models its prose protocol definitions and claims 1-to-1 against
`main.tex` on canonical `Cslib` and `CslibFrontier` carriers
(`Cslib.LTS`, `Cslib.Algorithms.StatefulProcesses.DiffieHellman`,
`Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.Experiment`, `Cslib.Crypto.distAdvantage`, and
`Cslib.Probability.PMF`), while empirical C/OpenSSL implementation details (Section 5) and
hardware Raspberry Pi timing measurements (Tables 2–3 of Section 6) are software and
benchmarking evaluation rather than mathematical theorems.

## Source & Attribution

- **Title**: *An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type*
- **Author(s)**: Leonardo Perugini, Andrea Vesco
- **Copyright**: Copyright © 2024 Leonardo Perugini, Andrea Vesco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.12536 (`arXiv:2407.12536v1`); DOI: https://doi.org/10.1109/CCNC54725.2025.10975914
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2407_12536` across the six modules below (import concrete leaf modules directly):

| Module | Source sections (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2407_12536.SSI` | §1 (`L42-44`), §2 (`L57-128`) | Layer 1 DLT ledger (`create`, `resolve`, `update`, `deactivate`), `DIDMethod`/`DID`/`DIDDocument`, Layer 3 `VerifiableCredential`/`VerifiablePresentation`, `trustedIssuers` allowlist verification, autonomous key rotation without VC refresh, immediate deactivation revocation, and Issuer key-caching equivalence. |
| `Papers.arxiv_2407_12536.Extensions` | §1 (`L54`), §3.2 (`L173-213`) | `CertificateType` (`X.509`, `RawPublicKey`, `VC`), `DIDMethodList` (`<2..2^16-2>` RFC-8446 wire bounds), RFC-7250 + `did_methods` negotiation soundness (including disjoint-offer abort and server-advertised `did_methods` when `client.didMethods = none`), full VC, hybrid, and X.509 fallback theorems. |
| `Papers.arxiv_2407_12536.HandshakeLTS` | §1 (`L29, 52, 54`), §3 (`L129-213`) | Unified `Cslib.LTS` TLS 1.3 state machine using only standard RFC-8446 message kinds, ephemeral DH agreement (`Cslib.Algorithms.StatefulProcesses.DiffieHellman`), no-unverified-channel and trusted-Issuer invariants, Layer-3 VP subsumption, incompatible-DID abort, and constructive unilateral/mutual/hybrid/fallback executions. |
| `Papers.arxiv_2407_12536.Security` | §4 (`L214-234`) | Constructive probability-`1` active MiTM attack against clear-text DID resolution; concrete EUF-CMA (`Cslib.Crypto.Signature.Scheme.eufCmaExperiment`) and CRHF (`Cslib.Crypto.CollisionResistant`) reductions for authenticated DLT impersonation, Issuer VC forgery, and `did_methods` tampering; and `tlsHandshakeLTS`-connected privacy and confidentiality bounds via `Cslib.Crypto.symmetricCPAGameOn` and `distAdvantage`. |
| `Papers.arxiv_2407_12536.Efficiency` | §3.2 (`L207, 209`), §4.1 (`L223-227`), §6 (`L294-311, 349-363`) | Signature-count reduction (`chainLen ≥ 3`), general and Table 1 Ed25519 public-key-object byte halving (`256` B vs `128` B), mutual doubling, hybrid symmetry, Issuer-caching DID-resolution halving, additive latency comparison (caching and pre-established IPSec vs. on-the-fly TLS), and IPSec+RPK vs. direct RPK key-storage scaling. |
| `Papers.arxiv_2407_12536.Witnesses` | Cross-section | Unconditional non-degenerate joint-hypothesis witnesses over `ZMod 23` (generator `5`), an 8-key signature scheme, 3-link X.509 chains, multiple DID methods, and distinct Issuer/Server/Client DIDs. |

## Formalized Results Summary

### Self-Sovereign Identity (`SSI.lean`)
- `Ledger.update_after_deactivate_eq_self` (`main.tex:85`): immutable ledger deactivation prevents reactivating a revoked DID.
- `verifyVC_update_subject_eq` and `verifyVP_after_key_rotation` (`main.tex:44, 84`): rotating a Holder's key pair on the DLT preserves validity of the existing Issuer-signed VC without refreshing it.
- `verifyVP_after_subject_deactivate_eq_false` and `verifyVC_after_issuer_deactivate_eq_false` (`main.tex:44, 85, 96`): deactivating a subject or Issuer DID immediately invalidates credential/presentation verification.
- `verifyVC_untrusted_issuer_eq_false` and `verifyVP_untrusted_issuer_eq_false` (`main.tex:52, 97, 209`): VCs and VPs whose Issuer DID is absent from `trustedIssuers` are rejected even when active on the ledger.
- `verifyVC_eq_verifyVCWithIssuerKey_of_resolve` (`main.tex:209, 353, 358`): local caching of an active trusted Issuer's public key is functionally equivalent to on-ledger Issuer DID resolution.

### Extension Negotiation (`Extensions.lean`)
- `DIDMethodList.byteLength_bounds` and `DIDMethodList.even_byteLength` (`main.tex:194-197`): exact RFC-8446 vector byte bounds `2 ≤ 2 * len ≤ 2^16 - 2`.
- `negotiateExtensions_wellFormed` (`main.tex:181, 201`): every successful negotiation obeys all RFC-7250 and `did_methods` wire obligations.
- `negotiateExtensions_full_vc`, `negotiateExtensions_hybrid_x509_client_vc_server`, `negotiateExtensions_hybrid_vc_client_x509_server` (covering both `client.didMethods = none` and `some`), `negotiateExtensions_fallback_no_rfc7250`, `negotiateExtensions_fallback_x509_only`, `negotiateExtensions_aborts_when_cert_types_disjoint`, and `negotiateExtensions_aborts_when_vc_selected_disjoint` (`main.tex:54, 176, 181, 201-212, 360-363`).

### Unified TLS 1.3 Handshake State Machine (`HandshakeLTS.lean`)
- `HandshakeMsg.kind_isRFC8446Standard` (`main.tex:29, 54`): zero new handshake message types beyond RFC-8446.
- `reachable_dh_key_agreement` (`main.tex:138`): client and server derive matching DH shared secrets and HKDF session keys in every reachable `established` state.
- `established_requires_full_authentication` and `established_vc_requires_trusted_issuer` (`main.tex:52, 97, 209`): no endpoint reaches `established` without full peer authentication against `trustedIssuers` (server authentication in unilateral mode; both server and client authentication in mutual mode).
- `established_vc_server_is_valid_vp` (`main.tex:205-209`): a VC-authenticated handshake transcript and `CertificateVerify` signature satisfy Layer-3 `verifyVP` over a transcript containing `ClientHello.random`, `ServerHello.random`, and the server's VC.
- `incompatible_server_vc_must_abort` (`main.tex:203`): an incompatible subject DID method blocks `Certificate` transmission and transitions to `aborted .incompatibleDIDMethod`.
- `unilateral_handshake_completes` and `mutual_handshake_completes` (`main.tex:136-142, 176-212`): constructive `Cslib.LTS.MTr` executions showing unilateral VC and X.509 fallback share the exact 7-message `unilateralRFC8446Flow`, while mutual VC and both hybrid directions share the exact 10-message `mutualRFC8446Flow`.

### Security, Active MiTM, and Privacy (`Security.lean`)
- `cleartext_mitm_impersonation_prob_one` (`main.tex:221`): under clear-text DID resolution, a constructive active MiTM impersonates any honest server with probability `1` without knowing the server's or Issuer's private keys.
- `authDLT_impersonation_le_eufCma` (`main.tex:221-227`): under an authenticated DLT channel (IPSec or TLS), adaptive server impersonation reduces quantitatively to `Cslib.Crypto.Signature.Scheme.eufCmaExperiment`.
- `issuer_vc_forgery_le_eufCma` (`main.tex:96-97, 209`): forging a fresh Verifiable Credential under an honest Issuer reduces quantitatively to `eufCmaExperiment`.
- `didMethods_tampering_le_eufCma` and `didMethods_tampering_withSetup_le_eufCma_add_collision` (`main.tex:219`): tampering with `did_methods` in `ClientHello` under an injective wire serialization `encodeTranscript` reduces quantitatively to `eufCmaExperiment` plus keyed CRHF collision resistance (`collisionExperiment` / `collisionGameFor`).
- `cleartext_didMethods_observer_advantage_zero`, `public_dlt_distinguishes_servers_tvd_one`, `public_dlt_distinguishes_servers_advantage_one`, `wireObserveTrace_advantage_eq_symmetricCPA`, `internal_dlt_server_confidentiality_le`, and `internal_dlt_external_observer_advantage_zero` (`main.tex:219, 229-234`): `tlsHandshakeLTS`-connected privacy and confidentiality bounds showing public DLT tracking advantage `1`, clear-text `ClientHello` server-hiding advantage `0`, and encrypted post-`ServerHello` wire confidentiality (including server `did_methods` and VC) via `symmetricCPAGameOn`.

### Wire Size, Resolution Cost, and Key-Storage Scaling (`Efficiency.lean`)
- `vc_fewer_signatures_than_x509` (`main.tex:207`): unilateral VC verifies `2 < chainLen` signatures for any X.509 chain with `chainLen ≥ 3`.
- `vc_half_pk_objects_bytes_general` and `table1_ed25519_exact` (`main.tex:294, 305-306`): exact 50% reduction in public-key-object bytes (`128` B vs `256` B for 3-link Ed25519 chains), with mutual doubling (`mutual_pk_objects_double`, `main.tex:296`) and hybrid symmetry (`hybrid_pk_objects_symmetric`, `main.tex:362`).
- `issuer_caching_halves_did_resolves`, `handshakeLatency_cached_lt_uncached`, `handshakeLatency_ipsec_lt_tls`, and `handshakeLatency_hybrid_symmetric` (`main.tex:209, 225-227, 349-362`).
- `ipsecRpk_iot_keys_lt_directRpk` and `ipsecRpk_total_keys_lt_directRpk` (`main.tex:223`): per-node (`d < n - 1`) and system-wide (`2 n d < n (n - 1)` for `2 d + 1 < n`) public-key storage advantages of IPSec+RPK towards internal DLT nodes over direct peer-to-peer RPK.

## Formalization Notes

- **Server-side placement of `did_methods` (`main.tex:201` vs. `main.tex:219`)**: Section 3.2
  (`main.tex:201`) specifies that the `did_methods` extension is carried in `ClientHello` and
  `EncryptedExtensions`, whereas Section 4.1 (`main.tex:219`) mentions `CertificateRequest` when
  discussing confidentiality of the server's `did_methods` extension. Under RFC-8446 both
  `EncryptedExtensions` and `CertificateRequest` are encrypted under the handshake traffic key.
  This formalization follows Section 3.2 (`EncryptedExtensions`) for extension negotiation.
- **Empirical measurements and OpenSSL implementation (`main.tex:235-364`)**: Section 5 documents
  an OpenSSL C provider (`ssi` and `identity-cbindings`), and Section 6 (Tables 2–3) reports
  empirical Raspberry Pi 4 millisecond averages over IOTA Tangle. The Lean modules formalize the
  structural protocol behavior, cryptographic reductions, exact Table 1 public-key-object byte
  accounting, DID-resolution counts, additive latency monotonicity, and key-storage scaling
  inequalities rather than hardware timing measurements or C bindings.
