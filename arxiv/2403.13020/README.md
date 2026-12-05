# ASOP: A Sovereign and Secure Device Onboarding Protocol for Cloud-based IoT Services

Lean 4 (`v4.36.0`) formalization of `arXiv:2403.13020` (*ASOP: A Sovereign and Secure Device
Onboarding Protocol for Cloud-based IoT Services* by Khan Reaz and Gerhard Wunder), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *ASOP: A Sovereign and Secure Device Onboarding Protocol for Cloud-based IoT Services*
- **Author(s)**: Khan Reaz, Gerhard Wunder
- **Copyright**: Copyright © 2024 Khan Reaz, Gerhard Wunder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13020 (`arXiv:2403.13020`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`arXiv:2403.13020`, `main.tex`) is a preliminary protocol specification with
no formal theorem environments, explicitly deferring formal security analysis to future work
(`main.tex:157`). This formalization translates the paper's exact Section 2 FIDO Device Onboard
(FDO) Ownership Voucher model and Section 3 ASOP protocol specification onto canonical `Cslib`
carriers (`Cslib.LTS` and `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`), proving under
standard Lean axioms:

1. **Functional onboarding completion & ERK re-login recovery** (`main.tex:149–157`): explicit
   six-step `Cslib.LTS.MTr` execution establishing matching dedicated key pairs
   `(D^S_s, D^S_p)` and `(S^D_s, S^D_p)`, shared long-lived token `T_D`, server registration
   `(D_u, D^S_p)`, and authenticator `<connected>` acknowledgement, plus re-login recovery after
   Ephemeral Root Key (ERK) expiry and permanent revocation blocking subsequent token chaining.
2. **ERK validity & RFC 6238 TOTP 30-second timeliness** (`main.tex:149–153`): formal enforcement
   that expired ERKs block Steps 1, 2, and 4 and that advancing by at least `defaultTotpStep = 30`
   seconds invalidates `T_n` and blocks server registration.
3. **Active Dolev-Yao secrecy and authentication guarantees** (`main.tex:149–157`):
   - Blind secrecy of `T_n` even when `C_K`, `D^S_s`, `S^D_s`, and `S ↔ A` transport
     authentication are compromised (`transient_token_secrecy`).
   - Unforgeability/secrecy of `A^S_s(S^A_p(T_n))`, server-side device-registration authenticity
     and key binding, long-lived token `T_D` secrecy, and authenticator `<connected>`
     authenticity under uncompromised `(A^S_s, S^A_s, D^S_s, C_K)` and TLS 1.3 on `S ↔ A`.
   - Device-side server-key authenticity when `D^S_p` remains confidential prior to Step 5
     (`device_onboarding_authentic_of_secret_pkD`).
4. **Sharp active-attacker boundary theorems** (`main.tex:149–154`): three concrete active-attack
   traces demonstrating exact threat-model boundaries of the literal Section 3.3 message flow
   (see `## Formalization Notes`).
5. **FIDO FDO Ownership Voucher fragility vs. ASOP sovereignty & probabilistic round-trip**
   (`main.tex:65, 106, 135, 149–154, 179`): single wrong-key or withheld intermediary handover
   invalidates FIDO Ownership Voucher verification, whereas ASOP security invariants persist
   under complete compromise of external manufacturer/supply-chain/rendezvous keys; end-to-end
   probabilistic round-trip over `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` and `PMF`
   evaluates to `PMF.pure true`.

## Module Structure & Source Correspondence

| Module | Source Reference (`main.tex`) | Key Declarations (`Papers.arxiv_2403_13020.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2403_13020/TermAlgebra.lean` | §3.1–§3.3 (`main.tex:119–154`) | `Entity`, `Principal`, `KeyId`, `Term`, `signedEncToken`, `asopMsg1`–`asopMsg5`, `Derivable`, `GenSafe`, `derivable_genSafe`, `not_derivable_of_genSafe`, `allowedSenc_of_derivable`, `allowedAenc_of_derivable`, `allowedAenc_of_derivable_of_forb_pubKey` |
| `Papers/arxiv_2403_13020/TimeWindows.lean` | §3.3 (`main.tex:149–153`) | `ValidityWindow`, `ValidityWindow.IsValidAt`, `ValidityWindow.renew`, `defaultTotpStep`, `totpCounter`, `TotpValidAt`, `totpValidAt_lt_add`, `not_totpValidAt_default_after_30s` |
| `Papers/arxiv_2403_13020/Protocol.lean` | §3.2–§3.3 (`main.tex:122–157`) | `AsopSession`, `ServerView`, `AuthView`, `DeviceView`, `ProtocolSnapshot`, `initSnapshot`, `AsopAction`, `AsopStep`, `asopLTS` (`Cslib.LTS`), `revoked_mTrInv`, `revocation_blocks_chainToken`, `erk_expired_blocks_onboarding`, `totp_expired_blocks_registration` |
| `Papers/arxiv_2403_13020/Security.lean` | §3.3 (`main.tex:149–157`) | `honestTrace`, `honest_onboarding_mTr`, `honest_onboarding_in_traces`, `relogin_enables_onboarding_after_expiry`, `transient_token_secrecy`, `FullDyInv`, `signed_token_secrecy`, `server_registration_authentic`, `long_lived_token_secrecy`, `auth_connected_authentic`, `device_onboarding_authentic_of_secret_pkD`, `attack_server_spoofing_when_devPubKey_public`, `attack_key_substitution_when_compassKey_compromised`, `attack_fake_connected_without_tls` |
| `Papers/arxiv_2403_13020/SovereigntyAndPrimitives.lean` | §2–§4 (`main.tex:65, 106, 135, 149–154, 179`) | `VoucherHop`, `ValidVoucherChain`, `fido_voucher_fails_on_wrong_key`, `fido_voucher_fails_on_rejected_handover`, `initialKnowledgeSafe_insert_external_keys`, `PublicKeyEncScheme`, `DigitalSigScheme`, `asopProbRoundtrip`, `asop_pmf_roundtrip_eq_pure_true`, `canonical_session_security_witness`, `canonical_session_attacks_witness`, `canonical_fido_voucher_witness`, `asop_pmf_roundtrip_witness` |
| `Papers/arxiv_2403_13020.lean` | Top-level export | Re-exports all five submodules. |

## Formalization Notes

Because `arXiv:2403.13020` presents a preliminary high-level protocol description and notes that a
formal security analysis is left for future work (`main.tex:157`), formalizing the literal
Section 3.3 message flow in a full active Dolev-Yao LTS clarifies four precise structural points:

1. **Unauthenticated Message 4 when `D^S_p` is public (`main.tex:154`)**: Message 4
   (`S → D : D^S_p(T_D, S^D_p)`) is encrypted under `D`'s public key without a server signature.
   Because `D` generates `(D^S_s, D^S_p)` freshly in Step 3 and transmits `D^S_p` exclusively
   inside `S^A_p(...)` (`main.tex:152`), device-side authenticity of `(T_D, S^D_p)` holds if
   `D^S_p` stays confidential prior to Step 5
   (`Papers.arxiv_2403_13020.device_onboarding_authentic_of_secret_pkD`). Conversely, if
   `D^S_p` is assumed public in the adversary's initial knowledge, an active adversary can spoof
   Message 4 and install an arbitrary `(advTok, kAdv)` on `D` without compromising any honest
   private key or `C_K` and even with TLS 1.3 enabled on `S ↔ A`
   (`Papers.arxiv_2403_13020.attack_server_spoofing_when_devPubKey_public`).
2. **Absence of device-identity/key binding in `A`'s signature under compromised `C_K`
   (`main.tex:151–154`)**: Authenticator `A`'s signature `A^S_s(S^A_p(T_n))` in Message 2 does not
   bind `D_u` or `D^S_p`. When `C_K` is uncompromised, `S` only accepts `(D_u, D^S_p)` from the
   honest device and `T_D` stays secret
   (`Papers.arxiv_2403_13020.server_registration_authentic`,
   `Papers.arxiv_2403_13020.long_lived_token_secrecy`). If `C_K` is compromised, an active
   adversary can extract `A^S_s(S^A_p(T_n))` from Message 2, substitute an attacker key `kAdv`
   and UUID `advUuid` into Message 3, register them at `S`, trigger `<connected>` at `A`, and
   decrypt `T_D` from Message 4
   (`Papers.arxiv_2403_13020.attack_key_substitution_when_compassKey_compromised`), whereas
   blind secrecy of `T_n` itself still holds
   (`Papers.arxiv_2403_13020.transient_token_secrecy`).
3. **Necessity of TLS 1.3 peer authentication on `S ↔ A` for Message 5 (`main.tex:149, 154`)**:
   Message 5 (`S → A : A^S_p(D_u || <connected>)`) carries no signature from `S`. Authenticity of
   `A`'s `<connected>` state (`Papers.arxiv_2403_13020.auth_connected_authentic`) therefore
   depends on the TLS 1.3 channel specified at `main.tex:149`; without `S ↔ A` transport
   authentication (`tlsAuthSA = false`), an active adversary knowing `A^S_p` and `D_u` can spoof
   Message 5 in one step (`Papers.arxiv_2403_13020.attack_fake_connected_without_tls`).
4. **Separation of KEM/PKE and digital signature roles in the CRYSTALS suite (`main.tex:149, 151`)**:
   Section 3.3 cites CRYSTALS-KYBER (a key encapsulation / public-key encryption primitive) when
   generating `(A^S_s, A^S_p)` (`main.tex:149`), while `main.tex:151` uses `A^S_s` to sign
   `S^A_p(T_n)` (a digital signature operation, corresponding in the CRYSTALS suite to
   CRYSTALS-Dilithium). The probabilistic round-trip model (`asopProbRoundtrip`) separates
   encryption (`PublicKeyEncScheme`) and signing (`DigitalSigScheme`) cleanly alongside
   `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` for `C_K`.
