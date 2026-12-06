module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Perugini, Andrea Vesco, "An
   Efficient TLS 1.3 Handshake Protocol with VC Certificate Type", arXiv:2407.12536,
   https://arxiv.org/abs/2407.12536, DOI: https://doi.org/10.1109/CCNC54725.2025.10975914.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12536.Security

/-!
# Unconditional Non-Degenerate Protocol and Security Witnesses

Concrete, non-degenerate instantiations demonstrating joint satisfiability of all protocol,
SSI-lifecycle, handshake-LTS, active-MiTM, and privacy hypotheses across
`Papers.arxiv_2407_12536` over nontrivial carriers (`ZMod 23` Diffie-Hellman with generator `5`,
an 8-key signature scheme with distinct public/secret key maps, multiple DID methods, 3-link
X.509 chains, and distinct Issuer/Server/Client DIDs).

## Main results

* `Papers.arxiv_2407_12536.ssi_lifecycle_nonvacuity`: witnesses DID creation, Issuer VC
  verification, autonomous key rotation without VC refresh, and immediate deactivation revocation.
* `Papers.arxiv_2407_12536.unilateral_vc_handshake_witness`,
  `Papers.arxiv_2407_12536.mutual_vc_handshake_witness`,
  `Papers.arxiv_2407_12536.hybrid_handshakes_witness`, and
  `Papers.arxiv_2407_12536.fallback_x509_handshake_witness`: witnesses complete `Cslib.LTS.MTr`
  executions across all four TLS 1.3 modes with identical RFC-8446 message-kind flows.
* `Papers.arxiv_2407_12536.cleartext_mitm_and_privacy_witness`: witnesses probability-`1`
  clear-text MiTM impersonation alongside the Section 4.2 privacy separation (`0` vs `1` advantage).
-/

public section

namespace Papers.arxiv_2407_12536

open Cslib
open Cslib.Crypto
open Cslib.Algorithms.StatefulProcesses.DiffieHellman
open scoped Cslib.Probability.PMF

/-- Concrete public-key derivation `k ↦ k + 3 (mod 8)` separating public and secret key
representations on `Fin 8`. -/
def demoDerivePK (sk : Fin 8) : Fin 8 :=
  ⟨(sk.val + 3) % 8, Nat.mod_lt _ (by omega)⟩

/-- Concrete deterministic 8-key signature scheme over `Fin 8` keys and `ℕ` messages with uniform
key generation. -/
def demoSigScheme : Signature.Scheme (Fin 8) (Fin 8) ℕ (Fin 8 × ℕ) where
  keyGen := (fun sk ↦ (demoDerivePK sk, sk)) <$> ProbComp.unifFin 7
  sign sk m := pure (demoDerivePK sk, m)
  verify pk m σ := decide (σ = (pk, m))

/-- Correctness of `demoSigScheme`. -/
theorem demoSigScheme_correct : demoSigScheme.Correct := by
  intro keys hkeys m σ hσ
  simp only [demoSigScheme, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.support_map,
    Set.mem_image] at hkeys
  obtain ⟨sk, _, hpair⟩ := hkeys
  simp only [demoSigScheme, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hσ
  subst hpair
  subst hσ
  simp [demoSigScheme]

/-- Concrete DID methods (`iota = 1`, `ethr = 2`, `key = 3`). -/
def iotaMethod : DIDMethod := ⟨⟨1, by omega⟩⟩

/-- Secondary DID method (`ethr = 2`) for multi-method negotiation tests. -/
def ethrMethod : DIDMethod := ⟨⟨2, by omega⟩⟩

/-- Unshared DID method (`key = 3`) for incompatibility tests. -/
def keyMethod : DIDMethod := ⟨⟨3, by omega⟩⟩

/-- Concrete two-method `DIDMethodList` `[iota, ethr]`. -/
def demoDidMethods : DIDMethodList where
  methods := [iotaMethod, ethrMethod]
  nonempty := by decide
  length_le := by decide

/-- Concrete Issuer DID on `iotaMethod`. -/
def demoIssuerDID : DID (Fin 16) := ⟨iotaMethod, ⟨1, by omega⟩⟩

/-- Concrete Server DID on `iotaMethod`. -/
def demoServerDID : DID (Fin 16) := ⟨iotaMethod, ⟨2, by omega⟩⟩

/-- Concrete Client DID on `ethrMethod`. -/
def demoClientDID : DID (Fin 16) := ⟨ethrMethod, ⟨3, by omega⟩⟩

/-- Second distinct Server DID on `iotaMethod` for privacy-distinguishing witnesses. -/
def demoAltServerDID : DID (Fin 16) := ⟨iotaMethod, ⟨4, by omega⟩⟩

/-- Standard W3C VC `@context` string from `main.tex:107`. -/
def demoContext : String := "https://www.w3.org/2018/credentials/v1"

/-- Concrete VC claims for the server node (`main.tex:106-116`). -/
def demoServerClaims : VCClaims (Fin 16) String where
  context := demoContext
  credId := "https://iot.example/credentials/1"
  issuer := demoIssuerDID
  issuanceTime := 100
  expirationTime := 2000
  subject := demoServerDID
  claim := "IoTCredential:Server"

/-- Concrete VC claims for the client node (`main.tex:106-116`). -/
def demoClientClaims : VCClaims (Fin 16) String where
  context := demoContext
  credId := "https://iot.example/credentials/2"
  issuer := demoIssuerDID
  issuanceTime := 100
  expirationTime := 2000
  subject := demoClientDID
  claim := "IoTCredential:Client"

/-- Simple message encoding of VC claims into `ℕ` for `demoSigScheme`. -/
def demoEncodeVC (c : VCClaims (Fin 16) String) : ℕ :=
  c.subject.specificId.val + 16 * c.issuer.specificId.val

/-- Simple encoding of public keys into `ℕ` for X.509 chain verification. -/
def demoEncodePK (pk : Fin 8) : ℕ :=
  1000 + pk.val

/-- Concrete ledger populated with Issuer (`sk = 0`), Server (`sk = 1`), and Client (`sk = 2`). -/
def demoLedger : Ledger (Fin 16) (Fin 8) :=
  ((Ledger.empty.create demoIssuerDID (demoDerivePK ⟨0, by omega⟩)).create
    demoServerDID (demoDerivePK ⟨1, by omega⟩)).create
    demoClientDID (demoDerivePK ⟨2, by omega⟩)

/-- Issuer-signed Verifiable Credential for `demoServerDID`. -/
def demoServerVC : VerifiableCredential (Fin 16) String (Fin 8 × ℕ) where
  claims := demoServerClaims
  issuerProof := (demoDerivePK ⟨0, by omega⟩, demoEncodeVC demoServerClaims)

/-- Issuer-signed Verifiable Credential for `demoClientDID`. -/
def demoClientVC : VerifiableCredential (Fin 16) String (Fin 8 × ℕ) where
  claims := demoClientClaims
  issuerProof := (demoDerivePK ⟨0, by omega⟩, demoEncodeVC demoClientClaims)

/-- Concrete 3-link X.509 wire chain (`[interm, leaf]`, Root CA `sk = 4`, Intermediate CA `sk = 5`,
Leaf `sk = 6`, matching `main.tex:288, 305`). -/
def demoX509Chain : List (X509Link (Fin 8) (Fin 8 × ℕ)) :=
  [ { subjectPK := demoDerivePK ⟨5, by omega⟩
      issuerSig := (demoDerivePK ⟨4, by omega⟩, demoEncodePK (demoDerivePK ⟨5, by omega⟩)) },
    { subjectPK := demoDerivePK ⟨6, by omega⟩
      issuerSig := (demoDerivePK ⟨5, by omega⟩, demoEncodePK (demoDerivePK ⟨6, by omega⟩)) } ]

/-- Helper: concrete transcript hash taking transcript length plus tag. -/
def demoTranscriptHash (tr : List (HandshakeMsg (Fin 16) String (Fin 8) (Fin 8 × ℕ) ℕ ℕ 23)) :
    ℕ :=
  5000 + tr.length

/-- Concrete TLS 1.3 handshake suite over `ZMod 23` (generator `5`) parameterized by server
capabilities and mutual-authentication flag. -/
def demoSuite (caps : ServerCapabilities) (mutAuth : Bool) :
    HandshakeSuite (Fin 16) String ℕ ℕ (Fin 8) (Fin 8) ℕ (Fin 8 × ℕ) 23 where
  dhGenerator := (5 : ZMod 23)
  sigScheme := demoSigScheme
  encodeVC := demoEncodeVC
  encodePK := demoEncodePK
  transcriptHash := demoTranscriptHash
  hkdf sec d := sec.val + 23 * d
  finishedTag k d := k + d
  expectedContext := demoContext
  now := 500
  rootCA := demoDerivePK ⟨4, by omega⟩
  trustedRPKs := []
  trustedIssuers := [demoIssuerDID]
  ledger := demoLedger
  serverCaps := caps
  mutualAuth := mutAuth

private theorem demo_did_ne {d₁ d₂ : DID (Fin 16)}
    (h : d₁.specificId.val ≠ d₂.specificId.val) : d₁ ≠ d₂ := fun heq ↦
  h (congrArg (fun d ↦ d.specificId.val) heq)

private theorem demoLedger_resolve_issuer :
    demoLedger.resolve demoIssuerDID = some (demoDerivePK ⟨0, by omega⟩) := by
  unfold demoLedger
  rw [Ledger.resolve_create_ne _ (demo_did_ne (by decide)),
    Ledger.resolve_create_ne _ (demo_did_ne (by decide))]
  exact Ledger.resolve_create_self (Ledger.lookup_empty _) _

private theorem demoLedger_resolve_server :
    demoLedger.resolve demoServerDID = some (demoDerivePK ⟨1, by omega⟩) := by
  unfold demoLedger
  rw [Ledger.resolve_create_ne _ (demo_did_ne (by decide))]
  apply Ledger.resolve_create_self
  rw [Ledger.lookup_create_ne _ (demo_did_ne (by decide)), Ledger.lookup_empty]

private theorem demoLedger_resolve_client :
    demoLedger.resolve demoClientDID = some (demoDerivePK ⟨2, by omega⟩) := by
  unfold demoLedger
  apply Ledger.resolve_create_self
  rw [Ledger.lookup_create_ne _ (demo_did_ne (by decide)),
    Ledger.lookup_create_ne _ (demo_did_ne (by decide)), Ledger.lookup_empty]

private theorem demoServerVC_valid :
    verifyVC demoSigScheme demoEncodeVC demoContext 500 [demoIssuerDID] demoLedger demoServerVC =
      true := by
  rw [verifyVC_eq_true_iff]
  refine ⟨List.mem_singleton.mpr rfl, demoDerivePK ⟨0, by omega⟩, demoLedger_resolve_issuer, ?_⟩
  rw [verifyVCWithIssuerKey_eq_true_iff]
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  decide

private theorem demoClientVC_valid :
    verifyVC demoSigScheme demoEncodeVC demoContext 500 [demoIssuerDID] demoLedger demoClientVC =
      true := by
  rw [verifyVC_eq_true_iff]
  refine ⟨List.mem_singleton.mpr rfl, demoDerivePK ⟨0, by omega⟩, demoLedger_resolve_issuer, ?_⟩
  rw [verifyVCWithIssuerKey_eq_true_iff]
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  decide

private theorem demoX509Chain_valid :
    verifyX509Chain demoSigScheme demoEncodePK (demoDerivePK ⟨4, by omega⟩) demoX509Chain =
      some (demoDerivePK ⟨6, by omega⟩) := by
  unfold demoX509Chain
  apply verifyX509Chain_two_links <;> decide

private theorem demoSuite_verify_serverVC (caps : ServerCapabilities) (mutAuth : Bool)
    {expected : CertificateType} {peerDm : Option DIDMethodList} {shared : DIDMethodList}
    (hexp : expected = .vc) (hdm : peerDm = some shared)
    (hcompat : vcMethodCompatible demoServerVC shared = true) :
    verifyAuthCredential (demoSuite caps mutAuth).sigScheme (demoSuite caps mutAuth).encodeVC
      (demoSuite caps mutAuth).encodePK (demoSuite caps mutAuth).expectedContext
      (demoSuite caps mutAuth).now (demoSuite caps mutAuth).rootCA
      (demoSuite caps mutAuth).trustedRPKs (demoSuite caps mutAuth).trustedIssuers
      (demoSuite caps mutAuth).ledger
      expected peerDm (.vc demoServerVC) = some (demoDerivePK ⟨1, by omega⟩) := by
  rw [verifyAuthCredential_vc_eq_some_iff]
  exact ⟨hexp, shared, hdm, hcompat, demoServerVC_valid, demoLedger_resolve_server⟩

private theorem demoSuite_verify_clientVC (caps : ServerCapabilities) (mutAuth : Bool)
    {expected : CertificateType} {peerDm : Option DIDMethodList} {shared : DIDMethodList}
    (hexp : expected = .vc) (hdm : peerDm = some shared)
    (hcompat : vcMethodCompatible demoClientVC shared = true) :
    verifyAuthCredential (demoSuite caps mutAuth).sigScheme (demoSuite caps mutAuth).encodeVC
      (demoSuite caps mutAuth).encodePK (demoSuite caps mutAuth).expectedContext
      (demoSuite caps mutAuth).now (demoSuite caps mutAuth).rootCA
      (demoSuite caps mutAuth).trustedRPKs (demoSuite caps mutAuth).trustedIssuers
      (demoSuite caps mutAuth).ledger
      expected peerDm (.vc demoClientVC) = some (demoDerivePK ⟨2, by omega⟩) := by
  rw [verifyAuthCredential_vc_eq_some_iff]
  exact ⟨hexp, shared, hdm, hcompat, demoClientVC_valid, demoLedger_resolve_client⟩

private theorem demoSuite_verify_x509 (caps : ServerCapabilities) (mutAuth : Bool)
    {expected : CertificateType} {peerDm : Option DIDMethodList} (hexp : expected = .x509) :
    verifyAuthCredential (demoSuite caps mutAuth).sigScheme (demoSuite caps mutAuth).encodeVC
      (demoSuite caps mutAuth).encodePK (demoSuite caps mutAuth).expectedContext
      (demoSuite caps mutAuth).now (demoSuite caps mutAuth).rootCA
      (demoSuite caps mutAuth).trustedRPKs (demoSuite caps mutAuth).trustedIssuers
      (demoSuite caps mutAuth).ledger
      expected peerDm (.x509 demoX509Chain) = some (demoDerivePK ⟨6, by omega⟩) := by
  rw [verifyAuthCredential_x509_eq_some_iff]
  exact ⟨hexp, demoX509Chain_valid⟩

/-- Concrete client extensions offering `VC` and `X.509` with `demoDidMethods`. -/
def demoClientExts : ClientExtensions where
  clientCertTypes := some [.vc, .x509]
  serverCertTypes := some [.vc, .x509]
  didMethods := some demoDidMethods

private theorem demoClientExts_wellFormed : demoClientExts.WellFormed := by
  rw [ClientExtensions.wellFormed_iff]
  intro _ _ _
  rfl

/-- **Unconditional non-degenerate SSI lifecycle witness** (`main.tex:44, 80-98`): verifies VC
validity, autonomous key rotation (`sk = 1 → sk = 7`) preserving the unrefreshed VC, and immediate
invalidation upon DID deactivation. -/
theorem ssi_lifecycle_nonvacuity :
    demoLedger.WellFormed ∧
    verifyVC demoSigScheme demoEncodeVC demoContext 500 [demoIssuerDID] demoLedger demoServerVC =
      true ∧
    verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500 [demoIssuerDID]
      (demoLedger.update demoServerDID (demoDerivePK ⟨7, by omega⟩))
      { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨7, by omega⟩, 42) } =
        true ∧
    verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500 [demoIssuerDID]
      (demoLedger.deactivate demoServerDID)
      { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨1, by omega⟩, 42) } =
        false := by
  have hwf : demoLedger.WellFormed :=
    Ledger.create_wellFormed
      (Ledger.create_wellFormed
        (Ledger.create_wellFormed Ledger.wellFormed_empty _ _) _ _) _ _
  have hrot :
      verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500 [demoIssuerDID]
        (demoLedger.update demoServerDID (demoDerivePK ⟨7, by omega⟩))
        { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨7, by omega⟩, 42) } =
          true := by
    apply verifyVP_after_key_rotation demoSigScheme_correct demoEncodeVC (fun _ n ↦ n)
      demoContext 500 [demoIssuerDID] demoLedger demoServerVC 42 (demo_did_ne (by decide))
      demoServerVC_valid demoLedger_resolve_server
    · simp only [demoSigScheme, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.support_map,
        Set.mem_image]
      exact ⟨⟨7, by omega⟩, by simp, rfl⟩
    · simp [demoSigScheme]
  have hdeact :
      verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500 [demoIssuerDID]
        (demoLedger.deactivate demoServerDID)
        { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨1, by omega⟩, 42) } =
          false :=
    verifyVP_after_subject_deactivate_eq_false demoSigScheme demoEncodeVC (fun _ n ↦ n)
      demoContext 500 [demoIssuerDID] demoLedger
      { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨1, by omega⟩, 42) }
  exact ⟨hwf, demoServerVC_valid, hrot, hdeact⟩

/-- **Unconditional unilateral VC handshake witness** (`main.tex:176, 181, 205-209`): exhibits a
7-step `Cslib.LTS.MTr` execution over `ZMod 23` reaching `established` with matching DH keys and a
verified Layer-3 Verifiable Presentation. -/
theorem unilateral_vc_handshake_witness :
    let caps : ServerCapabilities :=
      { supportsRFC7250 := true
        clientCertTypes := [.vc, .x509]
        serverCertTypes := [.vc, .x509]
        didMethods := [iotaMethod, ethrMethod] }
    let suite := demoSuite caps false
    ∃ trace sEnd,
      (tlsHandshakeLTS suite).MTr SessionState.initial trace sEnd ∧
      sEnd.phase = .established ∧
      trace.map HandshakeMsg.kind = unilateralRFC8446Flow ∧
      sEnd.serverCred = some (.vc demoServerVC) ∧
      ∃ sec key,
        sEnd.clientSharedSecret = some sec ∧
        sEnd.serverSharedSecret = some sec ∧
        sEnd.clientSessionKey = some key ∧
        sEnd.serverSessionKey = some key := by
  intro caps suite
  obtain ⟨resp, shared, hneg, _, hselS, hsh, hiota⟩ :=
    negotiateExtensions_full_vc (client := demoClientExts) (server := caps)
      (cList := demoDidMethods) (m := iotaMethod) rfl ⟨[.x509], rfl⟩ ⟨[.x509], rfl⟩ rfl
      (by decide) (by decide) (by simp [demoDidMethods]) (by simp [caps])
  have heffS : resp.effectiveServerType = .vc :=
    ServerEncryptedExtensions.effectiveServerType_eq_of_some hselS
  have hcompat : vcMethodCompatible demoServerVC shared = true :=
    (vcMethodCompatible_eq_true_iff _ _).mpr hiota
  obtain ⟨trace, sEnd, hmtr, hest, hflow, _, hcred⟩ :=
    unilateral_handshake_completes suite rfl 101 202 6 15 demoClientExts demoClientExts_wellFormed
      resp hneg (.vc demoServerVC)
      (by rw [AuthCredential.certType_vc, heffS])
      (fun vc hv ↦ by cases hv; exact ⟨shared, hsh, hcompat⟩)
      (demoDerivePK ⟨1, by omega⟩)
      (demoSuite_verify_serverVC caps false heffS hsh hcompat)
      (fun m ↦ (demoDerivePK ⟨1, by omega⟩, m))
      (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
  obtain ⟨sec, key, h1, h2, h3, h4⟩ :=
    reachable_dh_key_agreement suite ⟨trace, hmtr⟩ hest
  exact ⟨trace, sEnd, hmtr, hest, hflow, hcred, sec, key, h1, h2, h3, h4⟩

/-- **Unconditional mutual VC handshake witness** (`main.tex:176, 209, 355-359`): exhibits a
10-step `Cslib.LTS.MTr` authenticating both the server (`iotaMethod`) and the client
(`ethrMethod`) with VCs over `ZMod 23`. -/
theorem mutual_vc_handshake_witness :
    let caps : ServerCapabilities :=
      { supportsRFC7250 := true
        clientCertTypes := [.vc, .x509]
        serverCertTypes := [.vc, .x509]
        didMethods := [iotaMethod, ethrMethod] }
    let suite := demoSuite caps true
    ∃ trace sEnd,
      (tlsHandshakeLTS suite).MTr SessionState.initial trace sEnd ∧
      sEnd.phase = .established ∧
      trace.map HandshakeMsg.kind = mutualRFC8446Flow ∧
      sEnd.serverCred = some (.vc demoServerVC) ∧
      sEnd.clientCred = some (.vc demoClientVC) := by
  intro caps suite
  obtain ⟨resp, shared, hneg, hselC, hselS, hsh, hiota⟩ :=
    negotiateExtensions_full_vc (client := demoClientExts) (server := caps)
      (cList := demoDidMethods) (m := iotaMethod) rfl ⟨[.x509], rfl⟩ ⟨[.x509], rfl⟩ rfl
      (by decide) (by decide) (by simp [demoDidMethods]) (by simp [caps])
  have hwfResp := negotiateExtensions_wellFormed hneg
  have hethr : ethrMethod ∈ shared.methods :=
    (ServerEncryptedExtensions.wellFormed_sharedDidMethods_iff hwfResp rfl hsh ethrMethod).mpr
      ⟨by simp [demoDidMethods], by simp [caps]⟩
  have heffS : resp.effectiveServerType = .vc :=
    ServerEncryptedExtensions.effectiveServerType_eq_of_some hselS
  have heffC : resp.effectiveClientType = .vc :=
    ServerEncryptedExtensions.effectiveClientType_eq_of_some hselC
  have hcompatS : vcMethodCompatible demoServerVC shared = true :=
    (vcMethodCompatible_eq_true_iff _ _).mpr hiota
  have hcompatC : vcMethodCompatible demoClientVC shared = true :=
    (vcMethodCompatible_eq_true_iff _ _).mpr hethr
  obtain ⟨trace, sEnd, hmtr, hest, hflow, _, hcredS, hcredC⟩ :=
    mutual_handshake_completes suite rfl 101 202 6 15 demoClientExts demoClientExts_wellFormed
      resp hneg (.vc demoServerVC) (.vc demoClientVC)
      (by rw [AuthCredential.certType_vc, heffS])
      (by rw [AuthCredential.certType_vc, heffC])
      (fun vc hv ↦ by cases hv; exact ⟨shared, hsh, hcompatS⟩)
      (fun vc hv ↦ by cases hv; exact ⟨shared, hsh, hcompatC⟩)
      (demoDerivePK ⟨1, by omega⟩) (demoDerivePK ⟨2, by omega⟩)
      (demoSuite_verify_serverVC caps true heffS hsh hcompatS)
      (demoSuite_verify_clientVC caps true heffC hsh hcompatC)
      (fun m ↦ (demoDerivePK ⟨1, by omega⟩, m))
      (fun m ↦ (demoDerivePK ⟨2, by omega⟩, m))
      (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
      (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
  exact ⟨trace, sEnd, hmtr, hest, hflow, hcredS, hcredC⟩

/-- **Unconditional hybrid handshakes witness** (`main.tex:176, 211, 360-362`): exhibits complete
10-step `Cslib.LTS.MTr` executions for both hybrid directions — `(X.509 client, VC server)` and
`(VC client, X.509 server)` — using the 3-link `demoX509Chain`. -/
theorem hybrid_handshakes_witness :
    let caps : ServerCapabilities :=
      { supportsRFC7250 := true
        clientCertTypes := [.vc, .x509]
        serverCertTypes := [.vc, .x509]
        didMethods := [iotaMethod, ethrMethod] }
    let suite := demoSuite caps true
    (∃ trace sEnd,
      (tlsHandshakeLTS suite).MTr SessionState.initial trace sEnd ∧
      sEnd.phase = .established ∧
      trace.map HandshakeMsg.kind = mutualRFC8446Flow ∧
      sEnd.serverCred = some (.vc demoServerVC) ∧
      sEnd.clientCred = some (.x509 demoX509Chain)) ∧
    (∃ trace sEnd,
      (tlsHandshakeLTS suite).MTr SessionState.initial trace sEnd ∧
      sEnd.phase = .established ∧
      trace.map HandshakeMsg.kind = mutualRFC8446Flow ∧
      sEnd.serverCred = some (.x509 demoX509Chain) ∧
      sEnd.clientCred = some (.vc demoClientVC)) := by
  intro caps suite
  constructor
  · let cExts : ClientExtensions :=
      { clientCertTypes := some [.x509]
        serverCertTypes := some [.vc]
        didMethods := some demoDidMethods }
    have hwf : cExts.WellFormed := by
      rw [ClientExtensions.wellFormed_iff]
      intro _ _ _
      rfl
    obtain ⟨resp, shared, hneg, heffC, heffS, hsh, hiota⟩ :=
      negotiateExtensions_hybrid_x509_client_vc_server (client := cExts) (server := caps)
        (cList := demoDidMethods) (m := iotaMethod) rfl rfl ⟨[], rfl⟩ rfl (by decide) (by decide)
        (by simp [demoDidMethods]) (by simp [caps])
    have hcompatS : vcMethodCompatible demoServerVC shared = true :=
      (vcMethodCompatible_eq_true_iff _ _).mpr hiota
    obtain ⟨trace, sEnd, hmtr, hest, hflow, _, hcredS, hcredC⟩ :=
      mutual_handshake_completes suite rfl 11 22 6 15 cExts hwf resp hneg
        (.vc demoServerVC) (.x509 demoX509Chain)
        (by rw [AuthCredential.certType_vc, heffS])
        (by rw [AuthCredential.certType_x509, heffC])
        (fun vc hv ↦ by cases hv; exact ⟨shared, hsh, hcompatS⟩)
        (fun _ hv ↦ by cases hv)
        (demoDerivePK ⟨1, by omega⟩) (demoDerivePK ⟨6, by omega⟩)
        (demoSuite_verify_serverVC caps true heffS hsh hcompatS)
        (demoSuite_verify_x509 caps true heffC)
        (fun m ↦ (demoDerivePK ⟨1, by omega⟩, m))
        (fun m ↦ (demoDerivePK ⟨6, by omega⟩, m))
        (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
        (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
    exact ⟨trace, sEnd, hmtr, hest, hflow, hcredS, hcredC⟩
  · let cExts : ClientExtensions :=
      { clientCertTypes := some [.vc]
        serverCertTypes := some [.x509]
        didMethods := none }
    have hwf : cExts.WellFormed := by
      rw [ClientExtensions.wellFormed_iff]
      intro offered hoff hvc
      simp only [cExts, Option.some.injEq] at hoff
      subst hoff
      simp at hvc
    obtain ⟨resp, shared, hneg, heffC, heffS, hsh, hethr⟩ :=
      negotiateExtensions_hybrid_vc_client_x509_server (client := cExts) (server := caps)
        (m := ethrMethod) rfl ⟨[], rfl⟩ rfl (by decide) (by decide)
        (by simp [caps]) (by decide) (fun cList hc ↦ by simp [cExts] at hc)
    have hcompatC : vcMethodCompatible demoClientVC shared = true :=
      (vcMethodCompatible_eq_true_iff _ _).mpr hethr
    obtain ⟨trace, sEnd, hmtr, hest, hflow, _, hcredS, hcredC⟩ :=
      mutual_handshake_completes suite rfl 33 44 6 15 cExts hwf resp hneg
        (.x509 demoX509Chain) (.vc demoClientVC)
        (by rw [AuthCredential.certType_x509, heffS])
        (by rw [AuthCredential.certType_vc, heffC])
        (fun _ hv ↦ by cases hv)
        (fun vc hv ↦ by cases hv; exact ⟨shared, hsh, hcompatC⟩)
        (demoDerivePK ⟨6, by omega⟩) (demoDerivePK ⟨2, by omega⟩)
        (demoSuite_verify_x509 caps true heffS)
        (demoSuite_verify_clientVC caps true heffC hsh hcompatC)
        (fun m ↦ (demoDerivePK ⟨6, by omega⟩, m))
        (fun m ↦ (demoDerivePK ⟨2, by omega⟩, m))
        (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
        (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
    exact ⟨trace, sEnd, hmtr, hest, hflow, hcredS, hcredC⟩

/-- **Unconditional RFC-7250 fallback witness** (`main.tex:54, 176, 212, 363`): when the server
does not implement RFC-7250 (`supportsRFC7250 = false`), a VC-capable client falls back to the
original 7-message X.509 handshake flow `unilateralRFC8446Flow`. -/
theorem fallback_x509_handshake_witness :
    let legacyCaps : ServerCapabilities :=
      { supportsRFC7250 := false
        clientCertTypes := [.x509]
        serverCertTypes := [.x509]
        didMethods := [] }
    let suite := demoSuite legacyCaps false
    ∃ trace sEnd,
      (tlsHandshakeLTS suite).MTr SessionState.initial trace sEnd ∧
      sEnd.phase = .established ∧
      trace.map HandshakeMsg.kind = unilateralRFC8446Flow ∧
      sEnd.serverCred = some (.x509 demoX509Chain) := by
  intro legacyCaps suite
  obtain ⟨resp, hneg, _, _, _, heffS⟩ :=
    negotiateExtensions_fallback_no_rfc7250 demoClientExts (server := legacyCaps) rfl
  obtain ⟨trace, sEnd, hmtr, hest, hflow, _, hcredS⟩ :=
    unilateral_handshake_completes suite rfl 55 66 6 15 demoClientExts demoClientExts_wellFormed
      resp hneg (.x509 demoX509Chain) (by rw [AuthCredential.certType_x509, heffS])
      (fun _ hv ↦ by cases hv)
      (demoDerivePK ⟨6, by omega⟩)
      (demoSuite_verify_x509 legacyCaps false heffS)
      (fun m ↦ (demoDerivePK ⟨6, by omega⟩, m))
      (fun m ↦ by simp [suite, demoSuite, demoSigScheme])
  exact ⟨trace, sEnd, hmtr, hest, hflow, hcredS⟩

private def demoAltServerClaims : VCClaims (Fin 16) String where
  context := demoContext
  credId := "https://iot.example/credentials/3"
  issuer := demoIssuerDID
  issuanceTime := 100
  expirationTime := 2000
  subject := demoAltServerDID
  claim := "IoTCredential:AltServer"

private def demoAltServerVC : VerifiableCredential (Fin 16) String (Fin 8 × ℕ) where
  claims := demoAltServerClaims
  issuerProof := (demoDerivePK ⟨0, by omega⟩, demoEncodeVC demoAltServerClaims)

/-- Alternative ledger populated with `demoAltServerDID` (`sk = 3`) in addition to `demoLedger`. -/
def demoAltLedger : Ledger (Fin 16) (Fin 8) :=
  demoLedger.create demoAltServerDID (demoDerivePK ⟨3, by omega⟩)

private theorem demoAltLedger_resolve_issuer :
    demoAltLedger.resolve demoIssuerDID = some (demoDerivePK ⟨0, by omega⟩) := by
  unfold demoAltLedger
  rw [Ledger.resolve_create_ne _ (demo_did_ne (by decide))]
  exact demoLedger_resolve_issuer

private theorem demoAltLedger_resolve_altServer :
    demoAltLedger.resolve demoAltServerDID = some (demoDerivePK ⟨3, by omega⟩) := by
  unfold demoAltLedger
  apply Ledger.resolve_create_self
  unfold demoLedger
  rw [Ledger.lookup_create_ne _ (demo_did_ne (by decide)),
    Ledger.lookup_create_ne _ (demo_did_ne (by decide)),
    Ledger.lookup_create_ne _ (demo_did_ne (by decide)), Ledger.lookup_empty]

private theorem demoAltServerVC_valid :
    verifyVC demoSigScheme demoEncodeVC demoContext 500 [demoIssuerDID] demoAltLedger
        demoAltServerVC = true := by
  rw [verifyVC_eq_true_iff]
  refine ⟨List.mem_singleton.mpr rfl, demoDerivePK ⟨0, by omega⟩, demoAltLedger_resolve_issuer, ?_⟩
  rw [verifyVCWithIssuerKey_eq_true_iff]
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  decide

private theorem demoAltSuite_verify_serverVC (caps : ServerCapabilities) (mutAuth : Bool)
    {expected : CertificateType} {peerDm : Option DIDMethodList} {shared : DIDMethodList}
    (hexp : expected = .vc) (hdm : peerDm = some shared)
    (hcompat : vcMethodCompatible demoAltServerVC shared = true) :
    let suite := { demoSuite caps mutAuth with ledger := demoAltLedger }
    verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK suite.expectedContext
      suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers suite.ledger
      expected peerDm (.vc demoAltServerVC) = some (demoDerivePK ⟨3, by omega⟩) := by
  rw [verifyAuthCredential_vc_eq_some_iff]
  exact ⟨hexp, shared, hdm, hcompat, demoAltServerVC_valid, demoAltLedger_resolve_altServer⟩

private theorem demo_unilateral_trace_steps
    (suite : HandshakeSuite (Fin 16) String ℕ ℕ (Fin 8) (Fin 8) ℕ (Fin 8 × ℕ) 23)
    (hsig : suite.sigScheme = demoSigScheme)
    (huni : suite.mutualAuth = false) (rC rS : ℕ) (a b : ℕ)
    (cExts : ClientExtensions) (hwf : cExts.WellFormed)
    (resp : ServerEncryptedExtensions)
    (hneg : negotiateExtensions cExts suite.serverCaps = some resp)
    (vc : VerifiableCredential (Fin 16) String (Fin 8 × ℕ))
    (heff : resp.effectiveServerType = .vc)
    (hdid : ∃ dm, resp.sharedDidMethods = some dm ∧ vcMethodCompatible vc dm = true)
    (pkS : Fin 8)
    (hauth : verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
      suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
      suite.ledger resp.effectiveServerType resp.sharedDidMethods (.vc vc) = some pkS) :
    ∃ (m3 m4 m5 m6 m7 : HandshakeMsg (Fin 16) String (Fin 8) (Fin 8 × ℕ) ℕ ℕ 23)
      (sEnd : SessionState (Fin 16) String (Fin 8) (Fin 8 × ℕ) ℕ ℕ 23),
      let m1 := HandshakeMsg.clientHello (Id := Fin 16) (Claim := String) (PK := Fin 8)
        (Sig := Fin 8 × ℕ) (Key := ℕ) (p := 23) rC
        (computePublicMessage 23 suite.dhGenerator a) cExts;
      let m2 := HandshakeMsg.serverHello (Id := Fin 16) (Claim := String) (PK := Fin 8)
        (Sig := Fin 8 × ℕ) (Key := ℕ) (p := 23) rS
        (computePublicMessage 23 suite.dhGenerator b);
      m3.isClearText = false ∧ m4.isClearText = false ∧ m5.isClearText = false ∧
      m6.isClearText = false ∧ m7.isClearText = false ∧
      (tlsHandshakeLTS suite).MTr SessionState.initial [m1, m2, m3, m4, m5, m6, m7] sEnd ∧
      sEnd.phase = .established ∧
      sEnd.serverCred = some (.vc vc) := by
  let m1 := HandshakeMsg.clientHello (Id := Fin 16) (Claim := String) (PK := Fin 8)
    (Sig := Fin 8 × ℕ) (Key := ℕ) (p := 23) rC (computePublicMessage 23 suite.dhGenerator a) cExts
  let s1 : SessionState (Fin 16) String (Fin 8) (Fin 8 × ℕ) ℕ ℕ 23 :=
    { SessionState.initial with
      phase := .clientHelloSent
      transcript := [m1]
      clientExts := some cExts
      serverExts := none
      clientRandom := some rC
      clientDHExp := some a
      clientDHShare := some (computePublicMessage 23 suite.dhGenerator a) }
  have h1 : (tlsHandshakeLTS suite).Tr SessionState.initial m1 s1 :=
    HandshakeTr.clientHello SessionState.initial rC a cExts rfl hwf
  let shareS := computePublicMessage 23 suite.dhGenerator b
  let secC := computeSharedSecret 23 shareS a
  let secS := computeSharedSecret 23 (computePublicMessage 23 suite.dhGenerator a) b
  have hsecEq : secC = secS :=
    computePublicMessage_computeSharedSecret_eq 23 suite.dhGenerator a b
  let m2 := HandshakeMsg.serverHello (Id := Fin 16) (Claim := String) (PK := Fin 8)
    (Sig := Fin 8 × ℕ) (Key := ℕ) (p := 23) rS shareS
  let s2 :=
    { s1 with
      phase := .serverHelloSent
      transcript := s1.transcript ++ [m2]
      serverRandom := some rS
      serverDHExp := some b
      serverDHShare := some shareS
      clientSharedSecret := some secC
      serverSharedSecret := some secS }
  have h2 : (tlsHandshakeLTS suite).Tr s1 m2 s2 :=
    HandshakeTr.serverHello s1 rS b a (computePublicMessage 23 suite.dhGenerator a) rfl rfl rfl
  let m3 := HandshakeMsg.encryptedExtensions (Id := Fin 16) (Claim := String) (PK := Fin 8)
    (Sig := Fin 8 × ℕ) (Key := ℕ) (Nonce := ℕ) (p := 23) resp
  let tr3 := s2.transcript ++ [m3]
  let keyC := suite.hkdf secC (suite.transcriptHash tr3)
  let keyS := suite.hkdf secS (suite.transcriptHash tr3)
  have hkeyEq : keyC = keyS := congrArg (fun x ↦ suite.hkdf x (suite.transcriptHash tr3)) hsecEq
  let s3 :=
    { s2 with
      phase := .encryptedExtsSent
      transcript := tr3
      serverExts := some resp
      clientSessionKey := some keyC
      serverSessionKey := some keyS }
  have h3 : (tlsHandshakeLTS suite).Tr s2 m3 s3 :=
    HandshakeTr.encryptedExtensions s2 cExts resp secC secS rfl rfl hneg rfl rfl
  let m4 := HandshakeMsg.certificate (Id := Fin 16) (Claim := String) (PK := Fin 8)
    (Sig := Fin 8 × ℕ) (Key := ℕ) (Nonce := ℕ) (p := 23) .server (.vc vc)
  let s4 :=
    { s3 with
      phase := .serverCertSent
      transcript := s3.transcript ++ [m4]
      serverCred := some (.vc vc) }
  have h4 : (tlsHandshakeLTS suite).Tr s3 m4 s4 :=
    HandshakeTr.serverCertificate s3 resp (.vc vc) (Or.inl ⟨huni, rfl⟩) rfl
      (by rw [AuthCredential.certType_vc, heff]) (fun _ hv ↦ by cases hv; exact hdid)
  let sigS := (pkS, suite.transcriptHash s4.transcript)
  let m5 := HandshakeMsg.certificateVerify (Id := Fin 16) (Claim := String) (PK := Fin 8)
    (Key := ℕ) (Nonce := ℕ) (p := 23) .server sigS
  let s5 :=
    { s4 with
      phase := .serverVerified
      transcript := s4.transcript ++ [m5]
      serverAuthPK := some pkS
      serverAuthTranscript := some s4.transcript
      serverVerifySig := some sigS }
  have h5 : (tlsHandshakeLTS suite).Tr s4 m5 s5 := by
    apply HandshakeTr.serverCertVerify s4 resp (.vc vc) pkS sigS rfl rfl rfl hauth
    rw [hsig]
    simp [demoSigScheme, sigS]
  let m6 := HandshakeMsg.finished (Id := Fin 16) (Claim := String) (PK := Fin 8)
    (Sig := Fin 8 × ℕ) (Nonce := ℕ) (p := 23) .server
    (suite.finishedTag keyS (suite.transcriptHash s5.transcript))
  let s6 :=
    { s5 with
      phase := .serverFinishedSent
      transcript := s5.transcript ++ [m6] }
  have h6 : (tlsHandshakeLTS suite).Tr s5 m6 s6 := HandshakeTr.serverFinished s5 keyS rfl rfl
  let m7 := HandshakeMsg.finished (Id := Fin 16) (Claim := String) (PK := Fin 8)
    (Sig := Fin 8 × ℕ) (Nonce := ℕ) (p := 23) .client
    (suite.finishedTag keyC (suite.transcriptHash s6.transcript))
  let s7 :=
    { s6 with
      phase := .established
      transcript := s6.transcript ++ [m7] }
  have h7 : (tlsHandshakeLTS suite).Tr s6 m7 s7 :=
    HandshakeTr.clientFinishedUnilateral s6 keyC keyS rfl huni rfl rfl hkeyEq
  refine ⟨m3, m4, m5, m6, m7, s7, by simp [m3], by simp [m4], by simp [m5],
    by simp [m6], by simp [m7], ?_, rfl, rfl⟩
  exact .stepL h1 (.stepL h2 (.stepL h3 (.stepL h4 (.stepL h5 (.stepL h6 (.stepL h7 .refl))))))

/-- Fixed-width 8-bit little-endian binary encoding of a natural number for witness messages. -/
def demoBitEncode8 (k : ℕ) : List Bool :=
  List.ofFn (fun i : Fin 8 ↦ decide ((k / 2 ^ i.val) % 2 = 1))

/-- Non-constant fixed-width 8-bit wire encoding of demo `HandshakeMsg` values distinguishing
message kinds, negotiated `sharedDidMethods`, and VC subject DIDs (`RFC-8446` §5.4 padding). -/
def demoEncodeMsg :
    HandshakeMsg (Fin 16) String (Fin 8) (Fin 8 × ℕ) ℕ ℕ 23 → List Bool
  | .clientHello _ _ _ => demoBitEncode8 0
  | .serverHello _ _ => demoBitEncode8 1
  | .encryptedExtensions resp =>
      demoBitEncode8 (16 + (resp.sharedDidMethods.map (fun d ↦ d.methods.length)).getD 0)
  | .certificateRequest => demoBitEncode8 32
  | .certificate .server (.vc vc) => demoBitEncode8 (64 + vc.claims.subject.specificId.val)
  | .certificate .server _ => demoBitEncode8 96
  | .certificate .client _ => demoBitEncode8 112
  | .certificateVerify .server _ => demoBitEncode8 128
  | .certificateVerify .client _ => demoBitEncode8 144
  | .finished .server _ => demoBitEncode8 160
  | .finished .client _ => demoBitEncode8 176
  | .abort _ _ => demoBitEncode8 192

private theorem demoEncodeMsg_length
    (m : HandshakeMsg (Fin 16) String (Fin 8) (Fin 8 × ℕ) ℕ ℕ 23) :
    (demoEncodeMsg m).length = 8 := by
  rcases m with _ | _ | _ | _ | ⟨sender, cred⟩ | ⟨sender, _⟩ | ⟨sender, _⟩ | _
  · simp [demoEncodeMsg, demoBitEncode8]
  · simp [demoEncodeMsg, demoBitEncode8]
  · simp [demoEncodeMsg, demoBitEncode8]
  · simp [demoEncodeMsg, demoBitEncode8]
  · cases sender <;> cases cred <;> simp [demoEncodeMsg, demoBitEncode8]
  · cases sender <;> simp [demoEncodeMsg, demoBitEncode8]
  · cases sender <;> simp [demoEncodeMsg, demoBitEncode8]
  · simp [demoEncodeMsg, demoBitEncode8]

/-- **Unconditional clear-text MiTM and LTS-connected privacy separation witness**
(`main.tex:219, 221, 229-234`): instantiates `cleartext_mitm_impersonation_prob_one` (`= 1`) and
demonstrates on two reachable `tlsHandshakeLTS` servers (`demoServerDID ≠ demoAltServerDID`) with
distinct `did_methods` capabilities that a public DLT distinguishes them with advantage `1` while
passive clear-text `ClientHello` and internal-DLT wire observers have advantage `0`. -/
theorem cleartext_mitm_and_privacy_witness :
    Experiment.succProbability (cleartextMitmImpersonationExperiment demoSigScheme demoEncodeVC
      demoContext 500 demoDidMethods demoIssuerDID demoServerDID demoServerClaims 7777) = 1 ∧
    let caps₁ : ServerCapabilities :=
      { supportsRFC7250 := true
        clientCertTypes := [.vc, .x509]
        serverCertTypes := [.vc, .x509]
        didMethods := [iotaMethod, ethrMethod] }
    let caps₂ : ServerCapabilities := { caps₁ with didMethods := [iotaMethod] }
    let suite₁ := demoSuite caps₁ false
    let suite₂ := { demoSuite caps₂ false with ledger := demoAltLedger }
    (∀ D, distAdvantage
      (clientHelloPrefixView <$>
        sampleLTSClientHelloTrace suite₁ (pure 101) (pure 6) demoClientExts
          (fun _ _ ↦ pure []))
      (clientHelloPrefixView <$>
        sampleLTSClientHelloTrace suite₂ (pure 101) (pure 6) demoClientExts
          (fun _ _ ↦ pure [])) D = 0) ∧
    (∃ tr₁ s₁ tr₂ s₂,
      (tlsHandshakeLTS suite₁).MTr SessionState.initial tr₁ s₁ ∧
      (tlsHandshakeLTS suite₂).MTr SessionState.initial tr₂ s₂ ∧
      s₁.phase = .established ∧ s₂.phase = .established ∧
      dist (ProbComp.eval (pure (dltResolutionOfState (⟨0, by omega⟩ : Fin 4) s₁)))
        (ProbComp.eval (pure (dltResolutionOfState (⟨0, by omega⟩ : Fin 4) s₂))) = 1 ∧
      (∃ D, distAdvantage (pure (dltResolutionOfState (⟨0, by omega⟩ : Fin 4) s₁))
        (pure (dltResolutionOfState (⟨0, by omega⟩ : Fin 4) s₂)) D = 1) ∧
      (let valid : ℕ → List Bool → List Bool → Bool := fun _ a b ↦ decide (a.length = b.length)
       let keyGen : ℕ → ProbComp (List Bool) := fun _ ↦ pure [false]
       let encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
         fun _ _ m ↦ pure (List.replicate m.length false)
       let encodeMsg : HandshakeMsg (Fin 16) String (Fin 8) (Fin 8 × ℕ) ℕ ℕ 23 → List Bool :=
         demoEncodeMsg
       TracesPubliclyAligned valid 1 encodeMsg tr₁ tr₂ ∧
       ∀ D : List (WirePacket ℕ 23) → Experiment, Experiment.advantage
         (do let k ← keyGen 1; let w ← wireObserveTrace (encrypt 1 k) encodeMsg tr₁; D w)
         (do
           let k ← keyGen 1
           let w ← wireObserveTrace (encrypt 1 k) encodeMsg tr₂
           D w) = 0)) := by
  refine ⟨?_, ?_⟩
  · exact cleartext_mitm_impersonation_prob_one demoSigScheme_correct demoEncodeVC demoContext
      500 demoDidMethods demoIssuerDID demoServerDID demoServerClaims 7777
      (demo_did_ne (by decide)) rfl rfl rfl ⟨by decide, by decide⟩
      (by simp [demoDidMethods, demoServerDID])
  · intro caps₁ caps₂ suite₁ suite₂
    refine ⟨?_, ?_⟩
    · intro D
      exact cleartext_didMethods_observer_advantage_zero suite₁ suite₂ rfl (pure 101) (pure 6)
        demoClientExts (fun _ _ ↦ pure []) (fun _ _ ↦ pure []) D
    · obtain ⟨resp₁, shared₁, hneg₁, _, hselS₁, hsh₁, hiota₁⟩ :=
        negotiateExtensions_full_vc (client := demoClientExts) (server := caps₁)
          (cList := demoDidMethods) (m := iotaMethod) rfl ⟨[.x509], rfl⟩ ⟨[.x509], rfl⟩ rfl
          (by decide) (by decide) (by simp [demoDidMethods]) (by simp [caps₁])
      have heffS₁ : resp₁.effectiveServerType = .vc :=
        ServerEncryptedExtensions.effectiveServerType_eq_of_some hselS₁
      have hcompat₁ : vcMethodCompatible demoServerVC shared₁ = true :=
        (vcMethodCompatible_eq_true_iff _ _).mpr hiota₁
      obtain ⟨m3₁, m4₁, m5₁, m6₁, m7₁, s₁, hc3₁, hc4₁, hc5₁, hc6₁, hc7₁, hmtr₁, hest₁, hcred₁⟩ :=
        demo_unilateral_trace_steps suite₁ rfl rfl 101 202 6 15 demoClientExts
          demoClientExts_wellFormed resp₁ hneg₁ demoServerVC heffS₁ ⟨shared₁, hsh₁, hcompat₁⟩
          (demoDerivePK ⟨1, by omega⟩)
          (demoSuite_verify_serverVC caps₁ false heffS₁ hsh₁ hcompat₁)
      obtain ⟨resp₂, shared₂, hneg₂, _, hselS₂, hsh₂, hiota₂⟩ :=
        negotiateExtensions_full_vc (client := demoClientExts) (server := caps₂)
          (cList := demoDidMethods) (m := iotaMethod) rfl ⟨[.x509], rfl⟩ ⟨[.x509], rfl⟩ rfl
          (by decide) (by decide) (by simp [demoDidMethods]) (by simp [caps₂])
      have heffS₂ : resp₂.effectiveServerType = .vc :=
        ServerEncryptedExtensions.effectiveServerType_eq_of_some hselS₂
      have hcompat₂ : vcMethodCompatible demoAltServerVC shared₂ = true :=
        (vcMethodCompatible_eq_true_iff _ _).mpr hiota₂
      obtain ⟨m3₂, m4₂, m5₂, m6₂, m7₂, s₂, hc3₂, hc4₂, hc5₂, hc6₂, hc7₂, hmtr₂, hest₂, hcred₂⟩ :=
        demo_unilateral_trace_steps suite₂ rfl rfl 101 202 6 15 demoClientExts
          demoClientExts_wellFormed resp₂ hneg₂ demoAltServerVC heffS₂ ⟨shared₂, hsh₂, hcompat₂⟩
          (demoDerivePK ⟨3, by omega⟩)
          (demoAltSuite_verify_serverVC caps₂ false heffS₂ hsh₂ hcompat₂)
      refine ⟨_, s₁, _, s₂, hmtr₁, hmtr₂, hest₁, hest₂, ?_, ?_, ?_⟩
      · exact public_dlt_distinguishes_servers_tvd_one (⟨0, by omega⟩ : Fin 4)
          (⟨0, by omega⟩ : Fin 4) hcred₁ hcred₂ (demo_did_ne (by decide))
      · exact public_dlt_distinguishes_servers_advantage_one (⟨0, by omega⟩ : Fin 4)
          (⟨0, by omega⟩ : Fin 4) hcred₁ hcred₂ (demo_did_ne (by decide))
      · intro valid keyGen encrypt encodeMsg
        have halign : TracesPubliclyAligned valid 1 encodeMsg
            [HandshakeMsg.clientHello 101 (computePublicMessage 23 suite₁.dhGenerator 6)
              demoClientExts,
             HandshakeMsg.serverHello 202 (computePublicMessage 23 suite₁.dhGenerator 15),
             m3₁, m4₁, m5₁, m6₁, m7₁]
            [HandshakeMsg.clientHello 101 (computePublicMessage 23 suite₂.dhGenerator 6)
              demoClientExts,
             HandshakeMsg.serverHello 202 (computePublicMessage 23 suite₂.dhGenerator 15),
             m3₂, m4₂, m5₂, m6₂, m7₂] :=
          .cons_clear (HandshakeMsg.isClearText_clientHello _ _ _)
            (.cons_clear (HandshakeMsg.isClearText_serverHello _ _)
              (.cons_enc hc3₁ hc3₂ (by simp [valid, encodeMsg, demoEncodeMsg_length])
                (.cons_enc hc4₁ hc4₂ (by simp [valid, encodeMsg, demoEncodeMsg_length])
                  (.cons_enc hc5₁ hc5₂ (by simp [valid, encodeMsg, demoEncodeMsg_length])
                    (.cons_enc hc6₁ hc6₂ (by simp [valid, encodeMsg, demoEncodeMsg_length])
                      (.cons_enc hc7₁ hc7₂ (by simp [valid, encodeMsg, demoEncodeMsg_length])
                        .nil))))))
        refine ⟨halign, fun D ↦ ?_⟩
        refine internal_dlt_external_observer_advantage_zero valid keyGen encrypt encodeMsg halign
          (fun D' ↦ ?_) D
        have hrep :
            symmetricCPAReplyOn valid encrypt 1 [false] false =
              symmetricCPAReplyOn valid encrypt 1 [false] true := by
          funext q
          rcases q with ⟨⟨⟩, raw⟩
          simp only [symmetricCPAReplyOn, valid, encrypt, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hval
          · simp only [decide_eq_true_eq] at hval
            rw [hval]
          · rfl
        have hgame :
            symmetricCPAGameOn valid keyGen encrypt
                (traceLoRDistinguisher encodeMsg
                  [HandshakeMsg.clientHello 101 (computePublicMessage 23 suite₁.dhGenerator 6)
                    demoClientExts,
                   HandshakeMsg.serverHello 202 (computePublicMessage 23 suite₁.dhGenerator 15),
                   m3₁, m4₁, m5₁, m6₁, m7₁]
                  [HandshakeMsg.clientHello 101 (computePublicMessage 23 suite₂.dhGenerator 6)
                    demoClientExts,
                   HandshakeMsg.serverHello 202 (computePublicMessage 23 suite₂.dhGenerator 15),
                   m3₂, m4₂, m5₂, m6₂, m7₂] D') false 1 =
              symmetricCPAGameOn valid keyGen encrypt
                (traceLoRDistinguisher encodeMsg
                  [HandshakeMsg.clientHello 101 (computePublicMessage 23 suite₁.dhGenerator 6)
                    demoClientExts,
                   HandshakeMsg.serverHello 202 (computePublicMessage 23 suite₁.dhGenerator 15),
                   m3₁, m4₁, m5₁, m6₁, m7₁]
                  [HandshakeMsg.clientHello 101 (computePublicMessage 23 suite₂.dhGenerator 6)
                    demoClientExts,
                   HandshakeMsg.serverHello 202 (computePublicMessage 23 suite₂.dhGenerator 15),
                   m3₂, m4₂, m5₂, m6₂, m7₂] D') true 1 := by
          simp [symmetricCPAGameOn, keyGen, hrep]
        rw [hgame]
        exact Game.advantage_self _

/-- **Unconditional untrusted-Issuer rejection and disjoint certificate-type abort witness**:
demonstrates that an untrusted ledger DID cannot pass `verifyVC` even with a valid ledger entry
and signature, and that RFC-7250 negotiation aborts (`none`) when the client offers only `[.vc]`
to an `[.x509]`-only server. -/
theorem untrusted_issuer_and_disjoint_cert_types_witness :
    let rogueVC : VerifiableCredential (Fin 16) String (Fin 8 × ℕ) :=
      { claims := { demoServerClaims with issuer := demoServerDID }
        issuerProof := (demoDerivePK ⟨1, by omega⟩,
          demoEncodeVC { demoServerClaims with issuer := demoServerDID }) }
    verifyVC demoSigScheme demoEncodeVC demoContext 500 [demoIssuerDID] demoLedger rogueVC =
      false ∧
    negotiateExtensions
      { clientCertTypes := none, serverCertTypes := some [.vc], didMethods := some demoDidMethods }
      { supportsRFC7250 := true, clientCertTypes := [.x509], serverCertTypes := [.x509],
        didMethods := [iotaMethod] } = none := by
  intro rogueVC
  refine ⟨?_, ?_⟩
  · exact verifyVC_untrusted_issuer_eq_false demoSigScheme demoEncodeVC demoContext 500
      [demoIssuerDID] demoLedger rogueVC
      (by simp [rogueVC, demo_did_ne (d₁ := demoServerDID) (d₂ := demoIssuerDID) (by decide)])
  · exact negotiateExtensions_aborts_when_cert_types_disjoint rfl rfl (by simp)

end Papers.arxiv_2407_12536
