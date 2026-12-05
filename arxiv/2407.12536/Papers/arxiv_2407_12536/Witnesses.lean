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

public import Papers.arxiv_2407_12536.Efficiency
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
    verifyVC demoSigScheme demoEncodeVC demoContext 500 demoLedger demoServerVC = true := by
  rw [verifyVC_eq_true_iff]
  refine ⟨demoDerivePK ⟨0, by omega⟩, demoLedger_resolve_issuer, ?_⟩
  rw [verifyVCWithIssuerKey_eq_true_iff]
  refine ⟨rfl, by decide, by decide, ?_⟩
  decide

private theorem demoClientVC_valid :
    verifyVC demoSigScheme demoEncodeVC demoContext 500 demoLedger demoClientVC = true := by
  rw [verifyVC_eq_true_iff]
  refine ⟨demoDerivePK ⟨0, by omega⟩, demoLedger_resolve_issuer, ?_⟩
  rw [verifyVCWithIssuerKey_eq_true_iff]
  refine ⟨rfl, by decide, by decide, ?_⟩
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
      (demoSuite caps mutAuth).trustedRPKs (demoSuite caps mutAuth).ledger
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
      (demoSuite caps mutAuth).trustedRPKs (demoSuite caps mutAuth).ledger
      expected peerDm (.vc demoClientVC) = some (demoDerivePK ⟨2, by omega⟩) := by
  rw [verifyAuthCredential_vc_eq_some_iff]
  exact ⟨hexp, shared, hdm, hcompat, demoClientVC_valid, demoLedger_resolve_client⟩

private theorem demoSuite_verify_x509 (caps : ServerCapabilities) (mutAuth : Bool)
    {expected : CertificateType} {peerDm : Option DIDMethodList} (hexp : expected = .x509) :
    verifyAuthCredential (demoSuite caps mutAuth).sigScheme (demoSuite caps mutAuth).encodeVC
      (demoSuite caps mutAuth).encodePK (demoSuite caps mutAuth).expectedContext
      (demoSuite caps mutAuth).now (demoSuite caps mutAuth).rootCA
      (demoSuite caps mutAuth).trustedRPKs (demoSuite caps mutAuth).ledger
      expected peerDm (.x509 demoX509Chain) = some (demoDerivePK ⟨6, by omega⟩) := by
  rw [verifyAuthCredential_x509_eq_some_iff]
  exact ⟨hexp, demoX509Chain_valid⟩

private def demoClientExts : ClientExtensions where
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
    verifyVC demoSigScheme demoEncodeVC demoContext 500 demoLedger demoServerVC = true ∧
    verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500
      (demoLedger.update demoServerDID (demoDerivePK ⟨7, by omega⟩))
      { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨7, by omega⟩, 42) } =
        true ∧
    verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500
      (demoLedger.deactivate demoServerDID)
      { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨1, by omega⟩, 42) } =
        false := by
  have hwf : demoLedger.WellFormed :=
    Ledger.create_wellFormed
      (Ledger.create_wellFormed
        (Ledger.create_wellFormed Ledger.wellFormed_empty _ _) _ _) _ _
  have hrot :
      verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500
        (demoLedger.update demoServerDID (demoDerivePK ⟨7, by omega⟩))
        { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨7, by omega⟩, 42) } =
          true := by
    apply verifyVP_after_key_rotation demoSigScheme_correct demoEncodeVC (fun _ n ↦ n)
      demoContext 500 demoLedger demoServerVC 42 (demo_did_ne (by decide)) demoServerVC_valid
      demoLedger_resolve_server
    · simp only [demoSigScheme, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.support_map,
        Set.mem_image]
      exact ⟨⟨7, by omega⟩, by simp, rfl⟩
    · simp [demoSigScheme]
  have hdeact :
      verifyVP demoSigScheme demoEncodeVC (fun _ n ↦ n) demoContext 500
        (demoLedger.deactivate demoServerDID)
        { vc := demoServerVC, nonce := 42, holderProof := (demoDerivePK ⟨1, by omega⟩, 42) } =
          false :=
    verifyVP_after_subject_deactivate_eq_false demoSigScheme demoEncodeVC (fun _ n ↦ n)
      demoContext 500 demoLedger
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
        didMethods := some demoDidMethods }
    have hwf : cExts.WellFormed := by
      rw [ClientExtensions.wellFormed_iff]
      intro offered hoff hvc
      simp only [cExts, Option.some.injEq] at hoff
      subst hoff
      simp at hvc
    obtain ⟨resp, shared, hneg, heffC, heffS, hsh, hethr⟩ :=
      negotiateExtensions_hybrid_vc_client_x509_server (client := cExts) (server := caps)
        (cList := demoDidMethods) (m := ethrMethod) rfl ⟨[], rfl⟩ rfl rfl (by decide) (by decide)
        (by simp [demoDidMethods]) (by simp [caps])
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

/-- **Unconditional clear-text MiTM and privacy separation witness** (`main.tex:221, 229-234`):
instantiates `cleartext_mitm_impersonation_prob_one` (`= 1`) and demonstrates on two distinct
servers (`demoServerDID ≠ demoAltServerDID`) that a public DLT distinguishes them with advantage
`1` while passive clear-text `ClientHello` and internal-DLT external observers have advantage
`0`. -/
theorem cleartext_mitm_and_privacy_witness :
    Experiment.succProbability (cleartextMitmImpersonationExperiment demoSigScheme demoEncodeVC
      demoContext 500 demoDidMethods demoIssuerDID demoServerDID demoServerClaims 7777) = 1 ∧
    let cExts : ClientExtensions :=
      { clientCertTypes := some [.vc]
        serverCertTypes := some [.vc]
        didMethods := some demoDidMethods }
    let sc₁ : PrivacyScenario (Fin 4) (Fin 16) ℕ 23 :=
      { client := ⟨0, by omega⟩
        issuerDID := demoIssuerDID
        serverDID := demoServerDID
        clientExts := cExts
        clientRandomDist := pure 101
        serverRandomDist := pure 202
        clientShareDist := pure (computePublicMessage 23 5 6)
        serverShareDist := pure (computePublicMessage 23 5 15) }
    let sc₂ : PrivacyScenario (Fin 4) (Fin 16) ℕ 23 :=
      { sc₁ with serverDID := demoAltServerDID }
    (dist (ProbComp.eval sc₁.publicDLTView) (ProbComp.eval sc₂.publicDLTView) = 1) ∧
    (∃ D, distAdvantage sc₁.publicDLTView sc₂.publicDLTView D = 1) ∧
    (∀ D, distAdvantage sc₁.clientHelloNetworkView sc₂.clientHelloNetworkView D = 0) ∧
    (∀ D, distAdvantage sc₁.internalDLTExternalView sc₂.internalDLTExternalView D = 0) := by
  refine ⟨?_, ?_⟩
  · exact cleartext_mitm_impersonation_prob_one demoSigScheme_correct demoEncodeVC demoContext
      500 demoDidMethods demoIssuerDID demoServerDID demoServerClaims 7777
      (demo_did_ne (by decide)) rfl rfl rfl ⟨by decide, by decide⟩
      (by simp [demoDidMethods, demoServerDID])
  · intro cExts sc₁ sc₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact public_dlt_distinguishes_servers_tvd_one sc₁ sc₂ (demo_did_ne (by decide))
    · exact public_dlt_distinguishes_servers_advantage_one sc₁ sc₂ (demo_did_ne (by decide))
    · intro D
      exact cleartext_didMethods_observer_advantage_zero sc₁ sc₂ rfl rfl rfl D
    · intro D
      exact internal_dlt_external_observer_advantage_zero sc₁ sc₂ rfl rfl rfl rfl rfl D

end Papers.arxiv_2407_12536
