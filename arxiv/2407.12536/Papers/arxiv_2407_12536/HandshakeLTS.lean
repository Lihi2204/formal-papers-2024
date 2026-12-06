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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Algorithms.StatefulProcesses.DiffieHellman.Basic
public import Papers.arxiv_2407_12536.Extensions

/-!
# Unified TLS 1.3 Handshake Labeled Transition System (`Cslib.LTS`)

Formalization of the TLS 1.3 handshake protocol with `VC` certificate type (Section 3,
`sec:original-handshake` and `sec:vc-handshake`, `main.tex:129-213`, plus `main.tex:29, 52, 54`) of
Perugini and Vesco, *An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type*
(`arXiv:2407.12536`), modeled as a single unified `Cslib.LTS` using ephemeral Diffie-Hellman key
agreement (`Cslib.Algorithms.StatefulProcesses.DiffieHellman`) and typed signature verification
(`Cslib.Crypto.Signature.Scheme`).

## Main definitions

* `Papers.arxiv_2407_12536.HandshakeMsgKind` and `Papers.arxiv_2407_12536.HandshakeMsg`:
  the standard RFC-8446 TLS 1.3 handshake messages (zero new message types added,
  `main.tex:29, 54`).
* `Papers.arxiv_2407_12536.X509Link`, `Papers.arxiv_2407_12536.verifyX509Chain`,
  `Papers.arxiv_2407_12536.AuthCredential`, and
  `Papers.arxiv_2407_12536.verifyAuthCredential`: unified verification of X.509 certificate
  chains (`main.tex:139-140`), Raw Public Keys (`RFC-7250`), and Verifiable Credentials with
  `did_methods` compatibility and DLT resolution (`main.tex:203-209`).
* `Papers.arxiv_2407_12536.HandshakeSuite`, `Papers.arxiv_2407_12536.SessionState`, and
  `Papers.arxiv_2407_12536.tlsHandshakeLTS`: unified `Cslib.LTS` covering original X.509,
  unilateral/mutual VC, hybrid X.509/VC, and RFC-7250 fallback handshakes.

## Main results

* `Papers.arxiv_2407_12536.reachable_dh_key_agreement`: client and server derive identical DH
  shared secrets and HKDF session keys (`main.tex:138`).
* `Papers.arxiv_2407_12536.established_requires_full_authentication`: no endpoint reaches
  `established` without completing full peer authentication (`main.tex:52`).
* `Papers.arxiv_2407_12536.established_vc_server_is_valid_vp`: VC `Certificate` +
  `CertificateVerify` satisfies Layer-3 SSI `verifyVP` bound to a transcript containing
  `ClientHello.random`, `ServerHello.random`, and the server's VC (`main.tex:205-209`).
* `Papers.arxiv_2407_12536.incompatible_server_vc_must_abort`: a server VC whose subject DID
  method is absent from `sharedDidMethods` cannot be sent in `Certificate` and must abort
  (`main.tex:203`).
* `Papers.arxiv_2407_12536.unilateral_vc_handshake_completes`,
  `Papers.arxiv_2407_12536.mutual_vc_handshake_completes`,
  `Papers.arxiv_2407_12536.hybrid_x509_client_vc_server_completes`,
  `Papers.arxiv_2407_12536.hybrid_vc_client_x509_server_completes`, and
  `Papers.arxiv_2407_12536.fallback_x509_handshake_completes`: constructive `Cslib.LTS.MTr`
  executions with identical RFC-8446 message-kind flows (`main.tex:29, 54, 176, 211-212, 360-363`).
-/

public section

namespace Papers.arxiv_2407_12536

open Cslib
open Cslib.Crypto
open Cslib.Algorithms.StatefulProcesses.DiffieHellman

/-- Communicating endpoint role in a TLS 1.3 handshake. -/
inductive Role where
  /-- Initiating TLS client. -/
  | client
  /-- Responding TLS server. -/
  | server
deriving DecidableEq, Repr

/-- Standard RFC-8446 TLS 1.3 handshake message kinds plus alert/abort (`main.tex:29, 54,
136-142`). No new message kinds are introduced for `VC` authentication. -/
inductive HandshakeMsgKind where
  /-- `ClientHello` message (`RFC-8446`). -/
  | clientHello
  /-- `ServerHello` message (`RFC-8446`). -/
  | serverHello
  /-- `EncryptedExtensions` message (`RFC-8446`). -/
  | encryptedExtensions
  /-- `CertificateRequest` message for mutual authentication (`RFC-8446`). -/
  | certificateRequest
  /-- `Certificate` message carrying X.509 chain, RPK, or VC (`RFC-8446`, `RFC-7250`). -/
  | certificate
  /-- `CertificateVerify` message carrying transcript signature (`RFC-8446`). -/
  | certificateVerify
  /-- `Finished` message providing key confirmation (`RFC-8446`). -/
  | finished
  /-- TLS fatal `Alert` aborting the handshake (`RFC-8446`). -/
  | abort
deriving DecidableEq, Repr

/-- Every constructor of `HandshakeMsgKind` belongs to RFC-8446 (`main.tex:29, 54`). -/
def HandshakeMsgKind.isRFC8446Standard : HandshakeMsgKind → Bool
  | .clientHello | .serverHello | .encryptedExtensions | .certificateRequest
  | .certificate | .certificateVerify | .finished | .abort => true

/-- Standard unilateral RFC-8446 message-kind flow (7 messages, Fig. 1a–1b, `main.tex:136-156`). -/
def unilateralRFC8446Flow : List HandshakeMsgKind :=
  [.clientHello, .serverHello, .encryptedExtensions, .certificate, .certificateVerify,
    .finished, .finished]

/-- Standard mutual RFC-8446 message-kind flow (10 messages, Fig. 1a–2a, `main.tex:141-171`). -/
def mutualRFC8446Flow : List HandshakeMsgKind :=
  [.clientHello, .serverHello, .encryptedExtensions, .certificateRequest, .certificate,
    .certificateVerify, .finished, .certificate, .certificateVerify, .finished]

/-- A single link in an X.509 certificate chain (`main.tex:139-140`, `main.tex:207`): the subject
public key signed by its parent CA. -/
@[ext]
structure X509Link (PK Sig : Type*) where
  /-- Public key bound to the certificate subject. -/
  subjectPK : PK
  /-- Parent CA's signature over `subjectPK`. -/
  issuerSig : Sig
deriving DecidableEq, Repr

/-- Recursively verify an X.509 certificate chain ordered from the certificate issued by `parentPK`
down to the leaf endpoint certificate, returning the verified leaf public key (`main.tex:139-140`,
`main.tex:207`). -/
def verifyX509ChainAux {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodePK : PK → M) (parentPK : PK) : List (X509Link PK Sig) → Option PK
  | [] => some parentPK
  | link :: rest =>
      if S.verify parentPK (encodePK link.subjectPK) link.issuerSig then
        verifyX509ChainAux S encodePK link.subjectPK rest
      else
        none

/-- Verify a nonempty X.509 certificate chain anchored at `rootCA` (Root CA excluded from the wire
chain, `main.tex:139`), returning the leaf endpoint's public key on success. -/
def verifyX509Chain {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodePK : PK → M) (rootCA : PK) : List (X509Link PK Sig) → Option PK
  | [] => none
  | link :: rest =>
      if S.verify rootCA (encodePK link.subjectPK) link.issuerSig then
        verifyX509ChainAux S encodePK link.subjectPK rest
      else
        none

/-- Verification of a 2-certificate wire chain (3-link hierarchy: Root CA → Intermediate CA → Leaf,
`main.tex:288, 305`). -/
theorem verifyX509Chain_two_links {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodePK : PK → M) (rootCA : PK) (interm leaf : X509Link PK Sig)
    (h1 : S.verify rootCA (encodePK interm.subjectPK) interm.issuerSig = true)
    (h2 : S.verify interm.subjectPK (encodePK leaf.subjectPK) leaf.issuerSig = true) :
    verifyX509Chain S encodePK rootCA [interm, leaf] = some leaf.subjectPK := by
  simp [verifyX509Chain, verifyX509ChainAux, h1, h2]

/-- Payload carried inside a TLS 1.3 `Certificate` message (`main.tex:139, 180, 205`). -/
inductive AuthCredential (Id Claim PK Sig : Type*) where
  /-- X.509 certificate chain excluding the Root CA (`main.tex:139`). -/
  | x509 (chain : List (X509Link PK Sig))
  /-- Raw Public Key (`RFC-7250`). -/
  | rpk (pk : PK)
  /-- Verifiable Credential (`main.tex:180, 205`). -/
  | vc (credential : VerifiableCredential Id Claim Sig)
deriving DecidableEq, Repr

/-- Certificate type tag of an `AuthCredential`. -/
def AuthCredential.certType {Id Claim PK Sig : Type*} :
    AuthCredential Id Claim PK Sig → CertificateType
  | .x509 _ => .x509
  | .rpk _ => .rawPublicKey
  | .vc _ => .vc

@[simp]
theorem AuthCredential.certType_x509 {Id Claim PK Sig : Type*} (chain : List (X509Link PK Sig)) :
    (AuthCredential.x509 chain : AuthCredential Id Claim PK Sig).certType = .x509 := by
  rfl

@[simp]
theorem AuthCredential.certType_rpk {Id Claim PK Sig : Type*} (pk : PK) :
    (AuthCredential.rpk pk : AuthCredential Id Claim PK Sig).certType = .rawPublicKey := by
  rfl

@[simp]
theorem AuthCredential.certType_vc {Id Claim PK Sig : Type*}
    (vc : VerifiableCredential Id Claim Sig) :
    (AuthCredential.vc vc : AuthCredential Id Claim PK Sig).certType = .vc := by rfl

/-- Verify a peer's `Certificate` message against the negotiated `expectedType`, optional
`peerDidMethods`, Root CA, trusted RPKs, trusted VC Issuers, and DLT `ledger`, returning the
peer's verified authentication public key (`main.tex:97, 140, 203-209`). -/
def verifyAuthCredential {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    [DecidableEq PK] (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (encodePK : PK → M)
    (expectedContext : String) (now : ℕ) (rootCA : PK) (trustedRPKs : List PK)
    (trustedIssuers : List (DID Id)) (L : Ledger Id PK) (expectedType : CertificateType)
    (peerDidMethods : Option DIDMethodList)
    (cred : AuthCredential Id Claim PK Sig) : Option PK :=
  if cred.certType != expectedType then
    none
  else
    match cred with
    | .x509 chain => verifyX509Chain S encodePK rootCA chain
    | .rpk pk => if trustedRPKs.contains pk then some pk else none
    | .vc vc =>
        match peerDidMethods with
        | none => none
        | some dm =>
            if vcMethodCompatible vc dm &&
                verifyVC S encodeVC expectedContext now trustedIssuers L vc then
              L.resolve vc.claims.subject
            else
              none

/-- Characterization of `verifyAuthCredential` succeeding on a `VC` credential (`main.tex:97, 203,
209`). -/
theorem verifyAuthCredential_vc_eq_some_iff {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} [DecidableEq PK] (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (encodePK : PK → M)
    (expectedContext : String) (now : ℕ) (rootCA : PK) (trustedRPKs : List PK)
    (trustedIssuers : List (DID Id)) (L : Ledger Id PK) (expectedType : CertificateType)
    (peerDidMethods : Option DIDMethodList)
    (vc : VerifiableCredential Id Claim Sig) (pk : PK) :
    verifyAuthCredential S encodeVC encodePK expectedContext now rootCA trustedRPKs
        trustedIssuers L expectedType peerDidMethods (.vc vc) = some pk ↔
      expectedType = .vc ∧
        ∃ dm, peerDidMethods = some dm ∧
          vcMethodCompatible vc dm = true ∧
          verifyVC S encodeVC expectedContext now trustedIssuers L vc = true ∧
          L.resolve vc.claims.subject = some pk := by
  unfold verifyAuthCredential
  cases expectedType with
  | x509 => simp [AuthCredential.certType]
  | rawPublicKey => simp [AuthCredential.certType]
  | vc =>
      simp only [AuthCredential.certType, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        true_and]
      cases peerDidMethods with
      | none => simp
      | some dm =>
          by_cases hcompat : vcMethodCompatible vc dm = true
          · by_cases hvc :
                verifyVC S encodeVC expectedContext now trustedIssuers L vc = true
            · simp [hcompat, hvc]
            · simp [hcompat, hvc]
          · simp [hcompat]

/-- Characterization of `verifyAuthCredential` succeeding on an `X.509` credential. -/
theorem verifyAuthCredential_x509_eq_some_iff {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} [DecidableEq PK] (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (encodePK : PK → M)
    (expectedContext : String) (now : ℕ) (rootCA : PK) (trustedRPKs : List PK)
    (trustedIssuers : List (DID Id)) (L : Ledger Id PK) (expectedType : CertificateType)
    (peerDidMethods : Option DIDMethodList)
    (chain : List (X509Link PK Sig)) (pk : PK) :
    verifyAuthCredential S encodeVC encodePK expectedContext now rootCA trustedRPKs
        trustedIssuers L expectedType peerDidMethods (.x509 chain) = some pk ↔
      expectedType = .x509 ∧ verifyX509Chain S encodePK rootCA chain = some pk := by
  unfold verifyAuthCredential
  dsimp only
  clear encodeVC
  cases expectedType <;> simp [AuthCredential.certType]

/-- Reason recorded when a TLS 1.3 handshake aborts (`main.tex:203, 209`). -/
inductive AbortReason where
  /-- Extension negotiation failed (e.g. `VC` selected without any shared DID method). -/
  | negotiationFailed
  /-- Endpoint's VC subject DID method is absent from the peer's `did_methods` list
  (`main.tex:203`). -/
  | incompatibleDIDMethod
  /-- Peer credential failed verification (`main.tex:140, 209`). -/
  | invalidCredential
  /-- `CertificateVerify` signature verification failed (`main.tex:140, 209`). -/
  | invalidSignature
deriving DecidableEq, Repr

/-- Typed RFC-8446 handshake messages exchanged in the unified TLS 1.3 handshake (`main.tex:54,
136-213`). -/
inductive HandshakeMsg (Id Claim PK Sig Key Nonce : Type*) (p : ℕ) where
  /-- `ClientHello` with nonce, ephemeral DH share, and extensions (`main.tex:137, 181, 205`). -/
  | clientHello (clientRandom : Nonce) (clientDHShare : ZMod p) (exts : ClientExtensions)
  /-- `ServerHello` with nonce and ephemeral DH share (`main.tex:137-138, 205`). -/
  | serverHello (serverRandom : Nonce) (serverDHShare : ZMod p)
  /-- `EncryptedExtensions` carrying negotiated certificate types and shared `did_methods`
  (`main.tex:181, 201`). -/
  | encryptedExtensions (resp : ServerEncryptedExtensions)
  /-- `CertificateRequest` sent by the server when requesting mutual auth (`main.tex:141`). -/
  | certificateRequest
  /-- `Certificate` message carrying X.509 chain, RPK, or VC (`main.tex:139, 205`). -/
  | certificate (sender : Role) (cred : AuthCredential Id Claim PK Sig)
  /-- `CertificateVerify` signature over the running transcript hash (`main.tex:139, 205`). -/
  | certificateVerify (sender : Role) (sig : Sig)
  /-- `Finished` key-confirmation message (`RFC-8446`). -/
  | finished (sender : Role) (tag : Key)
  /-- Fatal TLS abort alert (`main.tex:203`). -/
  | abort (sender : Role) (reason : AbortReason)
deriving DecidableEq

/-- Project a typed `HandshakeMsg` to its RFC-8446 `HandshakeMsgKind`. -/
def HandshakeMsg.kind {Id Claim PK Sig Key Nonce : Type*} {p : ℕ} :
    HandshakeMsg Id Claim PK Sig Key Nonce p → HandshakeMsgKind
  | .clientHello _ _ _ => .clientHello
  | .serverHello _ _ => .serverHello
  | .encryptedExtensions _ => .encryptedExtensions
  | .certificateRequest => .certificateRequest
  | .certificate _ _ => .certificate
  | .certificateVerify _ _ => .certificateVerify
  | .finished _ _ => .finished
  | .abort _ _ => .abort

/-- Whether a `HandshakeMsg` is transmitted in clear text (`ClientHello`, `ServerHello`, or alert)
versus encrypted under the TLS 1.3 handshake traffic key (`EncryptedExtensions`,
`CertificateRequest`, `Certificate`, `CertificateVerify`, `Finished`; `RFC-8446`, `main.tex:219,
231-233`). -/
def HandshakeMsg.isClearText {Id Claim PK Sig Key Nonce : Type*} {p : ℕ} :
    HandshakeMsg Id Claim PK Sig Key Nonce p → Bool
  | .clientHello _ _ _ | .serverHello _ _ | .abort _ _ => true
  | .encryptedExtensions _ | .certificateRequest | .certificate _ _
  | .certificateVerify _ _ | .finished _ _ => false

@[simp]
theorem HandshakeMsg.isClearText_clientHello {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (rC : Nonce) (shC : ZMod p) (exts : ClientExtensions) :
    (HandshakeMsg.clientHello (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig) (Key := Key)
      rC shC exts).isClearText = true := by rfl

@[simp]
theorem HandshakeMsg.isClearText_serverHello {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (rS : Nonce) (shS : ZMod p) :
    (HandshakeMsg.serverHello (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig) (Key := Key)
      rS shS).isClearText = true := by rfl

@[simp]
theorem HandshakeMsg.isClearText_abort {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (sender : Role) (reason : AbortReason) :
    (HandshakeMsg.abort (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig) (Key := Key)
      (Nonce := Nonce) (p := p) sender reason).isClearText = true := by rfl

@[simp]
theorem HandshakeMsg.isClearText_encryptedExtensions {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (resp : ServerEncryptedExtensions) :
    (HandshakeMsg.encryptedExtensions (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
      (Key := Key) (Nonce := Nonce) (p := p) resp).isClearText = false := by rfl

@[simp]
theorem HandshakeMsg.isClearText_certificateRequest {Id Claim PK Sig Key Nonce : Type*} {p : ℕ} :
    (HandshakeMsg.certificateRequest (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
      (Key := Key) (Nonce := Nonce) (p := p)).isClearText = false := by rfl

@[simp]
theorem HandshakeMsg.isClearText_certificate {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (sender : Role) (cred : AuthCredential Id Claim PK Sig) :
    (HandshakeMsg.certificate (Key := Key) (Nonce := Nonce) (p := p)
      sender cred).isClearText = false := by rfl

@[simp]
theorem HandshakeMsg.isClearText_certificateVerify {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (sender : Role) (sig : Sig) :
    (HandshakeMsg.certificateVerify (Id := Id) (Claim := Claim) (PK := PK) (Key := Key)
      (Nonce := Nonce) (p := p) sender sig).isClearText = false := by rfl

@[simp]
theorem HandshakeMsg.isClearText_finished {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (sender : Role) (tag : Key) :
    (HandshakeMsg.finished (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
      (Nonce := Nonce) (p := p) sender tag).isClearText = false := by rfl

/-- Every `HandshakeMsg` has a standard RFC-8446 message kind (`main.tex:29, 54`). -/
theorem HandshakeMsg.kind_isRFC8446Standard {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (msg : HandshakeMsg Id Claim PK Sig Key Nonce p) :
    msg.kind.isRFC8446Standard = true := by
  cases msg <;> rfl

/-- Cryptographic suite and deployment configuration for the TLS 1.3 handshake (`main.tex:137-141,
181-212`). -/
structure HandshakeSuite (Id Claim Nonce Key : Type*) (PK SK M Sig : Type) (p : ℕ) where
  /-- Diffie-Hellman group generator in `ZMod p` (`main.tex:138`). -/
  dhGenerator : ZMod p
  /-- Digital signature scheme used for X.509, VCs, and `CertificateVerify` (`main.tex:288`). -/
  sigScheme : Signature.Scheme PK SK M Sig
  /-- Encoding of VC claims for Issuer signing. -/
  encodeVC : VCClaims Id Claim → M
  /-- Encoding of public keys for X.509 CA signing. -/
  encodePK : PK → M
  /-- Collision-resistant transcript hash (`main.tex:137, 205`). -/
  transcriptHash : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → M
  /-- HKDF key derivation function from DH shared secret and transcript digest (`main.tex:138`). -/
  hkdf : ZMod p → M → Key
  /-- Finished MAC computation from session key and transcript digest (`RFC-8446`). -/
  finishedTag : Key → M → Key
  /-- Expected W3C VC `@context` URI (`main.tex:106, 209`). -/
  expectedContext : String
  /-- Current wall-clock timestamp for VC validity checking (`main.tex:111-112, 209`). -/
  now : ℕ
  /-- Trusted Root CA public key for X.509 fallback/hybrid verification (`main.tex:139`). -/
  rootCA : PK
  /-- Locally trusted RPK list (`RFC-7250`). -/
  trustedRPKs : List PK
  /-- Trusted VC Issuer DIDs (`main.tex:97, 209`). -/
  trustedIssuers : List (DID Id)
  /-- Layer 1 DLT ledger used to resolve DIDs (`main.tex:62, 209`). -/
  ledger : Ledger Id PK
  /-- Server's RFC-7250 and DID-method capabilities (`main.tex:181-212`). -/
  serverCaps : ServerCapabilities
  /-- Whether the server requests mutual client authentication (`main.tex:141, 288`). -/
  mutualAuth : Bool

/-- Control-flow phase of the unified TLS 1.3 handshake state machine. -/
inductive HandshakePhase where
  /-- Initial pre-handshake state. -/
  | initial
  /-- After `ClientHello`. -/
  | clientHelloSent
  /-- After `ServerHello` and ephemeral DH derivation. -/
  | serverHelloSent
  /-- After `EncryptedExtensions`. -/
  | encryptedExtsSent
  /-- After `CertificateRequest` (mutual auth only). -/
  | certReqSent
  /-- After server `Certificate`. -/
  | serverCertSent
  /-- After server `CertificateVerify` succeeds. -/
  | serverVerified
  /-- After server `Finished`. -/
  | serverFinishedSent
  /-- After client `Certificate` (mutual auth only). -/
  | clientCertSent
  /-- After client `CertificateVerify` succeeds (mutual auth only). -/
  | clientVerified
  /-- Secure channel established after all required authentication and `Finished` checks. -/
  | established
  /-- Terminal aborted state (`main.tex:203`). -/
  | aborted (reason : AbortReason)
deriving DecidableEq, Repr

/-- Complete protocol state of a TLS 1.3 handshake session. -/
@[ext]
structure SessionState (Id Claim PK Sig Key Nonce : Type*) (p : ℕ) where
  /-- Current handshake state-machine phase. -/
  phase : HandshakePhase
  /-- Running message transcript in chronological order (`main.tex:139, 205`). -/
  transcript : List (HandshakeMsg Id Claim PK Sig Key Nonce p)
  /-- Extensions sent by the client in `ClientHello`. -/
  clientExts : Option ClientExtensions
  /-- Extensions selected by the server in `EncryptedExtensions`. -/
  serverExts : Option ServerEncryptedExtensions
  /-- Client nonce (`ClientHello.random`, `main.tex:205`). -/
  clientRandom : Option Nonce
  /-- Server nonce (`ServerHello.random`, `main.tex:205`). -/
  serverRandom : Option Nonce
  /-- Client ephemeral DH private exponent. -/
  clientDHExp : Option ℕ
  /-- Client ephemeral DH public share `g^a`. -/
  clientDHShare : Option (ZMod p)
  /-- Server ephemeral DH private exponent. -/
  serverDHExp : Option ℕ
  /-- Server ephemeral DH public share `g^b`. -/
  serverDHShare : Option (ZMod p)
  /-- DH shared secret computed by client `(g^b)^a`. -/
  clientSharedSecret : Option (ZMod p)
  /-- DH shared secret computed by server `(g^a)^b`. -/
  serverSharedSecret : Option (ZMod p)
  /-- Session key derived by client via HKDF. -/
  clientSessionKey : Option Key
  /-- Session key derived by server via HKDF. -/
  serverSessionKey : Option Key
  /-- Server credential presented in `Certificate`. -/
  serverCred : Option (AuthCredential Id Claim PK Sig)
  /-- Verified server public key extracted from `serverCred`. -/
  serverAuthPK : Option PK
  /-- Exact transcript prefix signed by server `CertificateVerify`. -/
  serverAuthTranscript : Option (List (HandshakeMsg Id Claim PK Sig Key Nonce p))
  /-- Verified server `CertificateVerify` signature. -/
  serverVerifySig : Option Sig
  /-- Client credential presented in `Certificate` (mutual auth). -/
  clientCred : Option (AuthCredential Id Claim PK Sig)
  /-- Verified client public key extracted from `clientCred` (mutual auth). -/
  clientAuthPK : Option PK
  /-- Exact transcript prefix signed by client `CertificateVerify` (mutual auth). -/
  clientAuthTranscript : Option (List (HandshakeMsg Id Claim PK Sig Key Nonce p))
  /-- Verified client `CertificateVerify` signature (mutual auth). -/
  clientVerifySig : Option Sig

/-- Initial empty session state before `ClientHello`. -/
@[expose] def SessionState.initial {Id Claim PK Sig Key Nonce : Type*} {p : ℕ} :
    SessionState Id Claim PK Sig Key Nonce p where
  phase := .initial
  transcript := []
  clientExts := none
  serverExts := none
  clientRandom := none
  serverRandom := none
  clientDHExp := none
  clientDHShare := none
  serverDHExp := none
  serverDHShare := none
  clientSharedSecret := none
  serverSharedSecret := none
  clientSessionKey := none
  serverSessionKey := none
  serverCred := none
  serverAuthPK := none
  serverAuthTranscript := none
  serverVerifySig := none
  clientCred := none
  clientAuthPK := none
  clientAuthTranscript := none
  clientVerifySig := none

section Transitions

variable {Id Claim Nonce Key : Type*} [DecidableEq Id]
variable {PK SK M Sig : Type} [DecidableEq PK] {p : ℕ}

/-- Single-step transition relation of the unified TLS 1.3 handshake protocol (`main.tex:133-213`).
Every mode (original X.509, unilateral VC, mutual VC, hybrid X.509/VC, and RFC-7250 fallback)
executes within this single transition relation using only RFC-8446 message types. -/
inductive HandshakeTr (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p) :
    SessionState Id Claim PK Sig Key Nonce p →
    HandshakeMsg Id Claim PK Sig Key Nonce p →
    SessionState Id Claim PK Sig Key Nonce p → Prop where
  /-- Step 1: Client sends well-formed `ClientHello` with fresh nonce and ephemeral DH share
  (`main.tex:137, 181, 201`). -/
  | clientHello (s : SessionState Id Claim PK Sig Key Nonce p)
      (rC : Nonce) (a : ℕ) (exts : ClientExtensions)
      (hphase : s.phase = .initial)
      (hwf : exts.WellFormed) :
      HandshakeTr suite s
        (.clientHello rC (computePublicMessage p suite.dhGenerator a) exts)
        { s with
          phase := .clientHelloSent
          transcript :=
            s.transcript ++ [.clientHello rC (computePublicMessage p suite.dhGenerator a) exts]
          clientExts := some exts
          serverExts := none
          clientRandom := some rC
          clientDHExp := some a
          clientDHShare := some (computePublicMessage p suite.dhGenerator a) }
  /-- Step 2: Server sends `ServerHello` with nonce and ephemeral DH share; both endpoints compute
  the DH shared secret (`main.tex:137-138`). -/
  | serverHello (s : SessionState Id Claim PK Sig Key Nonce p)
      (rS : Nonce) (b : ℕ) (a : ℕ) (shareC : ZMod p)
      (hphase : s.phase = .clientHelloSent)
      (ha : s.clientDHExp = some a)
      (hshareC : s.clientDHShare = some shareC) :
      HandshakeTr suite s
        (.serverHello rS (computePublicMessage p suite.dhGenerator b))
        { s with
          phase := .serverHelloSent
          transcript :=
            s.transcript ++ [.serverHello rS (computePublicMessage p suite.dhGenerator b)]
          serverRandom := some rS
          serverDHExp := some b
          serverDHShare := some (computePublicMessage p suite.dhGenerator b)
          clientSharedSecret :=
            some (computeSharedSecret p (computePublicMessage p suite.dhGenerator b) a)
          serverSharedSecret := some (computeSharedSecret p shareC b) }
  /-- Step 3: Server negotiates RFC-7250 + `did_methods` extensions and sends `EncryptedExtensions`,
  deriving session keys via HKDF (`main.tex:138, 181, 201`). -/
  | encryptedExtensions (s : SessionState Id Claim PK Sig Key Nonce p)
      (cExts : ClientExtensions) (resp : ServerEncryptedExtensions) (secC secS : ZMod p)
      (hphase : s.phase = .serverHelloSent)
      (hcExts : s.clientExts = some cExts)
      (hneg : negotiateExtensions cExts suite.serverCaps = some resp)
      (hsecC : s.clientSharedSecret = some secC)
      (hsecS : s.serverSharedSecret = some secS) :
      HandshakeTr suite s (.encryptedExtensions resp)
        { s with
          phase := .encryptedExtsSent
          transcript := s.transcript ++ [.encryptedExtensions resp]
          serverExts := some resp
          clientSessionKey :=
            some (suite.hkdf secC (suite.transcriptHash
              (s.transcript ++ [.encryptedExtensions resp])))
          serverSessionKey :=
            some (suite.hkdf secS (suite.transcriptHash
              (s.transcript ++ [.encryptedExtensions resp]))) }
  /-- Step 3-abort: Server aborts if `VC` is selected without any shared DID method
  (`main.tex:201`). -/
  | abortNegotiation (s : SessionState Id Claim PK Sig Key Nonce p)
      (cExts : ClientExtensions)
      (hphase : s.phase = .serverHelloSent)
      (hcExts : s.clientExts = some cExts)
      (hfail : negotiateExtensions cExts suite.serverCaps = none) :
      HandshakeTr suite s (.abort .server .negotiationFailed)
        { s with
          phase := .aborted .negotiationFailed
          transcript := s.transcript ++ [.abort .server .negotiationFailed] }
  /-- Step 4 (mutual auth): Server sends `CertificateRequest` (`main.tex:141`). -/
  | certificateRequest (s : SessionState Id Claim PK Sig Key Nonce p)
      (hphase : s.phase = .encryptedExtsSent)
      (hmut : suite.mutualAuth = true) :
      HandshakeTr suite s .certificateRequest
        { s with
          phase := .certReqSent
          transcript := s.transcript ++ [.certificateRequest] }
  /-- Step 5: Server sends `Certificate` matching the negotiated server certificate type, checking
  `did_methods` compatibility when presenting a `VC` (`main.tex:139, 203, 205`). -/
  | serverCertificate (s : SessionState Id Claim PK Sig Key Nonce p)
      (resp : ServerEncryptedExtensions) (cred : AuthCredential Id Claim PK Sig)
      (hphase : (suite.mutualAuth = false ∧ s.phase = .encryptedExtsSent) ∨
        (suite.mutualAuth = true ∧ s.phase = .certReqSent))
      (hresp : s.serverExts = some resp)
      (htype : cred.certType = resp.effectiveServerType)
      (hdid : ∀ vc, cred = .vc vc →
        ∃ dm, resp.sharedDidMethods = some dm ∧ vcMethodCompatible vc dm = true) :
      HandshakeTr suite s (.certificate .server cred)
        { s with
          phase := .serverCertSent
          transcript := s.transcript ++ [.certificate .server cred]
          serverCred := some cred }
  /-- Step 5-abort: Server aborts if its VC subject DID method is absent from the peer's shared
  `did_methods` list (`main.tex:203`). -/
  | abortIncompatibleServerDID (s : SessionState Id Claim PK Sig Key Nonce p)
      (resp : ServerEncryptedExtensions) (vc : VerifiableCredential Id Claim Sig)
      (hphase : (suite.mutualAuth = false ∧ s.phase = .encryptedExtsSent) ∨
        (suite.mutualAuth = true ∧ s.phase = .certReqSent))
      (hresp : s.serverExts = some resp)
      (htype : resp.effectiveServerType = .vc)
      (hincompat : ∀ dm, resp.sharedDidMethods = some dm → vcMethodCompatible vc dm = false) :
      HandshakeTr suite s (.abort .server .incompatibleDIDMethod)
        { s with
          phase := .aborted .incompatibleDIDMethod
          transcript := s.transcript ++ [.abort .server .incompatibleDIDMethod] }
  /-- Step 6: Server sends `CertificateVerify`; client verifies the server's credential (X.509
  chain, RPK, or VC with Issuer + DLT resolution) and transcript signature (`main.tex:139-140,
  205-209`). -/
  | serverCertVerify (s : SessionState Id Claim PK Sig Key Nonce p)
      (resp : ServerEncryptedExtensions) (cred : AuthCredential Id Claim PK Sig)
      (pkS : PK) (sig : Sig)
      (hphase : s.phase = .serverCertSent)
      (hresp : s.serverExts = some resp)
      (hcred : s.serverCred = some cred)
      (hauth : verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
        suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
        resp.effectiveServerType resp.sharedDidMethods cred = some pkS)
      (hsig : suite.sigScheme.verify pkS (suite.transcriptHash s.transcript) sig = true) :
      HandshakeTr suite s (.certificateVerify .server sig)
        { s with
          phase := .serverVerified
          transcript := s.transcript ++ [.certificateVerify .server sig]
          serverAuthPK := some pkS
          serverAuthTranscript := some s.transcript
          serverVerifySig := some sig }
  /-- Step 7: Server sends `Finished` MAC over the running transcript (`RFC-8446`). -/
  | serverFinished (s : SessionState Id Claim PK Sig Key Nonce p) (keyS : Key)
      (hphase : s.phase = .serverVerified)
      (hkeyS : s.serverSessionKey = some keyS) :
      HandshakeTr suite s
        (.finished .server (suite.finishedTag keyS (suite.transcriptHash s.transcript)))
        { s with
          phase := .serverFinishedSent
          transcript :=
            s.transcript ++
              [.finished .server (suite.finishedTag keyS (suite.transcriptHash s.transcript))] }
  /-- Step 8a (unilateral auth): Client sends `Finished` and establishes the secure channel
  (`main.tex:136-140, 209`). -/
  | clientFinishedUnilateral (s : SessionState Id Claim PK Sig Key Nonce p) (keyC keyS : Key)
      (hphase : s.phase = .serverFinishedSent)
      (huni : suite.mutualAuth = false)
      (hkeyC : s.clientSessionKey = some keyC)
      (hkeyS : s.serverSessionKey = some keyS)
      (hmatch : keyC = keyS) :
      HandshakeTr suite s
        (.finished .client (suite.finishedTag keyC (suite.transcriptHash s.transcript)))
        { s with
          phase := .established
          transcript :=
            s.transcript ++
              [.finished .client (suite.finishedTag keyC (suite.transcriptHash s.transcript))] }
  /-- Step 8b (mutual auth): Client sends `Certificate` matching the negotiated client certificate
  type and `did_methods` compatibility (`main.tex:141, 203, 209`). -/
  | clientCertificate (s : SessionState Id Claim PK Sig Key Nonce p)
      (resp : ServerEncryptedExtensions) (cred : AuthCredential Id Claim PK Sig)
      (hphase : s.phase = .serverFinishedSent)
      (hmut : suite.mutualAuth = true)
      (hresp : s.serverExts = some resp)
      (htype : cred.certType = resp.effectiveClientType)
      (hdid : ∀ vc, cred = .vc vc →
        ∃ dm, resp.sharedDidMethods = some dm ∧ vcMethodCompatible vc dm = true) :
      HandshakeTr suite s (.certificate .client cred)
        { s with
          phase := .clientCertSent
          transcript := s.transcript ++ [.certificate .client cred]
          clientCred := some cred }
  /-- Step 9 (mutual auth): Client sends `CertificateVerify`; server verifies client credential
  and transcript signature (`main.tex:141, 209`). -/
  | clientCertVerify (s : SessionState Id Claim PK Sig Key Nonce p)
      (resp : ServerEncryptedExtensions) (cred : AuthCredential Id Claim PK Sig)
      (pkC : PK) (sig : Sig)
      (hphase : s.phase = .clientCertSent)
      (hmut : suite.mutualAuth = true)
      (hresp : s.serverExts = some resp)
      (hcred : s.clientCred = some cred)
      (hauth : verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
        suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
        resp.effectiveClientType resp.sharedDidMethods cred = some pkC)
      (hsig : suite.sigScheme.verify pkC (suite.transcriptHash s.transcript) sig = true) :
      HandshakeTr suite s (.certificateVerify .client sig)
        { s with
          phase := .clientVerified
          transcript := s.transcript ++ [.certificateVerify .client sig]
          clientAuthPK := some pkC
          clientAuthTranscript := some s.transcript
          clientVerifySig := some sig }
  /-- Step 10 (mutual auth): Client sends `Finished` after mutual authentication succeeds,
  establishing the secure channel (`main.tex:52, 141, 209`). -/
  | clientFinishedMutual (s : SessionState Id Claim PK Sig Key Nonce p) (keyC keyS : Key)
      (hphase : s.phase = .clientVerified)
      (hmut : suite.mutualAuth = true)
      (hkeyC : s.clientSessionKey = some keyC)
      (hkeyS : s.serverSessionKey = some keyS)
      (hmatch : keyC = keyS) :
      HandshakeTr suite s
        (.finished .client (suite.finishedTag keyC (suite.transcriptHash s.transcript)))
        { s with
          phase := .established
          transcript :=
            s.transcript ++
              [.finished .client (suite.finishedTag keyC (suite.transcriptHash s.transcript))] }

/-- The unified TLS 1.3 handshake protocol represented as a `Cslib.LTS`. -/
@[expose] def tlsHandshakeLTS (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p) :
    LTS (SessionState Id Claim PK Sig Key Nonce p)
      (HandshakeMsg Id Claim PK Sig Key Nonce p) where
  Tr := HandshakeTr suite

/-- Phase-ordering helper predicates for inductive LTS invariants. -/
private def afterClientHello (ph : HandshakePhase) : Prop :=
  ph ∈ ([.clientHelloSent, .serverHelloSent, .encryptedExtsSent, .certReqSent, .serverCertSent,
    .serverVerified, .serverFinishedSent, .clientCertSent, .clientVerified, .established] :
    List HandshakePhase)

private def afterServerHello (ph : HandshakePhase) : Prop :=
  ph ∈ ([.serverHelloSent, .encryptedExtsSent, .certReqSent, .serverCertSent,
    .serverVerified, .serverFinishedSent, .clientCertSent, .clientVerified, .established] :
    List HandshakePhase)

private def afterEncryptedExts (ph : HandshakePhase) : Prop :=
  ph ∈ ([.encryptedExtsSent, .certReqSent, .serverCertSent, .serverVerified,
    .serverFinishedSent, .clientCertSent, .clientVerified, .established] : List HandshakePhase)

private def afterServerCert (ph : HandshakePhase) : Prop :=
  ph ∈ ([.serverCertSent, .serverVerified, .serverFinishedSent, .clientCertSent,
    .clientVerified, .established] : List HandshakePhase)

private def afterServerVerified (ph : HandshakePhase) : Prop :=
  ph ∈ ([.serverVerified, .serverFinishedSent, .clientCertSent, .clientVerified, .established] :
    List HandshakePhase)

private def afterClientVerified (ph : HandshakePhase) : Prop :=
  ph ∈ ([.clientVerified, .established] : List HandshakePhase)

/-- Full inductive safety invariant preserved by every step of `tlsHandshakeLTS`, bundling DH key
consistency, transcript provenance, extension well-formedness, and peer authentication. -/
private def SessionInv (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    (s : SessionState Id Claim PK Sig Key Nonce p) : Prop :=
  (∀ a shareC, s.clientDHExp = some a → s.clientDHShare = some shareC →
      shareC = computePublicMessage p suite.dhGenerator a) ∧
  (afterClientHello s.phase →
      ∃ rC shC cExts,
        HandshakeMsg.clientHello rC shC cExts ∈ s.transcript ∧
        s.clientExts = some cExts ∧
        s.clientRandom = some rC ∧
        cExts.WellFormed) ∧
  (afterServerHello s.phase →
      ∃ rS shS sec,
        HandshakeMsg.serverHello rS shS ∈ s.transcript ∧
        s.serverRandom = some rS ∧
        s.clientSharedSecret = some sec ∧
        s.serverSharedSecret = some sec) ∧
  (afterEncryptedExts s.phase →
      ∃ cExts resp key,
        s.clientExts = some cExts ∧
        s.serverExts = some resp ∧
        resp.WellFormed cExts suite.serverCaps ∧
        s.clientSessionKey = some key ∧
        s.serverSessionKey = some key) ∧
  (afterServerCert s.phase →
      ∃ cred,
        s.serverCred = some cred ∧
        HandshakeMsg.certificate .server cred ∈ s.transcript) ∧
  (afterServerVerified s.phase →
      ∃ resp cred pkS tr sig rC shC cExts rS shS,
        s.serverExts = some resp ∧
        s.serverCred = some cred ∧
        s.serverAuthPK = some pkS ∧
        s.serverAuthTranscript = some tr ∧
        s.serverVerifySig = some sig ∧
        HandshakeMsg.clientHello rC shC cExts ∈ tr ∧
        HandshakeMsg.serverHello rS shS ∈ tr ∧
        HandshakeMsg.certificate .server cred ∈ tr ∧
        verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
          suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
          resp.effectiveServerType resp.sharedDidMethods cred = some pkS ∧
        suite.sigScheme.verify pkS (suite.transcriptHash tr) sig = true) ∧
  (afterClientVerified s.phase →
      suite.mutualAuth = true →
      ∃ resp cred pkC tr sig,
        s.serverExts = some resp ∧
        s.clientCred = some cred ∧
        s.clientAuthPK = some pkC ∧
        s.clientAuthTranscript = some tr ∧
        s.clientVerifySig = some sig ∧
        verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
          suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
          resp.effectiveClientType resp.sharedDidMethods cred = some pkC ∧
        suite.sigScheme.verify pkC (suite.transcriptHash tr) sig = true)

private theorem sessionInv_initial (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p) :
    SessionInv suite SessionState.initial := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [SessionState.initial]
  · simp [SessionState.initial, afterClientHello]
  · simp [SessionState.initial, afterServerHello]
  · simp [SessionState.initial, afterEncryptedExts]
  · simp [SessionState.initial, afterServerCert]
  · simp [SessionState.initial, afterServerVerified]
  · simp [SessionState.initial, afterClientVerified]

private theorem sessionInv_trInv (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p) :
    (tlsHandshakeLTS suite).TrInv (SessionInv suite) := by
  intro s₁ μ s₂ htr hinv
  rcases hinv with ⟨hcdh, hch, hsh, hee, hsc, hsv, hcv⟩
  cases htr with
  | clientHello rC a exts hphase hwf =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a' sh' ha' hsh'
        simp only [Option.some.injEq] at ha' hsh'
        rw [← ha', ← hsh']
      · intro _
        refine ⟨rC, computePublicMessage p suite.dhGenerator a, exts, ?_, rfl, rfl, hwf⟩
        simp
      · simp [afterServerHello]
      · simp [afterEncryptedExts]
      · simp [afterServerCert]
      · simp [afterServerVerified]
      · simp [afterClientVerified]
  | serverHello rS b a shareC hphase ha hshareC =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      have hshareEq : shareC = computePublicMessage p suite.dhGenerator a :=
        hcdh a shareC ha hshareC
      have hdhEq :
          computeSharedSecret p (computePublicMessage p suite.dhGenerator b) a =
            computeSharedSecret p shareC b := by
        rw [hshareEq]
        exact computePublicMessage_computeSharedSecret_eq p suite.dhGenerator a b
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _
        refine ⟨rS, computePublicMessage p suite.dhGenerator b,
          computeSharedSecret p (computePublicMessage p suite.dhGenerator b) a, ?_, rfl, rfl, ?_⟩
        · simp
        · exact congrArg some hdhEq.symm
      · simp [afterEncryptedExts]
      · simp [afterServerCert]
      · simp [afterServerVerified]
      · simp [afterClientVerified]
  | encryptedExtensions cExts resp secC secS hphase hcExts hneg hsecC hsecS =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      obtain ⟨rC, shC, cExts', hmemCH, hcE', hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      have hcEq : cExts = cExts' := Option.some.inj (hcExts.symm.trans hcE')
      have hsecEqC : secC = sec := Option.some.inj (hsecC.symm.trans hsc')
      have hsecEqS : secS = sec := Option.some.inj (hsecS.symm.trans hss')
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        exact ⟨rC, shC, cExts', List.mem_append_left _ hmemCH, hcE', hcR, hwf⟩
      · intro _
        exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _
        refine ⟨cExts, resp, suite.hkdf sec
          (suite.transcriptHash (s₁.transcript ++ [.encryptedExtensions resp])),
          hcExts, rfl, negotiateExtensions_wellFormed hneg, ?_, ?_⟩
        · simp [hsecEqC]
        · simp [hsecEqS]
      · simp [afterServerCert]
      · simp [afterServerVerified]
      · simp [afterClientVerified]
  | abortNegotiation _ _ _ _ =>
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [afterClientHello, afterServerHello, afterEncryptedExts, afterServerCert,
          afterServerVerified, afterClientVerified]
  | certificateRequest hphase _ =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      have hee1 : afterEncryptedExts s₁.phase := by simp [afterEncryptedExts, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp, key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp, key, hcE', hsE, hrespWF, hkC, hkS⟩
      · simp [afterServerCert]
      · simp [afterServerVerified]
      · simp [afterClientVerified]
  | serverCertificate resp cred hphase hresp _ _ =>
      have hch1 : afterClientHello s₁.phase := by
        rcases hphase with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [afterClientHello, h]
      have hsh1 : afterServerHello s₁.phase := by
        rcases hphase with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [afterServerHello, h]
      have hee1 : afterEncryptedExts s₁.phase := by
        rcases hphase with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [afterEncryptedExts, h]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩
      · intro _; exact ⟨cred, rfl, by simp⟩
      · simp [afterServerVerified]
      · simp [afterClientVerified]
  | abortIncompatibleServerDID _ _ _ _ _ _ =>
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [afterClientHello, afterServerHello, afterEncryptedExts, afterServerCert,
          afterServerVerified, afterClientVerified]
  | serverCertVerify resp cred pkS sig hphase hresp hcred hauth hsig =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      have hee1 : afterEncryptedExts s₁.phase := by simp [afterEncryptedExts, hphase]
      have hsc1 : afterServerCert s₁.phase := by simp [afterServerCert, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      obtain ⟨cred', hcred', hmemSC⟩ := hsc hsc1
      have hcredEq : cred = cred' := Option.some.inj (hcred.symm.trans hcred')
      subst hcredEq
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩
      · intro _; exact ⟨cred, hcred, List.mem_append_left _ hmemSC⟩
      · intro _
        exact ⟨resp, cred, pkS, s₁.transcript, sig, rC, shC, cExts, rS, shS,
          hresp, hcred, rfl, rfl, rfl, hmemCH, hmemSH, hmemSC, hauth, hsig⟩
      · simp [afterClientVerified]
  | serverFinished _ hphase _ =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      have hee1 : afterEncryptedExts s₁.phase := by simp [afterEncryptedExts, hphase]
      have hsc1 : afterServerCert s₁.phase := by simp [afterServerCert, hphase]
      have hsv1 : afterServerVerified s₁.phase := by simp [afterServerVerified, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      obtain ⟨cred', hcred', hmemSC⟩ := hsc hsc1
      obtain ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsv hsv1
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩
      · intro _; exact ⟨cred', hcred', List.mem_append_left _ hmemSC⟩
      · intro _; exact ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      · simp [afterClientVerified]
  | clientFinishedUnilateral _ _ hphase huni _ _ _ =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      have hee1 : afterEncryptedExts s₁.phase := by simp [afterEncryptedExts, hphase]
      have hsc1 : afterServerCert s₁.phase := by simp [afterServerCert, hphase]
      have hsv1 : afterServerVerified s₁.phase := by simp [afterServerVerified, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      obtain ⟨cred', hcred', hmemSC⟩ := hsc hsc1
      obtain ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsv hsv1
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩
      · intro _; exact ⟨cred', hcred', List.mem_append_left _ hmemSC⟩
      · intro _; exact ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      · intro _ hmut
        rw [huni] at hmut
        cases hmut
  | clientCertificate _ _ hphase _ _ _ _ =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      have hee1 : afterEncryptedExts s₁.phase := by simp [afterEncryptedExts, hphase]
      have hsc1 : afterServerCert s₁.phase := by simp [afterServerCert, hphase]
      have hsv1 : afterServerVerified s₁.phase := by simp [afterServerVerified, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      obtain ⟨cred', hcred', hmemSC⟩ := hsc hsc1
      obtain ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsv hsv1
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩
      · intro _; exact ⟨cred', hcred', List.mem_append_left _ hmemSC⟩
      · intro _; exact ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      · simp [afterClientVerified]
  | clientCertVerify respC credC pkC sigC hphase _ hrespC hcredC hauthC hsigC =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      have hee1 : afterEncryptedExts s₁.phase := by simp [afterEncryptedExts, hphase]
      have hsc1 : afterServerCert s₁.phase := by simp [afterServerCert, hphase]
      have hsv1 : afterServerVerified s₁.phase := by simp [afterServerVerified, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      obtain ⟨cred', hcred', hmemSC⟩ := hsc hsc1
      obtain ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsv hsv1
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩
      · intro _; exact ⟨cred', hcred', List.mem_append_left _ hmemSC⟩
      · intro _; exact ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      · intro _ _
        exact ⟨respC, credC, pkC, s₁.transcript, sigC, hrespC, hcredC, rfl, rfl, rfl,
          hauthC, hsigC⟩
  | clientFinishedMutual _ _ hphase hmut _ _ _ =>
      have hch1 : afterClientHello s₁.phase := by simp [afterClientHello, hphase]
      have hsh1 : afterServerHello s₁.phase := by simp [afterServerHello, hphase]
      have hee1 : afterEncryptedExts s₁.phase := by simp [afterEncryptedExts, hphase]
      have hsc1 : afterServerCert s₁.phase := by simp [afterServerCert, hphase]
      have hsv1 : afterServerVerified s₁.phase := by simp [afterServerVerified, hphase]
      have hcv1 : afterClientVerified s₁.phase := by simp [afterClientVerified, hphase]
      obtain ⟨rC, shC, cExts, hmemCH, hcE, hcR, hwf⟩ := hch hch1
      obtain ⟨rS, shS, sec, hmemSH, hsR, hsc', hss'⟩ := hsh hsh1
      obtain ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩ := hee hee1
      obtain ⟨cred', hcred', hmemSC⟩ := hsc hsc1
      obtain ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsv hsv1
      obtain ⟨respC, credC, pkC, trC, sigC, c1, c2, c3, c4, c5, c6, c7⟩ := hcv hcv1 hmut
      refine ⟨hcdh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rC, shC, cExts, List.mem_append_left _ hmemCH, hcE, hcR, hwf⟩
      · intro _; exact ⟨rS, shS, sec, List.mem_append_left _ hmemSH, hsR, hsc', hss'⟩
      · intro _; exact ⟨cExts', resp', key, hcE', hsE, hrespWF, hkC, hkS⟩
      · intro _; exact ⟨cred', hcred', List.mem_append_left _ hmemSC⟩
      · intro _; exact ⟨resp, cred, pkS, tr, sig, rC', shC', cExts'', rS', shS',
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      · intro _ _; exact ⟨respC, credC, pkC, trC, sigC, c1, c2, c3, c4, c5, c6, c7⟩

/-- **Ephemeral Diffie-Hellman and HKDF session-key agreement** (`main.tex:138`): in every
reachable `established` session of `tlsHandshakeLTS`, client and server derive the exact same
ephemeral DH shared secret and HKDF session key. -/
theorem reachable_dh_key_agreement (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    {s : SessionState Id Claim PK Sig Key Nonce p}
    (hreach : (tlsHandshakeLTS suite).CanReach SessionState.initial s)
    (hest : s.phase = .established) :
    ∃ sec key,
      s.clientSharedSecret = some sec ∧
      s.serverSharedSecret = some sec ∧
      s.clientSessionKey = some key ∧
      s.serverSessionKey = some key := by
  obtain ⟨μs, hmtr⟩ := hreach
  have hinv := LTS.mtrInv_of_trInv (sessionInv_trInv suite)
    SessionState.initial μs s hmtr (sessionInv_initial suite)
  rcases hinv with ⟨_, _, hsh, hee, _, _, _⟩
  obtain ⟨_, _, sec, _, _, hsecC, hsecS⟩ := hsh (by simp [afterServerHello, hest])
  obtain ⟨_, _, key, _, _, _, hkeyC, hkeyS⟩ := hee (by simp [afterEncryptedExts, hest])
  exact ⟨sec, key, hsecC, hsecS, hkeyC, hkeyS⟩

/-- **No unverified secure channel** (`main.tex:52`): every reachable `established` state of
`tlsHandshakeLTS` has completed full server authentication (credential + transcript
`CertificateVerify`), well-formed extension negotiation, and—whenever `mutualAuth = true`—full
client authentication. -/
theorem established_requires_full_authentication
    (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    {s : SessionState Id Claim PK Sig Key Nonce p}
    (hreach : (tlsHandshakeLTS suite).CanReach SessionState.initial s)
    (hest : s.phase = .established) :
    (∃ cExts resp, s.clientExts = some cExts ∧ s.serverExts = some resp ∧
        cExts.WellFormed ∧ resp.WellFormed cExts suite.serverCaps) ∧
    (∃ resp cred pkS tr sig,
        s.serverExts = some resp ∧
        s.serverCred = some cred ∧
        s.serverAuthPK = some pkS ∧
        s.serverAuthTranscript = some tr ∧
        s.serverVerifySig = some sig ∧
        verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
          suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
          resp.effectiveServerType resp.sharedDidMethods cred = some pkS ∧
        suite.sigScheme.verify pkS (suite.transcriptHash tr) sig = true) ∧
    (suite.mutualAuth = true →
      ∃ resp cred pkC tr sig,
        s.serverExts = some resp ∧
        s.clientCred = some cred ∧
        s.clientAuthPK = some pkC ∧
        s.clientAuthTranscript = some tr ∧
        s.clientVerifySig = some sig ∧
        verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
          suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
          resp.effectiveClientType resp.sharedDidMethods cred = some pkC ∧
        suite.sigScheme.verify pkC (suite.transcriptHash tr) sig = true) := by
  obtain ⟨μs, hmtr⟩ := hreach
  have hinv := LTS.mtrInv_of_trInv (sessionInv_trInv suite)
    SessionState.initial μs s hmtr (sessionInv_initial suite)
  rcases hinv with ⟨_, hch, _, hee, _, hsv, hcv⟩
  obtain ⟨_, _, cExts, _, hcE, _, hwf⟩ := hch (by simp [afterClientHello, hest])
  obtain ⟨cExts', resp, _, hcE', hsE, hrespWF, _, _⟩ := hee (by simp [afterEncryptedExts, hest])
  have hcEq : cExts = cExts' := Option.some.inj (hcE.symm.trans hcE')
  subst hcEq
  obtain ⟨respS, credS, pkS, trS, sigS, _, _, _, _, _, h1, h2, h3, h4, h5, _, _, _, hauthS,
    hsigS⟩ :=
    hsv (by simp [afterServerVerified, hest])
  refine ⟨⟨cExts, resp, hcE, hsE, hwf, hrespWF⟩,
    ⟨respS, credS, pkS, trS, sigS, h1, h2, h3, h4, h5, hauthS, hsigS⟩, ?_⟩
  intro hmut
  exact hcv (by simp [afterClientVerified, hest]) hmut

/-- **TLS 1.3 VC authentication replicates Layer-3 SSI Verifiable Presentations**
(`main.tex:205-209`): whenever a reachable `established` state authenticated the server using a
`VC`, the server's `(vc, serverAuthTranscript, serverVerifySig)` verifies as a Layer-3
`VerifiablePresentation` under `verifyVP` on `suite.ledger`, and the signed transcript contains
`ClientHello` (with `clientRandom` and `did_methods`), `ServerHello` (with `serverRandom`), and
the server's `Certificate` message carrying `vc`. -/
theorem established_vc_server_is_valid_vp
    (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    {s : SessionState Id Claim PK Sig Key Nonce p}
    {vc : VerifiableCredential Id Claim Sig}
    (hreach : (tlsHandshakeLTS suite).CanReach SessionState.initial s)
    (hest : s.phase = .established)
    (hvc : s.serverCred = some (.vc vc)) :
    ∃ tr sig rC shC cExts rS shS,
      s.serverAuthTranscript = some tr ∧
      s.serverVerifySig = some sig ∧
      HandshakeMsg.clientHello rC shC cExts ∈ tr ∧
      HandshakeMsg.serverHello rS shS ∈ tr ∧
      HandshakeMsg.certificate .server (.vc vc) ∈ tr ∧
      verifyVP suite.sigScheme suite.encodeVC (fun _ t ↦ suite.transcriptHash t)
        suite.expectedContext suite.now suite.trustedIssuers suite.ledger
        { vc := vc, nonce := tr, holderProof := sig } = true := by
  obtain ⟨μs, hmtr⟩ := hreach
  have hinv := LTS.mtrInv_of_trInv (sessionInv_trInv suite)
    SessionState.initial μs s hmtr (sessionInv_initial suite)
  rcases hinv with ⟨_, _, _, _, _, hsv, _⟩
  obtain ⟨resp, cred, pkS, tr, sig, rC, shC, cExts, rS, shS,
    _, hcred, _, htr, hsigOpt, hmemCH, hmemSH, hmemSC, hauth, hsig⟩ :=
    hsv (by simp [afterServerVerified, hest])
  have hcredEq : cred = .vc vc := Option.some.inj (hcred.symm.trans hvc)
  subst hcredEq
  rw [verifyAuthCredential_vc_eq_some_iff] at hauth
  obtain ⟨_, _, _, _, hvcValid, hres⟩ := hauth
  refine ⟨tr, sig, rC, shC, cExts, rS, shS, htr, hsigOpt, hmemCH, hmemSH, hmemSC, ?_⟩
  rw [verifyVP_eq_true_iff]
  exact ⟨hvcValid, pkS, hres, hsig⟩

/-- **Trusted Issuer requirement for established VC sessions** (`main.tex:52, 97, 209`): any
server or client VC accepted in a reachable `established` state must be issued by a DID in
`suite.trustedIssuers` (preventing arbitrary self-issued ledger DIDs from establishing a
channel). -/
theorem established_vc_requires_trusted_issuer
    (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    {s : SessionState Id Claim PK Sig Key Nonce p}
    (hreach : (tlsHandshakeLTS suite).CanReach SessionState.initial s)
    (hest : s.phase = .established) :
    (∀ vc, s.serverCred = some (.vc vc) → vc.claims.issuer ∈ suite.trustedIssuers) ∧
    (suite.mutualAuth = true →
      ∀ vc, s.clientCred = some (.vc vc) → vc.claims.issuer ∈ suite.trustedIssuers) := by
  obtain ⟨_, hsrv, hcli⟩ := established_requires_full_authentication suite hreach hest
  refine ⟨?_, ?_⟩
  · intro vc hvc
    obtain ⟨_, cred, pkS, _, _, _, hcred, _, _, _, hauth, _⟩ := hsrv
    have hcredEq : cred = .vc vc := Option.some.inj (hcred.symm.trans hvc)
    subst hcredEq
    rw [verifyAuthCredential_vc_eq_some_iff] at hauth
    obtain ⟨_, _, _, _, hvcValid, _⟩ := hauth
    exact ((verifyVC_eq_true_iff _ _ _ _ _ _ _).mp hvcValid).1
  · intro hmut vc hvc
    obtain ⟨_, cred, pkC, _, _, _, hcred, _, _, _, hauth, _⟩ := hcli hmut
    have hcredEq : cred = .vc vc := Option.some.inj (hcred.symm.trans hvc)
    subst hcredEq
    rw [verifyAuthCredential_vc_eq_some_iff] at hauth
    obtain ⟨_, _, _, _, hvcValid, _⟩ := hauth
    exact ((verifyVC_eq_true_iff _ _ _ _ _ _ _).mp hvcValid).1

/-- **Incompatible server DID method aborts** (`main.tex:203`): if the server's VC subject DID
method does not belong to the negotiated `sharedDidMethods`, no `Certificate` transition can send
that VC, while `abortIncompatibleServerDID` transitions cleanly to
`aborted .incompatibleDIDMethod`. -/
theorem incompatible_server_vc_must_abort
    (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    {s : SessionState Id Claim PK Sig Key Nonce p}
    {resp : ServerEncryptedExtensions} {vc : VerifiableCredential Id Claim Sig}
    (hphase : (suite.mutualAuth = false ∧ s.phase = .encryptedExtsSent) ∨
      (suite.mutualAuth = true ∧ s.phase = .certReqSent))
    (hresp : s.serverExts = some resp)
    (htype : resp.effectiveServerType = .vc)
    (hincompat : ∀ dm, resp.sharedDidMethods = some dm → vcMethodCompatible vc dm = false) :
    (∀ s', ¬ (tlsHandshakeLTS suite).Tr s (.certificate .server (.vc vc)) s') ∧
    ∃ sAbort, (tlsHandshakeLTS suite).Tr s (.abort .server .incompatibleDIDMethod) sAbort ∧
      sAbort.phase = .aborted .incompatibleDIDMethod := by
  constructor
  · intro s' htr
    cases htr with
    | serverCertificate resp' _ _ hresp' _ hdid =>
        have hEq : resp' = resp := Option.some.inj (hresp'.symm.trans hresp)
        subst hEq
        obtain ⟨dm, hdm, hcompat⟩ := hdid vc rfl
        have hfalse := hincompat dm hdm
        rw [hcompat] at hfalse
        cases hfalse
  · refine ⟨_, HandshakeTr.abortIncompatibleServerDID s resp vc hphase hresp htype hincompat, rfl⟩

/-- **Constructive unilateral handshake completeness** (`main.tex:136-140, 176, 181, 205-209, 212`):
covers unilateral VC authentication and unilateral X.509 fallback via the exact same 7-message
RFC-8446 flow `unilateralRFC8446Flow`. -/
theorem unilateral_handshake_completes
    (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    (huni : suite.mutualAuth = false)
    (rC rS : Nonce) (a b : ℕ)
    (cExts : ClientExtensions) (hwf : cExts.WellFormed)
    (resp : ServerEncryptedExtensions)
    (hneg : negotiateExtensions cExts suite.serverCaps = some resp)
    (credS : AuthCredential Id Claim PK Sig)
    (htypeS : credS.certType = resp.effectiveServerType)
    (hdidS : ∀ vc, credS = .vc vc →
      ∃ dm, resp.sharedDidMethods = some dm ∧ vcMethodCompatible vc dm = true)
    (pkS : PK)
    (hauthS : verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
      suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
      resp.effectiveServerType resp.sharedDidMethods credS = some pkS)
    (mkSigS : M → Sig)
    (hmkSigS : ∀ m, suite.sigScheme.verify pkS m (mkSigS m) = true) :
    ∃ trace sEnd,
      (tlsHandshakeLTS suite).MTr SessionState.initial trace sEnd ∧
      sEnd.phase = .established ∧
      trace.map HandshakeMsg.kind = unilateralRFC8446Flow ∧
      sEnd.serverExts = some resp ∧
      sEnd.serverCred = some credS := by
  let lts := tlsHandshakeLTS suite
  let m1 := HandshakeMsg.clientHello (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Key := Key) (p := p) rC (computePublicMessage p suite.dhGenerator a) cExts
  let s1 : SessionState Id Claim PK Sig Key Nonce p :=
    { SessionState.initial with
      phase := .clientHelloSent
      transcript := [m1]
      clientExts := some cExts
      serverExts := none
      clientRandom := some rC
      clientDHExp := some a
      clientDHShare := some (computePublicMessage p suite.dhGenerator a) }
  have h1 : lts.Tr SessionState.initial m1 s1 :=
    HandshakeTr.clientHello SessionState.initial rC a cExts rfl hwf
  let shareS := computePublicMessage p suite.dhGenerator b
  let secC := computeSharedSecret p shareS a
  let secS := computeSharedSecret p (computePublicMessage p suite.dhGenerator a) b
  have hsecEq : secC = secS :=
    computePublicMessage_computeSharedSecret_eq p suite.dhGenerator a b
  let m2 := HandshakeMsg.serverHello (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Key := Key) (p := p) rS shareS
  let s2 :=
    { s1 with
      phase := .serverHelloSent
      transcript := s1.transcript ++ [m2]
      serverRandom := some rS
      serverDHExp := some b
      serverDHShare := some shareS
      clientSharedSecret := some secC
      serverSharedSecret := some secS }
  have h2 : lts.Tr s1 m2 s2 :=
    HandshakeTr.serverHello s1 rS b a (computePublicMessage p suite.dhGenerator a) rfl rfl rfl
  let m3 := HandshakeMsg.encryptedExtensions (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Key := Key) (Nonce := Nonce) (p := p) resp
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
  have h3 : lts.Tr s2 m3 s3 :=
    HandshakeTr.encryptedExtensions s2 cExts resp secC secS rfl rfl hneg rfl rfl
  let m4 := HandshakeMsg.certificate (Key := Key) (Nonce := Nonce) (p := p) .server credS
  let s4 :=
    { s3 with
      phase := .serverCertSent
      transcript := s3.transcript ++ [m4]
      serverCred := some credS }
  have h4 : lts.Tr s3 m4 s4 :=
    HandshakeTr.serverCertificate s3 resp credS (Or.inl ⟨huni, rfl⟩) rfl htypeS hdidS
  let sigS := mkSigS (suite.transcriptHash s4.transcript)
  let m5 := HandshakeMsg.certificateVerify (Id := Id) (Claim := Claim) (PK := PK) (Key := Key)
    (Nonce := Nonce) (p := p) .server sigS
  let s5 :=
    { s4 with
      phase := .serverVerified
      transcript := s4.transcript ++ [m5]
      serverAuthPK := some pkS
      serverAuthTranscript := some s4.transcript
      serverVerifySig := some sigS }
  have h5 : lts.Tr s4 m5 s5 :=
    HandshakeTr.serverCertVerify s4 resp credS pkS sigS rfl rfl rfl hauthS
      (hmkSigS (suite.transcriptHash s4.transcript))
  let m6 := HandshakeMsg.finished (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Nonce := Nonce) (p := p) .server (suite.finishedTag keyS (suite.transcriptHash s5.transcript))
  let s6 :=
    { s5 with
      phase := .serverFinishedSent
      transcript := s5.transcript ++ [m6] }
  have h6 : lts.Tr s5 m6 s6 := HandshakeTr.serverFinished s5 keyS rfl rfl
  let m7 := HandshakeMsg.finished (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Nonce := Nonce) (p := p) .client (suite.finishedTag keyC (suite.transcriptHash s6.transcript))
  let s7 :=
    { s6 with
      phase := .established
      transcript := s6.transcript ++ [m7] }
  have h7 : lts.Tr s6 m7 s7 :=
    HandshakeTr.clientFinishedUnilateral s6 keyC keyS rfl huni rfl rfl hkeyEq
  refine ⟨[m1, m2, m3, m4, m5, m6, m7], s7, ?_, rfl, rfl, rfl, rfl⟩
  exact .stepL h1 (.stepL h2 (.stepL h3 (.stepL h4 (.stepL h5 (.stepL h6 (.stepL h7 .refl))))))

/-- **Constructive mutual / hybrid handshake completeness** (`main.tex:141, 176, 181, 205-211,
355-362`): covers mutual VC, mutual X.509, hybrid `(X.509 client, VC server)`, and hybrid
`(VC client, X.509 server)` handshakes via the exact same 10-message RFC-8446 flow
`mutualRFC8446Flow`. -/
theorem mutual_handshake_completes
    (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    (hmut : suite.mutualAuth = true)
    (rC rS : Nonce) (a b : ℕ)
    (cExts : ClientExtensions) (hwf : cExts.WellFormed)
    (resp : ServerEncryptedExtensions)
    (hneg : negotiateExtensions cExts suite.serverCaps = some resp)
    (credS credC : AuthCredential Id Claim PK Sig)
    (htypeS : credS.certType = resp.effectiveServerType)
    (htypeC : credC.certType = resp.effectiveClientType)
    (hdidS : ∀ vc, credS = .vc vc →
      ∃ dm, resp.sharedDidMethods = some dm ∧ vcMethodCompatible vc dm = true)
    (hdidC : ∀ vc, credC = .vc vc →
      ∃ dm, resp.sharedDidMethods = some dm ∧ vcMethodCompatible vc dm = true)
    (pkS pkC : PK)
    (hauthS : verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
      suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
      resp.effectiveServerType resp.sharedDidMethods credS = some pkS)
    (hauthC : verifyAuthCredential suite.sigScheme suite.encodeVC suite.encodePK
      suite.expectedContext suite.now suite.rootCA suite.trustedRPKs suite.trustedIssuers
          suite.ledger
      resp.effectiveClientType resp.sharedDidMethods credC = some pkC)
    (mkSigS mkSigC : M → Sig)
    (hmkSigS : ∀ m, suite.sigScheme.verify pkS m (mkSigS m) = true)
    (hmkSigC : ∀ m, suite.sigScheme.verify pkC m (mkSigC m) = true) :
    ∃ trace sEnd,
      (tlsHandshakeLTS suite).MTr SessionState.initial trace sEnd ∧
      sEnd.phase = .established ∧
      trace.map HandshakeMsg.kind = mutualRFC8446Flow ∧
      sEnd.serverExts = some resp ∧
      sEnd.serverCred = some credS ∧
      sEnd.clientCred = some credC := by
  let lts := tlsHandshakeLTS suite
  let m1 := HandshakeMsg.clientHello (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Key := Key) (p := p) rC (computePublicMessage p suite.dhGenerator a) cExts
  let s1 : SessionState Id Claim PK Sig Key Nonce p :=
    { SessionState.initial with
      phase := .clientHelloSent
      transcript := [m1]
      clientExts := some cExts
      serverExts := none
      clientRandom := some rC
      clientDHExp := some a
      clientDHShare := some (computePublicMessage p suite.dhGenerator a) }
  have h1 : lts.Tr SessionState.initial m1 s1 :=
    HandshakeTr.clientHello SessionState.initial rC a cExts rfl hwf
  let shareS := computePublicMessage p suite.dhGenerator b
  let secC := computeSharedSecret p shareS a
  let secS := computeSharedSecret p (computePublicMessage p suite.dhGenerator a) b
  have hsecEq : secC = secS :=
    computePublicMessage_computeSharedSecret_eq p suite.dhGenerator a b
  let m2 := HandshakeMsg.serverHello (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Key := Key) (p := p) rS shareS
  let s2 :=
    { s1 with
      phase := .serverHelloSent
      transcript := s1.transcript ++ [m2]
      serverRandom := some rS
      serverDHExp := some b
      serverDHShare := some shareS
      clientSharedSecret := some secC
      serverSharedSecret := some secS }
  have h2 : lts.Tr s1 m2 s2 :=
    HandshakeTr.serverHello s1 rS b a (computePublicMessage p suite.dhGenerator a) rfl rfl rfl
  let m3 := HandshakeMsg.encryptedExtensions (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Key := Key) (Nonce := Nonce) (p := p) resp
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
  have h3 : lts.Tr s2 m3 s3 :=
    HandshakeTr.encryptedExtensions s2 cExts resp secC secS rfl rfl hneg rfl rfl
  let m4 := HandshakeMsg.certificateRequest (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Key := Key) (Nonce := Nonce) (p := p)
  let s4 :=
    { s3 with
      phase := .certReqSent
      transcript := s3.transcript ++ [m4] }
  have h4 : lts.Tr s3 m4 s4 := HandshakeTr.certificateRequest s3 rfl hmut
  let m5 := HandshakeMsg.certificate (Key := Key) (Nonce := Nonce) (p := p) .server credS
  let s5 :=
    { s4 with
      phase := .serverCertSent
      transcript := s4.transcript ++ [m5]
      serverCred := some credS }
  have h5 : lts.Tr s4 m5 s5 :=
    HandshakeTr.serverCertificate s4 resp credS (Or.inr ⟨hmut, rfl⟩) rfl htypeS hdidS
  let sigS := mkSigS (suite.transcriptHash s5.transcript)
  let m6 := HandshakeMsg.certificateVerify (Id := Id) (Claim := Claim) (PK := PK) (Key := Key)
    (Nonce := Nonce) (p := p) .server sigS
  let s6 :=
    { s5 with
      phase := .serverVerified
      transcript := s5.transcript ++ [m6]
      serverAuthPK := some pkS
      serverAuthTranscript := some s5.transcript
      serverVerifySig := some sigS }
  have h6 : lts.Tr s5 m6 s6 :=
    HandshakeTr.serverCertVerify s5 resp credS pkS sigS rfl rfl rfl hauthS
      (hmkSigS (suite.transcriptHash s5.transcript))
  let m7 := HandshakeMsg.finished (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Nonce := Nonce) (p := p) .server (suite.finishedTag keyS (suite.transcriptHash s6.transcript))
  let s7 :=
    { s6 with
      phase := .serverFinishedSent
      transcript := s6.transcript ++ [m7] }
  have h7 : lts.Tr s6 m7 s7 := HandshakeTr.serverFinished s6 keyS rfl rfl
  let m8 := HandshakeMsg.certificate (Key := Key) (Nonce := Nonce) (p := p) .client credC
  let s8 :=
    { s7 with
      phase := .clientCertSent
      transcript := s7.transcript ++ [m8]
      clientCred := some credC }
  have h8 : lts.Tr s7 m8 s8 :=
    HandshakeTr.clientCertificate s7 resp credC rfl hmut rfl htypeC hdidC
  let sigC := mkSigC (suite.transcriptHash s8.transcript)
  let m9 := HandshakeMsg.certificateVerify (Id := Id) (Claim := Claim) (PK := PK) (Key := Key)
    (Nonce := Nonce) (p := p) .client sigC
  let s9 :=
    { s8 with
      phase := .clientVerified
      transcript := s8.transcript ++ [m9]
      clientAuthPK := some pkC
      clientAuthTranscript := some s8.transcript
      clientVerifySig := some sigC }
  have h9 : lts.Tr s8 m9 s9 :=
    HandshakeTr.clientCertVerify s8 resp credC pkC sigC rfl hmut rfl rfl hauthC
      (hmkSigC (suite.transcriptHash s8.transcript))
  let m10 := HandshakeMsg.finished (Id := Id) (Claim := Claim) (PK := PK) (Sig := Sig)
    (Nonce := Nonce) (p := p) .client (suite.finishedTag keyC (suite.transcriptHash s9.transcript))
  let s10 :=
    { s9 with
      phase := .established
      transcript := s9.transcript ++ [m10] }
  have h10 : lts.Tr s9 m10 s10 :=
    HandshakeTr.clientFinishedMutual s9 keyC keyS rfl hmut rfl rfl hkeyEq
  refine ⟨[m1, m2, m3, m4, m5, m6, m7, m8, m9, m10], s10, ?_, rfl, rfl, rfl, rfl, rfl⟩
  exact .stepL h1 (.stepL h2 (.stepL h3 (.stepL h4 (.stepL h5
    (.stepL h6 (.stepL h7 (.stepL h8 (.stepL h9 (.stepL h10 .refl)))))))))

end Transitions

end Papers.arxiv_2407_12536
