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

public import CslibFrontier.Crypto.Computational.Signature.Scheme
import Mathlib.Data.Fintype.Prod

/-!
# Self-Sovereign Identity (SSI) Reference Model

Formalization of the three-layer Self-Sovereign Identity (SSI) model described in Section 1
(`main.tex:42-44`) and Section 2 (`sec:ssi`, `main.tex:57-128`) of Perugini and Vesco,
*An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type* (`arXiv:2407.12536`).

## Main definitions

* `Papers.arxiv_2407_12536.DIDMethod`: 16-bit DID method identifier matching the RFC-8446
  `DIDMethod` enumeration (`0..65535`, `main.tex:185-192`).
* `Papers.arxiv_2407_12536.DID`: Decentralized Identifier `did:method-name:method-specific-id`
  (`main.tex:64-66`).
* `Papers.arxiv_2407_12536.DIDDocument` and `Papers.arxiv_2407_12536.Ledger`: Layer 1 DLT
  root of trust with W3C `create`, `resolve`, `update`, and `deactivate` operations
  (`main.tex:62-88`).
* `Papers.arxiv_2407_12536.VCClaims`, `Papers.arxiv_2407_12536.VerifiableCredential`, and
  `Papers.arxiv_2407_12536.VerifiablePresentation`: Layer 3 Triangle-of-Trust credentials and
  presentations verified over `Cslib.Crypto.Signature.Scheme` (`main.tex:91-126`).

## Main results

* `Papers.arxiv_2407_12536.Ledger.update_after_deactivate_eq_self`: immutable revocation evidence
  prevents reactivating a deactivated DID (`main.tex:85`).
* `Papers.arxiv_2407_12536.verifyVC_update_subject_eq` and
  `Papers.arxiv_2407_12536.verifyVP_after_key_rotation`: autonomous Holder key rotation preserves
  the existing Issuer-signed VC without refreshing it (`main.tex:44`, `main.tex:84`).
* `Papers.arxiv_2407_12536.verifyVP_after_subject_deactivate_eq_false`: deactivating a DID
  immediately invalidates every presentation of VCs bound to that DID (`main.tex:44`,
  `main.tex:85`).
* `Papers.arxiv_2407_12536.verifyVC_eq_verifyVCWithIssuerKey_of_resolve`: locally caching a
  trusted Issuer's public key is functionally equivalent to on-ledger Issuer DID resolution
  (`main.tex:209`, `main.tex:353`, `main.tex:358`).
-/

public section

namespace Papers.arxiv_2407_12536

open Cslib.Crypto

/-- A 16-bit DID method identifier mapping W3C DID method names into the RFC-8446 `DIDMethod`
enumeration (`0..65535`, `main.tex:185-199`). -/
@[ext]
structure DIDMethod where
  /-- Numeric wire code in `0..65535`. -/
  code : Fin 65536
deriving DecidableEq, Repr

/-- Canonical `Fintype` instance on `DIDMethod` via its 16-bit wire code `Fin 65536`. -/
instance instFintypeDIDMethod : Fintype DIDMethod :=
  Fintype.ofEquiv (Fin 65536) ⟨DIDMethod.mk, DIDMethod.code, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A Decentralized Identifier (DID) of the form `did:method-name:method-specific-id`
(`main.tex:62-66`). -/
@[ext]
structure DID (Id : Type*) where
  /-- The DID method identifying the distributed ledger. -/
  method : DIDMethod
  /-- The method-specific address pointing to the DID Document on the ledger. -/
  specificId : Id
deriving DecidableEq, Repr

/-- Canonical `Fintype` instance on `DID Id` when `Id` is finite. -/
instance instFintypeDID {Id : Type*} [Fintype Id] : Fintype (DID Id) :=
  Fintype.ofEquiv (DIDMethod × Id)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun d ↦ (d.method, d.specificId), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A Layer 1 DID Document stored in the distributed ledger (`main.tex:66-86`), binding a DID to
its authentication public key and revocation state. -/
@[ext]
structure DIDDocument (Id PK : Type*) where
  /-- Subject DID identifying this DID Document (`"id"`). -/
  id : DID Id
  /-- Authentication public key (`"publicKeyJwk"` / verification method). -/
  authKey : PK
  /-- Active flag (`false` records immutable deactivation evidence in the ledger). -/
  active : Bool
deriving DecidableEq, Repr

/-- A Distributed Ledger Technology (DLT) acting as the Layer 1 Root of Trust mapping DIDs to
their stored DID Documents (`main.tex:62-88`). -/
@[ext]
structure Ledger (Id PK : Type*) where
  /-- Ledger lookup table returning the stored DID Document at a DID address, if any. -/
  lookup : DID Id → Option (DIDDocument Id PK)

namespace Ledger

variable {Id PK : Type*}

/-- The empty ledger containing no registered DID Documents. -/
def empty : Ledger Id PK where
  lookup := fun _ ↦ none

/-- A ledger is well-formed when every stored DID Document carries the exact DID address at which
it is indexed. -/
def WellFormed (L : Ledger Id PK) : Prop :=
  ∀ did doc, L.lookup did = some doc → doc.id = did

/-- Looking up any DID in the empty ledger returns `none`. -/
@[simp]
theorem lookup_empty (did : DID Id) : (empty (Id := Id) (PK := PK)).lookup did = none := by
  rfl

/-- Well-formedness of the empty ledger. -/
theorem wellFormed_empty : (empty (Id := Id) (PK := PK)).WellFormed := by
  intro _ _ h
  simp [empty] at h

/-- **Resolve** a DID (`main.tex:83`): retrieve the authentication public key if the DID Document
exists at `did`, matches `did`, and has not been deactivated. -/
def resolve [DecidableEq Id] (L : Ledger Id PK) (did : DID Id) : Option PK :=
  match L.lookup did with
  | some doc => if doc.id == did && doc.active then some doc.authKey else none
  | none => none

/-- **Create** a DID (`main.tex:82`): store a new active DID Document containing `pk` at an unused
DID address; existing entries are left untouched by ledger immutability. -/
def create [DecidableEq Id] (L : Ledger Id PK) (did : DID Id) (pk : PK) : Ledger Id PK where
  lookup := fun d ↦
    if d = did then
      match L.lookup did with
      | none => some { id := did, authKey := pk, active := true }
      | some doc => some doc
    else
      L.lookup d

/-- Creating a DID does not modify the stored entry of any distinct DID. -/
theorem lookup_create_ne [DecidableEq Id] (L : Ledger Id PK) {d₁ d₂ : DID Id}
    (hne : d₁ ≠ d₂) (pk : PK) :
    (L.create d₂ pk).lookup d₁ = L.lookup d₁ := by
  simp [create, hne]

/-- **Update** a DID (`main.tex:84`): rotate the authentication public key of an active DID
Document to `pk'` while preserving its DID. Deactivated or absent DIDs are unchanged. -/
def update [DecidableEq Id] (L : Ledger Id PK) (did : DID Id) (pk' : PK) : Ledger Id PK where
  lookup := fun d ↦
    if d = did then
      match L.lookup did with
      | some doc =>
          if doc.id == did && doc.active then
            some { doc with authKey := pk' }
          else
            some doc
      | none => none
    else
      L.lookup d

/-- **Deactivate** a DID (`main.tex:85`): record immutable revocation evidence in the ledger by
marking the DID Document inactive (`active := false`). -/
def deactivate [DecidableEq Id] (L : Ledger Id PK) (did : DID Id) : Ledger Id PK where
  lookup := fun d ↦
    if d = did then
      match L.lookup did with
      | some doc => some { doc with active := false }
      | none => none
    else
      L.lookup d

/-- `resolve` characterization on a ledger entry. -/
theorem resolve_eq_some_iff [DecidableEq Id] (L : Ledger Id PK) (did : DID Id) (pk : PK) :
    L.resolve did = some pk ↔
      ∃ doc, L.lookup did = some doc ∧ doc.id = did ∧ doc.active = true ∧ doc.authKey = pk := by
  unfold resolve
  cases h : L.lookup did with
  | none =>
      simp
  | some doc =>
      by_cases hid : doc.id = did
      · by_cases hact : doc.active = true
        · simp only [hid, beq_self_eq_true, hact, Bool.and_self, ↓reduceIte, Option.some.injEq]
          exact ⟨fun heq ↦ ⟨doc, rfl, hid, hact, heq⟩,
            fun ⟨_, hdoc, _, _, hpk⟩ ↦ hdoc ▸ hpk⟩
        · simp [hid, hact]
      · simp [hid]

/-- `create` preserves ledger well-formedness. -/
theorem create_wellFormed [DecidableEq Id] {L : Ledger Id PK} (hL : L.WellFormed)
    (did : DID Id) (pk : PK) : (L.create did pk).WellFormed := by
  intro d doc hd
  dsimp [create] at hd
  by_cases hdd : d = did
  · subst hdd
    simp only [↓reduceIte] at hd
    cases hcur : L.lookup d with
    | none =>
        simp only [hcur, Option.some.injEq] at hd
        rw [← hd]
    | some old =>
        simp only [hcur, Option.some.injEq] at hd
        rw [← hd]
        exact hL d old hcur
  · simp only [hdd, ↓reduceIte] at hd
    exact hL d doc hd

/-- `update` preserves ledger well-formedness. -/
theorem update_wellFormed [DecidableEq Id] {L : Ledger Id PK} (hL : L.WellFormed)
    (did : DID Id) (pk' : PK) : (L.update did pk').WellFormed := by
  intro d doc hd
  dsimp [update] at hd
  by_cases hdd : d = did
  · subst hdd
    simp only [↓reduceIte] at hd
    cases hcur : L.lookup d with
    | none =>
        simp [hcur] at hd
    | some old =>
        simp only [hcur] at hd
        by_cases hcond : old.id == d && old.active
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at hd
          rw [← hd]
          exact hL d old hcur
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
          rw [← hd]
          exact hL d old hcur
  · simp only [hdd, ↓reduceIte] at hd
    exact hL d doc hd

/-- `deactivate` preserves ledger well-formedness. -/
theorem deactivate_wellFormed [DecidableEq Id] {L : Ledger Id PK} (hL : L.WellFormed)
    (did : DID Id) : (L.deactivate did).WellFormed := by
  intro d doc hd
  dsimp [deactivate] at hd
  by_cases hdd : d = did
  · subst hdd
    simp only [↓reduceIte] at hd
    cases hcur : L.lookup d with
    | none =>
        simp [hcur] at hd
    | some old =>
        simp only [hcur, Option.some.injEq] at hd
        rw [← hd]
        exact hL d old hcur
  · simp only [hdd, ↓reduceIte] at hd
    exact hL d doc hd

/-- Creating an unused DID binds `pk` for subsequent `resolve` queries (`main.tex:82-83`). -/
theorem resolve_create_self [DecidableEq Id] {L : Ledger Id PK} {did : DID Id}
    (hfree : L.lookup did = none) (pk : PK) :
    (L.create did pk).resolve did = some pk := by
  rw [resolve_eq_some_iff]
  refine ⟨{ id := did, authKey := pk, active := true }, ?_, rfl, rfl, rfl⟩
  simp [create, hfree]

/-- Creating a DID does not alter resolution of any distinct DID. -/
theorem resolve_create_ne [DecidableEq Id] (L : Ledger Id PK) {d₁ d₂ : DID Id}
    (hne : d₁ ≠ d₂) (pk : PK) :
    (L.create d₂ pk).resolve d₁ = L.resolve d₁ := by
  unfold resolve create
  simp [hne]

/-- Rotating the key of an active DID causes `resolve` to return the new public key `pk'`
(`main.tex:84`). -/
theorem resolve_update_self [DecidableEq Id] {L : Ledger Id PK} {did : DID Id} {pk : PK}
    (hres : L.resolve did = some pk) (pk' : PK) :
    (L.update did pk').resolve did = some pk' := by
  rw [resolve_eq_some_iff] at hres ⊢
  obtain ⟨doc, hlk, hid, hact, _⟩ := hres
  refine ⟨{ doc with authKey := pk' }, ?_, hid, hact, rfl⟩
  simp [update, hlk, hid, hact]

/-- Updating a DID does not alter resolution of any distinct DID. -/
theorem resolve_update_ne [DecidableEq Id] (L : Ledger Id PK) {d₁ d₂ : DID Id}
    (hne : d₁ ≠ d₂) (pk' : PK) :
    (L.update d₂ pk').resolve d₁ = L.resolve d₁ := by
  unfold resolve update
  simp [hne]

/-- Deactivating a DID immediately causes `resolve` to return `none` (`main.tex:85`). -/
theorem resolve_deactivate_self [DecidableEq Id] (L : Ledger Id PK) (did : DID Id) :
    (L.deactivate did).resolve did = none := by
  unfold resolve deactivate
  cases h : L.lookup did <;> simp

/-- Deactivating a DID does not alter resolution of any distinct DID. -/
theorem resolve_deactivate_ne [DecidableEq Id] (L : Ledger Id PK) {d₁ d₂ : DID Id}
    (hne : d₁ ≠ d₂) :
    (L.deactivate d₂).resolve d₁ = L.resolve d₁ := by
  unfold resolve deactivate
  simp [hne]

/-- Immutable revocation evidence (`main.tex:85`): once a DID is deactivated on the ledger,
calling `update` on that DID has no effect and cannot reactivate it. -/
theorem update_after_deactivate_eq_self [DecidableEq Id] (L : Ledger Id PK) (did : DID Id)
    (pk' : PK) :
    (L.deactivate did).update did pk' = L.deactivate did := by
  ext d
  by_cases h : d = did
  · subst h
    dsimp [update, deactivate]
    cases hlk : L.lookup d <;> simp
  · dsimp [update, deactivate]
    simp [h]

end Ledger

/-- Metadata and identity claims carried by a W3C Verifiable Credential (`main.tex:100-116`). -/
@[ext]
structure VCClaims (Id Claim : Type*) where
  /-- JSON-LD `@context` schema URI (`main.tex:106-107`, `main.tex:209`). -/
  context : String
  /-- Unique credential identifier (`"id"`, `main.tex:108`). -/
  credId : String
  /-- DID of the Issuer asserting the credential (`"issuer"`, `main.tex:110`). -/
  issuer : DID Id
  /-- Credential issuance timestamp (`"issuanceDate"`, `main.tex:111`). -/
  issuanceTime : ℕ
  /-- Credential expiration timestamp (`"expirationDate"`, `main.tex:112`). -/
  expirationTime : ℕ
  /-- DID of the credential subject (`"credentialSubject.id"`, `main.tex:113-114`). -/
  subject : DID Id
  /-- Domain-specific identity attributes (`"credentialSubject"` properties, `main.tex:115`). -/
  claim : Claim
deriving DecidableEq, Repr

/-- Validity window check on VC timestamps (`issuanceTime ≤ now ≤ expirationTime`). -/
def VCClaims.isWithinValidity {Id Claim : Type*} (c : VCClaims Id Claim) (now : ℕ) : Bool :=
  decide (c.issuanceTime ≤ now ∧ now ≤ c.expirationTime)

/-- Characterization of `VCClaims.isWithinValidity`. -/
theorem VCClaims.isWithinValidity_eq_true_iff {Id Claim : Type*} (c : VCClaims Id Claim)
    (now : ℕ) :
    c.isWithinValidity now = true ↔ c.issuanceTime ≤ now ∧ now ≤ c.expirationTime := by
  cases c
  simp [isWithinValidity]

/-- A Layer 3 Verifiable Credential consisting of claims signed by the Issuer
(`main.tex:96`, `main.tex:106-126`). -/
@[ext]
structure VerifiableCredential (Id Claim Sig : Type*) where
  /-- Credential metadata and subject claims. -/
  claims : VCClaims Id Claim
  /-- Issuer's cryptographic signature (`"proof.proofValue"`). -/
  issuerProof : Sig
deriving DecidableEq, Repr

/-- A Layer 3 Verifiable Presentation wrapping a VC and verifier nonce, signed with the Holder's
private key (`main.tex:95`, `main.tex:205`). -/
@[ext]
structure VerifiablePresentation (Id Claim Nonce Sig : Type*) where
  /-- Embedded Verifiable Credential. -/
  vc : VerifiableCredential Id Claim Sig
  /-- Verifier-supplied freshness nonce (in TLS 1.3, bound via the handshake transcript). -/
  nonce : Nonce
  /-- Holder's cryptographic signature over the presentation. -/
  holderProof : Sig
deriving DecidableEq, Repr

/-- Verify a Verifiable Credential using a known (e.g. locally cached) trusted Issuer's DID and
public key (`main.tex:209, 353`): checks the Issuer DID, `@context` schema, validity timestamps, and
Issuer signature. -/
def verifyVCWithIssuerKey {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (issuerDID : DID Id) (issuerPK : PK)
    (vc : VerifiableCredential Id Claim Sig) : Bool :=
  (vc.claims.issuer == issuerDID) &&
    (vc.claims.context == expectedContext) &&
    vc.claims.isWithinValidity now &&
    S.verify issuerPK (encodeVC vc.claims) vc.issuerProof

/-- Verify a Verifiable Credential against `trustedIssuers` by resolving the Issuer's DID on the
ledger `L` (`main.tex:97, 209`). -/
def verifyVC {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vc : VerifiableCredential Id Claim Sig) : Bool :=
  if trustedIssuers.contains vc.claims.issuer then
    match L.resolve vc.claims.issuer with
    | some issuerPK =>
        verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer issuerPK vc
    | none => false
  else
    false

/-- Verify a Layer 3 Verifiable Presentation against `trustedIssuers` and ledger `L`
(`main.tex:97`): verifies the trusted Issuer's signature on the VC and the Holder's signature on
`(vc, nonce)` using the Holder's resolved public key. -/
def verifyVP {Id Claim Nonce : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (encodeVP : VerifiableCredential Id Claim Sig → Nonce → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vp : VerifiablePresentation Id Claim Nonce Sig) : Bool :=
  if verifyVC S encodeVC expectedContext now trustedIssuers L vp.vc then
    match L.resolve vp.vc.claims.subject with
    | some holderPK => S.verify holderPK (encodeVP vp.vc vp.nonce) vp.holderProof
    | none => false
  else
    false

/-- Characterization of `verifyVCWithIssuerKey`. -/
theorem verifyVCWithIssuerKey_eq_true_iff {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (issuerDID : DID Id) (issuerPK : PK)
    (vc : VerifiableCredential Id Claim Sig) :
    verifyVCWithIssuerKey S encodeVC expectedContext now issuerDID issuerPK vc = true ↔
      vc.claims.issuer = issuerDID ∧
        vc.claims.context = expectedContext ∧
        vc.claims.issuanceTime ≤ now ∧
        now ≤ vc.claims.expirationTime ∧
        S.verify issuerPK (encodeVC vc.claims) vc.issuerProof = true := by
  change ((vc.claims.issuer == issuerDID) && (vc.claims.context == expectedContext) &&
      vc.claims.isWithinValidity now && S.verify issuerPK (encodeVC vc.claims) vc.issuerProof) =
      true ↔ _
  simp [VCClaims.isWithinValidity, and_assoc]

/-- Characterization of `verifyVC`. -/
theorem verifyVC_eq_true_iff {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vc : VerifiableCredential Id Claim Sig) :
    verifyVC S encodeVC expectedContext now trustedIssuers L vc = true ↔
      vc.claims.issuer ∈ trustedIssuers ∧
        ∃ issuerPK, L.resolve vc.claims.issuer = some issuerPK ∧
          verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer issuerPK vc =
            true := by
  unfold verifyVC
  by_cases htrust : vc.claims.issuer ∈ trustedIssuers
  · simp only [List.contains_eq_mem, htrust, decide_true, ↓reduceIte, true_and]
    cases h : L.resolve vc.claims.issuer <;> simp
  · simp [htrust]

/-- Characterization of `verifyVP`. -/
theorem verifyVP_eq_true_iff {Id Claim Nonce : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (encodeVP : VerifiableCredential Id Claim Sig → Nonce → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vp : VerifiablePresentation Id Claim Nonce Sig) :
    verifyVP S encodeVC encodeVP expectedContext now trustedIssuers L vp = true ↔
      verifyVC S encodeVC expectedContext now trustedIssuers L vp.vc = true ∧
        ∃ holderPK, L.resolve vp.vc.claims.subject = some holderPK ∧
          S.verify holderPK (encodeVP vp.vc vp.nonce) vp.holderProof = true := by
  unfold verifyVP
  by_cases hvc : verifyVC S encodeVC expectedContext now trustedIssuers L vp.vc = true
  · simp only [hvc, ↓reduceIte, true_and]
    cases h : L.resolve vp.vc.claims.subject <;> simp
  · simp [hvc]

/-- **Issuer public-key caching equivalence** (`main.tex:209`, `main.tex:353`, `main.tex:358`):
when a verifier caches the active ledger public key of a trusted Issuer, VC verification produces
the exact same Boolean outcome as resolving the Issuer's DID on the ledger. -/
theorem verifyVC_eq_verifyVCWithIssuerKey_of_resolve {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (expectedContext : String) (now : ℕ)
    (trustedIssuers : List (DID Id)) (L : Ledger Id PK)
    (vc : VerifiableCredential Id Claim Sig) (issuerDID : DID Id) (issuerPK : PK)
    (htrust : issuerDID ∈ trustedIssuers) (hiss : vc.claims.issuer = issuerDID)
    (hres : L.resolve issuerDID = some issuerPK) :
    verifyVC S encodeVC expectedContext now trustedIssuers L vc =
      verifyVCWithIssuerKey S encodeVC expectedContext now issuerDID issuerPK vc := by
  change (if trustedIssuers.contains vc.claims.issuer then
      match L.resolve vc.claims.issuer with
      | some pk => verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer pk vc
      | none => false
    else false) = verifyVCWithIssuerKey S encodeVC expectedContext now issuerDID issuerPK vc
  simp [hiss, htrust, hres]

/-- **Autonomous key rotation without VC refresh** (`main.tex:44(i)`, `main.tex:84`): when a
Holder (distinct from the Issuer) updates its DID Document on the ledger to a rotated public key
`pk'`, the existing Issuer-signed VC retains the exact same verification status. -/
theorem verifyVC_update_subject_eq {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vc : VerifiableCredential Id Claim Sig) (pk' : PK)
    (hne : vc.claims.issuer ≠ vc.claims.subject) :
    verifyVC S encodeVC expectedContext now trustedIssuers (L.update vc.claims.subject pk') vc =
      verifyVC S encodeVC expectedContext now trustedIssuers L vc := by
  change (if trustedIssuers.contains vc.claims.issuer then
      match (L.update vc.claims.subject pk').resolve vc.claims.issuer with
      | some pk => verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer pk vc
      | none => false
    else false) = _
  rw [Ledger.resolve_update_ne L hne pk']
  rfl

/-- **Post-rotation presentation acceptance** (`main.tex:44(i)`, `main.tex:84`): after rotating an
active subject DID's key to a freshly generated `(pk', sk')`, a Verifiable Presentation signed with
`sk'` verifies under the updated ledger using the original unrefreshed VC. -/
theorem verifyVP_after_key_rotation {Id Claim Nonce : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} {S : Signature.Scheme PK SK M Sig} (hS : S.Correct)
    (encodeVC : VCClaims Id Claim → M)
    (encodeVP : VerifiableCredential Id Claim Sig → Nonce → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vc : VerifiableCredential Id Claim Sig) (nonce : Nonce)
    {pkOld pk' : PK} {sk' : SK} {σ' : Sig}
    (hne : vc.claims.issuer ≠ vc.claims.subject)
    (hvc : verifyVC S encodeVC expectedContext now trustedIssuers L vc = true)
    (hactive : L.resolve vc.claims.subject = some pkOld)
    (hkey : (pk', sk') ∈ (Cslib.ProbComp.eval S.keyGen).support)
    (hsign : σ' ∈ (Cslib.ProbComp.eval (S.sign sk' (encodeVP vc nonce))).support) :
    verifyVP S encodeVC encodeVP expectedContext now trustedIssuers
        (L.update vc.claims.subject pk')
        { vc := vc, nonce := nonce, holderProof := σ' } = true := by
  rw [verifyVP_eq_true_iff]
  refine ⟨?_, pk', Ledger.resolve_update_self hactive pk', hS (pk', sk') hkey _ σ' hsign⟩
  rw [verifyVC_update_subject_eq S encodeVC expectedContext now trustedIssuers L vc pk' hne]
  exact hvc

/-- **Immediate VC invalidation upon DID deactivation** (`main.tex:44(ii)`, `main.tex:85`): once a
Holder deactivates its DID on the ledger, every presentation of a VC for that subject DID is
immediately rejected regardless of expiration time or Issuer signature. -/
theorem verifyVP_after_subject_deactivate_eq_false {Id Claim Nonce : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M)
    (encodeVP : VerifiableCredential Id Claim Sig → Nonce → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vp : VerifiablePresentation Id Claim Nonce Sig) :
    verifyVP S encodeVC encodeVP expectedContext now trustedIssuers
        (L.deactivate vp.vc.claims.subject) vp = false := by
  change (if verifyVC S encodeVC expectedContext now trustedIssuers
        (L.deactivate vp.vc.claims.subject) vp.vc then
      match (L.deactivate vp.vc.claims.subject).resolve vp.vc.claims.subject with
      | some holderPK => S.verify holderPK (encodeVP vp.vc vp.nonce) vp.holderProof
      | none => false
    else false) = false
  rw [Ledger.resolve_deactivate_self]
  simp

/-- **Issuer DID deactivation invalidates issued credentials** (`main.tex:96`): once an Issuer
deactivates its DID on the ledger, `verifyVC` returns `false` for all VCs from that Issuer. -/
theorem verifyVC_after_issuer_deactivate_eq_false {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (expectedContext : String) (now : ℕ)
    (trustedIssuers : List (DID Id)) (L : Ledger Id PK)
    (vc : VerifiableCredential Id Claim Sig) :
    verifyVC S encodeVC expectedContext now trustedIssuers
        (L.deactivate vc.claims.issuer) vc = false := by
  change (if trustedIssuers.contains vc.claims.issuer then
      match (L.deactivate vc.claims.issuer).resolve vc.claims.issuer with
      | some pk => verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer pk vc
      | none => false
    else false) = false
  rw [Ledger.resolve_deactivate_self]
  simp

/-- **Untrusted Issuer rejection** (`main.tex:52, 97, 209`): a VC whose Issuer DID is not in
`trustedIssuers` (such as a self-issued VC from an arbitrary ledger DID) fails verification. -/
theorem verifyVC_untrusted_issuer_eq_false {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (expectedContext : String) (now : ℕ)
    (trustedIssuers : List (DID Id)) (L : Ledger Id PK)
    (vc : VerifiableCredential Id Claim Sig) (huntrust : vc.claims.issuer ∉ trustedIssuers) :
    verifyVC S encodeVC expectedContext now trustedIssuers L vc = false := by
  change (if trustedIssuers.contains vc.claims.issuer then
      match L.resolve vc.claims.issuer with
      | some pk => verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer pk vc
      | none => false
    else false) = false
  simp [huntrust]

/-- **Untrusted Issuer presentation rejection** (`main.tex:52, 97, 209`): a VP carrying a VC from
an untrusted Issuer fails verification. -/
theorem verifyVP_untrusted_issuer_eq_false {Id Claim Nonce : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M)
    (encodeVP : VerifiableCredential Id Claim Sig → Nonce → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vp : VerifiablePresentation Id Claim Nonce Sig)
    (huntrust : vp.vc.claims.issuer ∉ trustedIssuers) :
    verifyVP S encodeVC encodeVP expectedContext now trustedIssuers L vp = false := by
  change (if verifyVC S encodeVC expectedContext now trustedIssuers L vp.vc then
      match L.resolve vp.vc.claims.subject with
      | some holderPK => S.verify holderPK (encodeVP vp.vc vp.nonce) vp.holderProof
      | none => false
    else false) = false
  simp [verifyVC_untrusted_issuer_eq_false, huntrust]

/-- **Expired VC rejection** (`main.tex:100`, `main.tex:112`, `main.tex:209`): a VC whose
`expirationTime` precedes the current time `now` fails verification. -/
theorem verifyVC_expired_eq_false {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vc : VerifiableCredential Id Claim Sig)
    (hexp : vc.claims.expirationTime < now) :
    verifyVC S encodeVC expectedContext now trustedIssuers L vc = false := by
  cases h : verifyVC S encodeVC expectedContext now trustedIssuers L vc
  · rfl
  · rw [verifyVC_eq_true_iff] at h
    obtain ⟨_, _, _, hvc⟩ := h
    rw [verifyVCWithIssuerKey_eq_true_iff] at hvc
    omega

/-- **Schema `@context` mismatch rejection** (`main.tex:106`, `main.tex:209`): a VC whose
`@context` differs from the expected schema fails verification. -/
theorem verifyVC_wrong_context_eq_false {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (L : Ledger Id PK) (vc : VerifiableCredential Id Claim Sig)
    (hctx : vc.claims.context ≠ expectedContext) :
    verifyVC S encodeVC expectedContext now trustedIssuers L vc = false := by
  cases h : verifyVC S encodeVC expectedContext now trustedIssuers L vc
  · rfl
  · rw [verifyVC_eq_true_iff] at h
    obtain ⟨_, _, _, hvc⟩ := h
    rw [verifyVCWithIssuerKey_eq_true_iff] at hvc
    exact absurd hvc.2.1 hctx

end Papers.arxiv_2407_12536
