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

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Encryption.SymmetricCPA
public import CslibFrontier.Crypto.Computational.Signature.Scheme
import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2407_12536.HandshakeLTS
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Cryptographic Security, Active MiTM Attack, and Privacy Analysis

Formalization of Section 4 (`sec:security`, `main.tex:214-234`) of Perugini and Vesco,
*An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type* (`arXiv:2407.12536`), built on
`Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.CollisionResistant`,
`Cslib.Crypto.SymmetricINDCPAOn`, `Cslib.Crypto.Experiment`, `Cslib.Crypto.distAdvantage`, and
`Cslib.Probability.PMF`.

## Main definitions

* `Papers.arxiv_2407_12536.DLTResolver`, `Papers.arxiv_2407_12536.spoofedResolver`, and
  `Papers.arxiv_2407_12536.verifyServerVCWithResolver`: authentic vs. MiTM-spoofed DID
  resolution during TLS 1.3 VC verification (`main.tex:221`).
* `Papers.arxiv_2407_12536.cleartextMitmImpersonationExperiment`: constructive active MiTM attack
  against clear-text DID resolution (`main.tex:221`).
* `Papers.arxiv_2407_12536.authDLTImpersonationExperiment` and
  `Papers.arxiv_2407_12536.issuerVCForgeryExperiment`: adaptive impersonation and VC-forgery
  games under an authenticated DLT channel (IPSec/TLS, `main.tex:221-227`).
* `Papers.arxiv_2407_12536.tamperDidMethodsExperiment`: active `did_methods` tampering game over
  `ClientHello` transcripts using a keyed hash family (`main.tex:219`).
* `Papers.arxiv_2407_12536.WirePacket`, `Papers.arxiv_2407_12536.wireObserveTrace`,
  `Papers.arxiv_2407_12536.clientHelloPrefixView`, and
  `Papers.arxiv_2407_12536.dltResolutionOfState`: wire-level and DLT observer projections directly
  over `tlsHandshakeLTS` traces and states (`main.tex:219, 229-234`).

## Main results

* `Papers.arxiv_2407_12536.cleartext_mitm_impersonation_prob_one`: under clear-text DID
  resolution, an active MiTM impersonating the DLT node achieves server impersonation with
  probability `1` without possessing the server's or Issuer's secret key (`main.tex:221`).
* `Papers.arxiv_2407_12536.authDLT_impersonation_le_eufCma`: under an authenticated DLT channel
  (IPSec or TLS), any adaptive server-impersonation adversary reduces quantitatively to
  `S.eufCmaExperiment` (`main.tex:221-227`).
* `Papers.arxiv_2407_12536.issuer_vc_forgery_le_eufCma`: under an authenticated DLT channel,
  forging a Verifiable Credential reduces quantitatively to `S.eufCmaExperiment` on the Issuer key
  (`main.tex:96-97, 209`).
* `Papers.arxiv_2407_12536.didMethods_tampering_le_eufCma` and
  `Papers.arxiv_2407_12536.didMethods_tampering_withSetup_le_eufCma_add_collision`: tampering with
  `did_methods` in `ClientHello` reduces quantitatively to `S.eufCmaExperiment` plus collision
  resistance (`collisionExperiment` / `collisionGameFor`) of the transcript hash (`main.tex:219`).
* `Papers.arxiv_2407_12536.cleartext_didMethods_observer_advantage_zero`,
  `Papers.arxiv_2407_12536.public_dlt_distinguishes_servers_tvd_one`,
  `Papers.arxiv_2407_12536.public_dlt_distinguishes_servers_advantage_one`,
  `Papers.arxiv_2407_12536.wireObserveTrace_advantage_eq_symmetricCPA`,
  `Papers.arxiv_2407_12536.internal_dlt_server_confidentiality_le`, and
  `Papers.arxiv_2407_12536.internal_dlt_external_observer_advantage_zero`: privacy and
  confidentiality analysis connected directly to `tlsHandshakeLTS` and `symmetricCPAGameOn`
  (`main.tex:219, 229-234`).
-/

public section

namespace Papers.arxiv_2407_12536

open Cslib
open Cslib.Crypto
open Cslib.Probability
open Cslib.Algorithms.StatefulProcesses.DiffieHellman
open scoped NNReal
open scoped Cslib.Probability.PMF

/-- A DID resolution oracle mapping a DID to the resolved authentication public key (or `none`). -/
abbrev DLTResolver (Id PK : Type*) := DID Id → Option PK

/-- Resolver seen by a client over a clear-text DLT channel when an active MiTM intercepts
`Resolve(targetDID)` and returns a forged `DIDDocument` (`main.tex:221`). -/
def spoofedResolver {Id PK : Type*} [DecidableEq Id] (L : Ledger Id PK) (targetDID : DID Id)
    (forgedDoc : DIDDocument Id PK) : DLTResolver Id PK := fun d ↦
  if d = targetDID then
    if forgedDoc.id == targetDID && forgedDoc.active then some forgedDoc.authKey else none
  else
    L.resolve d

/-- Client-side verification of a server's VC `Certificate` and `CertificateVerify` digest using
`trustedIssuers` and an arbitrary `DLTResolver` (either the authentic ledger `L.resolve` over
IPSec/TLS or a MiTM `spoofedResolver` over clear-text HTTP, `main.tex:97, 203-209, 221`). -/
def verifyServerVCWithResolver {Id Claim : Type*} [DecidableEq Id] {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (peerDidMethods : DIDMethodList) (resolver : DLTResolver Id PK)
    (vc : VerifiableCredential Id Claim Sig)
    (transcriptDigest : M) (certVerifySig : Sig) : Bool :=
  if trustedIssuers.contains vc.claims.issuer && vcMethodCompatible vc peerDidMethods then
    match resolver vc.claims.issuer, resolver vc.claims.subject with
    | some pkI, some pkS =>
        verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer pkI vc &&
          S.verify pkS transcriptDigest certVerifySig
    | _, _ => false
  else
    false

/-- Characterization of `verifyServerVCWithResolver`. -/
theorem verifyServerVCWithResolver_eq_true_iff {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (trustedIssuers : List (DID Id))
    (peerDidMethods : DIDMethodList) (resolver : DLTResolver Id PK)
    (vc : VerifiableCredential Id Claim Sig)
    (transcriptDigest : M) (certVerifySig : Sig) :
    verifyServerVCWithResolver S encodeVC expectedContext now trustedIssuers peerDidMethods
        resolver vc transcriptDigest certVerifySig = true ↔
      vc.claims.issuer ∈ trustedIssuers ∧
        vcMethodCompatible vc peerDidMethods = true ∧
        ∃ pkI pkS,
          resolver vc.claims.issuer = some pkI ∧
          resolver vc.claims.subject = some pkS ∧
          verifyVCWithIssuerKey S encodeVC expectedContext now vc.claims.issuer pkI vc = true ∧
          S.verify pkS transcriptDigest certVerifySig = true := by
  unfold verifyServerVCWithResolver
  by_cases htrust : vc.claims.issuer ∈ trustedIssuers
  · by_cases hcompat : vcMethodCompatible vc peerDidMethods = true
    · simp only [List.contains_eq_mem, htrust, decide_true, hcompat, Bool.and_self, ↓reduceIte,
        true_and]
      cases hi : resolver vc.claims.issuer with
      | none => simp
      | some pkI =>
          cases hs : resolver vc.claims.subject with
          | none => simp
          | some pkS => simp
    · simp [htrust, hcompat]
  · simp [htrust]

/-- Under an authentic ledger resolver `L.resolve`, `verifyServerVCWithResolver` agrees identically
with `verifyAuthCredential` (for `.vc`) paired with `S.verify` (`main.tex:97, 209`). -/
theorem verifyServerVCWithResolver_authentic_iff {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} [DecidableEq PK] (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (encodePK : PK → M)
    (expectedContext : String) (now : ℕ) (rootCA : PK) (trustedRPKs : List PK)
    (trustedIssuers : List (DID Id)) (L : Ledger Id PK) (peerDidMethods : DIDMethodList)
    (vc : VerifiableCredential Id Claim Sig) (transcriptDigest : M) (certVerifySig : Sig) :
    verifyServerVCWithResolver S encodeVC expectedContext now trustedIssuers peerDidMethods
        L.resolve vc transcriptDigest certVerifySig = true ↔
      ∃ pkS,
        verifyAuthCredential S encodeVC encodePK expectedContext now rootCA trustedRPKs
          trustedIssuers L .vc (some peerDidMethods) (.vc vc) = some pkS ∧
        S.verify pkS transcriptDigest certVerifySig = true := by
  rw [verifyServerVCWithResolver_eq_true_iff]
  constructor
  · rintro ⟨htrust, hcompat, pkI, pkS, hI, hS, hvcI, hsig⟩
    refine ⟨pkS, ?_, hsig⟩
    rw [verifyAuthCredential_vc_eq_some_iff]
    refine ⟨rfl, peerDidMethods, rfl, hcompat, ?_, hS⟩
    rw [verifyVC_eq_true_iff]
    exact ⟨htrust, pkI, hI, hvcI⟩
  · rintro ⟨pkS, hauth, hsig⟩
    rw [verifyAuthCredential_vc_eq_some_iff] at hauth
    obtain ⟨_, dm, hdm, hcompat, hvc, hS⟩ := hauth
    simp only [Option.some.injEq] at hdm
    subst hdm
    rw [verifyVC_eq_true_iff] at hvc
    obtain ⟨htrust, pkI, hI, hvcI⟩ := hvc
    exact ⟨htrust, hcompat, pkI, pkS, hI, hS, hvcI, hsig⟩

/-! ### Part 1: Constructive Active MiTM Attack under Clear-Text DID Resolution (`main.tex:221`) -/

/-- Constructive active MiTM experiment on clear-text DID resolution (`main.tex:221`): honest
Issuer and Server generate keys and register DIDs on ledger `L`, and Issuer issues a valid VC for
`serverDID`. Without access to `skI` or `skS`, the active MiTM generates its own key pair
`(pkAtt, skAtt)`, forges a DID Document associating `serverDID` with `pkAtt` in transit, replays
the genuine VC, and signs `targetDigest` with `skAtt`. -/
def cleartextMitmImpersonationExperiment {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (expectedContext : String) (now : ℕ)
    (peerDidMethods : DIDMethodList) (issuerDID serverDID : DID Id)
    (claims : VCClaims Id Claim) (targetDigest : M) : Experiment := do
  let (pkI, skI) ← S.keyGen
  let (pkS, _skS) ← S.keyGen
  let L := (Ledger.empty.create issuerDID pkI).create serverDID pkS
  let σI ← S.sign skI (encodeVC claims)
  let vc : VerifiableCredential Id Claim Sig := { claims := claims, issuerProof := σI }
  let (pkAtt, skAtt) ← S.keyGen
  let forgedDoc : DIDDocument Id PK := { id := serverDID, authKey := pkAtt, active := true }
  let σAtt ← S.sign skAtt targetDigest
  return verifyServerVCWithResolver S encodeVC expectedContext now [issuerDID] peerDidMethods
    (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt

/-- **Active MiTM breaks authentication with probability `1` under clear-text DID resolution**
(`main.tex:221`): for any correct signature scheme `S`, an active MiTM impersonating the DLT node
causes an honest client to accept a forged `CertificateVerify` on `targetDigest` with exact
probability `1`, without knowing the server's or Issuer's secret keys. -/
theorem cleartext_mitm_impersonation_prob_one {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} {S : Signature.Scheme PK SK M Sig} (hS : S.Correct)
    (encodeVC : VCClaims Id Claim → M) (expectedContext : String) (now : ℕ)
    (peerDidMethods : DIDMethodList) (issuerDID serverDID : DID Id)
    (claims : VCClaims Id Claim) (targetDigest : M)
    (hne : issuerDID ≠ serverDID)
    (hiss : claims.issuer = issuerDID)
    (hsubj : claims.subject = serverDID)
    (hctx : claims.context = expectedContext)
    (hvalid : claims.issuanceTime ≤ now ∧ now ≤ claims.expirationTime)
    (hmethod : serverDID.method ∈ peerDidMethods.methods) :
    Experiment.succProbability (cleartextMitmImpersonationExperiment S encodeVC expectedContext
      now peerDidMethods issuerDID serverDID claims targetDigest) = 1 := by
  have heval :
      ProbComp.eval (cleartextMitmImpersonationExperiment S encodeVC expectedContext
        now peerDidMethods issuerDID serverDID claims targetDigest) = PMF.pure true := by
    unfold cleartextMitmImpersonationExperiment
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    have step1 : ∀ kI ∈ (ProbComp.eval S.keyGen).support,
        (ProbComp.eval S.keyGen).bind (fun kS ↦
          let L := (Ledger.empty.create issuerDID kI.1).create serverDID kS.1
          (ProbComp.eval (S.sign kI.2 (encodeVC claims))).bind (fun σI ↦
            let vc : VerifiableCredential Id Claim Sig := { claims := claims, issuerProof := σI }
            (ProbComp.eval S.keyGen).bind (fun kAtt ↦
              let forgedDoc : DIDDocument Id PK :=
                { id := serverDID, authKey := kAtt.1, active := true }
              (ProbComp.eval (S.sign kAtt.2 targetDigest)).bind (fun σAtt ↦
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now [issuerDID]
                  peerDidMethods (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt))))) =
        PMF.pure true := by
      intro kI hkI
      have step2 : ∀ kS ∈ (ProbComp.eval S.keyGen).support,
          (let L := (Ledger.empty.create issuerDID kI.1).create serverDID kS.1
          (ProbComp.eval (S.sign kI.2 (encodeVC claims))).bind (fun σI ↦
            let vc : VerifiableCredential Id Claim Sig := { claims := claims, issuerProof := σI }
            (ProbComp.eval S.keyGen).bind (fun kAtt ↦
              let forgedDoc : DIDDocument Id PK :=
                { id := serverDID, authKey := kAtt.1, active := true }
              (ProbComp.eval (S.sign kAtt.2 targetDigest)).bind (fun σAtt ↦
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now [issuerDID]
                  peerDidMethods (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt))))) =
          PMF.pure true := by
        intro kS _
        dsimp only
        have step3 : ∀ σI ∈ (ProbComp.eval (S.sign kI.2 (encodeVC claims))).support,
            (let L := (Ledger.empty.create issuerDID kI.1).create serverDID kS.1
            let vc : VerifiableCredential Id Claim Sig := { claims := claims, issuerProof := σI }
            (ProbComp.eval S.keyGen).bind (fun kAtt ↦
              let forgedDoc : DIDDocument Id PK :=
                { id := serverDID, authKey := kAtt.1, active := true }
              (ProbComp.eval (S.sign kAtt.2 targetDigest)).bind (fun σAtt ↦
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now [issuerDID]
                  peerDidMethods (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt)))) =
            PMF.pure true := by
          intro σI hσI
          dsimp only
          have hsigI : S.verify kI.1 (encodeVC claims) σI = true := hS kI hkI _ σI hσI
          have step4 : ∀ kAtt ∈ (ProbComp.eval S.keyGen).support,
              (let L := (Ledger.empty.create issuerDID kI.1).create serverDID kS.1
              let vc : VerifiableCredential Id Claim Sig := { claims := claims, issuerProof := σI }
              let forgedDoc : DIDDocument Id PK :=
                { id := serverDID, authKey := kAtt.1, active := true }
              (ProbComp.eval (S.sign kAtt.2 targetDigest)).bind (fun σAtt ↦
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now [issuerDID]
                  peerDidMethods (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt))) =
              PMF.pure true := by
            intro kAtt hkAtt
            dsimp only
            have step5 : ∀ σAtt ∈ (ProbComp.eval (S.sign kAtt.2 targetDigest)).support,
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now [issuerDID]
                  peerDidMethods
                  (spoofedResolver ((Ledger.empty.create issuerDID kI.1).create serverDID kS.1)
                    serverDID { id := serverDID, authKey := kAtt.1, active := true })
                  { claims := claims, issuerProof := σI } targetDigest σAtt) =
                PMF.pure true := by
              intro σAtt hσAtt
              have hsigAtt : S.verify kAtt.1 targetDigest σAtt = true := hS kAtt hkAtt _ σAtt hσAtt
              have hver :
                  verifyServerVCWithResolver S encodeVC expectedContext now [issuerDID]
                    peerDidMethods
                    (spoofedResolver ((Ledger.empty.create issuerDID kI.1).create serverDID kS.1)
                      serverDID { id := serverDID, authKey := kAtt.1, active := true })
                    { claims := claims, issuerProof := σI } targetDigest σAtt = true := by
                rw [verifyServerVCWithResolver_eq_true_iff]
                refine ⟨?_, ?_, kI.1, kAtt.1, ?_, ?_, ?_, hsigAtt⟩
                · simp [hiss]
                · rw [vcMethodCompatible_eq_true_iff]
                  simpa [hsubj] using hmethod
                · rw [hiss]
                  unfold spoofedResolver
                  simp only [hne, ↓reduceIte]
                  rw [Ledger.resolve_create_ne _ hne kS.1]
                  exact Ledger.resolve_create_self (Ledger.lookup_empty _) kI.1
                · rw [hsubj]
                  unfold spoofedResolver
                  simp
                · rw [verifyVCWithIssuerKey_eq_true_iff]
                  exact ⟨rfl, hctx, hvalid.1, hvalid.2, hsigI⟩
              rw [hver]
            rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) step5, PMF.bind_const]
          rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) step4, PMF.bind_const]
        rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) step3, PMF.bind_const]
      rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) step2, PMF.bind_const]
    rw [PMF.bind_congr_on_support _ _ (fun _ ↦ PMF.pure true) step1, PMF.bind_const]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-! ### Part 2: Authenticated DLT Channel Security Reductions (`main.tex:221-227`) -/

/-- Adaptive server-impersonation experiment when DID resolution runs over an authenticated DLT
channel (IPSec or TLS, `main.tex:221-227`): the adversary receives the honest server's public key
and oracle access to the honest server's `CertificateVerify` signing oracle, and wins by producing
a `(vc', tr', sig')` for `serverDID` that passes authentic-ledger VC verification on a fresh
transcript digest. -/
def authDLTImpersonationExperiment {Id Claim : Type} [DecidableEq Id]
    {PK SK M Sig Tr : Type} [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (transcriptHash : Tr → M) (expectedContext : String) (now : ℕ)
    (trustedIssuers : List (DID Id)) (peerDidMethods : DIDMethodList)
    (issuerDID serverDID : DID Id) (issuerPK : PK)
    (A : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig × Tr × Sig)) :
    Experiment := do
  let (pkS, skS) ← S.keyGen
  let L := (Ledger.empty.create issuerDID issuerPK).create serverDID pkS
  let ((vc', tr', sig'), log) ← (A pkS).runLogWith (Signer.ofSign S.sign skS)
  return decide (vc'.claims.subject = serverDID) &&
    verifyServerVCWithResolver S encodeVC expectedContext now trustedIssuers peerDidMethods
      L.resolve vc' (transcriptHash tr') sig' &&
    freshMessage (transcriptHash tr') sig' log

/-- Explicit EUF-CMA forger reduction extracted from any adaptive server-impersonation adversary
`A` against an authenticated DLT channel. -/
def impersonationToForger {Id Claim : Type} {PK M Sig Tr : Type}
    (transcriptHash : Tr → M)
    (A : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig × Tr × Sig)) :
    Signature.Forger PK M Sig := fun pkS ↦
  (fun out ↦ (transcriptHash out.2.1, out.2.2)) <$> A pkS

/-- **Authenticated DLT restores server-authentication security** (`main.tex:221-227`): when DID
resolution is authenticated (e.g. via IPSec or TLS towards the DLT node), the impersonation
probability of *any* adaptive adversary `A` targeting `serverDID` is bounded by the EUF-CMA
forgery probability of `impersonationToForger transcriptHash A` against `S`. -/
theorem authDLT_impersonation_le_eufCma {Id Claim : Type} [DecidableEq Id]
    {PK SK M Sig Tr : Type} [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (transcriptHash : Tr → M) (expectedContext : String) (now : ℕ)
    (trustedIssuers : List (DID Id)) (peerDidMethods : DIDMethodList)
    (issuerDID serverDID : DID Id) (issuerPK : PK) (hne : issuerDID ≠ serverDID)
    (A : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig × Tr × Sig)) :
    Experiment.succProbability (authDLTImpersonationExperiment S encodeVC transcriptHash
      expectedContext now trustedIssuers peerDidMethods issuerDID serverDID issuerPK A) ≤
    Experiment.succProbability (S.eufCmaExperiment (impersonationToForger transcriptHash A)) := by
  apply Game.succProbability_mono
  simp only [authDLTImpersonationExperiment, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    impersonationToForger, ProbOracleComp.runLogWith_map, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨pkS, skS⟩ _ ↦ ?_
  rw [PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨vc', tr', sig'⟩, log⟩ _ ↦ ?_
  have hresS :
      ((Ledger.empty.create issuerDID issuerPK).create serverDID pkS).resolve serverDID =
        some pkS := by
    apply Ledger.resolve_create_self
    rw [Ledger.lookup_create_ne _ hne.symm, Ledger.lookup_empty]
  cases hwin :
      (decide (vc'.claims.subject = serverDID) &&
        verifyServerVCWithResolver S encodeVC expectedContext now trustedIssuers peerDidMethods
          ((Ledger.empty.create issuerDID issuerPK).create serverDID pkS).resolve vc'
          (transcriptHash tr') sig' &&
        freshMessage (transcriptHash tr') sig' log) with
  | false =>
      simp
  | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hsubj, hvis⟩, hfresh⟩ := hwin
      rw [verifyServerVCWithResolver_eq_true_iff] at hvis
      obtain ⟨_, _, _, pkResolved, _, hres, _, hsig⟩ := hvis
      rw [hsubj, hresS, Option.some.injEq] at hres
      subst hres
      simp [hsig, hfresh]

/-- Adaptive Issuer VC-forgery experiment over an authenticated DLT (`main.tex:96-97, 209`): the
adversary has oracle access to the honest Issuer's credential-signing oracle and wins by producing
a valid VC for `issuerDID` whose claims were never signed by the Issuer. -/
def issuerVCForgeryExperiment {Id Claim : Type} [DecidableEq Id]
    {PK SK M Sig : Type} [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (issuerDID : DID Id)
    (B : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig)) :
    Experiment := do
  let (pkI, skI) ← S.keyGen
  let L := Ledger.empty.create issuerDID pkI
  let (vc', log) ← (B pkI).runLogWith (Signer.ofSign S.sign skI)
  return decide (vc'.claims.issuer = issuerDID) &&
    verifyVC S encodeVC expectedContext now [issuerDID] L vc' &&
    freshMessage (encodeVC vc'.claims) vc'.issuerProof log

/-- Explicit EUF-CMA forger reduction extracted from a VC-forgery adversary `B`. -/
def vcClaimForger {Id Claim : Type} {PK M Sig : Type}
    (encodeVC : VCClaims Id Claim → M)
    (B : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig)) :
    Signature.Forger PK M Sig := fun pkI ↦
  (fun vc' ↦ (encodeVC vc'.claims, vc'.issuerProof)) <$> B pkI

/-- **Issuer VC unforgeability reduction** (`main.tex:96-97, 209`): forging a fresh Verifiable
Credential under an honest Issuer's DID on an authenticated DLT reduces quantitatively to
`S.eufCmaExperiment` on the Issuer's key. -/
theorem issuer_vc_forgery_le_eufCma {Id Claim : Type} [DecidableEq Id]
    {PK SK M Sig : Type} [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (issuerDID : DID Id)
    (B : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig)) :
    Experiment.succProbability (issuerVCForgeryExperiment S encodeVC expectedContext now
      issuerDID B) ≤
    Experiment.succProbability (S.eufCmaExperiment (vcClaimForger encodeVC B)) := by
  apply Game.succProbability_mono
  simp only [issuerVCForgeryExperiment, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    vcClaimForger, ProbOracleComp.runLogWith_map, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨pkI, skI⟩ _ ↦ ?_
  rw [PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨vc', log⟩ _ ↦ ?_
  have hresI : (Ledger.empty.create issuerDID pkI).resolve issuerDID = some pkI :=
    Ledger.resolve_create_self (Ledger.lookup_empty _) pkI
  cases hwin :
      (decide (vc'.claims.issuer = issuerDID) &&
        verifyVC S encodeVC expectedContext now [issuerDID]
          (Ledger.empty.create issuerDID pkI) vc' &&
        freshMessage (encodeVC vc'.claims) vc'.issuerProof log) with
  | false =>
      simp
  | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hiss, hvc⟩, hfresh⟩ := hwin
      rw [verifyVC_eq_true_iff] at hvc
      obtain ⟨_, pkResolved, hres, hvcKey⟩ := hvc
      rw [hiss, hresI, Option.some.injEq] at hres
      subst hres
      rw [verifyVCWithIssuerKey_eq_true_iff] at hvcKey
      simp [hvcKey.2.2.2.2, hfresh]

/-! ### Part 3: `did_methods` Transcript Integrity & Downgrade Protection (`main.tex:219`) -/

/-- Predicate checking that a handshake transcript begins with a `ClientHello` carrying the
specified `ClientExtensions`. -/
def transcriptHasClientExts {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (exts : ClientExtensions) : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → Bool
  | .clientHello _ _ e :: _ => e == exts
  | _ => false

/-- Forward only admissible transcript-signing queries (`transcriptHasClientExts origExts tr`) to
the underlying digest-signing oracle `S`, returning `default` locally for inadmissible queries. -/
private def forwardOrigTranscripts {Id Claim Nonce Key : Type} {PK M Sig Param : Type}
    {p : ℕ} [Inhabited Sig]
    (H : Param → List Bool → M)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (origExts : ClientExtensions) (d : Param)
    (A : ProbOracleComp (fun _ : List (HandshakeMsg Id Claim PK Sig Key Nonce p) => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    ProbOracleComp (fun _ : M => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig) :=
  ProbOracleComp.simulate
    (fun tr ↦
      if transcriptHasClientExts origExts tr then
        ProbOracleComp.query (H d (encodeTranscript tr))
      else
        pure default) A

private theorem eval_runState_forwardOrigTranscripts {Id Claim Nonce Key α : Type}
    {PK SK M Sig Param : Type} {p : ℕ} [Inhabited Sig]
    (S : Signature.Scheme PK SK M Sig) (skS : SK)
    (H : Param → List Bool → M)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (origExts : ClientExtensions) (d : Param)
    (A : ProbOracleComp (fun _ : List (HandshakeMsg Id Claim PK Sig Key Nonce p) => Sig) α)
    (log : List (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    ProbComp.eval (((ProbOracleComp.simulate
      (fun tr ↦
        if transcriptHasClientExts origExts tr then
          ProbOracleComp.query (H d (encodeTranscript tr))
        else
          pure default) A).runState
      (ProbOracleComp.logOracle (Signer.ofSign S.sign skS))).run
        (log.map (fun e ↦ (H d (encodeTranscript e.1), e.2)))) =
    (ProbComp.eval ((A.runState (ProbOracleComp.logOracle
      ((Signer.ofSign (fun sk tr ↦ S.sign sk (H d (encodeTranscript tr)))).restrict
        (transcriptHasClientExts origExts) skS))).run log)).map
      (fun r ↦ (r.1, r.2.map (fun e ↦ (H d (encodeTranscript e.1), e.2)))) := by
  induction A using ProbOracleComp.induction generalizing log with
  | pure a =>
      simp
  | sample_bind n cont ih =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind]
      dsimp only [StateT.lift, StateT.run]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun i _ ↦ ?_
      exact ih i log
  | query_bind tr cont ih =>
      by_cases hadm : transcriptHasClientExts origExts tr = true
      · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, hadm, ↓reduceIte,
          ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
          ProbOracleComp.logOracle_run, Signer.ofSign_apply, Signer.restrict_apply,
          ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun sig _ ↦ ?_
        simpa [List.map_append] using ih sig (log ++ [(tr, sig)])
      · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, hadm,
          Bool.false_eq_true, ↓reduceIte, pure_bind, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_query, StateT.run_bind, ProbOracleComp.logOracle_run,
          Signer.restrict_apply]
        exact ih default log

/-- Active `did_methods` tampering experiment (`main.tex:219`) with a keyed transcript hash
`H d ∘ encodeTranscript`: the honest server signs only transcripts whose `ClientHello` carries
`origExts`, while the adversary attempts to produce a valid server `CertificateVerify` signature on
a transcript whose `ClientHello` carries modified extensions `tamperedExts ≠ origExts`. -/
def tamperDidMethodsExperiment {Id Claim Nonce Key : Type} {PK SK M Sig Param : Type}
    {p : ℕ} [Inhabited Sig]
    (S : Signature.Scheme PK SK M Sig)
    (H : Param → List Bool → M)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (origExts tamperedExts : ClientExtensions) (d : Param)
    (A : PK → ProbOracleComp (fun _ : List (HandshakeMsg Id Claim PK Sig Key Nonce p) => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    Experiment := do
  let (pkS, skS) ← S.keyGen
  let ((tr', sig'), _log) ← (A pkS).runLogWith
    ((Signer.ofSign (fun sk tr ↦ S.sign sk (H d (encodeTranscript tr)))).restrict
      (transcriptHasClientExts origExts) skS)
  return transcriptHasClientExts tamperedExts tr' &&
    S.verify pkS (H d (encodeTranscript tr')) sig'

/-- Explicit EUF-CMA forger extracted from a `did_methods` tampering adversary `A`. -/
def tamperDidMethodsForger {Id Claim Nonce Key : Type} {PK M Sig Param : Type} {p : ℕ}
    [Inhabited Sig]
    (H : Param → List Bool → M)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (origExts : ClientExtensions) (d : Param)
    (A : PK → ProbOracleComp (fun _ : List (HandshakeMsg Id Claim PK Sig Key Nonce p) => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    Signature.Forger PK M Sig := fun pkS ↦
  (fun out ↦ (H d (encodeTranscript out.1), out.2)) <$>
    forwardOrigTranscripts H encodeTranscript origExts d (A pkS)

/-- Extract a colliding serialized-transcript pair from a tampering run when the target digest
collides with a previously signed `origExts` transcript. -/
def tamperCollisionOf {Id Claim Nonce Key : Type} {PK M Sig Param : Type} {p : ℕ}
    [DecidableEq M]
    (H : Param → List Bool → M)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (d : Param)
    (out : (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig) ×
      List (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    List Bool × List Bool :=
  match out.2.find? (fun entry ↦
      H d (encodeTranscript entry.1) == H d (encodeTranscript out.1.1)) with
  | some entry => (encodeTranscript entry.1, encodeTranscript out.1.1)
  | none => ([], [])

/-- Explicit collision-finder reduction extracted from a `did_methods` tampering adversary `A`. -/
def tamperCollisionFinder {Id Claim Nonce Key : Type} {PK SK M Sig Param : Type} {p : ℕ}
    [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig)
    (H : Param → List Bool → M)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (origExts : ClientExtensions)
    (A : PK → ProbOracleComp (fun _ : List (HandshakeMsg Id Claim PK Sig Key Nonce p) => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    CollisionFinderFor Param := fun _ d ↦ do
  let (pkS, skS) ← S.keyGen
  let out ← (A pkS).runLogWith
    ((Signer.ofSign (fun sk tr ↦ S.sign sk (H d (encodeTranscript tr)))).restrict
      (transcriptHasClientExts origExts) skS)
  return tamperCollisionOf H encodeTranscript d out

/-- **Integrity and authentication of `did_methods` in `ClientHello` via EUF-CMA + CRHF**
(`main.tex:219`): assuming only injective wire serialization `encodeTranscript` (no idealized
injective hash), any adversary tampering with `ClientHello` extensions (`tamperedExts ≠ origExts`)
either breaks EUF-CMA of `S` or finds a hash collision in `H d`. -/
theorem didMethods_tampering_le_eufCma {Id Claim Nonce Key : Type}
    {PK SK M Sig Param : Type} {p : ℕ} [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig)
    (H : Param → List Bool → M)
    (valid : ℕ → Param → List Bool → Bool)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (hEncInj : Function.Injective encodeTranscript)
    (origExts tamperedExts : ClientExtensions) (hne : tamperedExts ≠ origExts)
    (n : ℕ) (d : Param)
    (hValid : ∀ tr, valid n d (encodeTranscript tr) = true)
    (A : PK → ProbOracleComp (fun _ : List (HandshakeMsg Id Claim PK Sig Key Nonce p) => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    Experiment.succProbability (tamperDidMethodsExperiment S H encodeTranscript origExts
      tamperedExts d A) ≤
    Experiment.succProbability (S.eufCmaExperiment
      (tamperDidMethodsForger H encodeTranscript origExts d A)) +
    Experiment.succProbability (collisionExperiment (Digest := fun _ ↦ M) H valid
      (tamperCollisionFinder S H encodeTranscript origExts A) n d) := by
  let joint : PMF ((PK × SK) ×
      ((List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig) ×
        List (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig))) :=
    (ProbComp.eval S.keyGen).bind fun keys ↦
      (ProbComp.eval ((A keys.1).runLogWith
        ((Signer.ofSign (fun sk tr ↦ S.sign sk (H d (encodeTranscript tr)))).restrict
          (transcriptHasClientExts origExts) keys.2))).map fun out ↦ (keys, out)
  have htamp :
      ProbComp.eval (tamperDidMethodsExperiment S H encodeTranscript origExts tamperedExts d A) =
        joint.bind fun z ↦
          PMF.pure (transcriptHasClientExts tamperedExts z.2.1.1 &&
            S.verify z.1.1 (H d (encodeTranscript z.2.1.1)) z.2.1.2) := by
    simp [tamperDidMethodsExperiment, joint, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_bind, PMF.map, Function.comp_def]
  have heuf :
      ProbComp.eval (S.eufCmaExperiment
          (tamperDidMethodsForger H encodeTranscript origExts d A)) =
        joint.bind fun z ↦
          PMF.pure (S.verify z.1.1 (H d (encodeTranscript z.2.1.1)) z.2.1.2 &&
            freshMessage (H d (encodeTranscript z.2.1.1)) z.2.1.2
              (z.2.2.map fun e ↦ (H d (encodeTranscript e.1), e.2))) := by
    simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, tamperDidMethodsForger,
      forwardOrigTranscripts, ProbOracleComp.runLogWith_map, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, joint, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun keys _ ↦ ?_
    simp only [ProbOracleComp.runLogWith]
    have hsim := eval_runState_forwardOrigTranscripts S keys.2 H encodeTranscript origExts d
      (A keys.1) []
    simp only [List.map_nil] at hsim
    rw [PMF.bind_map, hsim]
    simp [PMF.bind_map, Function.comp_def]
  have hcol :
      ProbComp.eval (collisionExperiment (Digest := fun _ ↦ M) H valid
          (tamperCollisionFinder S H encodeTranscript origExts A) n d) =
        joint.bind fun z ↦
          PMF.pure (isCollisionFor (Digest := fun _ ↦ M) H valid n d
            (tamperCollisionOf H encodeTranscript d z.2).1
            (tamperCollisionOf H encodeTranscript d z.2).2) := by
    simp [collisionExperiment, tamperCollisionFinder, joint, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_bind, PMF.map, Function.comp_def]
  change Game.succProbability (ProbComp.eval _) ≤
    Game.succProbability (ProbComp.eval _) + Game.succProbability (ProbComp.eval _)
  rw [htamp, heuf, hcol]
  refine Game.succProbability_bind_pure_le_add joint ?_
  rintro ⟨⟨pkS, skS⟩, ⟨⟨tr', sig'⟩, log⟩⟩ hz hwin
  simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
  obtain ⟨keys', _, ⟨out', hout', hEq⟩⟩ := hz
  obtain ⟨hkeysEq, houtEq⟩ := Prod.ext_iff.mp hEq
  dsimp only at hkeysEq houtEq
  subst hkeysEq houtEq
  have hout : ((tr', sig'), log) ∈ (ProbComp.eval ((A pkS).runLogWith
      ((Signer.ofSign (fun sk tr ↦ S.sign sk (H d (encodeTranscript tr)))).restrict
        (transcriptHasClientExts origExts) skS))).support := hout'
  simp only [Bool.and_eq_true] at hwin
  obtain ⟨htampTr, hsig⟩ := hwin
  have hlogOrig : ∀ entry ∈ log, transcriptHasClientExts origExts entry.1 = true := by
    refine ProbOracleComp.forall_mem_runLogWith
      (P := fun entry ↦ transcriptHasClientExts origExts entry.1 = true) ?_ (A pkS) hout
    intro _ tr _ hopt _ _
    simp only [Signer.restrict_apply, Signer.ofSign_apply] at hopt
    split_ifs at hopt with hq
    exact hq
  cases hfind :
      log.find? (fun entry ↦ H d (encodeTranscript entry.1) == H d (encodeTranscript tr')) with
  | none =>
      left
      simp only [Bool.and_eq_true, hsig, true_and, freshMessage, decide_eq_true_eq]
      intro hmem
      obtain ⟨⟨m0, σ0⟩, hmemMap, hmEq⟩ := List.mem_map.mp hmem
      obtain ⟨entry, hmemLog, hentryEq⟩ := List.mem_map.mp hmemMap
      have hm0 : H d (encodeTranscript entry.1) = m0 := congrArg Prod.fst hentryEq
      have hbeq : (H d (encodeTranscript entry.1) == H d (encodeTranscript tr')) = true :=
        beq_iff_eq.mpr (hm0.trans hmEq)
      exact absurd hbeq (by simpa using List.find?_eq_none.mp hfind entry hmemLog)
  | some entry =>
      right
      have hmemLog : entry ∈ log := List.mem_of_find?_eq_some hfind
      have horig : transcriptHasClientExts origExts entry.1 = true := hlogOrig entry hmemLog
      have hbeq : (H d (encodeTranscript entry.1) == H d (encodeTranscript tr')) = true :=
        List.find?_some (p := fun (e : List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig) ↦
          H d (encodeTranscript e.1) == H d (encodeTranscript tr')) hfind
      have hcollHash : H d (encodeTranscript entry.1) = H d (encodeTranscript tr') :=
        beq_iff_eq.mp hbeq
      have hneTr : entry.1 ≠ tr' := by
        intro heq
        rw [heq] at horig
        cases tr' with
        | nil => simp [transcriptHasClientExts] at htampTr
        | cons hd tl =>
            cases hd with
            | clientHello _ _ e =>
                simp only [transcriptHasClientExts, beq_iff_eq] at htampTr horig
                exact hne (htampTr.symm.trans horig)
            | _ => simp [transcriptHasClientExts] at htampTr
      have hneEnc : encodeTranscript entry.1 ≠ encodeTranscript tr' :=
        fun h ↦ hneTr (hEncInj h)
      simp only [tamperCollisionOf, hfind]
      exact (isCollisionFor_eq_true_iff (Digest := fun _ ↦ M)).mpr
        ⟨hValid entry.1, hValid tr', hneEnc, hcollHash⟩

/-- **Setup-averaged `did_methods` tampering bound (`collisionGameFor`)** (`main.tex:219`):
integrating over a public hash parameter `d ← setup` yields the `collisionGameFor` security
reduction against `S.eufCmaExperiment` plus keyed CRHF collision resistance. -/
theorem didMethods_tampering_withSetup_le_eufCma_add_collision {Id Claim Nonce Key : Type}
    {PK SK M Sig Param : Type} {p : ℕ} [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig)
    (H : Param → List Bool → M)
    (valid : ℕ → Param → List Bool → Bool) (setup : PMF Param)
    (encodeTranscript : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → List Bool)
    (hEncInj : Function.Injective encodeTranscript)
    (origExts tamperedExts : ClientExtensions) (hne : tamperedExts ≠ origExts)
    (n : ℕ) (hValid : ∀ d ∈ setup.support, ∀ tr, valid n d (encodeTranscript tr) = true)
    (A : Param → PK →
      ProbOracleComp (fun _ : List (HandshakeMsg Id Claim PK Sig Key Nonce p) => Sig)
        (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    Game.succProbability (Game.withSetup setup (fun d ↦
      tamperDidMethodsExperiment S H encodeTranscript origExts tamperedExts d (A d))) ≤
    Game.succProbability (Game.withSetup setup (fun d ↦
      S.eufCmaExperiment (tamperDidMethodsForger H encodeTranscript origExts d (A d)))) +
    Game.succProbability (collisionGameFor (Digest := fun _ ↦ M) (fun _ ↦ setup) H valid
      (fun n d ↦ tamperCollisionFinder S H encodeTranscript origExts (A d) n d) n) := by
  have h1 :
      Game.succProbability (Game.withSetup setup (fun d ↦
        tamperDidMethodsExperiment S H encodeTranscript origExts tamperedExts d (A d))) =
      ((setup.bind fun d ↦
        ProbComp.eval (tamperDidMethodsExperiment S H encodeTranscript origExts tamperedExts d
          (A d))) true).toNNReal := rfl
  have h2 :
      Game.succProbability (Game.withSetup setup (fun d ↦
        S.eufCmaExperiment (tamperDidMethodsForger H encodeTranscript origExts d (A d)))) =
      ((setup.bind fun d ↦
        ProbComp.eval (S.eufCmaExperiment
          (tamperDidMethodsForger H encodeTranscript origExts d (A d)))) true).toNNReal := rfl
  have h3 :
      Game.succProbability (collisionGameFor (Digest := fun _ ↦ M) (fun _ ↦ setup) H valid
        (fun n d ↦ tamperCollisionFinder S H encodeTranscript origExts (A d) n d) n) =
      ((setup.bind fun d ↦
        ProbComp.eval (collisionExperiment (Digest := fun _ ↦ M) H valid
          (fun n d ↦ tamperCollisionFinder S H encodeTranscript origExts (A d) n d) n d))
        true).toNNReal := rfl
  rw [h1, h2, h3]
  have hpt : ∀ d ∈ setup.support,
      (ProbComp.eval (tamperDidMethodsExperiment S H encodeTranscript origExts tamperedExts d
        (A d))) true ≤
      (ProbComp.eval (S.eufCmaExperiment
        (tamperDidMethodsForger H encodeTranscript origExts d (A d)))) true +
      (ProbComp.eval (collisionExperiment (Digest := fun _ ↦ M) H valid
        (fun n d ↦ tamperCollisionFinder S H encodeTranscript origExts (A d) n d) n d)) true := by
    intro d hd
    have hle := didMethods_tampering_le_eufCma S H valid encodeTranscript hEncInj
      origExts tamperedExts hne n d (hValid d hd) (A d)
    have hle' :
        ((ProbComp.eval (tamperDidMethodsExperiment S H encodeTranscript origExts tamperedExts d
          (A d))) true).toNNReal ≤
        ((ProbComp.eval (S.eufCmaExperiment
          (tamperDidMethodsForger H encodeTranscript origExts d (A d)))) true).toNNReal +
        ((ProbComp.eval (collisionExperiment (Digest := fun _ ↦ M) H valid
          (fun n d ↦ tamperCollisionFinder S H encodeTranscript origExts (A d) n d) n d))
          true).toNNReal := hle
    have hcoe := ENNReal.coe_le_coe.mpr hle'
    simpa [ENNReal.coe_toNNReal, PMF.apply_ne_top] using hcoe
  have hsum :
      (setup.bind fun d ↦ ProbComp.eval (tamperDidMethodsExperiment S H encodeTranscript origExts
        tamperedExts d (A d))) true ≤
      (setup.bind fun d ↦ ProbComp.eval (S.eufCmaExperiment
        (tamperDidMethodsForger H encodeTranscript origExts d (A d)))) true +
      (setup.bind fun d ↦ ProbComp.eval (collisionExperiment (Digest := fun _ ↦ M) H valid
        (fun n d ↦ tamperCollisionFinder S H encodeTranscript origExts (A d) n d) n d)) true := by
    simp only [PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun d ↦ ?_
    by_cases hd : d ∈ setup.support
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt d hd) zero_le
    · have hz : setup d = 0 := not_not.mp ((PMF.mem_support_iff setup d).not.mp hd)
      simp [hz]
  have hto := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
    PMF.apply_ne_top _ _⟩) hsum
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
  exact hto

/-! ### Part 4: Privacy and Confidentiality over `tlsHandshakeLTS` (`main.tex:219, 229-234`) -/

/-- Network wire packet observed by a passive eavesdropper on a `tlsHandshakeLTS` execution
(`RFC-8446`, `main.tex:219, 231-233`): `ClientHello`, `ServerHello`, and alerts are in the clear,
whereas every post-`ServerHello` message (`EncryptedExtensions`, `CertificateRequest`,
`Certificate`, `CertificateVerify`, `Finished`) is transmitted as an encrypted record. -/
inductive WirePacket (Nonce : Type) (p : ℕ) where
  /-- Clear-text `ClientHello` packet (`main.tex:231`). -/
  | clearClientHello (clientRandom : Nonce) (clientDHShare : ZMod p) (exts : ClientExtensions)
  /-- Clear-text `ServerHello` packet (`RFC-8446`). -/
  | clearServerHello (serverRandom : Nonce) (serverDHShare : ZMod p)
  /-- Clear-text TLS alert (`RFC-8446`). -/
  | clearAbort (sender : Role) (reason : AbortReason)
  /-- AEAD-encrypted post-`ServerHello` handshake record (`main.tex:219, 233`). -/
  | encryptedRecord (ciphertext : List Bool)
deriving DecidableEq, Repr

/-- Project a single `HandshakeMsg` to its wire packet under encryption routine `enc` and message
serialization `encodeMsg` (`RFC-8446`). -/
def wireObserveMsg {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (enc : List Bool → ProbComp (List Bool))
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool) :
    HandshakeMsg Id Claim PK Sig Key Nonce p → ProbComp (WirePacket Nonce p)
  | .clientHello rC shC exts => pure (.clearClientHello rC shC exts)
  | .serverHello rS shS => pure (.clearServerHello rS shS)
  | .abort sender reason => pure (.clearAbort sender reason)
  | msg => WirePacket.encryptedRecord <$> enc (encodeMsg msg)

/-- Project an entire `tlsHandshakeLTS` trace to the wire-packet sequence observed by a passive
external network eavesdropper (`main.tex:219, 231-233`). -/
def wireObserveTrace {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (enc : List Bool → ProbComp (List Bool))
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool) :
    List (HandshakeMsg Id Claim PK Sig Key Nonce p) → ProbComp (List (WirePacket Nonce p))
  | [] => pure []
  | msg :: rest => do
      let pkt ← wireObserveMsg enc encodeMsg msg
      let pkts ← wireObserveTrace enc encodeMsg rest
      return pkt :: pkts

/-- Extract the clear-text `ClientHello` parameters (`clientRandom`, `clientDHShare`, `exts`)
from a `tlsHandshakeLTS` trace (`main.tex:231`). -/
def clientHelloPrefixView {Id Claim PK Sig Key Nonce : Type} {p : ℕ} :
    List (HandshakeMsg Id Claim PK Sig Key Nonce p) → Option (Nonce × ZMod p × ClientExtensions)
  | .clientHello rC shC exts :: _ => some (rC, shC, exts)
  | _ => none

/-- A `tlsHandshakeLTS` session sampler that samples `ClientHello` parameters `(rC, a)` from
`clientRandomDist` and `clientExpDist`, executes `HandshakeTr.clientHello`, and completes the
remaining trace via `completeTail`. -/
def sampleLTSClientHelloTrace {Id Claim Nonce Key : Type} {PK SK M Sig : Type} {p : ℕ}
    (suite : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    (clientRandomDist : ProbComp Nonce) (clientExpDist : ProbComp ℕ)
    (cExts : ClientExtensions)
    (completeTail : Nonce → ℕ → ProbComp (List (HandshakeMsg Id Claim PK Sig Key Nonce p))) :
    ProbComp (List (HandshakeMsg Id Claim PK Sig Key Nonce p)) := do
  let rC ← clientRandomDist
  let a ← clientExpDist
  let tail ← completeTail rC a
  return .clientHello rC (computePublicMessage p suite.dhGenerator a) cExts :: tail

/-- **Clear-text `did_methods` reveals no server identity beyond client parameters**
(`main.tex:231`): for any two `tlsHandshakeLTS` sessions sharing the client's random/DH
distributions, group generator, and `ClientExtensions`, the passive `ClientHello` wire view
has identical distribution and distinguishing advantage `0` for every distinguisher `D`,
regardless of the server identities, capabilities, or ledger completions. -/
theorem cleartext_didMethods_observer_advantage_zero
    {Id Claim Nonce Key : Type} {PK SK M Sig : Type} {p : ℕ}
    (suite₁ suite₂ : HandshakeSuite Id Claim Nonce Key PK SK M Sig p)
    (hgen : suite₁.dhGenerator = suite₂.dhGenerator)
    (clientRandomDist : ProbComp Nonce) (clientExpDist : ProbComp ℕ)
    (cExts : ClientExtensions)
    (tail₁ tail₂ : Nonce → ℕ → ProbComp (List (HandshakeMsg Id Claim PK Sig Key Nonce p)))
    (D : Option (Nonce × ZMod p × ClientExtensions) → Experiment) :
    distAdvantage
      (clientHelloPrefixView <$>
        sampleLTSClientHelloTrace suite₁ clientRandomDist clientExpDist cExts tail₁)
      (clientHelloPrefixView <$>
        sampleLTSClientHelloTrace suite₂ clientRandomDist clientExpDist cExts tail₂) D = 0 := by
  cases cExts
  apply distAdvantage_eq_zero_of_eval_eq _ D
  unfold sampleLTSClientHelloTrace
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, hgen]
  refine PMF.bind_congr_on_support _ _ _ fun rC _ ↦ ?_
  refine PMF.bind_congr_on_support _ _ _ fun a _ ↦ ?_
  simp [clientHelloPrefixView, PMF.bind_const]

/-- Public DLT node's resolution view extracted directly from a reachable VC-authenticated
`tlsHandshakeLTS` `SessionState` (`main.tex:209, 233`). -/
def dltResolutionOfState {ClientId Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (client : ClientId) (s : SessionState Id Claim PK Sig Key Nonce p) :
    Option (ClientId × DID Id × DID Id) :=
  match s.serverCred with
  | some (.vc vc) => some (client, vc.claims.issuer, vc.claims.subject)
  | _ => none

/-- **Public DLT node distinguishes distinct `tlsHandshakeLTS` servers with TVD `1`**
(`main.tex:233`): for any two reachable VC-authenticated `SessionState`s whose presented server VCs
belong to distinct server DIDs (`vc₁.claims.subject ≠ vc₂.claims.subject`), the public DLT
resolution views have disjoint support and total variation distance `1`. -/
theorem public_dlt_distinguishes_servers_tvd_one
    {ClientId Id Claim PK Sig Key Nonce : Type} {p : ℕ} [Fintype ClientId] [Fintype Id]
    (client₁ client₂ : ClientId)
    {s₁ s₂ : SessionState Id Claim PK Sig Key Nonce p}
    {vc₁ vc₂ : VerifiableCredential Id Claim Sig}
    (hcred₁ : s₁.serverCred = some (.vc vc₁))
    (hcred₂ : s₂.serverCred = some (.vc vc₂))
    (hne : vc₁.claims.subject ≠ vc₂.claims.subject) :
    dist (ProbComp.eval (pure (dltResolutionOfState client₁ s₁)))
      (ProbComp.eval (pure (dltResolutionOfState client₂ s₂))) = 1 := by
  apply PMF.dist_eq_one_of_disjoint_support
  rw [Set.disjoint_left]
  intro v hv1 hv2
  simp only [dltResolutionOfState, hcred₁, hcred₂, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hv1 hv2
  rw [hv1] at hv2
  exact hne (Option.some.inj hv2 |> congrArg (fun x ↦ x.2.2))

/-- **Explicit public-DLT distinguisher achieves advantage `1` on `tlsHandshakeLTS` sessions**
(`main.tex:233`). -/
theorem public_dlt_distinguishes_servers_advantage_one
    {ClientId Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (client₁ client₂ : ClientId)
    {s₁ s₂ : SessionState Id Claim PK Sig Key Nonce p}
    {vc₁ vc₂ : VerifiableCredential Id Claim Sig}
    (hcred₁ : s₁.serverCred = some (.vc vc₁))
    (hcred₂ : s₂.serverCred = some (.vc vc₂))
    (hne : vc₁.claims.subject ≠ vc₂.claims.subject) :
    ∃ D : Option (ClientId × DID Id × DID Id) → Experiment,
      distAdvantage (pure (dltResolutionOfState client₁ s₁))
        (pure (dltResolutionOfState client₂ s₂)) D = 1 := by
  classical
  refine ⟨fun v ↦ pure (decide (v.map (fun x ↦ x.2.2) = some vc₁.claims.subject)), ?_⟩
  simp [distAdvantage, Experiment.advantage, Game.succProbability, dltResolutionOfState,
    hcred₁, hcred₂, ProbComp.eval_pure, hne.symm]

/-- Alignment of two `tlsHandshakeLTS` traces whose clear-text packets agree identically and whose
encrypted post-`ServerHello` records satisfy the cipher challenge admissibility predicate `valid n`
(`SymmetricINDCPAOn`, `main.tex:219, 233`). -/
inductive TracesPubliclyAligned {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (valid : ℕ → List Bool → List Bool → Bool) (n : ℕ)
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool) :
    List (HandshakeMsg Id Claim PK Sig Key Nonce p) →
    List (HandshakeMsg Id Claim PK Sig Key Nonce p) → Prop
  | nil : TracesPubliclyAligned valid n encodeMsg [] []
  | cons_clear {m : HandshakeMsg Id Claim PK Sig Key Nonce p}
      (hclear : m.isClearText = true) {tl₁ tl₂} :
      TracesPubliclyAligned valid n encodeMsg tl₁ tl₂ →
      TracesPubliclyAligned valid n encodeMsg (m :: tl₁) (m :: tl₂)
  | cons_enc {m₁ m₂ : HandshakeMsg Id Claim PK Sig Key Nonce p}
      (henc₁ : m₁.isClearText = false) (henc₂ : m₂.isClearText = false)
      (hval : valid n (encodeMsg m₁) (encodeMsg m₂) = true) {tl₁ tl₂} :
      TracesPubliclyAligned valid n encodeMsg tl₁ tl₂ →
      TracesPubliclyAligned valid n encodeMsg (m₁ :: tl₁) (m₂ :: tl₂)

/-- Build the wire-packet view of two aligned traces using the left-or-right symmetric CPA
encryption oracle (`symmetricCPAGameOn`). -/
def buildLoRWireTrace {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool) :
    List (HandshakeMsg Id Claim PK Sig Key Nonce p) →
    List (HandshakeMsg Id Claim PK Sig Key Nonce p) →
    WordOracleComp Unit (List (WirePacket Nonce p))
  | m₁ :: tl₁, m₂ :: tl₂ =>
      if m₁.isClearText then do
        let pkt := match m₁ with
          | .clientHello rC shC exts => WirePacket.clearClientHello rC shC exts
          | .serverHello rS shS => WirePacket.clearServerHello rS shS
          | .abort sender reason => WirePacket.clearAbort sender reason
          | _ => WirePacket.encryptedRecord []
        let rest ← buildLoRWireTrace encodeMsg tl₁ tl₂
        return pkt :: rest
      else do
        let ct ← ProbOracleComp.query
          ((), Turing.MultiTapeTM.frame (encodeMsg m₁) ++ encodeMsg m₂)
        let rest ← buildLoRWireTrace encodeMsg tl₁ tl₂
        return WirePacket.encryptedRecord ct :: rest
  | _, _ => pure []

/-- Explicit `OracleDistinguisher` for `symmetricCPAGameOn` extracted from an external wire-trace
distinguisher `D`. -/
def traceLoRDistinguisher {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool)
    (tr₁ tr₂ : List (HandshakeMsg Id Claim PK Sig Key Nonce p))
    (D : List (WirePacket Nonce p) → Experiment) : OracleDistinguisher := fun _ _ ↦ do
  let wireTr ← buildLoRWireTrace encodeMsg tr₁ tr₂
  ProbOracleComp.sample (D wireTr)

private theorem run_buildLoRWireTrace_eq {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    {valid : ℕ → List Bool → List Bool → Bool} {n : ℕ}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool}
    {tr₁ tr₂ : List (HandshakeMsg Id Claim PK Sig Key Nonce p)}
    (halign : TracesPubliclyAligned valid n encodeMsg tr₁ tr₂)
    (k : List Bool) (bit : Bool) :
    (buildLoRWireTrace encodeMsg tr₁ tr₂).run (symmetricCPAReplyOn valid encrypt n k bit) =
      wireObserveTrace (encrypt n k) encodeMsg (if bit then tr₂ else tr₁) := by
  induction halign with
  | nil =>
      simp [buildLoRWireTrace, wireObserveTrace]
  | @cons_clear m hclear tl₁ tl₂ _ ih =>
      cases m with
      | clientHello rC shC exts =>
          cases bit <;> simp [buildLoRWireTrace, wireObserveTrace, wireObserveMsg, ih]
      | serverHello rS shS =>
          cases bit <;> simp [buildLoRWireTrace, wireObserveTrace, wireObserveMsg, ih]
      | abort sender reason =>
          cases bit <;> simp [buildLoRWireTrace, wireObserveTrace, wireObserveMsg, ih]
      | encryptedExtensions _ | certificateRequest | certificate _ _
      | certificateVerify _ _ | finished _ _ =>
          simp at hclear
  | @cons_enc m₁ m₂ henc₁ henc₂ hval tl₁ tl₂ _ ih =>
      have hrep :
          symmetricCPAReplyOn valid encrypt n k bit
              ((), Turing.MultiTapeTM.frame (encodeMsg m₁) ++ encodeMsg m₂) =
            encrypt n k (if bit then encodeMsg m₂ else encodeMsg m₁) := by
        simp [symmetricCPAReplyOn, hval]
      have hobs₁ : wireObserveMsg (encrypt n k) encodeMsg m₁ =
          WirePacket.encryptedRecord <$> encrypt n k (encodeMsg m₁) := by
        cases m₁ <;> simp_all [wireObserveMsg]
      have hobs₂ : wireObserveMsg (encrypt n k) encodeMsg m₂ =
          WirePacket.encryptedRecord <$> encrypt n k (encodeMsg m₂) := by
        cases m₂ <;> simp_all [wireObserveMsg]
      cases bit <;>
        simp [buildLoRWireTrace, henc₁, hrep, ih, wireObserveTrace, hobs₁, hobs₂]

/-- **Post-`ServerHello` record & server `did_methods` confidentiality from `SymmetricCPA`**
(`main.tex:219, 233`): for any two publicly aligned `tlsHandshakeLTS` traces `tr₁, tr₂` (differing
in `EncryptedExtensions.sharedDidMethods`, `CertificateRequest`, or `serverCred`/`serverVC`),
every external observer's advantage on the encrypted wire traces under `key ← keyGen n` equals the
exact `symmetricCPAGameOn` advantage of `traceLoRDistinguisher`. -/
theorem wireObserveTrace_advantage_eq_symmetricCPA
    {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (valid : ℕ → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool)
    {n : ℕ} {tr₁ tr₂ : List (HandshakeMsg Id Claim PK Sig Key Nonce p)}
    (halign : TracesPubliclyAligned valid n encodeMsg tr₁ tr₂)
    (D : List (WirePacket Nonce p) → Experiment) :
    Experiment.advantage
        (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w)
        (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w) =
      Game.advantage
        (ProbComp.eval (symmetricCPAGameOn valid keyGen encrypt
          (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) false n))
        (ProbComp.eval (symmetricCPAGameOn valid keyGen encrypt
          (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) true n)) := by
  have hfalse :
      symmetricCPAGameOn valid keyGen encrypt (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) false n =
        (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w) := by
    simp [symmetricCPAGameOn, traceLoRDistinguisher, run_buildLoRWireTrace_eq halign]
  have htrue :
      symmetricCPAGameOn valid keyGen encrypt (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) true n =
        (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w) := by
    simp [symmetricCPAGameOn, traceLoRDistinguisher, run_buildLoRWireTrace_eq halign]
  rw [hfalse, htrue]

/-- **Internal-DLT confidentiality and server `did_methods` hiding for real-key `tlsHandshakeLTS`
sessions** (`main.tex:219, 233`): when DLT nodes are deployed internally (so the external observer
sees only the TLS wire trace `wireObserveTrace`) and the two sessions produce publicly aligned
traces `tr₁, tr₂` under derived session-key distributions `realKey₁, realKey₂`, any external
observer's distinguishing advantage is bounded by the key-indistinguishability terms (`realKeyᵢ`
vs. `keyGen n`) plus the `symmetricCPAGameOn` IND-CPA advantage. -/
theorem internal_dlt_server_confidentiality_le
    {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (valid : ℕ → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool)
    {n : ℕ} {tr₁ tr₂ : List (HandshakeMsg Id Claim PK Sig Key Nonce p)}
    (halign : TracesPubliclyAligned valid n encodeMsg tr₁ tr₂)
    (realKey₁ realKey₂ : ProbComp (List Bool))
    (D : List (WirePacket Nonce p) → Experiment) :
    Experiment.advantage
        (do let k ← realKey₁; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w)
        (do let k ← realKey₂; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w) ≤
      Experiment.advantage
        (do let k ← realKey₁; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w)
        (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w) +
      Game.advantage
        (ProbComp.eval (symmetricCPAGameOn valid keyGen encrypt
          (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) false n))
        (ProbComp.eval (symmetricCPAGameOn valid keyGen encrypt
          (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) true n)) +
      Experiment.advantage
        (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w)
        (do let k ← realKey₂; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w) := by
  let gR₁ := ProbComp.eval (do
    let k ← realKey₁; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w)
  let gI₁ := ProbComp.eval (do
    let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w)
  let gI₂ := ProbComp.eval (do
    let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w)
  let gR₂ := ProbComp.eval (do
    let k ← realKey₂; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w)
  have htri₁ : Game.advantage gR₁ gR₂ ≤ Game.advantage gR₁ gI₁ + Game.advantage gI₁ gR₂ :=
    Game.advantage_triangle gR₁ gI₁ gR₂
  have htri₂ : Game.advantage gI₁ gR₂ ≤ Game.advantage gI₁ gI₂ + Game.advantage gI₂ gR₂ :=
    Game.advantage_triangle gI₁ gI₂ gR₂
  have hcpa := wireObserveTrace_advantage_eq_symmetricCPA valid keyGen encrypt encodeMsg halign D
  change Game.advantage gR₁ gR₂ ≤ Game.advantage gR₁ gI₁ + _ + Game.advantage gI₂ gR₂
  rw [← hcpa]
  calc
    Game.advantage gR₁ gR₂ ≤ Game.advantage gR₁ gI₁ + Game.advantage gI₁ gR₂ := htri₁
    _ ≤ Game.advantage gR₁ gI₁ + (Game.advantage gI₁ gI₂ + Game.advantage gI₂ gR₂) :=
      add_le_add le_rfl htri₂
    _ = Game.advantage gR₁ gI₁ + Game.advantage gI₁ gI₂ + Game.advantage gI₂ gR₂ :=
      (add_assoc _ _ _).symm

/-- **Zero-advantage specialization under ideal uniform encryption** (`main.tex:219, 233`): when
both sessions use ideal keys `keyGen n` and `encrypt` yields length-only ciphertext distributions on
`valid`-admissible pairs, the external observer's advantage on `wireObserveTrace` is `0`. -/
theorem internal_dlt_external_observer_advantage_zero
    {Id Claim PK Sig Key Nonce : Type} {p : ℕ}
    (valid : ℕ → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (encodeMsg : HandshakeMsg Id Claim PK Sig Key Nonce p → List Bool)
    {n : ℕ} {tr₁ tr₂ : List (HandshakeMsg Id Claim PK Sig Key Nonce p)}
    (halign : TracesPubliclyAligned valid n encodeMsg tr₁ tr₂)
    (hcpa0 : ∀ D : List (WirePacket Nonce p) → Experiment,
      Game.advantage
        (ProbComp.eval (symmetricCPAGameOn valid keyGen encrypt
          (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) false n))
        (ProbComp.eval (symmetricCPAGameOn valid keyGen encrypt
          (traceLoRDistinguisher encodeMsg tr₁ tr₂ D) true n)) = 0)
    (D : List (WirePacket Nonce p) → Experiment) :
    Experiment.advantage
      (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₁; D w)
      (do let k ← keyGen n; let w ← wireObserveTrace (encrypt n k) encodeMsg tr₂; D w) = 0 := by
  rw [wireObserveTrace_advantage_eq_symmetricCPA valid keyGen encrypt encodeMsg halign D]
  exact hcpa0 D

end Papers.arxiv_2407_12536
