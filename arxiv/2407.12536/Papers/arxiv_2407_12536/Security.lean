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
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2407_12536.HandshakeLTS
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind

/-!
# Cryptographic Security, Active MiTM Attack, and Privacy Analysis

Formalization of Section 4 (`sec:security`, `main.tex:214-234`) of Perugini and Vesco,
*An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type* (`arXiv:2407.12536`), built on
`Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.Experiment`, `Cslib.Crypto.distAdvantage`, and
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
  `ClientHello` transcripts (`main.tex:219`).
* `Papers.arxiv_2407_12536.PrivacyScenario` and its three observer projections
  (`clientHelloNetworkView`, `publicDLTView`, `internalDLTExternalView`): Section 4.2 privacy
  model (`main.tex:229-234`).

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
* `Papers.arxiv_2407_12536.didMethods_tampering_le_eufCma`: tampering with `did_methods` in
  `ClientHello` under an injective transcript hash reduces directly to `S.eufCmaExperiment`
  (`main.tex:219`).
* `Papers.arxiv_2407_12536.cleartext_didMethods_observer_advantage_zero`,
  `Papers.arxiv_2407_12536.public_dlt_distinguishes_servers_tvd_one`,
  `Papers.arxiv_2407_12536.public_dlt_distinguishes_servers_advantage_one`, and
  `Papers.arxiv_2407_12536.internal_dlt_external_observer_advantage_zero`: privacy analysis for
  clear-text `ClientHello`, public DLT linkability, and internal DLT mitigation
  (`main.tex:229-234`).
-/

public section

namespace Papers.arxiv_2407_12536

open Cslib
open Cslib.Crypto
open Cslib.Probability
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
an arbitrary `DLTResolver` (either the authentic ledger `L.resolve` over IPSec/TLS or a MiTM
`spoofedResolver` over clear-text HTTP, `main.tex:203-209, 221`). -/
def verifyServerVCWithResolver {Id Claim : Type*} {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (peerDidMethods : DIDMethodList)
    (resolver : DLTResolver Id PK) (vc : VerifiableCredential Id Claim Sig)
    (transcriptDigest : M) (certVerifySig : Sig) : Bool :=
  if vcMethodCompatible vc peerDidMethods then
    match resolver vc.claims.issuer, resolver vc.claims.subject with
    | some pkI, some pkS =>
        verifyVCWithIssuerKey S encodeVC expectedContext now pkI vc &&
          S.verify pkS transcriptDigest certVerifySig
    | _, _ => false
  else
    false

/-- Characterization of `verifyServerVCWithResolver`. -/
theorem verifyServerVCWithResolver_eq_true_iff {Id Claim : Type*} {PK SK M Sig : Type}
    (S : Signature.Scheme PK SK M Sig) (encodeVC : VCClaims Id Claim → M)
    (expectedContext : String) (now : ℕ) (peerDidMethods : DIDMethodList)
    (resolver : DLTResolver Id PK) (vc : VerifiableCredential Id Claim Sig)
    (transcriptDigest : M) (certVerifySig : Sig) :
    verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods resolver vc
        transcriptDigest certVerifySig = true ↔
      vcMethodCompatible vc peerDidMethods = true ∧
        ∃ pkI pkS,
          resolver vc.claims.issuer = some pkI ∧
          resolver vc.claims.subject = some pkS ∧
          verifyVCWithIssuerKey S encodeVC expectedContext now pkI vc = true ∧
          S.verify pkS transcriptDigest certVerifySig = true := by
  unfold verifyServerVCWithResolver
  by_cases hcompat : vcMethodCompatible vc peerDidMethods = true
  · simp only [hcompat, ↓reduceIte, true_and]
    cases hi : resolver vc.claims.issuer with
    | none => simp
    | some pkI =>
        cases hs : resolver vc.claims.subject with
        | none => simp
        | some pkS => simp
  · simp [hcompat]

/-- Under an authentic ledger resolver `L.resolve`, `verifyServerVCWithResolver` agrees identically
with `verifyAuthCredential` (for `.vc`) paired with `S.verify` (`main.tex:209`). -/
theorem verifyServerVCWithResolver_authentic_iff {Id Claim : Type*} [DecidableEq Id]
    {PK SK M Sig : Type} [DecidableEq PK] (S : Signature.Scheme PK SK M Sig)
    (encodeVC : VCClaims Id Claim → M) (encodePK : PK → M)
    (expectedContext : String) (now : ℕ) (rootCA : PK) (trustedRPKs : List PK)
    (L : Ledger Id PK) (peerDidMethods : DIDMethodList)
    (vc : VerifiableCredential Id Claim Sig) (transcriptDigest : M) (certVerifySig : Sig) :
    verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods L.resolve vc
        transcriptDigest certVerifySig = true ↔
      ∃ pkS,
        verifyAuthCredential S encodeVC encodePK expectedContext now rootCA trustedRPKs L
          .vc (some peerDidMethods) (.vc vc) = some pkS ∧
        S.verify pkS transcriptDigest certVerifySig = true := by
  rw [verifyServerVCWithResolver_eq_true_iff]
  constructor
  · rintro ⟨hcompat, pkI, pkS, hI, hS, hvcI, hsig⟩
    refine ⟨pkS, ?_, hsig⟩
    rw [verifyAuthCredential_vc_eq_some_iff]
    refine ⟨rfl, peerDidMethods, rfl, hcompat, ?_, hS⟩
    rw [verifyVC_eq_true_iff]
    exact ⟨pkI, hI, hvcI⟩
  · rintro ⟨pkS, hauth, hsig⟩
    rw [verifyAuthCredential_vc_eq_some_iff] at hauth
    obtain ⟨_, dm, hdm, hcompat, hvc, hS⟩ := hauth
    simp only [Option.some.injEq] at hdm
    subst hdm
    rw [verifyVC_eq_true_iff] at hvc
    obtain ⟨pkI, hI, hvcI⟩ := hvc
    exact ⟨hcompat, pkI, pkS, hI, hS, hvcI, hsig⟩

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
  return verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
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
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
                  (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt))))) =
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
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
                  (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt))))) =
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
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
                  (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt)))) =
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
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
                  (spoofedResolver L serverDID forgedDoc) vc targetDigest σAtt))) =
              PMF.pure true := by
            intro kAtt hkAtt
            dsimp only
            have step5 : ∀ σAtt ∈ (ProbComp.eval (S.sign kAtt.2 targetDigest)).support,
                PMF.pure (verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
                  (spoofedResolver ((Ledger.empty.create issuerDID kI.1).create serverDID kS.1)
                    serverDID { id := serverDID, authKey := kAtt.1, active := true })
                  { claims := claims, issuerProof := σI } targetDigest σAtt) =
                PMF.pure true := by
              intro σAtt hσAtt
              have hsigAtt : S.verify kAtt.1 targetDigest σAtt = true := hS kAtt hkAtt _ σAtt hσAtt
              have hver :
                  verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
                    (spoofedResolver ((Ledger.empty.create issuerDID kI.1).create serverDID kS.1)
                      serverDID { id := serverDID, authKey := kAtt.1, active := true })
                    { claims := claims, issuerProof := σI } targetDigest σAtt = true := by
                rw [verifyServerVCWithResolver_eq_true_iff]
                refine ⟨?_, kI.1, kAtt.1, ?_, ?_, ?_, hsigAtt⟩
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
                  exact ⟨hctx, hvalid.1, hvalid.2, hsigI⟩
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
    (peerDidMethods : DIDMethodList) (issuerDID serverDID : DID Id) (issuerPK : PK)
    (A : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig × Tr × Sig)) :
    Experiment := do
  let (pkS, skS) ← S.keyGen
  let L := (Ledger.empty.create issuerDID issuerPK).create serverDID pkS
  let ((vc', tr', sig'), log) ← (A pkS).runLogWith (Signer.ofSign S.sign skS)
  return decide (vc'.claims.subject = serverDID) &&
    verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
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
    (peerDidMethods : DIDMethodList) (issuerDID serverDID : DID Id) (issuerPK : PK)
    (hne : issuerDID ≠ serverDID)
    (A : PK → ProbOracleComp (fun _ : M => Sig) (VerifiableCredential Id Claim Sig × Tr × Sig)) :
    Experiment.succProbability (authDLTImpersonationExperiment S encodeVC transcriptHash
      expectedContext now peerDidMethods issuerDID serverDID issuerPK A) ≤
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
        verifyServerVCWithResolver S encodeVC expectedContext now peerDidMethods
          ((Ledger.empty.create issuerDID issuerPK).create serverDID pkS).resolve vc'
          (transcriptHash tr') sig' &&
        freshMessage (transcriptHash tr') sig' log) with
  | false =>
      simp
  | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hsubj, hvis⟩, hfresh⟩ := hwin
      rw [verifyServerVCWithResolver_eq_true_iff] at hvis
      obtain ⟨_, _, pkResolved, _, hres, _, hsig⟩ := hvis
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
    verifyVC S encodeVC expectedContext now L vc' &&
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
        verifyVC S encodeVC expectedContext now (Ledger.empty.create issuerDID pkI) vc' &&
        freshMessage (encodeVC vc'.claims) vc'.issuerProof log) with
  | false =>
      simp
  | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨⟨hiss, hvc⟩, hfresh⟩ := hwin
      rw [verifyVC_eq_true_iff] at hvc
      obtain ⟨pkResolved, hres, hvcKey⟩ := hvc
      rw [hiss, hresI, Option.some.injEq] at hres
      subst hres
      rw [verifyVCWithIssuerKey_eq_true_iff] at hvcKey
      simp [hvcKey.2.2.2, hfresh]

/-! ### Part 3: `did_methods` Transcript Integrity & Downgrade Protection (`main.tex:219`) -/

/-- Predicate checking that a handshake transcript begins with a `ClientHello` carrying the
specified `ClientExtensions`. -/
def transcriptHasClientExts {Id Claim PK Sig Key Nonce : Type*} {p : ℕ}
    (exts : ClientExtensions) : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → Bool
  | .clientHello _ _ e :: _ => e == exts
  | _ => false

/-- Oracle wrapper forwarding only queries satisfying `adm` to the underlying oracle and returning
`default` locally for all inadmissible queries. -/
private def restrictQueries {Q R α : Type} [Inhabited R] (adm : Q → Bool)
    (A : ProbOracleComp (fun _ : Q => R) α) : ProbOracleComp (fun _ : Q => R) α :=
  OracleComp.substitute
    (fun s ↦ match s with
      | Sum.inl n => OracleComp.query (Sum.inl n)
      | Sum.inr q => if adm q then ProbOracleComp.query q else pure default) A

private theorem runLogWith_restrictQueries_eq {Q R α : Type} [Inhabited R]
    (adm : Q → Bool) (O : Q → ProbComp R) (A : ProbOracleComp (fun _ : Q => R) α) :
    (restrictQueries adm A).runLogWith (fun _ q ↦ some (O q)) =
      A.runLogWith (fun _ q ↦ if adm q then some (O q) else none) := by
  unfold ProbOracleComp.runLogWith ProbOracleComp.runState restrictQueries
  rw [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  congr 1
  congr 1
  funext s
  cases s with
  | inl n =>
      rfl
  | inr q =>
      by_cases hq : adm q = true
      · simp only [hq, ↓reduceIte, ProbOracleComp.query, OracleComp.interpret_query,
          OracleComp.sumHandler]
        funext log
        simp [ProbOracleComp.logOracle, hq]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
          OracleComp.sumHandler]
        funext log
        simp only [ProbOracleComp.logOracle, hq, Bool.false_eq_true, ↓reduceIte]
        rfl

/-- Active `did_methods` tampering experiment (`main.tex:219`): the honest server signs only
transcript digests passing `isOrigDigest` (corresponding to transcripts with `origExts` in
`ClientHello`), while the adversary attempts to produce a valid server `CertificateVerify`
signature on a transcript whose `ClientHello` carries modified extensions
`tamperedExts ≠ origExts` (e.g. a downgraded `did_methods` list). -/
def tamperDidMethodsExperiment {Id Claim Nonce Key : Type} {PK SK M Sig : Type} {p : ℕ}
    [Inhabited Sig]
    (S : Signature.Scheme PK SK M Sig)
    (transcriptHash : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → M)
    (isOrigDigest : M → Bool) (tamperedExts : ClientExtensions)
    (A : PK → ProbOracleComp (fun _ : M => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    Experiment := do
  let (pkS, skS) ← S.keyGen
  let ((tr', sig'), _log) ← (A pkS).runLogWith ((Signer.ofSign S.sign).restrict isOrigDigest skS)
  return transcriptHasClientExts tamperedExts tr' && S.verify pkS (transcriptHash tr') sig'

/-- Explicit EUF-CMA forger extracted from a `did_methods` tampering adversary `A`: filters
inadmissible signing queries locally so only `origExts` digests hit the EUF-CMA signing oracle. -/
def tamperDidMethodsForger {Id Claim Nonce Key : Type} {PK M Sig : Type} {p : ℕ}
    [Inhabited Sig]
    (transcriptHash : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → M)
    (isOrigDigest : M → Bool)
    (A : PK → ProbOracleComp (fun _ : M => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    Signature.Forger PK M Sig := fun pkS ↦
  (fun out ↦ (transcriptHash out.1, out.2)) <$> restrictQueries isOrigDigest (A pkS)

/-- **Integrity and authentication of `did_methods` in `ClientHello`** (`main.tex:219`): under an
injective transcript hash, any adversary tampering with `ClientHello` extensions (`tamperedExts ≠
origExts`) automatically yields a fresh digest never signed by the honest server, reducing
quantitatively to standard EUF-CMA forgery (`S.eufCmaExperiment`). -/
theorem didMethods_tampering_le_eufCma {Id Claim Nonce Key : Type} {PK SK M Sig : Type} {p : ℕ}
    [Inhabited Sig] [DecidableEq M]
    (S : Signature.Scheme PK SK M Sig)
    (transcriptHash : List (HandshakeMsg Id Claim PK Sig Key Nonce p) → M)
    (hHashInj : Function.Injective transcriptHash)
    (origExts tamperedExts : ClientExtensions)
    (hne : tamperedExts ≠ origExts)
    (isOrigDigest : M → Bool)
    (hadm : ∀ m, isOrigDigest m = true →
      ∃ tr, transcriptHasClientExts origExts tr = true ∧ transcriptHash tr = m)
    (A : PK → ProbOracleComp (fun _ : M => Sig)
      (List (HandshakeMsg Id Claim PK Sig Key Nonce p) × Sig)) :
    Experiment.succProbability (tamperDidMethodsExperiment S transcriptHash isOrigDigest
      tamperedExts A) ≤
    Experiment.succProbability (S.eufCmaExperiment
      (tamperDidMethodsForger transcriptHash isOrigDigest A)) := by
  apply Game.succProbability_mono
  simp only [tamperDidMethodsExperiment, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    tamperDidMethodsForger, ProbOracleComp.runLogWith_map]
  have hrun : ∀ pkS skS,
      (restrictQueries isOrigDigest (A pkS)).runLogWith (Signer.ofSign S.sign skS) =
        (A pkS).runLogWith ((Signer.ofSign S.sign).restrict isOrigDigest skS) := fun pkS skS ↦
    runLogWith_restrictQueries_eq isOrigDigest (S.sign skS) (A pkS)
  simp only [hrun, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨pkS, skS⟩ _ ↦ ?_
  rw [PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨tr', sig'⟩, log⟩ hout ↦ ?_
  cases hwin :
      (transcriptHasClientExts tamperedExts tr' && S.verify pkS (transcriptHash tr') sig') with
  | false =>
      simp
  | true =>
      simp only [Bool.and_eq_true] at hwin
      obtain ⟨htamp, hsig⟩ := hwin
      have hlogAdm : ∀ entry ∈ log, isOrigDigest entry.1 = true := by
        refine ProbOracleComp.forall_mem_runLogWith (P := fun entry ↦ isOrigDigest entry.1 = true)
          ?_ (A pkS) hout
        intro _ q _ hopt _ _
        simp only [Signer.restrict_apply, Signer.ofSign_apply] at hopt
        split_ifs at hopt with hq
        exact hq
      have hfresh : freshMessage (transcriptHash tr') sig' log = true := by
        simp only [freshMessage, decide_eq_true_eq]
        intro hmem
        obtain ⟨⟨m0, σ0⟩, hmemLog, hmEq⟩ := List.mem_map.mp hmem
        have hadmM0 : isOrigDigest m0 = true := hlogAdm (m0, σ0) hmemLog
        obtain ⟨tr0, horig0, hhash0⟩ := hadm m0 hadmM0
        have htrEq : tr0 = tr' := hHashInj (hhash0.trans hmEq)
        subst htrEq
        cases tr0 with
        | nil => simp [transcriptHasClientExts] at htamp
        | cons hd tl =>
            cases hd with
            | clientHello _ _ e =>
                simp only [transcriptHasClientExts, beq_iff_eq] at htamp horig0
                exact hne (htamp.symm.trans horig0)
            | _ => simp [transcriptHasClientExts] at htamp
      simp [hsig, hfresh]

/-! ### Part 4: Privacy Analysis (`main.tex:229-234`) -/

/-- Scenario parameters for a unilateral VC TLS 1.3 handshake used to compare the views of a
passive network observer (`ClientHello` in clear), a public external DLT node, and an external
observer when DLT nodes are deployed internally (`main.tex:229-234`). -/
@[ext]
structure PrivacyScenario (ClientId Id Nonce : Type) (p : ℕ) where
  /-- Identifier of the connecting client. -/
  client : ClientId
  /-- Issuer DID resolved during VC verification. -/
  issuerDID : DID Id
  /-- Target server DID resolved during VC verification. -/
  serverDID : DID Id
  /-- Client extensions advertised in `ClientHello` (including `did_methods`). -/
  clientExts : ClientExtensions
  /-- Distribution of `ClientHello.random`. -/
  clientRandomDist : ProbComp Nonce
  /-- Distribution of `ServerHello.random`. -/
  serverRandomDist : ProbComp Nonce
  /-- Distribution of client ephemeral DH share. -/
  clientShareDist : ProbComp (ZMod p)
  /-- Distribution of server ephemeral DH share. -/
  serverShareDist : ProbComp (ZMod p)

namespace PrivacyScenario

variable {ClientId Id Nonce : Type} {p : ℕ}

/-- Passive network observer's view of clear-text `ClientHello` (`main.tex:231`): observes the
client nonce, client DH share, and `ClientExtensions` (including `did_methods`). -/
def clientHelloNetworkView (sc : PrivacyScenario ClientId Id Nonce p) :
    ProbComp (Nonce × ZMod p × ClientExtensions) := do
  let rC ← sc.clientRandomDist
  let shC ← sc.clientShareDist
  return (rC, shC, sc.clientExts)

/-- Public external DLT node's view when serving DID resolution queries (`main.tex:233`):
observes the client identity together with the resolved Issuer DID and Server DID. -/
def publicDLTView (sc : PrivacyScenario ClientId Id Nonce p) :
    ProbComp (ClientId × DID Id × DID Id) :=
  pure (sc.client, sc.issuerDID, sc.serverDID)

/-- External passive network observer's view when DLT nodes are deployed internally within the IoT
system and post-`ServerHello` TLS messages are encrypted (`main.tex:233`). -/
def internalDLTExternalView (sc : PrivacyScenario ClientId Id Nonce p) :
    ProbComp (Nonce × Nonce × ZMod p × ZMod p × ClientExtensions) := do
  let rC ← sc.clientRandomDist
  let rS ← sc.serverRandomDist
  let shC ← sc.clientShareDist
  let shS ← sc.serverShareDist
  return (rC, rS, shC, shS, sc.clientExts)

end PrivacyScenario

/-- **Clear-text `did_methods` reveals no server identity beyond supported methods**
(`main.tex:231`): two sessions connecting to different servers with the same client random/DH
distributions and advertised `ClientExtensions` yield identical `ClientHello` distributions and
distinguishing advantage `0` for every distinguisher `D`. -/
theorem cleartext_didMethods_observer_advantage_zero {ClientId Id Nonce : Type} {p : ℕ}
    (sc₁ sc₂ : PrivacyScenario ClientId Id Nonce p)
    (hExts : sc₁.clientExts = sc₂.clientExts)
    (hRand : sc₁.clientRandomDist = sc₂.clientRandomDist)
    (hShare : sc₁.clientShareDist = sc₂.clientShareDist)
    (D : (Nonce × ZMod p × ClientExtensions) → Experiment) :
    distAdvantage sc₁.clientHelloNetworkView sc₂.clientHelloNetworkView D = 0 := by
  apply distAdvantage_eq_zero_of_eval_eq _ D
  unfold PrivacyScenario.clientHelloNetworkView
  rw [hExts, hRand, hShare]

/-- **Public DLT node distinguishes distinct servers with statistical distance `1`**
(`main.tex:233`): whenever `sc₁.serverDID ≠ sc₂.serverDID`, the views observed by a public DLT
node have disjoint support and total variation distance exactly `1`. -/
theorem public_dlt_distinguishes_servers_tvd_one {ClientId Id : Type} {Nonce : Type} {p : ℕ}
    [Fintype ClientId] [Fintype Id]
    (sc₁ sc₂ : PrivacyScenario ClientId Id Nonce p)
    (hne : sc₁.serverDID ≠ sc₂.serverDID) :
    dist (ProbComp.eval sc₁.publicDLTView) (ProbComp.eval sc₂.publicDLTView) = 1 := by
  apply PMF.dist_eq_one_of_disjoint_support
  rw [Set.disjoint_left]
  intro v hv1 hv2
  simp only [PrivacyScenario.publicDLTView, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hv1 hv2
  rw [hv1] at hv2
  exact hne (congrArg (fun x ↦ x.2.2) hv2)

/-- **Explicit public-DLT distinguisher achieves advantage `1`** (`main.tex:233`): a public DLT
node monitoring DID resolutions distinguishes connections to `sc₁.serverDID` vs `sc₂.serverDID`
with advantage `1`. -/
theorem public_dlt_distinguishes_servers_advantage_one {ClientId Id Nonce : Type} {p : ℕ}
    (sc₁ sc₂ : PrivacyScenario ClientId Id Nonce p)
    (hne : sc₁.serverDID ≠ sc₂.serverDID) :
    ∃ D : (ClientId × DID Id × DID Id) → Experiment,
      distAdvantage sc₁.publicDLTView sc₂.publicDLTView D = 1 := by
  classical
  refine ⟨fun v ↦ pure (decide (v.2.2 = sc₁.serverDID)), ?_⟩
  simp [distAdvantage, Experiment.advantage, Game.succProbability, PrivacyScenario.publicDLTView,
    ProbComp.eval_pure, hne.symm]

/-- **Internal DLT deployment eliminates external connection tracking** (`main.tex:233`): when DLT
nodes are deployed inside the IoT system and post-`ServerHello` handshake messages are encrypted,
any external observer has distinguishing advantage `0` between connections to distinct servers
sharing the same clear-text hello parameters. -/
theorem internal_dlt_external_observer_advantage_zero {ClientId Id Nonce : Type} {p : ℕ}
    (sc₁ sc₂ : PrivacyScenario ClientId Id Nonce p)
    (hExts : sc₁.clientExts = sc₂.clientExts)
    (hCRand : sc₁.clientRandomDist = sc₂.clientRandomDist)
    (hSRand : sc₁.serverRandomDist = sc₂.serverRandomDist)
    (hCShare : sc₁.clientShareDist = sc₂.clientShareDist)
    (hSShare : sc₁.serverShareDist = sc₂.serverShareDist)
    (D : (Nonce × Nonce × ZMod p × ZMod p × ClientExtensions) → Experiment) :
    distAdvantage sc₁.internalDLTExternalView sc₂.internalDLTExternalView D = 0 := by
  apply distAdvantage_eq_zero_of_eval_eq _ D
  unfold PrivacyScenario.internalDLTExternalView
  rw [hExts, hCRand, hSRand, hCShare, hSShare]

end Papers.arxiv_2407_12536
