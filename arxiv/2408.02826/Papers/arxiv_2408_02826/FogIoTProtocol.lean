module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Shaaban, Almohammady S.
   Alsharkawy, Mohammad T. AbouKreisha, Mohammed Abdel Razek, "Efficient ECC-based
   authentication scheme for fog-based IoT environment", arXiv:2408.02826,
   https://arxiv.org/abs/2408.02826, DOI: https://doi.org/10.5121/ijcnc.2023.15404. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02826.ECDSA

/-!
# Cloud–Fog–IoT ECDSA Authentication Protocol (Sections 3 & 4.3)

Formalizes the two-phase lightweight ECDSA authentication scheme of Shaaban et al.
(`arXiv:2408.02826`, Section 4.3, `paper.md:241-268`) and analyzes its security properties against
the threat list in Section 3 (`paper.md:63`):

## Main definitions

* `AuthResult`: verification outcome (`valid` / `notValid`) returned by Cloud and Fog verifiers.
* `KeySigBundle`, `SignedAuthRequest`: key-issuance and message-authentication transcripts.
* `CloudState`, `FogState`: explicit Cloud and Fog node protocol state for Phase 1
  (Section 4.3.1, Initialization) and Phase 2 (Section 4.3.2, IoT-Devices Authentication).
* `cloudRegisterFog`, `cloudIssueFogKeys`, `cloudVerifyFogAuth`: Phase 1 protocol operations.
* `cloudProvisionDevice`, `fogIssueDeviceKeys`, `fogVerifyDeviceAuth`: Phase 2 operations.
* `fogAuthImpersonationGame`: ROM game modeling impersonation / message-modification against a
  registered IoT device authenticated via `fogVerifyDeviceAuth`.
* `FreshNonceFogState`, `freshNonceFogVerify`: minimal stateful replay-resistant augmentation
  tracking consumed `(deviceId, nonce)` pairs.

## Main results

* `initPhase_honest_valid`, `initPhase_unregistered_key_rejected`,
  `initPhase_valid_implies_ecdsaVerify`: completeness, unregistered rejection, and verification
  characterization for Phase 1 (§4.3.1).
* `iotAuth_honest_valid`, `iotAuth_unregistered_key_rejected`, `iotAuth_valid_implies_ecdsaVerify`:
  completeness, unauthorized rejection, and verification characterization for Phase 2 (§4.3.2).
* `fogAuthImpersonationGame_eq_eufCmaGame`: exact reduction proving that impersonating an honest
  registered IoT device or forging a fresh authenticated message in Phase 2 is equivalent to
  breaking `Cslib.Crypto.Protocols.ROMSignature.eufCmaGame` for `params.toROMScheme`.
* `fogIssueDeviceKeys_key_escrow`: Fog-side private-key generation in §4.3.2 gives the Fog node
  full signing capability on behalf of every enrolled IoT device (key escrow).
* `iotAuth_signature_malleable`: signature `(r, s)` malleability `(r, -s)` propagates to accepted
  Phase 2 authentication requests on odd-order curves without low-`s` normalization.
* `initPhase_stateless_replay`, `iotAuth_stateless_replay`: disproof of unqualified replay
  resistance (§3, `paper.md:63`) for the stateless verification specified in §4.3.1–4.3.2.
* `freshNonceFogAuth_honest_valid`, `freshNonceFogAuth_replay_rejected`: completeness and strict
  replay rejection for the fresh-nonce repair `freshNonceFogVerify`.
-/

public section

namespace Papers.arxiv_2408_02826

/-- Binary verification decision returned by Cloud (§4.3.1, `paper.md:250`) and Fog (§4.3.2,
`paper.md:261`) verifiers. -/
inductive AuthResult where
  | valid
  | notValid
  deriving DecidableEq, Repr

/-- Key-pair and issuer registration signature bundle returned by Cloud to a Fog node (§4.3.1,
`paper.md:248`) or by a Fog node to an IoT device (§4.3.2, `paper.md:260`). -/
@[ext]
structure KeySigBundle {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (params : ECDSAParams p n) where
  /-- Issued ECDSA private key `d ∈ (ZMod n)ˣ`. -/
  sk : (ZMod n)ˣ
  /-- Issued ECDSA public key `Q = d • G`. -/
  pk : params.curve.toAffine.Point
  /-- Issuer's ECDSA signature certifying the issued identity/key registration. -/
  regSig : ZMod n × ZMod n

/-- Signed message authentication request sent from a Fog node to Cloud (§4.3.1, `paper.md:249`)
or from an IoT device to a Fog node (§4.3.2, `paper.md:261`). -/
@[ext]
structure SignedAuthRequest (Id Msg : Type) (n : ℕ) where
  /-- Claimed sender identifier (`FogId` or `DeviceId`). -/
  senderId : Id
  /-- Message payload `M` to be authenticated. -/
  message : Msg
  /-- Candidate ECDSA signature `(r, s)` over `M`. -/
  sig : ZMod n × ZMod n

/-- Cloud Identity Provider and authentication server state across Phases 1 and 2. -/
@[ext]
structure CloudState {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (params : ECDSAParams p n)
    (FogId DeviceId : Type) where
  /-- Cloud's own ECDSA signing key for issuing registration signatures. -/
  cloudKey : (ZMod n)ˣ
  /-- Registered Fog node identifiers authorized during Phase 1. -/
  registeredFogs : List FogId
  /-- Public keys issued to and bound to Fog node identifiers. -/
  fogPublicKeys : FogId → Option params.curve.toAffine.Point
  /-- IoT device identifiers registered with the Cloud Identity Provider (§4.3.2). -/
  registeredDevices : List DeviceId

/-- Fog node state after Phase 1 initialization, serving Phase 2 IoT-device authentication. -/
@[ext]
structure FogState {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (params : ECDSAParams p n)
    (FogId DeviceId : Type) where
  /-- Identifier of this Fog node. -/
  fogId : FogId
  /-- Fog node's ECDSA signing key (issued by Cloud in Phase 1). -/
  fogKey : (ZMod n)ˣ
  /-- IoT device identifiers provisioned to this Fog node by the Cloud IdP (§4.3.2). -/
  authorizedDevices : List DeviceId
  /-- Public keys issued to and bound to IoT device identifiers. -/
  devicePublicKeys : DeviceId → Option params.curve.toAffine.Point

section ProtocolOps

variable {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
variable {FogId DeviceId Msg Nonce : Type}

/-- Initial empty Cloud state with Cloud signing key `cloudKey`. -/
def CloudState.init (params : ECDSAParams p n) (cloudKey : (ZMod n)ˣ) :
    CloudState params FogId DeviceId where
  cloudKey := cloudKey
  registeredFogs := []
  fogPublicKeys _ := none
  registeredDevices := []

/-- `CloudState.init` stores `cloudKey`. -/
@[simp] theorem CloudState.init_cloudKey (params : ECDSAParams p n) (cloudKey : (ZMod n)ˣ) :
    (CloudState.init (FogId := FogId) (DeviceId := DeviceId) params cloudKey).cloudKey =
      cloudKey := by rfl

/-- Initial Fog state for `fogId` with signing key `fogKey` and no enrolled devices yet. -/
def FogState.init (params : ECDSAParams p n) (fid : FogId) (fogKey : (ZMod n)ˣ) :
    FogState params FogId DeviceId where
  fogId := fid
  fogKey := fogKey
  authorizedDevices := []
  devicePublicKeys _ := none

/-- `FogState.init` stores `fogKey`. -/
@[simp] theorem FogState.init_fogKey (params : ECDSAParams p n) (fid : FogId)
    (fogKey : (ZMod n)ˣ) :
    (FogState.init (FogId := FogId) (DeviceId := DeviceId) params fid fogKey).fogKey = fogKey := by
  rfl

/-! ### Section 4.3.1: Phase 1 (Initialization Phase — Fog ↔ Cloud) -/

/-- Register a Fog node identifier `fid` at the Cloud server. -/
def cloudRegisterFog {params : ECDSAParams p n} (st : CloudState params FogId DeviceId)
    (fid : FogId) : CloudState params FogId DeviceId :=
  { st with registeredFogs := fid :: st.registeredFogs }

/-- Cloud handles a Fog node's key-pair and signature request (§4.3.1, `paper.md:247-248`):
checks whether `fid` is registered; if so, binds `Q = dF • G` to `fid`, signs `hashId fid` under
`st.cloudKey` with nonce `kCloud`, and returns the updated state and `KeySigBundle`. -/
def cloudIssueFogKeys [DecidableEq FogId] {params : ECDSAParams p n}
    (st : CloudState params FogId DeviceId) (hashId : FogId → ZMod n) (fid : FogId)
    (dF kCloud : (ZMod n)ˣ) :
    Option (CloudState params FogId DeviceId × KeySigBundle params) :=
  if fid ∈ st.registeredFogs then
    match params.ecdsaSign st.cloudKey (hashId fid) kCloud with
    | none => none
    | some regSig =>
      let Q := params.publicKey dF
      let st' : CloudState params FogId DeviceId :=
        { st with fogPublicKeys := fun x => if x = fid then some Q else st.fogPublicKeys x }
      some (st', ⟨dF, Q, regSig⟩)
  else
    none

/-- Cloud verifies a Fog node's signed message authentication request (§4.3.1,
`paper.md:249-250`). -/
def cloudVerifyFogAuth {params : ECDSAParams p n} (st : CloudState params FogId DeviceId)
    (hashMsg : Msg → ZMod n) (req : SignedAuthRequest FogId Msg n) : AuthResult :=
  match st.fogPublicKeys req.senderId with
  | none => .notValid
  | some Q =>
    if params.ecdsaVerify Q (hashMsg req.message) req.sig then .valid else .notValid

/-- Exact characterization of when `cloudVerifyFogAuth` accepts a request. -/
theorem initPhase_valid_implies_ecdsaVerify {params : ECDSAParams p n}
    (st : CloudState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (req : SignedAuthRequest FogId Msg n) :
    cloudVerifyFogAuth st hashMsg req = .valid ↔
      ∃ Q, st.fogPublicKeys req.senderId = some Q ∧
        params.ecdsaVerify Q (hashMsg req.message) req.sig = true := by
  unfold cloudVerifyFogAuth
  cases hpk : st.fogPublicKeys req.senderId with
  | none => simp
  | some Q =>
    cases hv : params.ecdsaVerify Q (hashMsg req.message) req.sig <;> simp

/-- Unregistered Fog nodes cannot obtain a key bundle from Cloud (§4.3.1). -/
theorem initPhase_unregistered_key_rejected [DecidableEq FogId] {params : ECDSAParams p n}
    (st : CloudState params FogId DeviceId) (hashId : FogId → ZMod n) (fid : FogId)
    (dF kCloud : (ZMod n)ˣ) (hnot : fid ∉ st.registeredFogs) :
    cloudIssueFogKeys st hashId fid dF kCloud = none := by
  change (if fid ∈ st.registeredFogs then _ else none) = none
  simp [hnot]

/-- A Fog node with no bound public key in Cloud state is rejected by `cloudVerifyFogAuth`. -/
theorem initPhase_unbound_auth_rejected {params : ECDSAParams p n}
    (st : CloudState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (req : SignedAuthRequest FogId Msg n) (hnone : st.fogPublicKeys req.senderId = none) :
    cloudVerifyFogAuth st hashMsg req = .notValid := by
  change (match st.fogPublicKeys req.senderId with
    | none => AuthResult.notValid | some _ => _) = AuthResult.notValid
  rw [hnone]

/-- **Phase 1 Completeness Theorem** (Section 4.3.1, `paper.md:246-251`): after Cloud registers
`fid` and issues `(st', bundle)`, the Cloud registration signature `bundle.regSig` verifies under
Cloud's public key, and any message signed by the Fog node with `bundle.sk` is accepted as
`.valid` by `cloudVerifyFogAuth`. -/
theorem initPhase_honest_valid [DecidableEq FogId] {params : ECDSAParams p n}
    (st : CloudState params FogId DeviceId) (hashId : FogId → ZMod n) (hashMsg : Msg → ZMod n)
    (fid : FogId) (dF kCloud kFog : (ZMod n)ˣ) (msg : Msg)
    {regSig σ : ZMod n × ZMod n}
    (hreg : params.ecdsaSign st.cloudKey (hashId fid) kCloud = some regSig)
    (hsign : params.ecdsaSign dF (hashMsg msg) kFog = some σ) :
    ∃ st' bundle,
      cloudIssueFogKeys (cloudRegisterFog st fid) hashId fid dF kCloud = some (st', bundle) ∧
        bundle.sk = dF ∧
        bundle.pk = params.publicKey dF ∧
        st'.fogPublicKeys fid = some (params.publicKey dF) ∧
        params.ecdsaVerify (params.publicKey st.cloudKey) (hashId fid) bundle.regSig = true ∧
        cloudVerifyFogAuth st' hashMsg ⟨fid, msg, σ⟩ = .valid := by
  have hmem : fid ∈ (cloudRegisterFog st fid).registeredFogs := by
    simp [cloudRegisterFog]
  have hcloudKey : (cloudRegisterFog st fid).cloudKey = st.cloudKey := rfl
  let Q := params.publicKey dF
  let st' : CloudState params FogId DeviceId :=
    { cloudRegisterFog st fid with
      fogPublicKeys := fun x =>
        if x = fid then some Q else (cloudRegisterFog st fid).fogPublicKeys x }
  refine ⟨st', ⟨dF, Q, regSig⟩, ?_, rfl, rfl, by simp [st', Q], ?_, ?_⟩
  · unfold cloudIssueFogKeys
    simp only [hmem, ↓reduceIte, hcloudKey, hreg]
    rfl
  · exact params.ecdsa_verify_sign st.cloudKey (hashId fid) kCloud hreg
  · rw [initPhase_valid_implies_ecdsaVerify]
    refine ⟨Q, ?_, params.ecdsa_verify_sign dF (hashMsg msg) kFog hsign⟩
    simp [st']

/-! ### Section 4.3.2: Phase 2 (IoT-Devices Authentication — IoT ↔ Cloud & Fog) -/

/-- Cloud Identity Provider registers IoT device `did` and provisions `did` to Fog node `fst`
(§4.3.2, `paper.md:257-258`). -/
def cloudProvisionDevice {params : ECDSAParams p n} (cst : CloudState params FogId DeviceId)
    (fst : FogState params FogId DeviceId) (did : DeviceId) :
    CloudState params FogId DeviceId × FogState params FogId DeviceId :=
  ({ cst with registeredDevices := did :: cst.registeredDevices },
   { fst with authorizedDevices := did :: fst.authorizedDevices })

/-- Fog node handles an IoT device's key-pair and signature request (§4.3.2, `paper.md:259-260`):
checks whether `did` is provisioned in `fst.authorizedDevices`; if so, generates `(dI, Q = dI • G)`
and registration signature `regSig` under `fst.fogKey`, binds `Q` to `did`, and returns the
updated Fog state and `KeySigBundle`. -/
def fogIssueDeviceKeys [DecidableEq DeviceId] {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashId : DeviceId → ZMod n) (did : DeviceId)
    (dI kFog : (ZMod n)ˣ) :
    Option (FogState params FogId DeviceId × KeySigBundle params) :=
  if did ∈ fst.authorizedDevices then
    match params.ecdsaSign fst.fogKey (hashId did) kFog with
    | none => none
    | some regSig =>
      let Q := params.publicKey dI
      let fst' : FogState params FogId DeviceId :=
        { fst with devicePublicKeys := fun x => if x = did then some Q else fst.devicePublicKeys x }
      some (fst', ⟨dI, Q, regSig⟩)
  else
    none

/-- Fog node verifies an IoT device's signed message authentication request (§4.3.2,
`paper.md:261`). -/
def fogVerifyDeviceAuth {params : ECDSAParams p n} (fst : FogState params FogId DeviceId)
    (hashMsg : Msg → ZMod n) (req : SignedAuthRequest DeviceId Msg n) : AuthResult :=
  match fst.devicePublicKeys req.senderId with
  | none => .notValid
  | some Q =>
    if params.ecdsaVerify Q (hashMsg req.message) req.sig then .valid else .notValid

/-- Exact characterization of when `fogVerifyDeviceAuth` accepts an IoT device request. -/
theorem iotAuth_valid_implies_ecdsaVerify {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (req : SignedAuthRequest DeviceId Msg n) :
    fogVerifyDeviceAuth fst hashMsg req = .valid ↔
      ∃ Q, fst.devicePublicKeys req.senderId = some Q ∧
        params.ecdsaVerify Q (hashMsg req.message) req.sig = true := by
  unfold fogVerifyDeviceAuth
  cases hpk : fst.devicePublicKeys req.senderId with
  | none => simp
  | some Q =>
    cases hv : params.ecdsaVerify Q (hashMsg req.message) req.sig <;> simp

/-- Unauthorized IoT devices not provisioned by the Cloud IdP cannot obtain keys from the Fog
node (§4.3.2). -/
theorem iotAuth_unregistered_key_rejected [DecidableEq DeviceId] {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashId : DeviceId → ZMod n) (did : DeviceId)
    (dI kFog : (ZMod n)ˣ) (hnot : did ∉ fst.authorizedDevices) :
    fogIssueDeviceKeys fst hashId did dI kFog = none := by
  change (if did ∈ fst.authorizedDevices then _ else none) = none
  simp [hnot]

/-- An IoT device with no bound public key at the Fog node is always rejected by
`fogVerifyDeviceAuth`. -/
theorem iotAuth_unbound_auth_rejected {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (req : SignedAuthRequest DeviceId Msg n) (hnone : fst.devicePublicKeys req.senderId = none) :
    fogVerifyDeviceAuth fst hashMsg req = .notValid := by
  change (match fst.devicePublicKeys req.senderId with
    | none => AuthResult.notValid | some _ => _) = AuthResult.notValid
  rw [hnone]

/-- **Phase 2 Completeness Theorem** (Section 4.3.2, `paper.md:255-262`): after the Cloud IdP
provisions `did` to Fog node `fst` and Fog issues `(fst', bundle)`, the Fog registration signature
`bundle.regSig` verifies under Fog's public key, and any message signed by the IoT device with
`bundle.sk` is accepted as `.valid` by `fogVerifyDeviceAuth`. -/
theorem iotAuth_honest_valid [DecidableEq DeviceId] {params : ECDSAParams p n}
    (cst : CloudState params FogId DeviceId) (fst : FogState params FogId DeviceId)
    (hashId : DeviceId → ZMod n) (hashMsg : Msg → ZMod n)
    (did : DeviceId) (dI kFog kDev : (ZMod n)ˣ) (msg : Msg)
    {regSig σ : ZMod n × ZMod n}
    (hreg : params.ecdsaSign fst.fogKey (hashId did) kFog = some regSig)
    (hsign : params.ecdsaSign dI (hashMsg msg) kDev = some σ) :
    let (_, fst₁) := cloudProvisionDevice cst fst did
    ∃ fst' bundle,
      fogIssueDeviceKeys fst₁ hashId did dI kFog = some (fst', bundle) ∧
        bundle.sk = dI ∧
        bundle.pk = params.publicKey dI ∧
        fst'.devicePublicKeys did = some (params.publicKey dI) ∧
        params.ecdsaVerify (params.publicKey fst.fogKey) (hashId did) bundle.regSig = true ∧
        fogVerifyDeviceAuth fst' hashMsg ⟨did, msg, σ⟩ = .valid := by
  dsimp only [cloudProvisionDevice]
  have hmem :
      did ∈ ({ fst with authorizedDevices := did :: fst.authorizedDevices }).authorizedDevices := by
    simp
  let Q := params.publicKey dI
  let fst' : FogState params FogId DeviceId :=
    { fst with
      authorizedDevices := did :: fst.authorizedDevices
      devicePublicKeys := fun x => if x = did then some Q else fst.devicePublicKeys x }
  refine ⟨fst', ⟨dI, Q, regSig⟩, ?_, rfl, rfl, by simp [fst', Q], ?_, ?_⟩
  · unfold fogIssueDeviceKeys
    simp only [hmem, ↓reduceIte, hreg]
    rfl
  · exact params.ecdsa_verify_sign fst.fogKey (hashId did) kFog hreg
  · rw [iotAuth_valid_implies_ecdsaVerify]
    refine ⟨Q, ?_, params.ecdsa_verify_sign dI (hashMsg msg) kDev hsign⟩
    simp [fst']

/-! ### Security Properties & Structural Analysis vs. Section 3 Claims (`paper.md:63`) -/

/-- **Key Escrow in Phase 2** (Section 4.3.2, `paper.md:260` vs. Abstract, `paper.md:10`): because
the Fog node itself generates and holds the device's full private key `dI` during
`fogIssueDeviceKeys`, the Fog node can unilaterally produce a `.valid` authentication transcript
for any message `msg` on behalf of `did` (contrasting with the abstract's statement about
generating valid signatures without reestablishing the whole private key). -/
theorem fogIssueDeviceKeys_key_escrow [DecidableEq DeviceId] {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashId : DeviceId → ZMod n) (hashMsg : Msg → ZMod n)
    (did : DeviceId) (dI kFog kEscrow : (ZMod n)ˣ) (msg : Msg)
    {fst' : FogState params FogId DeviceId} {bundle : KeySigBundle params}
    {σ : ZMod n × ZMod n}
    (hissue : fogIssueDeviceKeys fst hashId did dI kFog = some (fst', bundle))
    (hforge : params.ecdsaSign bundle.sk (hashMsg msg) kEscrow = some σ) :
    bundle.sk = dI ∧ fogVerifyDeviceAuth fst' hashMsg ⟨did, msg, σ⟩ = .valid := by
  unfold fogIssueDeviceKeys at hissue
  split_ifs at hissue with hmem
  · cases hreg : params.ecdsaSign fst.fogKey (hashId did) kFog with
    | none => simp [hreg] at hissue
    | some regSig =>
      simp only [hreg, Option.some.injEq, Prod.mk.injEq] at hissue
      obtain ⟨rfl, rfl⟩ := hissue
      refine ⟨rfl, ?_⟩
      rw [iotAuth_valid_implies_ecdsaVerify]
      refine ⟨params.publicKey dI, by simp, ?_⟩
      exact params.ecdsa_verify_sign dI (hashMsg msg) kEscrow hforge

/-- **Transcript Malleability**: whenever an authentication request `⟨did, msg, (r, s)⟩` is
accepted for a device bound to an honest public key `params.publicKey d`, the distinct mutated
request `⟨did, msg, (r, -s)⟩` is also accepted as `.valid` (for odd prime order `n ≠ 2`). -/
theorem iotAuth_signature_malleable {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (did : DeviceId) (d : (ZMod n)ˣ) (msg : Msg) (r s : ZMod n)
    (hpk : fst.devicePublicKeys did = some (params.publicKey d))
    (hn2 : (2 : ZMod n) ≠ 0)
    (hval : fogVerifyDeviceAuth fst hashMsg ⟨did, msg, (r, s)⟩ = .valid) :
    (r, -s) ≠ (r, s) ∧ fogVerifyDeviceAuth fst hashMsg ⟨did, msg, (r, -s)⟩ = .valid := by
  have hv : params.ecdsaVerify (params.publicKey d) (hashMsg msg) (r, s) = true := by
    rw [iotAuth_valid_implies_ecdsaVerify] at hval
    obtain ⟨Q, hQ, hve⟩ := hval
    rw [hpk, Option.some.injEq] at hQ
    rwa [hQ]
  have hs0 : s ≠ 0 := ((params.ecdsa_verify_iff_exists_nonce d (hashMsg msg) r s).mp hv).2.1
  have hneg_ne : -s ≠ s := by
    intro heq
    have h2s : (2 : ZMod n) * s = 0 := by linear_combination -heq
    exact hs0 ((mul_eq_zero.mp h2s).resolve_left hn2)
  refine ⟨fun hp => hneg_ne (congrArg Prod.snd hp), ?_⟩
  rw [iotAuth_valid_implies_ecdsaVerify]
  refine ⟨params.publicKey d, hpk, ?_⟩
  rw [params.ecdsa_verify_publicKey_neg_s]
  exact hv

/-- **ROM Impersonation / Forgery Reduction for Phase 2** (Section 3, `paper.md:63`; Section 4.3.2):
an adversary interacting with the honest IoT device's signing oracle and the random oracle `H`
whose forged request `⟨did, msg, sig⟩` is verified by `fogVerifyDeviceAuth` against a Fog node
binding `did ↦ some Q` wins if and only if it wins `ROMSignature.eufCmaGame` for
`params.toROMScheme`. -/
noncomputable def fogAuthImpersonationGame [DecidableEq DeviceId] [DecidableEq Msg]
    (params : ECDSAParams p n) (fst : FogState params FogId DeviceId) (did : DeviceId)
    (coinDist : PMF (ECDSAParams.TwoNonceCoins params))
    (A : Cslib.Crypto.Protocols.ROMSignature.Forger
      params.curve.toAffine.Point Msg (ZMod n × ZMod n) Msg (ZMod n)) : PMF Bool :=
  let scheme := params.toROMScheme Msg coinDist
  let bindFog (Q : params.curve.toAffine.Point) : FogState params FogId DeviceId :=
    { fst with devicePublicKeys := fun x => if x = did then some Q else fst.devicePublicKeys x }
  let protoScheme : Cslib.Crypto.Protocols.ROMSignature.Scheme
      params.curve.toAffine.Point (ZMod n)ˣ Msg (ZMod n × ZMod n) Msg (ZMod n) :=
    { scheme with
      verify := fun Q m σ => do
        let h ← Cslib.OracleComp.query m
        return decide (fogVerifyDeviceAuth (bindFog Q) (fun _ => h) ⟨did, m, σ⟩ = .valid) }
  Cslib.Crypto.Protocols.ROMSignature.eufCmaGame protoScheme A

/-- Exact identity between `fogAuthImpersonationGame` and `ROMSignature.eufCmaGame`: forging a
fresh valid authentication request for a registered device `did` in Phase 2 has the exact same
success distribution as existential forgery under chosen-message attack on ECDSA. -/
theorem fogAuthImpersonationGame_eq_eufCmaGame [DecidableEq DeviceId] [DecidableEq Msg]
    (params : ECDSAParams p n) (fst : FogState params FogId DeviceId) (did : DeviceId)
    (coinDist : PMF (ECDSAParams.TwoNonceCoins params))
    (A : Cslib.Crypto.Protocols.ROMSignature.Forger
      params.curve.toAffine.Point Msg (ZMod n × ZMod n) Msg (ZMod n)) :
    fogAuthImpersonationGame params fst did coinDist A =
      Cslib.Crypto.Protocols.ROMSignature.eufCmaGame (params.toROMScheme Msg coinDist) A := by
  unfold fogAuthImpersonationGame
  dsimp only
  have hscheme :
      ({ params.toROMScheme Msg coinDist with
        verify := fun Q m σ => do
          let h ← Cslib.OracleComp.query m
          return decide
            (fogVerifyDeviceAuth
              { fst with
                devicePublicKeys := fun x => if x = did then some Q else fst.devicePublicKeys x }
              (fun _ => h) ⟨did, m, σ⟩ = .valid) } :
        Cslib.Crypto.Protocols.ROMSignature.Scheme
          params.curve.toAffine.Point (ZMod n)ˣ Msg (ZMod n × ZMod n) Msg (ZMod n)) =
      params.toROMScheme Msg coinDist := by
    cases h : params.toROMScheme Msg coinDist with
    | mk keyGen SignCoins signCoins sign verify =>
      dsimp only
      congr 1
      funext Q m σ
      have hver : verify Q m σ = (do
          let h ← Cslib.OracleComp.query m
          return params.ecdsaVerify Q h σ) := by
        have hv := congrArg Cslib.Crypto.Protocols.ROMSignature.Scheme.verify h
        exact (congrFun (congrFun (congrFun hv.symm Q) m) σ).trans
          (params.toROMScheme_verify Msg coinDist Q m σ)
      rw [hver]
      congr 1
      funext hval
      congr 1
      unfold fogVerifyDeviceAuth
      simp only [↓reduceIte]
      cases params.ecdsaVerify Q hval σ <;> rfl
  rw [hscheme]

/-! ### Replay Attack on Stateless Verification (§3, `paper.md:63` vs. §4.3) & Nonce Repair -/

/-- Evaluate a sequence of Phase 1 Fog authentication requests under the stateless verifier
`cloudVerifyFogAuth`. -/
def cloudVerifyFogTrace {params : ECDSAParams p n}
    (st : CloudState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (reqs : List (SignedAuthRequest FogId Msg n)) : List AuthResult :=
  reqs.map (cloudVerifyFogAuth st hashMsg)

/-- **Stateless Replay Vulnerability in Phase 1** (Section 3, `paper.md:63` vs. Section 4.3.1,
`paper.md:249-250`): because `cloudVerifyFogAuth` maintains no replay cache, timestamp window, or
fresh challenge nonce, replaying any previously accepted request `m` times yields `m` `.valid`
decisions. -/
theorem initPhase_stateless_replay {params : ECDSAParams p n}
    (st : CloudState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (req : SignedAuthRequest FogId Msg n)
    (hacc : cloudVerifyFogAuth st hashMsg req = .valid) (m : ℕ) :
    cloudVerifyFogTrace st hashMsg (List.replicate m req) = List.replicate m .valid := by
  change (List.replicate m req).map (cloudVerifyFogAuth st hashMsg) = List.replicate m .valid
  simp [hacc]

/-- Evaluate a sequence of Phase 2 IoT device authentication requests under the stateless verifier
`fogVerifyDeviceAuth`. -/
def fogVerifyDeviceTrace {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (reqs : List (SignedAuthRequest DeviceId Msg n)) : List AuthResult :=
  reqs.map (fogVerifyDeviceAuth fst hashMsg)

/-- **Stateless Replay Vulnerability in Phase 2** (Section 3, `paper.md:63` vs. Section 4.3.2,
`paper.md:261`): `fogVerifyDeviceAuth` is pure and stateless, so replaying any accepted transcript
`m` times yields `m` consecutive `.valid` decisions. -/
theorem iotAuth_stateless_replay {params : ECDSAParams p n}
    (fst : FogState params FogId DeviceId) (hashMsg : Msg → ZMod n)
    (req : SignedAuthRequest DeviceId Msg n)
    (hacc : fogVerifyDeviceAuth fst hashMsg req = .valid) (m : ℕ) :
    fogVerifyDeviceTrace fst hashMsg (List.replicate m req) = List.replicate m .valid := by
  change (List.replicate m req).map (fogVerifyDeviceAuth fst hashMsg) = List.replicate m .valid
  simp [hacc]

/-- Minimal stateful augmentation of `FogState` tracking consumed `(DeviceId, Nonce)` pairs to
achieve the replay resistance claimed in Section 3 (`paper.md:63`). -/
@[ext]
structure FreshNonceFogState (params : ECDSAParams p n)
    (FogId DeviceId Nonce : Type) where
  /-- Underlying Fog node key/device state. -/
  base : FogState params FogId DeviceId
  /-- Previously accepted `(deviceId, nonce)` pairs rejected on replay. -/
  usedNonces : List (DeviceId × Nonce)

/-- Nonce-tagged signed authentication request binding `senderId`, `nonce`, and `message`. -/
@[ext]
structure NonceAuthRequest (Id Nonce Msg : Type) (n : ℕ) where
  /-- Claimed sender identifier. -/
  senderId : Id
  /-- Fresh per-request challenge nonce or monotonic counter. -/
  nonce : Nonce
  /-- Message payload `M`. -/
  message : Msg
  /-- ECDSA signature over `(senderId, nonce, message)`. -/
  sig : ZMod n × ZMod n

/-- Stateful replay-resistant Fog verification: rejects if `(req.senderId, req.nonce)` has already
been accepted; otherwise verifies the ECDSA signature and records `(req.senderId, req.nonce)` on
acceptance. -/
def freshNonceFogVerify [DecidableEq DeviceId] [DecidableEq Nonce] {params : ECDSAParams p n}
    (st : FreshNonceFogState params FogId DeviceId Nonce)
    (hashReq : DeviceId → Nonce → Msg → ZMod n)
    (req : NonceAuthRequest DeviceId Nonce Msg n) :
    AuthResult × FreshNonceFogState params FogId DeviceId Nonce :=
  if (req.senderId, req.nonce) ∈ st.usedNonces then
    (.notValid, st)
  else
    match st.base.devicePublicKeys req.senderId with
    | none => (.notValid, st)
    | some Q =>
      if params.ecdsaVerify Q (hashReq req.senderId req.nonce req.message) req.sig then
        (.valid, { st with usedNonces := (req.senderId, req.nonce) :: st.usedNonces })
      else
        (.notValid, st)

/-- **Completeness of the Fresh-Nonce Repair**: an honest registered device using a fresh unused
`nonce` authenticates as `.valid` and records `(did, nonce)` in `usedNonces`. -/
theorem freshNonceFogAuth_honest_valid [DecidableEq DeviceId] [DecidableEq Nonce]
    {params : ECDSAParams p n}
    (st : FreshNonceFogState params FogId DeviceId Nonce)
    (hashReq : DeviceId → Nonce → Msg → ZMod n)
    (did : DeviceId) (dI kDev : (ZMod n)ˣ) (nonce : Nonce) (msg : Msg)
    {σ : ZMod n × ZMod n}
    (hpk : st.base.devicePublicKeys did = some (params.publicKey dI))
    (hfresh : (did, nonce) ∉ st.usedNonces)
    (hsign : params.ecdsaSign dI (hashReq did nonce msg) kDev = some σ) :
    let res := freshNonceFogVerify st hashReq ⟨did, nonce, msg, σ⟩
    res.1 = .valid ∧ (did, nonce) ∈ res.2.usedNonces := by
  dsimp only
  unfold freshNonceFogVerify
  have hv := params.ecdsa_verify_sign dI (hashReq did nonce msg) kDev hsign
  simp [hfresh, hpk, hv]

/-- **Strict Replay Rejection of the Fresh-Nonce Repair**: immediately after `freshNonceFogVerify`
accepts any request `req` and yields updated state `st'`, replaying `req` against `st'` (or any
later state preserving `usedNonces`) is unconditionally rejected with `.notValid`. -/
theorem freshNonceFogAuth_replay_rejected [DecidableEq DeviceId] [DecidableEq Nonce]
    {params : ECDSAParams p n}
    (st st' : FreshNonceFogState params FogId DeviceId Nonce)
    (hashReq : DeviceId → Nonce → Msg → ZMod n)
    (req : NonceAuthRequest DeviceId Nonce Msg n)
    (hacc : freshNonceFogVerify st hashReq req = (.valid, st')) :
    (freshNonceFogVerify st' hashReq req).1 = .notValid := by
  unfold freshNonceFogVerify at hacc
  split_ifs at hacc with hused
  · cases hacc
  · cases hpk : st.base.devicePublicKeys req.senderId with
    | none => simp [hpk] at hacc
    | some Q =>
      simp only [hpk] at hacc
      split_ifs at hacc with hv
      · simp only [Prod.mk.injEq, true_and] at hacc
        subst hacc
        unfold freshNonceFogVerify
        simp
      · cases hacc

end ProtocolOps

end Papers.arxiv_2408_02826
