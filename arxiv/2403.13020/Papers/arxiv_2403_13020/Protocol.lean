module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khan Reaz, Gerhard Wunder, "ASOP: A
   Sovereign and Secure Device Onboarding Protocol for Cloud-based IoT Services",
   arXiv:2403.13020, https://arxiv.org/abs/2403.13020. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2403_13020.TermAlgebra
public import Papers.arxiv_2403_13020.TimeWindows

/-!
# ASOP Operational Semantics as a `Cslib.LTS`

Formalizes the complete five-message ASOP onboarding protocol, ephemeral root key renewal
(`relogin`), RFC 6238 TOTP validation, post-onboarding token chaining, and device revocation from
Section 3.2–3.3 of `arXiv:2403.13020` (`main.tex`, lines 122–158)
as a labelled transition system (`Cslib.LTS`).

## Main definitions

- `Papers.arxiv_2403_13020.AsopSession`: session identities, keys (`S^A`, `A^S`, `D^S`, `S^D`,
  `C_K`), tokens (`T_n`, `T_D`), validity parameters, and initial adversary knowledge.
- `Papers.arxiv_2403_13020.ServerView`, `AuthView`, `DeviceView`, `ProtocolSnapshot`: local
  entity views and global network/intruder snapshot.
- `Papers.arxiv_2403_13020.AsopAction`: labelled protocol transitions covering time ticks,
  ERK re-login, the five onboarding messages (`main.tex:150–154`), post-onboarding token chaining,
  and device revocation (`main.tex:157`).
- `Papers.arxiv_2403_13020.AsopStep` and `Papers.arxiv_2403_13020.asopLTS`: the `Cslib.LTS`
  transition system parameterized by `tlsAuthSA : Bool` (modeling TLS 1.3 peer authentication on
  the server–authenticator channel, `main.tex:149`).

## Main results

- `Papers.arxiv_2403_13020.intruder_mono_of_step` and `intruder_mono_of_mTr`: adversary
  knowledge is monotone along all protocol executions.
- `Papers.arxiv_2403_13020.revoked_trInv` and `revoked_mTrInv`: once a device token `T_D` is
  revoked (`main.tex:157`), revocation is permanent and blocks subsequent token chaining.
- `Papers.arxiv_2403_13020.erk_expired_blocks_onboarding`: expired ephemeral root keys block
  server issuance, authenticator forwarding, and server registration (`main.tex:149`).
- `Papers.arxiv_2403_13020.totp_expired_blocks_registration`: expired TOTP tokens cannot be
  validated by the server (`main.tex:150, 153`).
-/

public section

namespace Papers.arxiv_2403_13020

/-- Session-level cryptographic identities, timing parameters, and threat-model knowledge for an
ASOP onboarding run (`main.tex:122–157`). -/
@[ext]
structure AsopSession where
  /-- Server's ephemeral root key pair `(S^A_s, S^A_p)` for the authenticator (`main.tex:149`). -/
  kSA : KeyId
  /-- Authenticator's ephemeral root key pair `(A^S_s, A^S_p)` for the server (`main.tex:149`). -/
  kAS : KeyId
  /-- Device's dedicated key pair `(D^S_s, D^S_p)` generated in Step 3 (`main.tex:152`). -/
  kDS : KeyId
  /-- Server's dedicated key pair `(S^D_s, S^D_p)` generated in Step 4 (`main.tex:154`). -/
  kSD : KeyId
  /-- Pre-established symmetric ComPass key `C_K` shared by `A` and `D` (`main.tex:135`). -/
  compassKey : ℕ
  /-- Transient RFC 6238 TOTP token `T_n` (`main.tex:150`). -/
  totpToken : ℕ
  /-- Long-lived device/revocation token `T_D` (`main.tex:154, 157`). -/
  longToken : ℕ
  /-- Server API address `S_a` (`main.tex:150`). -/
  apiAddr : ℕ
  /-- Device pseudo-UUID `D_u` (`main.tex:152`). -/
  deviceUuid : ℕ
  /-- Initial Ephemeral Root Key validity window (`main.tex:149`). -/
  erkWindow : ValidityWindow
  /-- RFC 6238 TOTP epoch `T₀` (`main.tex:150`). -/
  totpEpoch : ℕ
  /-- RFC 6238 TOTP time-step size `X` (default 30 seconds, `main.tex:150`). -/
  totpStep : ℕ
  /-- Initial symbolic knowledge of the network adversary. -/
  initialIntruder : Set Term

/-- Local state of the Cloud Server `S` (`main.tex:133, 149–157`). -/
@[ext]
structure ServerView where
  /-- Current Ephemeral Root Key validity window. -/
  erkWindow : ValidityWindow
  /-- Current Ephemeral Root Key epoch counter. -/
  erkEpoch : ℕ
  /-- Issued transient TOTP token identifier and issuance timestamp, if any. -/
  issuedTotp : Option (ℕ × ℕ)
  /-- Registered device `(D_u, D^S_p)` in the server database, if any (`main.tex:153`). -/
  registered : Option (ℕ × KeyId)
  /-- Issued long-lived token and fresh server key `(T_D, S^D_p)`, if any (`main.tex:154`). -/
  issuedLongToken : Option (ℕ × KeyId)
  /-- Whether the server emitted the `<connected>` notification to `A` (`main.tex:154`). -/
  notifiedAuth : Bool
  /-- Whether the long-lived token `T_D` has been revoked (`main.tex:157`). -/
  revoked : Bool
  /-- Number of post-onboarding chained token renewals (`main.tex:157`). -/
  chainCounter : ℕ
  deriving DecidableEq, Repr

/-- Local state of the User's Authenticator `A` (`main.tex:131, 149–154`). -/
@[ext]
structure AuthView where
  /-- Current Ephemeral Root Key epoch counter known to the authenticator. -/
  erkEpoch : ℕ
  /-- Decrypted `(T_n, S_a)` pair received from Message 1, if any (`main.tex:150–151`). -/
  receivedInit : Option (ℕ × ℕ)
  /-- Whether Message 2 has been forwarded to the device (`main.tex:151`). -/
  forwardedToDevice : Bool
  /-- Device UUID acknowledged via `<connected>` notification, if any (`main.tex:154`). -/
  deviceConnected : Option ℕ
  deriving DecidableEq, Repr

/-- Local state of the IoT Device `D` (`main.tex:129, 151–157`). -/
@[ext]
structure DeviceView where
  /-- Decrypted `(S_a, S^A_p, σ)` received from Message 2, if any (`main.tex:151–152`). -/
  receivedAuthMsg : Option (ℕ × Term × Term)
  /-- Freshly generated device key identifier `D^S_p`, if any (`main.tex:152`). -/
  generatedKey : Option KeyId
  /-- Whether Message 3 has been transmitted to the server (`main.tex:152`). -/
  sentReg : Bool
  /-- Onboarded server credentials `(T_D, S^D_p)` received from Message 4 (`main.tex:154`). -/
  onboarded : Option (ℕ × KeyId)
  deriving DecidableEq, Repr

/-- Global snapshot of an ASOP execution in the symbolic Dolev-Yao network model. -/
@[ext]
structure ProtocolSnapshot where
  /-- Global protocol clock timestamp (in seconds). -/
  now : ℕ
  /-- Server local view. -/
  server : ServerView
  /-- Authenticator local view. -/
  auth : AuthView
  /-- Device local view. -/
  device : DeviceView
  /-- Messages genuinely sent by `S` over the TLS 1.3 `S → A` link (`main.tex:149`). -/
  saChannel : Set Term
  /-- Cumulative symbolic knowledge observed by the network adversary. -/
  intruder : Set Term

/-- Initial protocol snapshot immediately after account registration and ERK exchange at
timestamp `t0` (`main.tex:149`). -/
@[expose]
def initSnapshot (cfg : AsopSession) (t0 : ℕ) : ProtocolSnapshot where
  now := t0
  server :=
    { erkWindow := cfg.erkWindow
      erkEpoch := 0
      issuedTotp := none
      registered := none
      issuedLongToken := none
      notifiedAuth := false
      revoked := false
      chainCounter := 0 }
  auth :=
    { erkEpoch := 0
      receivedInit := none
      forwardedToDevice := false
      deviceConnected := none }
  device :=
    { receivedAuthMsg := none
      generatedKey := none
      sentReg := false
      onboarded := none }
  saChannel := ∅
  intruder := cfg.initialIntruder

/-- Labelled actions of the ASOP protocol LTS (`main.tex:149–157`). -/
inductive AsopAction where
  /-- Advance global clock by `dt` seconds. -/
  | tick (dt : ℕ)
  /-- Re-login after ERK expiration to establish a fresh validity window (`main.tex:149`). -/
  | relogin (newDuration : ℕ)
  /-- Step 1: Server generates `T_n` and emits `A^S_p(T_n, S_a)` (`main.tex:150`). -/
  | step1ServerSend
  /-- Step 2: Authenticator processes `A^S_p(tn, sa)` and emits `C_K(sa, S^A_p, σ)`
  (`main.tex:151`). -/
  | step2AuthProcess (tn sa : ℕ)
  /-- Step 3: Device processes `C_K(sa, pkS, sigTok)`, generates `D^S`, and emits
  `pkS(D^S_p || D_u || sigTok)` (`main.tex:152`). -/
  | step3DeviceProcess (sa : ℕ) (pkS sigTok : Term)
  /-- Step 4: Server validates `S^A_p(pkD || u || σ)`, registers `(u, pkD)`, and emits
  `pkD(T_D, S^D_p)` and `A^S_p(u || <connected>)` (`main.tex:153–154`). -/
  | step4ServerValidateAndReply (pkD : KeyId) (u : ℕ)
  /-- Step 5: Device decrypts `D^S_p(td, kSD)` and completes onboarding (`main.tex:154, 157`). -/
  | step5DeviceReceive (td : ℕ) (kSD : KeyId)
  /-- Step 6: Authenticator receives `A^S_p(u || <connected>)` (`main.tex:154`). -/
  | step6AuthReceive (u : ℕ)
  /-- Post-onboarding long-lived token chaining for subsequent API sessions (`main.tex:157`). -/
  | chainToken
  /-- Revocation of `T_D` upon device decommissioning or resale (`main.tex:157`). -/
  | revokeDevice
  deriving DecidableEq, Repr

/-- Single-step operational transition relation for ASOP (`main.tex:149–157`).
When `tlsAuthSA = true`, the server-to-authenticator link enforces TLS 1.3 peer authentication
(`main.tex:149`); all device-facing messages (`step3`, `step4`, `step5`) are always delivered
through the active Dolev-Yao network adversary (`Derivable s.intruder`). -/
inductive AsopStep (cfg : AsopSession) (tlsAuthSA : Bool) :
    ProtocolSnapshot → AsopAction → ProtocolSnapshot → Prop where
  /-- Clock progression. -/
  | tick {s : ProtocolSnapshot} (dt : ℕ) :
      AsopStep cfg tlsAuthSA s (.tick dt) { s with now := s.now + dt }
  /-- Re-login upon ERK expiration (`main.tex:149`). -/
  | relogin {s : ProtocolSnapshot} (newDuration : ℕ)
      (hexp : ¬ s.server.erkWindow.IsValidAt s.now)
      (hnotReg : s.server.registered = none) :
      AsopStep cfg tlsAuthSA s (.relogin newDuration)
        { s with
          server :=
            { s.server with
              erkWindow := ValidityWindow.renew s.now newDuration
              erkEpoch := s.server.erkEpoch + 1
              issuedTotp := none }
          auth :=
            { s.auth with
              erkEpoch := s.auth.erkEpoch + 1
              receivedInit := none
              forwardedToDevice := false } }
  /-- Step 1 (`main.tex:150`): `S → A : A^S_p(T_n, S_a)`. -/
  | step1ServerSend {s : ProtocolSnapshot}
      (herk : s.server.erkWindow.IsValidAt s.now)
      (hepoch : s.server.erkEpoch = s.auth.erkEpoch)
      (hnone : s.server.issuedTotp = none) :
      AsopStep cfg tlsAuthSA s .step1ServerSend
        { s with
          server := { s.server with issuedTotp := some (cfg.totpToken, s.now) }
          saChannel := insert (asopMsg1 cfg.kAS cfg.totpToken cfg.apiAddr) s.saChannel
          intruder := insert (asopMsg1 cfg.kAS cfg.totpToken cfg.apiAddr) s.intruder }
  /-- Step 2 (`main.tex:151`): `A → D : C_K(S_a, S^A_p, A^S_s(S^A_p(T_n)))`. -/
  | step2AuthProcess {s : ProtocolSnapshot} {tn sa : ℕ}
      (herk : s.server.erkWindow.IsValidAt s.now)
      (hepoch : s.server.erkEpoch = s.auth.erkEpoch)
      (hnotFwd : s.auth.forwardedToDevice = false)
      (hmsg : if tlsAuthSA then asopMsg1 cfg.kAS tn sa ∈ s.saChannel
              else Derivable s.intruder (asopMsg1 cfg.kAS tn sa)) :
      AsopStep cfg tlsAuthSA s (.step2AuthProcess tn sa)
        { s with
          auth :=
            { s.auth with
              receivedInit := some (tn, sa)
              forwardedToDevice := true }
          intruder := insert (asopMsg2 cfg.compassKey sa cfg.kSA cfg.kAS tn) s.intruder }
  /-- Step 3 (`main.tex:152`): `D → S : S^A_p(D^S_p || D_u || A^S_s(S^A_p(T_n)))`. -/
  | step3DeviceProcess {s : ProtocolSnapshot} {sa : ℕ} {pkS sigTok : Term}
      (hnotSent : s.device.sentReg = false)
      (hmsg : Derivable s.intruder
        (.senc (.symKey cfg.compassKey) (.pair (.apiAddr sa) (.pair pkS sigTok)))) :
      AsopStep cfg tlsAuthSA s (.step3DeviceProcess sa pkS sigTok)
        { s with
          device :=
            { s.device with
              receivedAuthMsg := some (sa, pkS, sigTok)
              generatedKey := some cfg.kDS
              sentReg := true }
          intruder := insert (asopMsg3 pkS cfg.kDS cfg.deviceUuid sigTok) s.intruder }
  /-- Step 4 (`main.tex:153–154`): Server validates signature and TOTP window, registers `(u, pkD)`,
  emits `pkD(T_D, S^D_p)` to `D` and `A^S_p(u || <connected>)` to `A`. -/
  | step4ServerValidateAndReply {s : ProtocolSnapshot} {tn issueTime : ℕ}
      {pkD : KeyId} {u : ℕ}
      (herk : s.server.erkWindow.IsValidAt s.now)
      (hissued : s.server.issuedTotp = some (tn, issueTime))
      (hnotReg : s.server.registered = none)
      (htotp : TotpValidAt cfg.totpEpoch cfg.totpStep issueTime s.now)
      (hmsg : Derivable s.intruder
        (asopMsg3 (.pubKey cfg.kSA) pkD u (signedEncToken cfg.kAS cfg.kSA tn))) :
      AsopStep cfg tlsAuthSA s (.step4ServerValidateAndReply pkD u)
        { s with
          server :=
            { s.server with
              registered := some (u, pkD)
              issuedLongToken := some (cfg.longToken, cfg.kSD)
              notifiedAuth := true }
          saChannel := insert (asopMsg5 cfg.kAS u) s.saChannel
          intruder :=
            insert (asopMsg4 pkD cfg.longToken cfg.kSD)
              (insert (asopMsg5 cfg.kAS u) s.intruder) }
  /-- Step 5 (`main.tex:154, 157`): Device decrypts `D^S_p(T_D, S^D_p)` and stores credentials. -/
  | step5DeviceReceive {s : ProtocolSnapshot} {kDS : KeyId} {td : ℕ} {kSD : KeyId}
      (hsent : s.device.sentReg = true)
      (hkey : s.device.generatedKey = some kDS)
      (hnone : s.device.onboarded = none)
      (hmsg : Derivable s.intruder (asopMsg4 kDS td kSD)) :
      AsopStep cfg tlsAuthSA s (.step5DeviceReceive td kSD)
        { s with device := { s.device with onboarded := some (td, kSD) } }
  /-- Step 6 (`main.tex:154`): Authenticator receives `A^S_p(u || <connected>)`. -/
  | step6AuthReceive {s : ProtocolSnapshot} {u : ℕ}
      (hnone : s.auth.deviceConnected = none)
      (hmsg : if tlsAuthSA then asopMsg5 cfg.kAS u ∈ s.saChannel
              else Derivable s.intruder (asopMsg5 cfg.kAS u)) :
      AsopStep cfg tlsAuthSA s (.step6AuthReceive u)
        { s with auth := { s.auth with deviceConnected := some u } }
  /-- Chaining the long-lived token `T_D` across subsequent API sessions while unrevoked
  (`main.tex:157`). -/
  | chainToken {s : ProtocolSnapshot}
      (hreg : s.server.registered.isSome = true)
      (htok : s.server.issuedLongToken.isSome = true)
      (hnotRev : s.server.revoked = false) :
      AsopStep cfg tlsAuthSA s .chainToken
        { s with server := { s.server with chainCounter := s.server.chainCounter + 1 } }
  /-- Revoking `T_D` upon device decommissioning or resale (`main.tex:157`). -/
  | revokeDevice {s : ProtocolSnapshot}
      (hreg : s.server.registered.isSome = true)
      (hnotRev : s.server.revoked = false) :
      AsopStep cfg tlsAuthSA s .revokeDevice
        { s with server := { s.server with revoked := true } }

/-- The ASOP protocol packaged as a canonical `Cslib.LTS`. -/
@[expose]
def asopLTS (cfg : AsopSession) (tlsAuthSA : Bool) : Cslib.LTS ProtocolSnapshot AsopAction where
  Tr := AsopStep cfg tlsAuthSA

/-- Single-step monotonicity of adversary knowledge. -/
theorem intruder_mono_of_step {cfg : AsopSession} {tlsAuthSA : Bool}
    {s₁ s₂ : ProtocolSnapshot} {a : AsopAction}
    (hstep : (asopLTS cfg tlsAuthSA).Tr s₁ a s₂) :
    s₁.intruder ⊆ s₂.intruder := by
  cases hstep with
  | tick _ => exact subset_rfl
  | relogin _ _ _ => exact subset_rfl
  | step1ServerSend _ _ _ => exact Set.subset_insert _ _
  | step2AuthProcess _ _ _ _ => exact Set.subset_insert _ _
  | step3DeviceProcess _ _ => exact Set.subset_insert _ _
  | step4ServerValidateAndReply _ _ _ _ _ =>
      exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  | step5DeviceReceive _ _ _ _ => exact subset_rfl
  | step6AuthReceive _ _ => exact subset_rfl
  | chainToken _ _ _ => exact subset_rfl
  | revokeDevice _ _ => exact subset_rfl

/-- Multistep monotonicity of adversary knowledge along any `Cslib.LTS.MTr` execution. -/
theorem intruder_mono_of_mTr {cfg : AsopSession} {tlsAuthSA : Bool}
    {s₁ s₂ : ProtocolSnapshot} {tr : List AsopAction}
    (hmtr : (asopLTS cfg tlsAuthSA).MTr s₁ tr s₂) :
    s₁.intruder ⊆ s₂.intruder := by
  induction hmtr with
  | refl => exact subset_rfl
  | stepL hstep _ ih => exact (intruder_mono_of_step hstep).trans ih

/-- Revocation permanence is a single-step `Cslib.LTS.TrInv` invariant (`main.tex:157`). -/
theorem revoked_trInv (cfg : AsopSession) (tlsAuthSA : Bool) :
    (asopLTS cfg tlsAuthSA).TrInv (fun s ↦ s.server.revoked = true) := by
  intro s₁ a s₂ hstep hrev
  cases hstep <;> first | exact hrev | rfl

/-- Once revoked, `server.revoked = true` holds across every reachable continuation state
(`main.tex:157`). -/
theorem revoked_mTrInv (cfg : AsopSession) (tlsAuthSA : Bool) :
    (asopLTS cfg tlsAuthSA).MTrInv (fun s ↦ s.server.revoked = true) :=
  Cslib.LTS.mtrInv_of_trInv (revoked_trInv cfg tlsAuthSA)

/-- Revocation permanently blocks subsequent `chainToken` transitions (`main.tex:157`). -/
theorem revocation_blocks_chainToken {cfg : AsopSession} {tlsAuthSA : Bool}
    {s₁ s₂ : ProtocolSnapshot} {tr : List AsopAction}
    (hrev : s₁.server.revoked = true)
    (hmtr : (asopLTS cfg tlsAuthSA).MTr s₁ tr s₂)
    {s₃ : ProtocolSnapshot} :
    ¬ (asopLTS cfg tlsAuthSA).Tr s₂ .chainToken s₃ := by
  have hrev₂ : s₂.server.revoked = true := revoked_mTrInv cfg tlsAuthSA s₁ tr s₂ hmtr hrev
  intro hstep
  cases hstep with
  | chainToken _ _ hnotRev =>
      rw [hrev₂] at hnotRev
      exact Bool.noConfusion hnotRev

/-- Expired Ephemeral Root Keys block Step 1, Step 2, and Step 4 (`main.tex:149`). -/
theorem erk_expired_blocks_onboarding {cfg : AsopSession} {tlsAuthSA : Bool}
    {s : ProtocolSnapshot}
    (hexp : ¬ s.server.erkWindow.IsValidAt s.now) :
    (∀ s', ¬ (asopLTS cfg tlsAuthSA).Tr s .step1ServerSend s') ∧
    (∀ tn sa s', ¬ (asopLTS cfg tlsAuthSA).Tr s (.step2AuthProcess tn sa) s') ∧
    (∀ pkD u s', ¬ (asopLTS cfg tlsAuthSA).Tr s (.step4ServerValidateAndReply pkD u) s') := by
  refine ⟨?_, ?_, ?_⟩
  · intro s' hstep
    cases hstep with
    | step1ServerSend herk _ _ => exact hexp herk
  · intro tn sa s' hstep
    cases hstep with
    | step2AuthProcess herk _ _ _ => exact hexp herk
  · intro pkD u s' hstep
    cases hstep with
    | step4ServerValidateAndReply herk _ _ _ _ => exact hexp herk

/-- Once `s.now ≥ issueTime + cfg.totpStep` (in particular after 30 seconds for RFC 6238
`defaultTotpStep`), the server rejects Step 4 device registration (`main.tex:150, 153`). -/
theorem totp_expired_blocks_registration {cfg : AsopSession} {tlsAuthSA : Bool}
    {s : ProtocolSnapshot} {tn issueTime : ℕ}
    (hissued : s.server.issuedTotp = some (tn, issueTime))
    (hexp : issueTime + cfg.totpStep ≤ s.now)
    (pkD : KeyId) (u : ℕ) (s' : ProtocolSnapshot) :
    ¬ (asopLTS cfg tlsAuthSA).Tr s (.step4ServerValidateAndReply pkD u) s' := by
  intro hstep
  cases hstep with
  | step4ServerValidateAndReply _ hiss' _ htotp _ =>
      rw [hissued] at hiss'
      injection hiss' with heq
      have htime : issueTime = _ := congrArg Prod.snd heq
      subst htime
      exact not_totpValidAt_of_add_le hexp htotp

/-- If `s.now < issueTime`, the server rejects premature Step 4 device registration. -/
theorem totp_premature_blocks_registration {cfg : AsopSession} {tlsAuthSA : Bool}
    {s : ProtocolSnapshot} {tn issueTime : ℕ}
    (hissued : s.server.issuedTotp = some (tn, issueTime))
    (hlt : s.now < issueTime)
    (pkD : KeyId) (u : ℕ) (s' : ProtocolSnapshot) :
    ¬ (asopLTS cfg tlsAuthSA).Tr s (.step4ServerValidateAndReply pkD u) s' := by
  intro hstep
  cases hstep with
  | step4ServerValidateAndReply _ hiss' _ htotp _ =>
      rw [hissued] at hiss'
      injection hiss' with heq
      have htime : issueTime = _ := congrArg Prod.snd heq
      subst htime
      exact not_totpValidAt_of_lt hlt htotp

end Papers.arxiv_2403_13020

end
