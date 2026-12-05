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

public import Papers.arxiv_2403_13020.Protocol

/-!
# Functional Correctness, Symbolic Security Proofs, and Sharp Active Attacks for ASOP

Establishes both the positive functional/security guarantees and exact sharp active-attacker
counterexamples for the five-message ASOP protocol (`arXiv:2403.13020`, Section 3.3,
`main.tex`, lines 149–158) on `Cslib.LTS`.

## Main definitions

- `Papers.arxiv_2403_13020.honestTrace`: six-action honest onboarding trace (`main.tex:150–154`).
- `Papers.arxiv_2403_13020.TotpSafe`: Dolev-Yao secrecy invariant for `T_n` even under
  compromised `C_K` and `D^S_s`.
- `Papers.arxiv_2403_13020.FullDyInv`: joint active Dolev-Yao invariant under uncompromised
  `(A^S_s, S^A_s, D^S_s, C_K)` and TLS 1.3 authentication on `S ↔ A`, parameterized by
  `secretPkD : Bool`.

## Main results

- `Papers.arxiv_2403_13020.honest_onboarding_mTr` and `honest_onboarding_in_traces`: honest
  execution establishes matching dedicated key pairs `(D^S_s, D^S_p)`, `(S^D_s, S^D_p)` and
  long-lived token `T_D` (`main.tex:157`).
- `Papers.arxiv_2403_13020.relogin_enables_onboarding_after_expiry`: ERK re-login recovers
  onboarding after expiration (`main.tex:149`).
- `Papers.arxiv_2403_13020.transient_token_secrecy`: blind Dolev-Yao secrecy of `T_n` even when
  `C_K`, `D^S_s`, and `S ↔ A` transport authentication are compromised.
- `Papers.arxiv_2403_13020.signed_token_secrecy`, `server_registration_authentic`,
  `long_lived_token_secrecy`, `auth_connected_authentic`: full active Dolev-Yao secrecy and
  authentication guarantees under uncompromised `(A^S_s, S^A_s, D^S_s, C_K)` and TLS 1.3.
- `Papers.arxiv_2403_13020.device_onboarding_authentic_of_secret_pkD`: device-side server key
  authenticity when `D^S_p` is not initially public.
- `Papers.arxiv_2403_13020.attack_server_spoofing_when_devPubKey_public`: active spoofing of
  unsigned Message 4 (`main.tex:154`) whenever `D^S_p` is public.
- `Papers.arxiv_2403_13020.attack_key_substitution_when_compassKey_compromised`: active key
  substitution and `T_D` compromise when `C_K` is compromised (`main.tex:151–154`).
- `Papers.arxiv_2403_13020.attack_fake_connected_without_tls`: active spoofing of unsigned
  Message 5 (`main.tex:154`) when `S ↔ A` TLS authentication is absent.
-/

public section

namespace Papers.arxiv_2403_13020

/-! ### Honest Execution and Re-Login Recovery -/

/-- The six-action honest onboarding trace corresponding to Steps 1–5 of Section 3.3
(`main.tex:150–154`). -/
@[expose]
def honestTrace (cfg : AsopSession) : List AsopAction :=
  [ .step1ServerSend,
    .step2AuthProcess cfg.totpToken cfg.apiAddr,
    .step3DeviceProcess cfg.apiAddr (.pubKey cfg.kSA)
      (signedEncToken cfg.kAS cfg.kSA cfg.totpToken),
    .step4ServerValidateAndReply cfg.kDS cfg.deviceUuid,
    .step5DeviceReceive cfg.longToken cfg.kSD,
    .step6AuthReceive cfg.deviceUuid ]

private def afterStep1 (cfg : AsopSession) (s0 : ProtocolSnapshot) : ProtocolSnapshot :=
  { s0 with
    server := { s0.server with issuedTotp := some (cfg.totpToken, s0.now) }
    saChannel := insert (asopMsg1 cfg.kAS cfg.totpToken cfg.apiAddr) s0.saChannel
    intruder := insert (asopMsg1 cfg.kAS cfg.totpToken cfg.apiAddr) s0.intruder }

private def afterStep2 (cfg : AsopSession) (s1 : ProtocolSnapshot) : ProtocolSnapshot :=
  { s1 with
    auth :=
      { s1.auth with
        receivedInit := some (cfg.totpToken, cfg.apiAddr)
        forwardedToDevice := true }
    intruder := insert (asopMsg2 cfg.compassKey cfg.apiAddr cfg.kSA cfg.kAS cfg.totpToken)
      s1.intruder }

private def afterStep3 (cfg : AsopSession) (s2 : ProtocolSnapshot) : ProtocolSnapshot :=
  { s2 with
    device :=
      { s2.device with
        receivedAuthMsg := some
          (cfg.apiAddr, .pubKey cfg.kSA, signedEncToken cfg.kAS cfg.kSA cfg.totpToken)
        generatedKey := some cfg.kDS
        sentReg := true }
    intruder := insert
      (asopMsg3 (.pubKey cfg.kSA) cfg.kDS cfg.deviceUuid
        (signedEncToken cfg.kAS cfg.kSA cfg.totpToken))
      s2.intruder }

private theorem honest_steps12 (cfg : AsopSession) (tlsAuthSA : Bool)
    (s0 : ProtocolSnapshot)
    (herk : s0.server.erkWindow.IsValidAt s0.now)
    (hepoch : s0.server.erkEpoch = s0.auth.erkEpoch)
    (hiss : s0.server.issuedTotp = none)
    (hfwd : s0.auth.forwardedToDevice = false) :
    (asopLTS cfg tlsAuthSA).Tr s0 .step1ServerSend (afterStep1 cfg s0) ∧
    (asopLTS cfg tlsAuthSA).Tr (afterStep1 cfg s0)
      (.step2AuthProcess cfg.totpToken cfg.apiAddr) (afterStep2 cfg (afterStep1 cfg s0)) := by
  have h1 : (asopLTS cfg tlsAuthSA).Tr s0 .step1ServerSend (afterStep1 cfg s0) :=
    AsopStep.step1ServerSend herk hepoch hiss
  have h2msg : if tlsAuthSA
      then asopMsg1 cfg.kAS cfg.totpToken cfg.apiAddr ∈ (afterStep1 cfg s0).saChannel
      else Derivable (afterStep1 cfg s0).intruder
        (asopMsg1 cfg.kAS cfg.totpToken cfg.apiAddr) := by
    cases tlsAuthSA
    · exact Derivable.mem (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
  exact ⟨h1, AsopStep.step2AuthProcess herk hepoch hfwd h2msg⟩

private theorem honest_step3 (cfg : AsopSession) (tlsAuthSA : Bool)
    (s0 : ProtocolSnapshot) (hsent : s0.device.sentReg = false) :
    (asopLTS cfg tlsAuthSA).Tr (afterStep2 cfg (afterStep1 cfg s0))
      (.step3DeviceProcess cfg.apiAddr (.pubKey cfg.kSA)
        (signedEncToken cfg.kAS cfg.kSA cfg.totpToken))
      (afterStep3 cfg (afterStep2 cfg (afterStep1 cfg s0))) :=
  AsopStep.step3DeviceProcess hsent (Derivable.mem (Set.mem_insert _ _))

private theorem honest_onboarding_from_state (cfg : AsopSession) (tlsAuthSA : Bool)
    (s0 : ProtocolSnapshot)
    (herk : s0.server.erkWindow.IsValidAt s0.now)
    (hepoch : s0.server.erkEpoch = s0.auth.erkEpoch)
    (hstep : 0 < cfg.totpStep) (ht0 : cfg.totpEpoch ≤ s0.now)
    (hiss : s0.server.issuedTotp = none)
    (hreg : s0.server.registered = none)
    (hfwd : s0.auth.forwardedToDevice = false)
    (hconn : s0.auth.deviceConnected = none)
    (hsent : s0.device.sentReg = false)
    (honb : s0.device.onboarded = none) :
    ∃ sFinal : ProtocolSnapshot,
      (asopLTS cfg tlsAuthSA).MTr s0 (honestTrace cfg) sFinal ∧
      sFinal.server.erkEpoch = s0.server.erkEpoch ∧
      sFinal.auth.erkEpoch = s0.auth.erkEpoch ∧
      sFinal.server.registered = some (cfg.deviceUuid, cfg.kDS) ∧
      sFinal.server.issuedLongToken = some (cfg.longToken, cfg.kSD) ∧
      sFinal.device.generatedKey = some cfg.kDS ∧
      sFinal.device.onboarded = some (cfg.longToken, cfg.kSD) ∧
      sFinal.auth.deviceConnected = some cfg.deviceUuid := by
  obtain ⟨h1, h2⟩ := honest_steps12 cfg tlsAuthSA s0 herk hepoch hiss hfwd
  have h3 := honest_step3 cfg tlsAuthSA s0 hsent
  let s3 := afterStep3 cfg (afterStep2 cfg (afterStep1 cfg s0))
  let s4 : ProtocolSnapshot :=
    { s3 with
      server :=
        { s3.server with
          registered := some (cfg.deviceUuid, cfg.kDS)
          issuedLongToken := some (cfg.longToken, cfg.kSD)
          notifiedAuth := true }
      saChannel := insert (asopMsg5 cfg.kAS cfg.deviceUuid) s3.saChannel
      intruder :=
        insert (asopMsg4 cfg.kDS cfg.longToken cfg.kSD)
          (insert (asopMsg5 cfg.kAS cfg.deviceUuid) s3.intruder) }
  let s5 : ProtocolSnapshot :=
    { s4 with device := { s4.device with onboarded := some (cfg.longToken, cfg.kSD) } }
  let s6 : ProtocolSnapshot :=
    { s5 with auth := { s5.auth with deviceConnected := some cfg.deviceUuid } }
  have h4 : (asopLTS cfg tlsAuthSA).Tr s3
      (.step4ServerValidateAndReply cfg.kDS cfg.deviceUuid) s4 :=
    AsopStep.step4ServerValidateAndReply herk rfl hreg (totpValidAt_self hstep ht0)
      (Derivable.mem (Set.mem_insert _ _))
  have h5 : (asopLTS cfg tlsAuthSA).Tr s4 (.step5DeviceReceive cfg.longToken cfg.kSD) s5 :=
    AsopStep.step5DeviceReceive rfl rfl honb (Derivable.mem (Set.mem_insert _ _))
  have h6msg : if tlsAuthSA
      then asopMsg5 cfg.kAS cfg.deviceUuid ∈ s5.saChannel
      else Derivable s5.intruder (asopMsg5 cfg.kAS cfg.deviceUuid) := by
    cases tlsAuthSA
    · exact Derivable.mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert _ _
  have h6 : (asopLTS cfg tlsAuthSA).Tr s5 (.step6AuthReceive cfg.deviceUuid) s6 :=
    AsopStep.step6AuthReceive hconn h6msg
  exact ⟨s6, .stepL h1 (.stepL h2 (.stepL h3 (.stepL h4 (.stepL h5 (.stepL h6 .refl))))),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Functional completion theorem (`main.tex:149–157`): under a valid ERK window and positive
RFC 6238 TOTP step, an honest 6-step `Cslib.LTS.MTr` execution reaches a state in which `D` and
`S` share matching dedicated key pairs `(D^S_s, D^S_p)` and `(S^D_s, S^D_p)` plus the long-lived
token `T_D`, `S` has registered `(D_u, D^S_p)`, and `A` has received `<connected>`. -/
theorem honest_onboarding_mTr (cfg : AsopSession) (tlsAuthSA : Bool) (t0 : ℕ)
    (herk : cfg.erkWindow.IsValidAt t0)
    (hstep : 0 < cfg.totpStep)
    (ht0 : cfg.totpEpoch ≤ t0) :
    ∃ sFinal : ProtocolSnapshot,
      (asopLTS cfg tlsAuthSA).MTr (initSnapshot cfg t0) (honestTrace cfg) sFinal ∧
      sFinal.server.registered = some (cfg.deviceUuid, cfg.kDS) ∧
      sFinal.server.issuedLongToken = some (cfg.longToken, cfg.kSD) ∧
      sFinal.device.generatedKey = some cfg.kDS ∧
      sFinal.device.onboarded = some (cfg.longToken, cfg.kSD) ∧
      sFinal.auth.deviceConnected = some cfg.deviceUuid := by
  obtain ⟨sFinal, hmtr, _, _, hreg, hlt, hgk, honb, hconn⟩ :=
    honest_onboarding_from_state cfg tlsAuthSA (initSnapshot cfg t0) herk rfl hstep ht0
      rfl rfl rfl rfl rfl rfl
  exact ⟨sFinal, hmtr, hreg, hlt, hgk, honb, hconn⟩

/-- The honest onboarding trace belongs to `Cslib.LTS.traces (initSnapshot cfg t0)`. -/
theorem honest_onboarding_in_traces (cfg : AsopSession) (tlsAuthSA : Bool) (t0 : ℕ)
    (herk : cfg.erkWindow.IsValidAt t0)
    (hstep : 0 < cfg.totpStep)
    (ht0 : cfg.totpEpoch ≤ t0) :
    honestTrace cfg ∈ (asopLTS cfg tlsAuthSA).traces (initSnapshot cfg t0) := by
  obtain ⟨sFinal, hmtr, _⟩ := honest_onboarding_mTr cfg tlsAuthSA t0 herk hstep ht0
  exact Cslib.LTS.traces_in hmtr

/-- Re-login recovery (`main.tex:149`): if the initial Ephemeral Root Key window is expired at
`t0`, executing `relogin newDuration` renews the ERK window and enables full honest onboarding. -/
theorem relogin_enables_onboarding_after_expiry (cfg : AsopSession) (tlsAuthSA : Bool)
    (t0 newDuration : ℕ)
    (hexp : ¬ cfg.erkWindow.IsValidAt t0)
    (hstep : 0 < cfg.totpStep)
    (ht0 : cfg.totpEpoch ≤ t0) :
    ∃ sFinal : ProtocolSnapshot,
      (asopLTS cfg tlsAuthSA).MTr (initSnapshot cfg t0)
        (.relogin newDuration :: honestTrace cfg) sFinal ∧
      sFinal.server.erkEpoch = 1 ∧
      sFinal.auth.erkEpoch = 1 ∧
      sFinal.server.registered = some (cfg.deviceUuid, cfg.kDS) ∧
      sFinal.device.onboarded = some (cfg.longToken, cfg.kSD) ∧
      sFinal.auth.deviceConnected = some cfg.deviceUuid := by
  let sRel : ProtocolSnapshot :=
    { initSnapshot cfg t0 with
      server :=
        { (initSnapshot cfg t0).server with
          erkWindow := ValidityWindow.renew t0 newDuration
          erkEpoch := 1
          issuedTotp := none }
      auth :=
        { (initSnapshot cfg t0).auth with
          erkEpoch := 1
          receivedInit := none
          forwardedToDevice := false } }
  have hrel : (asopLTS cfg tlsAuthSA).Tr (initSnapshot cfg t0) (.relogin newDuration) sRel :=
    AsopStep.relogin newDuration hexp rfl
  obtain ⟨sFinal, hmtr, hse, hae, hreg, _, _, honb, hconn⟩ :=
    honest_onboarding_from_state cfg tlsAuthSA sRel
      (ValidityWindow.isValidAt_renew t0 newDuration) rfl hstep ht0
      rfl rfl rfl rfl rfl rfl
  exact ⟨sFinal, .stepL hrel hmtr, hse, hae, hreg, honb, hconn⟩

/-! ### Blind Secrecy of Transient Token `T_n` (Even Under Compromised `C_K` and `D^S_s`) -/

/-- Secrecy predicate for the transient TOTP token `T_n`: protects only `A^S_s` and `S^A_s`
(making no secrecy assumption on `C_K`, `D^S_s`, or `S^D_s`). -/
@[expose]
def TotpSafe (cfg : AsopSession) (t : Term) : Prop :=
  GenSafe (fun u ↦ u = .transientToken cfg.totpToken)
    (fun k ↦ k = cfg.kAS ∨ k = cfg.kSA)
    (fun _ ↦ False)
    (fun _ _ ↦ True)
    (fun _ _ ↦ False) t

private theorem totpForb_closed (cfg : AsopSession) :
    ForbiddenClosed (fun u ↦ u = .transientToken cfg.totpToken)
      (fun k ↦ k = cfg.kAS ∨ k = cfg.kSA)
      (fun _ ↦ False)
      (fun _ _ ↦ True)
      (fun _ _ ↦ False) where
  pair_safe _ _ _ _ h := Term.noConfusion h
  aenc_safe _ _ _ _ h := Term.noConfusion h
  senc_safe _ _ _ _ h := Term.noConfusion h
  sign_safe _ _ _ _ h := Term.noConfusion h

private theorem totpSafe_trInv (cfg : AsopSession) (tlsAuthSA : Bool) :
    (asopLTS cfg tlsAuthSA).TrInv (fun s ↦ ∀ t ∈ s.intruder, TotpSafe cfg t) := by
  intro s₁ a s₂ hstep hinv
  cases hstep with
  | tick _ => exact hinv
  | relogin _ _ _ => exact hinv
  | step5DeviceReceive _ _ _ _ => exact hinv
  | step6AuthReceive _ _ => exact hinv
  | chainToken _ _ _ => exact hinv
  | revokeDevice _ _ => exact hinv
  | step1ServerSend _ _ _ =>
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht'
      · exact ⟨Term.noConfusion, Or.inl ⟨Or.inl rfl, trivial⟩⟩
      · exact hinv t ht'
  | step2AuthProcess _ _ _ _ =>
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht'
      · refine ⟨Term.noConfusion, Or.inr ⟨not_false, Term.noConfusion, Term.noConfusion,
          Term.noConfusion, Term.noConfusion, Term.noConfusion,
          ⟨Term.noConfusion, Or.inl ⟨Or.inr rfl, trivial⟩⟩⟩⟩
      · exact hinv t ht'
  | @step3DeviceProcess sa pkS sigTok _ hmsg =>
      have hsmsg : TotpSafe cfg
          (.senc (.symKey cfg.compassKey) (.pair (.apiAddr sa) (.pair pkS sigTok))) :=
        derivable_genSafe (totpForb_closed cfg) hinv hmsg
      have hsig : TotpSafe cfg sigTok := by
        rcases hsmsg.2 with ⟨hf, _⟩ | ⟨_, hpair⟩
        · exact hf.elim
        · exact hpair.2.2.2.2
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht'
      · refine ⟨Term.noConfusion, ?_⟩
        have hbody : TotpSafe cfg
            (.pair (.pubKey cfg.kDS) (.pair (.uuid cfg.deviceUuid) sigTok)) :=
          ⟨Term.noConfusion, Term.noConfusion, Term.noConfusion, Term.noConfusion, hsig⟩
        cases pkS with
        | pubKey k => exact Or.inr ⟨Term.noConfusion, hbody⟩
        | _ => exact hbody
      · exact hinv t ht'
  | step4ServerValidateAndReply _ _ _ _ _ =>
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht₁
      · refine ⟨Term.noConfusion, Or.inr ⟨Term.noConfusion,
          Term.noConfusion, Term.noConfusion, Term.noConfusion⟩⟩
      · rcases Set.mem_insert_iff.mp ht₁ with rfl | ht₂
        · exact ⟨Term.noConfusion, Or.inl ⟨Or.inl rfl, trivial⟩⟩
        · exact hinv t ht₂

/-- Blind secrecy of the transient TOTP token `T_n` (`main.tex:150–153`): in every state reachable
in the full active Dolev-Yao LTS (for either `tlsAuthSA = true` or `tlsAuthSA = false`), the
adversary cannot derive `T_n`, even if `C_K`, `D^S_s`, and `S^D_s` are all compromised. -/
theorem transient_token_secrecy {cfg : AsopSession} {tlsAuthSA : Bool} {t0 : ℕ}
    {s : ProtocolSnapshot}
    (hinit : ∀ t ∈ cfg.initialIntruder, TotpSafe cfg t)
    (hreach : (asopLTS cfg tlsAuthSA).CanReach (initSnapshot cfg t0) s) :
    ¬ Derivable s.intruder (.transientToken cfg.totpToken) := by
  obtain ⟨tr, hmtr⟩ := hreach
  have hinv := Cslib.LTS.mtrInv_of_trInv (totpSafe_trInv cfg tlsAuthSA) _ tr _ hmtr hinit
  exact not_derivable_of_genSafe (totpForb_closed cfg) hinv rfl

/-! ### Full Active Dolev-Yao Secrecy and Authentication (Uncompromised `A^S, S^A, D^S, C_K`) -/

/-- Forbidden secret terms protected under the full active Dolev-Yao threat model: `T_n`, `T_D`,
and the authenticator's signed encrypted token `A^S_s(S^A_p(T_n))`. -/
@[expose]
def FullForb (cfg : AsopSession) (t : Term) : Prop :=
  t = .transientToken cfg.totpToken ∨
  t = .longLivedToken cfg.longToken ∨
  t = signedEncToken cfg.kAS cfg.kSA cfg.totpToken

/-- Uncompromised asymmetric key identifiers in the full active Dolev-Yao model. -/
@[expose]
def FullUncompAsym (cfg : AsopSession) (k : KeyId) : Prop :=
  k = cfg.kAS ∨ k = cfg.kSA ∨ k = cfg.kDS

/-- Allowed asymmetric ciphertext payloads produced by honest roles at snapshot `s`. -/
@[expose]
def FullAllowedAenc (cfg : AsopSession) (s : ProtocolSnapshot) (k : KeyId) (m : Term) : Prop :=
  (k = cfg.kAS ∧
    (m = .pair (.transientToken cfg.totpToken) (.apiAddr cfg.apiAddr) ∨
     m = .pair (.uuid cfg.deviceUuid) .connectedTag)) ∨
  (k = cfg.kSA ∧ s.device.sentReg = true ∧
    m = .pair (.pubKey cfg.kDS)
      (.pair (.uuid cfg.deviceUuid) (signedEncToken cfg.kAS cfg.kSA cfg.totpToken))) ∨
  (k = cfg.kDS ∧ s.server.registered = some (cfg.deviceUuid, cfg.kDS) ∧
    m = .pair (.longLivedToken cfg.longToken) (.pubKey cfg.kSD))

/-- Allowed symmetric ciphertext payloads under `C_K` produced by the honest authenticator. -/
@[expose]
def FullAllowedSenc (cfg : AsopSession) (sid : ℕ) (m : Term) : Prop :=
  sid = cfg.compassKey ∧
  m = .pair (.apiAddr cfg.apiAddr)
    (.pair (.pubKey cfg.kSA) (signedEncToken cfg.kAS cfg.kSA cfg.totpToken))

/-- Joint active Dolev-Yao reachability invariant for `asopLTS cfg true` (parameterized by an
extra boolean `secretPkD` indicating whether `D^S_p` itself is also confidential). -/
structure FullDyInv (cfg : AsopSession) (secretPkD : Bool) (s : ProtocolSnapshot) : Prop where
  /-- Every term in intruder knowledge satisfies `GenSafe`. -/
  intruder_safe : ∀ t ∈ s.intruder,
    GenSafe (fun u ↦ FullForb cfg u ∨ (secretPkD = true ∧ u = .pubKey cfg.kDS))
      (FullUncompAsym cfg)
      (fun sid ↦ sid = cfg.compassKey)
      (FullAllowedAenc cfg s)
      (FullAllowedSenc cfg) t
  /-- Every message on the authenticated TLS 1.3 `S → A` channel is an honest Message 1 or
  an honest Message 5 emitted after registering `(D_u, D^S_p)`. -/
  sa_channel_exact : ∀ t ∈ s.saChannel,
    t = asopMsg1 cfg.kAS cfg.totpToken cfg.apiAddr ∨
      (s.server.registered = some (cfg.deviceUuid, cfg.kDS) ∧
       t = asopMsg5 cfg.kAS cfg.deviceUuid)
  /-- Any TOTP token recorded as issued by the server is `cfg.totpToken`. -/
  issued_totp_exact : ∀ tn ts, s.server.issuedTotp = some (tn, ts) → tn = cfg.totpToken
  /-- Any device key recorded by the device is `cfg.kDS`. -/
  generated_key_exact : ∀ k, s.device.generatedKey = some k → k = cfg.kDS
  /-- Any device registered by the server is the honest `(D_u, D^S_p)` after `D` sent Step 3. -/
  registered_exact : ∀ u pkD, s.server.registered = some (u, pkD) →
    u = cfg.deviceUuid ∧ pkD = cfg.kDS ∧ s.device.sentReg = true
  /-- Any `<connected>` notification accepted by `A` matches `D_u` after `S` registered `D`. -/
  connected_exact : ∀ u, s.auth.deviceConnected = some u →
    u = cfg.deviceUuid ∧ s.server.registered = some (cfg.deviceUuid, cfg.kDS)
  /-- When `secretPkD = true`, any onboarding credentials accepted by `D` are the honest
  `(T_D, S^D_p)` after `S` registered `(D_u, D^S_p)`. -/
  onboarded_exact : secretPkD = true → ∀ td kSD, s.device.onboarded = some (td, kSD) →
    td = cfg.longToken ∧ kSD = cfg.kSD ∧ s.server.registered = some (cfg.deviceUuid, cfg.kDS)

private theorem fullForb_closed (cfg : AsopSession) (secretPkD : Bool) (s : ProtocolSnapshot) :
    ForbiddenClosed (fun u ↦ FullForb cfg u ∨ (secretPkD = true ∧ u = .pubKey cfg.kDS))
      (FullUncompAsym cfg)
      (fun sid ↦ sid = cfg.compassKey)
      (FullAllowedAenc cfg s)
      (FullAllowedSenc cfg) where
  pair_safe _ _ _ _ h := by
    rcases h with (h | h | h) | ⟨_, h⟩ <;> exact Term.noConfusion h
  aenc_safe _ _ _ _ h := by
    rcases h with (h | h | h) | ⟨_, h⟩ <;> exact Term.noConfusion h
  senc_safe _ _ _ _ h := by
    rcases h with (h | h | h) | ⟨_, h⟩ <;> exact Term.noConfusion h
  sign_safe sk m hsk _ h := by
    rcases h with (h | h | h) | ⟨_, h⟩
    · exact Term.noConfusion h
    · exact Term.noConfusion h
    · injection h with hskEq _
      subst hskEq
      exact hsk.1 (Or.inl rfl)
    · exact Term.noConfusion h

private theorem fullAllowedAenc_mono (cfg : AsopSession) {s₁ s₂ : ProtocolSnapshot}
    (hsent : s₁.device.sentReg = true → s₂.device.sentReg = true)
    (hreg : s₁.server.registered = some (cfg.deviceUuid, cfg.kDS) →
      s₂.server.registered = some (cfg.deviceUuid, cfg.kDS))
    {k : KeyId} {m : Term} (h : FullAllowedAenc cfg s₁ k m) :
    FullAllowedAenc cfg s₂ k m := by
  rcases h with h1 | ⟨hk, hs, hm⟩ | ⟨hk, hr, hm⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨hk, hsent hs, hm⟩)
  · exact Or.inr (Or.inr ⟨hk, hreg hr, hm⟩)

private theorem fullDyInv_of_unchanged {cfg : AsopSession} {secretPkD : Bool}
    {s₁ s₂ : ProtocolSnapshot}
    (hinv : FullDyInv cfg secretPkD s₁)
    (hintr : s₂.intruder = s₁.intruder)
    (hsa : s₂.saChannel = s₁.saChannel)
    (hiss : s₂.server.issuedTotp = s₁.server.issuedTotp)
    (hreg : s₂.server.registered = s₁.server.registered)
    (hgk : s₂.device.generatedKey = s₁.device.generatedKey)
    (hsent : s₂.device.sentReg = s₁.device.sentReg)
    (honb : s₂.device.onboarded = s₁.device.onboarded)
    (hconn : s₂.auth.deviceConnected = s₁.auth.deviceConnected) :
    FullDyInv cfg secretPkD s₂ where
  intruder_safe t ht := by
    rw [hintr] at ht
    exact GenSafe.mono_allowed
      (fun _ _ h ↦ fullAllowedAenc_mono cfg (fun hs ↦ hsent.symm ▸ hs)
        (fun hr ↦ hreg.symm ▸ hr) h)
      (fun _ _ h ↦ h) (hinv.intruder_safe t ht)
  sa_channel_exact t ht := by
    rw [hsa] at ht
    rw [hreg]
    exact hinv.sa_channel_exact t ht
  issued_totp_exact tn ts h := by
    rw [hiss] at h
    exact hinv.issued_totp_exact tn ts h
  generated_key_exact k h := by
    rw [hgk] at h
    exact hinv.generated_key_exact k h
  registered_exact u pkD h := by
    rw [hreg] at h
    rw [hsent]
    exact hinv.registered_exact u pkD h
  connected_exact u h := by
    rw [hconn] at h
    rw [hreg]
    exact hinv.connected_exact u h
  onboarded_exact hsp td kSD h := by
    rw [honb] at h
    rw [hreg]
    exact hinv.onboarded_exact hsp td kSD h

private theorem fullDyInv_trInv (cfg : AsopSession) (secretPkD : Bool) :
    (asopLTS cfg true).TrInv (FullDyInv cfg secretPkD) := by
  intro s₁ a s₂ hstep hinv
  cases hstep with
  | tick _ =>
      exact fullDyInv_of_unchanged hinv rfl rfl rfl rfl rfl rfl rfl rfl
  | chainToken _ _ _ =>
      exact fullDyInv_of_unchanged hinv rfl rfl rfl rfl rfl rfl rfl rfl
  | revokeDevice _ _ =>
      exact fullDyInv_of_unchanged hinv rfl rfl rfl rfl rfl rfl rfl rfl
  | relogin _ _ _ =>
      refine
        { intruder_safe := fun t ht ↦ GenSafe.mono_allowed
            (fun _ _ h ↦ fullAllowedAenc_mono cfg id id h) (fun _ _ h ↦ h)
            (hinv.intruder_safe t ht)
          sa_channel_exact := hinv.sa_channel_exact
          issued_totp_exact := fun _ _ h ↦ nomatch h
          generated_key_exact := hinv.generated_key_exact
          registered_exact := hinv.registered_exact
          connected_exact := hinv.connected_exact
          onboarded_exact := hinv.onboarded_exact }
  | step1ServerSend _ _ _ =>
      refine
        { intruder_safe := ?_
          sa_channel_exact := ?_
          issued_totp_exact := ?_
          generated_key_exact := hinv.generated_key_exact
          registered_exact := hinv.registered_exact
          connected_exact := hinv.connected_exact
          onboarded_exact := hinv.onboarded_exact }
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht'
        · refine ⟨?_, Or.inl ⟨Or.inl rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
          rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
        · exact hinv.intruder_safe t ht'
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht'
        · exact Or.inl rfl
        · exact hinv.sa_channel_exact t ht'
      · intro tn ts h
        injection h with heq
        exact (congrArg Prod.fst heq).symm
  | @step2AuthProcess tn sa _ _ _ hmsg =>
      have hmsg' : asopMsg1 cfg.kAS tn sa ∈ s₁.saChannel := hmsg
      have hEq : tn = cfg.totpToken ∧ sa = cfg.apiAddr := by
        rcases hinv.sa_channel_exact _ hmsg' with h1 | ⟨_, h5⟩
        · injection h1 with _ hp
          injection hp with htn hsa
          injection htn with htn'
          injection hsa with hsa'
          exact ⟨htn', hsa'⟩
        · injection h5 with _ hp
          injection hp with hbad _
          exact Term.noConfusion hbad
      rcases hEq with ⟨rfl, rfl⟩
      refine
        { intruder_safe := ?_
          sa_channel_exact := hinv.sa_channel_exact
          issued_totp_exact := hinv.issued_totp_exact
          generated_key_exact := hinv.generated_key_exact
          registered_exact := hinv.registered_exact
          connected_exact := hinv.connected_exact
          onboarded_exact := hinv.onboarded_exact }
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht'
        · refine ⟨?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
          rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
        · exact hinv.intruder_safe t ht'
  | @step3DeviceProcess sa pkS sigTok _ hmsg =>
      have hall := allowedSenc_of_derivable (fullForb_closed cfg secretPkD s₁)
        hinv.intruder_safe rfl hmsg
      have hpair : sa = cfg.apiAddr ∧ pkS = .pubKey cfg.kSA ∧
          sigTok = signedEncToken cfg.kAS cfg.kSA cfg.totpToken := by
        rcases hall with ⟨_, hbody⟩
        injection hbody with hsa hrest
        injection hsa with hsa'
        injection hrest with hpk hsig
        exact ⟨hsa', hpk, hsig⟩
      rcases hpair with ⟨rfl, rfl, rfl⟩
      refine
        { intruder_safe := ?_
          sa_channel_exact := hinv.sa_channel_exact
          issued_totp_exact := hinv.issued_totp_exact
          generated_key_exact := fun k hk ↦ by injection hk with heq; exact heq.symm
          registered_exact := fun u pkD hr ↦ by
            obtain ⟨hu, hpk, _⟩ := hinv.registered_exact u pkD hr
            exact ⟨hu, hpk, rfl⟩
          connected_exact := hinv.connected_exact
          onboarded_exact := hinv.onboarded_exact }
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht'
        · refine ⟨?_, Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩
          rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
        · refine GenSafe.mono_allowed ?_ (fun _ _ h ↦ h) (hinv.intruder_safe t ht')
          intro _ _ h
          apply fullAllowedAenc_mono cfg _ _ h
          · exact fun _ ↦ rfl
          · exact fun hr ↦ hr
  | @step4ServerValidateAndReply tn issueTime pkD u _ hiss hnotReg _ hmsg =>
      have htn : tn = cfg.totpToken := hinv.issued_totp_exact tn issueTime hiss
      subst htn
      have hnotSafe : ¬ GenSafe
          (fun w ↦ FullForb cfg w ∨ (secretPkD = true ∧ w = .pubKey cfg.kDS))
          (FullUncompAsym cfg)
          (fun sid ↦ sid = cfg.compassKey)
          (FullAllowedAenc cfg s₁)
          (FullAllowedSenc cfg)
          (.pair (.pubKey pkD)
            (.pair (.uuid u) (signedEncToken cfg.kAS cfg.kSA cfg.totpToken))) := by
        intro hs
        exact hs.2.2.2.2.1 (Or.inl (Or.inr (Or.inr rfl)))
      have hall := (allowedAenc_of_derivable (fullForb_closed cfg secretPkD s₁)
        hinv.intruder_safe hnotSafe hmsg).2
      have hEq : pkD = cfg.kDS ∧ u = cfg.deviceUuid ∧ s₁.device.sentReg = true := by
        rcases hall with ⟨_, h1 | h5⟩ | ⟨_, hsent, h3⟩ | ⟨_, _, h4⟩
        · injection h1 with hbad _
          exact Term.noConfusion hbad
        · injection h5 with hbad _
          exact Term.noConfusion hbad
        · injection h3 with hpk hrest
          injection hpk with hpk'
          injection hrest with hu _
          injection hu with hu'
          exact ⟨hpk', hu', hsent⟩
        · injection h4 with hbad _
          exact Term.noConfusion hbad
      rcases hEq with ⟨rfl, rfl, hsent⟩
      refine
        { intruder_safe := ?_
          sa_channel_exact := ?_
          issued_totp_exact := hinv.issued_totp_exact
          generated_key_exact := hinv.generated_key_exact
          registered_exact := fun u' pkD' hr ↦ by
            injection hr with heq
            exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm, hsent⟩
          connected_exact := fun u' hc ↦ by
            obtain ⟨hu, _⟩ := hinv.connected_exact u' hc
            exact ⟨hu, rfl⟩
          onboarded_exact := fun hsp td kSD honb ↦ by
            obtain ⟨htd, hksd, _⟩ := hinv.onboarded_exact hsp td kSD honb
            exact ⟨htd, hksd, rfl⟩ }
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht₁
        · refine ⟨?_, Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩
          rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
        · rcases Set.mem_insert_iff.mp ht₁ with rfl | ht₂
          · refine ⟨?_, Or.inl ⟨Or.inl rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
            rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
          · refine GenSafe.mono_allowed ?_ (fun _ _ h ↦ h) (hinv.intruder_safe t ht₂)
            intro _ _ h
            apply fullAllowedAenc_mono cfg _ _ h
            · exact fun hs ↦ hs
            · exact fun _ ↦ rfl
      · intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht'
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases hinv.sa_channel_exact t ht' with h1 | ⟨hbad, _⟩
          · exact Or.inl h1
          · rw [hnotReg] at hbad
            exact nomatch hbad
  | @step5DeviceReceive kDS td kSD _ hkey _ hmsg =>
      have hkEq : kDS = cfg.kDS := hinv.generated_key_exact kDS hkey
      subst hkEq
      refine
        { intruder_safe := hinv.intruder_safe
          sa_channel_exact := hinv.sa_channel_exact
          issued_totp_exact := hinv.issued_totp_exact
          generated_key_exact := hinv.generated_key_exact
          registered_exact := hinv.registered_exact
          connected_exact := hinv.connected_exact
          onboarded_exact := ?_ }
      intro hsp td' kSD' honb
      injection honb with heq
      have htd : td' = td := (congrArg Prod.fst heq).symm
      have hksd : kSD' = kSD := (congrArg Prod.snd heq).symm
      subst htd
      subst hksd
      have hall := (allowedAenc_of_derivable_of_forb_pubKey
        (fullForb_closed cfg secretPkD s₁) hinv.intruder_safe
        (Or.inr ⟨hsp, rfl⟩) hmsg).2
      rcases hall with ⟨_, h1 | h5⟩ | ⟨_, _, h3⟩ | ⟨_, hreg, h4⟩
      · injection h1 with hbad _
        exact Term.noConfusion hbad
      · injection h5 with hbad _
        exact Term.noConfusion hbad
      · injection h3 with hbad _
        exact Term.noConfusion hbad
      · injection h4 with htok hpk
        injection htok with htok'
        injection hpk with hpk'
        exact ⟨htok', hpk', hreg⟩
  | @step6AuthReceive u _ hmsg =>
      have hmsg' : asopMsg5 cfg.kAS u ∈ s₁.saChannel := hmsg
      have hEq : u = cfg.deviceUuid ∧ s₁.server.registered = some (cfg.deviceUuid, cfg.kDS) := by
        rcases hinv.sa_channel_exact _ hmsg' with h1 | ⟨hreg, h5⟩
        · injection h1 with _ hp
          injection hp with hbad _
          exact Term.noConfusion hbad
        · injection h5 with _ hp
          injection hp with hu _
          injection hu with hu'
          exact ⟨hu', hreg⟩
      refine
        { intruder_safe := hinv.intruder_safe
          sa_channel_exact := hinv.sa_channel_exact
          issued_totp_exact := hinv.issued_totp_exact
          generated_key_exact := hinv.generated_key_exact
          registered_exact := hinv.registered_exact
          connected_exact := fun u' hc ↦ by
            injection hc with hu
            subst hu
            exact hEq
          onboarded_exact := hinv.onboarded_exact }

/-- Initial intruder-knowledge hypothesis ensuring `FullDyInv cfg secretPkD` at `initSnapshot`. -/
@[expose]
def InitialKnowledgeSafe (cfg : AsopSession) (secretPkD : Bool) : Prop :=
  ∀ t ∈ cfg.initialIntruder,
    GenSafe (fun u ↦ FullForb cfg u ∨ (secretPkD = true ∧ u = .pubKey cfg.kDS))
      (FullUncompAsym cfg)
      (fun sid ↦ sid = cfg.compassKey)
      (FullAllowedAenc cfg (initSnapshot cfg 0))
      (FullAllowedSenc cfg) t

private theorem fullDyInv_init (cfg : AsopSession) (secretPkD : Bool) (t0 : ℕ)
    (hinit : InitialKnowledgeSafe cfg secretPkD) :
    FullDyInv cfg secretPkD (initSnapshot cfg t0) where
  intruder_safe := fun t ht ↦ GenSafe.mono_allowed
    (fun _ _ h ↦ fullAllowedAenc_mono cfg id id h) (fun _ _ h ↦ h) (hinit t ht)
  sa_channel_exact := fun _ h ↦ h.elim
  issued_totp_exact := fun _ _ h ↦ nomatch h
  generated_key_exact := fun _ h ↦ nomatch h
  registered_exact := fun _ _ h ↦ nomatch h
  connected_exact := fun _ h ↦ nomatch h
  onboarded_exact := fun _ _ _ h ↦ nomatch h

/-- Multistep preservation of `FullDyInv` across all reachable states of `asopLTS cfg true`. -/
theorem fullDyInv_of_canReach {cfg : AsopSession} {secretPkD : Bool} {t0 : ℕ}
    {s : ProtocolSnapshot}
    (hinit : InitialKnowledgeSafe cfg secretPkD)
    (hreach : (asopLTS cfg true).CanReach (initSnapshot cfg t0) s) :
    FullDyInv cfg secretPkD s := by
  obtain ⟨tr, hmtr⟩ := hreach
  exact Cslib.LTS.mtrInv_of_trInv (fullDyInv_trInv cfg secretPkD) _ tr _ hmtr
    (fullDyInv_init cfg secretPkD t0 hinit)

/-- Unforgeability and secrecy of the authenticator's signed encrypted token
`A^S_s(S^A_p(T_n))` (`main.tex:151–153`) across all active Dolev-Yao executions. -/
theorem signed_token_secrecy {cfg : AsopSession} {t0 : ℕ} {s : ProtocolSnapshot}
    (hinit : InitialKnowledgeSafe cfg false)
    (hreach : (asopLTS cfg true).CanReach (initSnapshot cfg t0) s) :
    ¬ Derivable s.intruder (signedEncToken cfg.kAS cfg.kSA cfg.totpToken) := by
  have hinv := fullDyInv_of_canReach hinit hreach
  exact not_derivable_of_genSafe (fullForb_closed cfg false s) hinv.intruder_safe
    (Or.inl (Or.inr (Or.inr rfl)))

/-- Server-side registration authenticity and key binding (`main.tex:152–153`): under uncompromised
`(A^S_s, S^A_s, D^S_s, C_K)` and TLS 1.3 on `S ↔ A`, any device `(u, pkD)` registered in the
server database must be the honest device `(D_u, D^S_p)` after `D` transmitted Step 3. -/
theorem server_registration_authentic {cfg : AsopSession} {t0 : ℕ} {s : ProtocolSnapshot}
    {u : ℕ} {pkD : KeyId}
    (hinit : InitialKnowledgeSafe cfg false)
    (hreach : (asopLTS cfg true).CanReach (initSnapshot cfg t0) s)
    (hreg : s.server.registered = some (u, pkD)) :
    u = cfg.deviceUuid ∧ pkD = cfg.kDS ∧ s.device.sentReg = true :=
  (fullDyInv_of_canReach hinit hreach).registered_exact u pkD hreg

/-- Secrecy of the long-lived device token `T_D` (`main.tex:154, 157`) across all active Dolev-Yao
executions under uncompromised `(A^S_s, S^A_s, D^S_s, C_K)` and TLS 1.3 on `S ↔ A`. -/
theorem long_lived_token_secrecy {cfg : AsopSession} {t0 : ℕ} {s : ProtocolSnapshot}
    (hinit : InitialKnowledgeSafe cfg false)
    (hreach : (asopLTS cfg true).CanReach (initSnapshot cfg t0) s) :
    ¬ Derivable s.intruder (.longLivedToken cfg.longToken) := by
  have hinv := fullDyInv_of_canReach hinit hreach
  exact not_derivable_of_genSafe (fullForb_closed cfg false s) hinv.intruder_safe
    (Or.inl (Or.inr (Or.inl rfl)))

/-- Authenticator completion authenticity (`main.tex:149, 154`): under TLS 1.3 on `S ↔ A` and
uncompromised `(A^S_s, S^A_s, D^S_s, C_K)`, if `A` receives `<connected>` for `u`, then
`u = D_u` and `S` has genuinely registered `(D_u, D^S_p)`. -/
theorem auth_connected_authentic {cfg : AsopSession} {t0 : ℕ} {s : ProtocolSnapshot} {u : ℕ}
    (hinit : InitialKnowledgeSafe cfg false)
    (hreach : (asopLTS cfg true).CanReach (initSnapshot cfg t0) s)
    (hconn : s.auth.deviceConnected = some u) :
    u = cfg.deviceUuid ∧ s.server.registered = some (cfg.deviceUuid, cfg.kDS) :=
  (fullDyInv_of_canReach hinit hreach).connected_exact u hconn

/-- Device-side server-key authenticity under confidential `D^S_p` (`main.tex:152, 154`): when
`D^S_p` is kept secret from the adversary prior to Step 5 (reflecting its fresh generation in
Step 3 and transmission solely inside `S^A_p(...)`), the adversary cannot derive `D^S_p` and any
onboarding credentials `(td, kSD)` accepted by `D` must be the honest `(T_D, S^D_p)` issued by
`S` after registering `(D_u, D^S_p)`. -/
theorem device_onboarding_authentic_of_secret_pkD {cfg : AsopSession} {t0 : ℕ}
    {s : ProtocolSnapshot} {td : ℕ} {kSD : KeyId}
    (hinit : InitialKnowledgeSafe cfg true)
    (hreach : (asopLTS cfg true).CanReach (initSnapshot cfg t0) s)
    (honb : s.device.onboarded = some (td, kSD)) :
    ¬ Derivable s.intruder (.pubKey cfg.kDS) ∧
    td = cfg.longToken ∧ kSD = cfg.kSD ∧
    s.server.registered = some (cfg.deviceUuid, cfg.kDS) := by
  have hinv := fullDyInv_of_canReach hinit hreach
  have hnoPk : ¬ Derivable s.intruder (.pubKey cfg.kDS) :=
    not_derivable_of_genSafe (fullForb_closed cfg true s) hinv.intruder_safe
      (Or.inr ⟨rfl, rfl⟩)
  exact ⟨hnoPk, hinv.onboarded_exact rfl td kSD honb⟩

/-! ### Sharp Active-Attacker Counterexamples on the Literal §3.3 Specification -/

/-- Active attack 1 (Server spoofing on unsigned Message 4, `main.tex:154`): if `D^S_p` is public
(present in `cfg.initialIntruder`), an active Dolev-Yao adversary — without compromising ANY
honest private key or `C_K`, and even with TLS 1.3 enabled on `S ↔ A` — can spoof Message 4
`D^S_p(advTok, kAdv)` so that `D` completes onboarding with attacker-chosen `(advTok, kAdv)`
while the server `S` has never registered `D`. -/
theorem attack_server_spoofing_when_devPubKey_public (cfg : AsopSession) (t0 : ℕ)
    (advTok : ℕ) (kAdv : KeyId)
    (herk : cfg.erkWindow.IsValidAt t0)
    (hpkD : Term.pubKey cfg.kDS ∈ cfg.initialIntruder)
    (hadvTok : Term.longLivedToken advTok ∈ cfg.initialIntruder)
    (hadvKey : Term.pubKey kAdv ∈ cfg.initialIntruder) :
    ∃ sAtk : ProtocolSnapshot,
      (asopLTS cfg true).CanReach (initSnapshot cfg t0) sAtk ∧
      sAtk.device.onboarded = some (advTok, kAdv) ∧
      sAtk.server.registered = none := by
  let s0 := initSnapshot cfg t0
  obtain ⟨h1, h2⟩ := honest_steps12 cfg true s0 herk rfl rfl rfl
  have h3 := honest_step3 cfg true s0 rfl
  let s3 := afterStep3 cfg (afterStep2 cfg (afterStep1 cfg s0))
  let sAtk : ProtocolSnapshot :=
    { s3 with device := { s3.device with onboarded := some (advTok, kAdv) } }
  have hsub : cfg.initialIntruder ⊆ s3.intruder :=
    (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  have hforge : Derivable s3.intruder (asopMsg4 cfg.kDS advTok kAdv) :=
    Derivable.aencIntro (Derivable.mem (hsub hpkD))
      (Derivable.pairIntro (Derivable.mem (hsub hadvTok)) (Derivable.mem (hsub hadvKey)))
  have h5 : (asopLTS cfg true).Tr s3 (.step5DeviceReceive advTok kAdv) sAtk :=
    AsopStep.step5DeviceReceive rfl rfl rfl hforge
  exact ⟨sAtk, ⟨_, .stepL h1 (.stepL h2 (.stepL h3 (.stepL h5 .refl)))⟩, rfl, rfl⟩

/-- Active attack 2 (Key substitution and `T_D` compromise under compromised `C_K`,
`main.tex:151–154`): because `A`'s signature `A^S_s(S^A_p(T_n))` does not bind `D_u` or `D^S_p`,
an active adversary who knows `C_K` and `S^A_p` can decrypt Message 2, extract the signed token,
register an attacker key `kAdv` and arbitrary UUID `advUuid` at `S` without `D` ever sending
Message 3, cause `A` to accept `<connected>` for `advUuid`, and decrypt Message 4 to learn the
long-lived token `T_D`. -/
theorem attack_key_substitution_when_compassKey_compromised (cfg : AsopSession) (t0 : ℕ)
    (advUuid : ℕ) (kAdv : KeyId)
    (herk : cfg.erkWindow.IsValidAt t0)
    (hstep : 0 < cfg.totpStep)
    (ht0 : cfg.totpEpoch ≤ t0)
    (hck : Term.symKey cfg.compassKey ∈ cfg.initialIntruder)
    (hpkSA : Term.pubKey cfg.kSA ∈ cfg.initialIntruder)
    (hadvPk : Term.pubKey kAdv ∈ cfg.initialIntruder)
    (hadvSk : Term.privKey kAdv ∈ cfg.initialIntruder)
    (hadvUuid : Term.uuid advUuid ∈ cfg.initialIntruder) :
    ∃ sAtk : ProtocolSnapshot,
      (asopLTS cfg true).CanReach (initSnapshot cfg t0) sAtk ∧
      sAtk.server.registered = some (advUuid, kAdv) ∧
      sAtk.device.sentReg = false ∧
      sAtk.auth.deviceConnected = some advUuid ∧
      Derivable sAtk.intruder (.longLivedToken cfg.longToken) := by
  let s0 := initSnapshot cfg t0
  obtain ⟨h1, h2⟩ := honest_steps12 cfg true s0 herk rfl rfl rfl
  let s2 := afterStep2 cfg (afterStep1 cfg s0)
  let s4 : ProtocolSnapshot :=
    { s2 with
      server :=
        { s2.server with
          registered := some (advUuid, kAdv)
          issuedLongToken := some (cfg.longToken, cfg.kSD)
          notifiedAuth := true }
      saChannel := insert (asopMsg5 cfg.kAS advUuid) s2.saChannel
      intruder :=
        insert (asopMsg4 kAdv cfg.longToken cfg.kSD)
          (insert (asopMsg5 cfg.kAS advUuid) s2.intruder) }
  let sAtk : ProtocolSnapshot :=
    { s4 with auth := { s4.auth with deviceConnected := some advUuid } }
  have hsub2 : cfg.initialIntruder ⊆ s2.intruder :=
    (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hm2 : Derivable s2.intruder
      (asopMsg2 cfg.compassKey cfg.apiAddr cfg.kSA cfg.kAS cfg.totpToken) :=
    Derivable.mem (Set.mem_insert _ _)
  have hdec2 := Derivable.sencElim hm2 (Derivable.mem (hsub2 hck))
  have hsig : Derivable s2.intruder (signedEncToken cfg.kAS cfg.kSA cfg.totpToken) :=
    Derivable.pairSnd (Derivable.pairSnd hdec2)
  have hforge3 : Derivable s2.intruder
      (asopMsg3 (.pubKey cfg.kSA) kAdv advUuid (signedEncToken cfg.kAS cfg.kSA cfg.totpToken)) :=
    Derivable.aencIntro (Derivable.mem (hsub2 hpkSA))
      (Derivable.pairIntro (Derivable.mem (hsub2 hadvPk))
        (Derivable.pairIntro (Derivable.mem (hsub2 hadvUuid)) hsig))
  have h4 : (asopLTS cfg true).Tr s2 (.step4ServerValidateAndReply kAdv advUuid) s4 :=
    AsopStep.step4ServerValidateAndReply herk rfl rfl (totpValidAt_self hstep ht0) hforge3
  have h6 : (asopLTS cfg true).Tr s4 (.step6AuthReceive advUuid) sAtk :=
    AsopStep.step6AuthReceive rfl (Set.mem_insert _ _)
  have hsub4 : cfg.initialIntruder ⊆ sAtk.intruder :=
    hsub2.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  have hsteal : Derivable sAtk.intruder (.longLivedToken cfg.longToken) :=
    Derivable.pairFst
      (Derivable.aencElim (Derivable.mem (Set.mem_insert _ _)) (Derivable.mem (hsub4 hadvSk)))
  exact ⟨sAtk, ⟨_, .stepL h1 (.stepL h2 (.stepL h4 (.stepL h6 .refl)))⟩,
    rfl, rfl, rfl, hsteal⟩

/-- Active attack 3 (Spoofing unsigned Message 5 without TLS 1.3 on `S ↔ A`, `main.tex:149, 154`):
when `tlsAuthSA = false`, because `A^S_p(D_u || <connected>)` is unsigned, an active adversary
knowing `A^S_p`, `advUuid`, and `<connected>` can spoof `<connected>` to the authenticator in one
step even when the server has never issued a TOTP token or registered any device. -/
theorem attack_fake_connected_without_tls (cfg : AsopSession) (t0 advUuid : ℕ)
    (hpkAS : Term.pubKey cfg.kAS ∈ cfg.initialIntruder)
    (huuid : Term.uuid advUuid ∈ cfg.initialIntruder)
    (htag : Term.connectedTag ∈ cfg.initialIntruder) :
    ∃ sAtk : ProtocolSnapshot,
      (asopLTS cfg false).CanReach (initSnapshot cfg t0) sAtk ∧
      sAtk.auth.deviceConnected = some advUuid ∧
      sAtk.server.issuedTotp = none ∧
      sAtk.server.registered = none := by
  let s0 := initSnapshot cfg t0
  let sAtk : ProtocolSnapshot :=
    { s0 with auth := { s0.auth with deviceConnected := some advUuid } }
  have hforge5 : Derivable s0.intruder (asopMsg5 cfg.kAS advUuid) :=
    Derivable.aencIntro (Derivable.mem hpkAS)
      (Derivable.pairIntro (Derivable.mem huuid) (Derivable.mem htag))
  have h6 : (asopLTS cfg false).Tr s0 (.step6AuthReceive advUuid) sAtk :=
    AsopStep.step6AuthReceive rfl hforge5
  exact ⟨sAtk, ⟨[.step6AuthReceive advUuid], .stepL h6 .refl⟩, rfl, rfl, rfl⟩

end Papers.arxiv_2403_13020

end
