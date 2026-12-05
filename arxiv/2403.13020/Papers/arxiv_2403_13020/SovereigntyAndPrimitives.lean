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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Papers.arxiv_2403_13020.Security

/-!
# FIDO Ownership Voucher Comparison, ASOP Sovereignty, Cryptographic Bridges, and Witnesses

Formalizes three components of `arXiv:2403.13020` (`main.tex`):

1. **FIDO Device Onboard (FDO) Ownership Voucher chain vs. ASOP sovereignty** (§2,
   `main.tex:65, 106, 179`): proves that FDO ownership transfer fails whenever any single
   supply-chain intermediary signs with a wrong key or rejects handover, whereas ASOP onboarding
   completion, secrecy, and authenticity remain invariant under complete compromise of
   manufacturer, supply-chain, and rendezvous-server keys.
2. **Probabilistic cryptographic round-trip over `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
   and `PMF`** (§3.2–§3.3, `main.tex:135, 149–154`): models the ComPass symmetric channel `C_K`
   directly with `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, separates public-key
   encryption (`S^A_p, A^S_p, D^S_p`) from digital signing (`A^S_s`), and proves end-to-end
   round-trip correctness `asopProbRoundtrip ... = PMF.pure true`.
3. **Unconditional non-degenerate joint-hypothesis witnesses**: concrete intended-domain sessions
   inhabiting all positive security hypotheses, all three active-attack hypotheses, the FIDO
   voucher failure modes, and the probabilistic round-trip theorem.

## Main definitions

- `Papers.arxiv_2403_13020.VoucherHop` and `ValidVoucherChain`: FIDO FDO chained Ownership
  Voucher model (`main.tex:106`).
- `Papers.arxiv_2403_13020.PublicKeyEncScheme` and `DigitalSigScheme`: `PMF`-based public-key
  encryption and digital signature carriers complementing `Cslib`'s `EncScheme`.
- `Papers.arxiv_2403_13020.asopProbRoundtrip`: `PMF Bool` end-to-end round-trip execution of
  all five ASOP messages over `EncScheme`, `PublicKeyEncScheme`, and `DigitalSigScheme`.
- `Papers.arxiv_2403_13020.canonicalSession`: concrete non-degenerate ASOP session with four
  distinct honest principals, RFC 6238 30-second TOTP window, 1-hour ERK window, and compromised
  manufacturer OEM keys.

## Main results

- `Papers.arxiv_2403_13020.fido_voucher_fails_on_wrong_key`: a single wrong-key intermediary
  signature invalidates the FIDO Ownership Voucher chain (`main.tex:65, 106`).
- `Papers.arxiv_2403_13020.fido_voucher_fails_on_rejected_handover`: omitting the final handover
  to the user invalidates FIDO ownership transfer (`main.tex:65`).
- `Papers.arxiv_2403_13020.initialKnowledgeSafe_insert_external_keys`: inserting compromised
  manufacturer/supply-chain/rendezvous keys preserves `InitialKnowledgeSafe` (`main.tex:65, 179`).
- `Papers.arxiv_2403_13020.asop_pmf_roundtrip_eq_pure_true`: end-to-end probabilistic
  round-trip across all five ASOP messages evaluates to `PMF.pure true`.
- `Papers.arxiv_2403_13020.canonical_session_security_witness`,
  `canonical_session_attacks_witness`, `canonical_fido_voucher_witness`, and
  `asop_pmf_roundtrip_witness`: unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2403_13020

/-! ### Section 2: FIDO Device Onboard Ownership Voucher Chain vs. ASOP Sovereignty -/

/-- A single supply-chain handover entry in a FIDO Device Onboard Ownership Voucher
(`main.tex:106`): binds device `uuid` and the next party's public key `nextOwnerKey` under the
current holder's signature. -/
@[ext]
structure VoucherHop where
  /-- Unique device identifier bound by the voucher entry. -/
  uuid : ℕ
  /-- Key identifier of the party issuing this handover entry. -/
  signerKey : KeyId
  /-- Public key identifier of the next supply-chain party (or end-user). -/
  nextOwnerKey : KeyId
  /-- Symbolic signature produced by the current party. -/
  signature : Term
  deriving DecidableEq, Repr

/-- A single FIDO Ownership Voucher hop is valid for `deviceUuid` from `expectedSigner` when it
carries the matching UUID, signer key, and signature over `(uuid, nextOwnerKey)`. -/
@[expose]
def VoucherHop.IsValid (deviceUuid : ℕ) (expectedSigner : KeyId) (hop : VoucherHop) : Prop :=
  hop.uuid = deviceUuid ∧
  hop.signerKey = expectedSigner ∧
  hop.signature =
    .sign (.privKey expectedSigner) (.pair (.uuid deviceUuid) (.pubKey hop.nextOwnerKey))

/-- Recursive verification of a chained FIDO Ownership Voucher from manufacturer key `currentKey`
to prospective user key `targetUserKey` (`main.tex:106`). -/
@[expose]
def ValidVoucherChain (deviceUuid : ℕ) (currentKey targetUserKey : KeyId) :
    List VoucherHop → Prop
  | [] => currentKey = targetUserKey
  | hop :: rest =>
      hop.IsValid deviceUuid currentKey ∧
      ValidVoucherChain deviceUuid hop.nextOwnerKey targetUserKey rest

/-- Concatenation law for FIDO Ownership Voucher chains: a split chain `pre ++ post` is valid from
`kStart` to `kEnd` iff there is an intermediate owner key `kMid` at which both halves match. -/
theorem validVoucherChain_append_iff (deviceUuid : ℕ) (kStart kEnd : KeyId)
    (pre post : List VoucherHop) :
    ValidVoucherChain deviceUuid kStart kEnd (pre ++ post) ↔
      ∃ kMid, ValidVoucherChain deviceUuid kStart kMid pre ∧
        ValidVoucherChain deviceUuid kMid kEnd post := by
  induction pre generalizing kStart with
  | nil =>
      constructor
      · intro h
        exact ⟨kStart, rfl, h⟩
      · rintro ⟨kMid, rfl, hpost⟩
        exact hpost
  | cons hop rest ih =>
      constructor
      · rintro ⟨hvalid, hrest⟩
        obtain ⟨kMid, hpre, hpost⟩ := (ih hop.nextOwnerKey).mp hrest
        exact ⟨kMid, ⟨hvalid, hpre⟩, hpost⟩
      · rintro ⟨kMid, ⟨hvalid, hpre⟩, hpost⟩
        exact ⟨hvalid, (ih hop.nextOwnerKey).mpr ⟨kMid, hpre, hpost⟩⟩

/-- Malicious intermediary wrong-key theorem (`main.tex:65, 106`): if any supply-chain intermediary
in `pre ++ hop :: post` signs its Ownership Voucher hop using a key `kWrong` that differs from the
authorized intermediate holder `kMid`, the entire Ownership Voucher chain fails verification. -/
theorem fido_voucher_fails_on_wrong_key (deviceUuid : ℕ) (kMfg kUser kWrong : KeyId)
    (pre post : List VoucherHop) (hop : VoucherHop)
    (hwrong : hop.signature =
      .sign (.privKey kWrong) (.pair (.uuid deviceUuid) (.pubKey hop.nextOwnerKey)))
    (hne : ∀ kMid, ValidVoucherChain deviceUuid kMfg kMid pre → kWrong ≠ kMid) :
    ¬ ValidVoucherChain deviceUuid kMfg kUser (pre ++ hop :: post) := by
  intro hchain
  obtain ⟨kMid, hpre, hhop, _⟩ :=
    (validVoucherChain_append_iff deviceUuid kMfg kUser pre (hop :: post)).mp hchain
  have hsig : hop.signature =
      .sign (.privKey kMid) (.pair (.uuid deviceUuid) (.pubKey hop.nextOwnerKey)) := hhop.2.2
  rw [hwrong] at hsig
  injection hsig with hsk _
  injection hsk with hkEq
  exact hne kMid hpre hkEq

/-- Malicious intermediary rejection theorem (`main.tex:65, 106`): if a supply-chain intermediary
at key `kInter ≠ kUser` refuses to extend the Ownership Voucher to `kUser`, the truncated voucher
chain cannot verify ownership transfer to `kUser`. -/
theorem fido_voucher_fails_on_rejected_handover (deviceUuid : ℕ) (kMfg kInter kUser : KeyId)
    (pre : List VoucherHop)
    (hpre : ValidVoucherChain deviceUuid kMfg kInter pre)
    (hne : kInter ≠ kUser) :
    ¬ ValidVoucherChain deviceUuid kMfg kUser pre := by
  intro huser
  have hdet : ∀ (l : List VoucherHop) (k0 k1 k2 : KeyId),
      ValidVoucherChain deviceUuid k0 k1 l → ValidVoucherChain deviceUuid k0 k2 l → k1 = k2 := by
    intro l
    induction l with
    | nil =>
        intro k0 k1 k2 h1 h2
        exact h1.symm.trans h2
    | cons hop rest ih =>
        intro k0 k1 k2 ⟨_, hr1⟩ ⟨_, hr2⟩
        exact ih hop.nextOwnerKey k1 k2 hr1 hr2
  exact hne (hdet pre kMfg kInter kUser hpre huser)

/-- ASOP sovereignty invariance theorem (`main.tex:65, 179`): compromising any external
manufacturer, supply-chain, or rendezvous-server key pair `kExt ∉ {kAS, kSA, kDS}` (inserting
both its private and public keys into `initialIntruder`) preserves `InitialKnowledgeSafe`, so
ASOP onboarding completion, secrecy, and authentication remain unaffected. -/
theorem initialKnowledgeSafe_insert_external_keys (cfg : AsopSession) (secretPkD : Bool)
    (kExt : KeyId)
    (hinit : InitialKnowledgeSafe cfg secretPkD)
    (hneAS : kExt ≠ cfg.kAS) (hneSA : kExt ≠ cfg.kSA) (hneDS : kExt ≠ cfg.kDS) :
    InitialKnowledgeSafe
      ({ cfg with
          initialIntruder :=
            insert (Term.privKey kExt) (insert (Term.pubKey kExt) cfg.initialIntruder) } :
        AsopSession)
      secretPkD := by
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ht₁
  · refine ⟨?_, ?_⟩
    · rintro (h | h | h)
      · exact hneAS h
      · exact hneSA h
      · exact hneDS h
    · rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
  · rcases Set.mem_insert_iff.mp ht₁ with rfl | ht₂
    · rintro ((h | h | h) | ⟨_, h⟩)
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · injection h with hkEq
        exact hneDS hkEq
    · exact hinit t ht₂

/-! ### Probabilistic Cryptographic Round-Trip Using `Cslib.Crypto` `EncScheme` and `PMF` -/

/-- Probabilistic public-key encryption scheme over `PMF`, complementing
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` for ASOP's asymmetric keys
(`S^A_p, A^S_p, D^S_p`, `main.tex:149–154`). -/
@[ext]
structure PublicKeyEncScheme (PK SK M C : Type*) where
  /-- Key-pair generation distribution. -/
  keyGen : PMF (PK × SK)
  /-- Probabilistic public-key encryption. -/
  enc : PK → M → PMF C
  /-- Deterministic decryption returning `none` on invalid ciphertexts. -/
  dec : SK → C → Option M
  /-- Every ciphertext produced under an honestly generated key pair decrypts to its plaintext. -/
  correct : ∀ kp, kp ∈ keyGen.support → ∀ m c, c ∈ (enc kp.1 m).support → dec kp.2 c = some m

/-- Probabilistic digital signature scheme over `PMF` for Authenticator signing `A^S_s(S^A_p(T_n))`
(`main.tex:151`), separated from KEM/PKE encryption. -/
@[ext]
structure DigitalSigScheme (VK SSK M Sig : Type*) where
  /-- Verification/signing key-pair generation distribution. -/
  keyGen : PMF (VK × SSK)
  /-- Probabilistic signing algorithm. -/
  sign : SSK → M → PMF Sig
  /-- Deterministic Boolean signature verification. -/
  verify : VK → M → Sig → Bool
  /-- Every signature produced under an honestly generated key pair verifies as `true`. -/
  correct : ∀ kp, kp ∈ keyGen.support → ∀ m σ, σ ∈ (sign kp.2 m).support → verify kp.1 m σ = true

/-- End-to-end probabilistic execution (`PMF Bool`) of ASOP's five cryptographic message exchanges
combining a `PublicKeyEncScheme` (`S^A, A^S, D^S`), a canonical
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` for the ComPass symmetric key `C_K`
(`main.tex:135, 151`), and a `DigitalSigScheme` for `A^S_s` (`main.tex:151`). -/
noncomputable def asopProbRoundtrip {PK SK M C SymK SymC VK SSK Sig : Type*}
    [DecidableEq M]
    (pke : PublicKeyEncScheme PK SK M C)
    (compass : Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme M SymK SymC)
    (sig : DigitalSigScheme VK SSK C Sig)
    (msg1 msgTn msg2 msg3 msg4 msg5 : M) : PMF Bool :=
  pke.keyGen.bind fun kSA ↦
  pke.keyGen.bind fun kAS ↦
  pke.keyGen.bind fun kDS ↦
  sig.keyGen.bind fun kSig ↦
  compass.gen.bind fun ck ↦
  (pke.enc kAS.1 msg1).bind fun c1 ↦
  (pke.enc kSA.1 msgTn).bind fun cTn ↦
  (sig.sign kSig.2 cTn).bind fun sigma ↦
  (compass.enc ck msg2).bind fun c2 ↦
  (pke.enc kSA.1 msg3).bind fun c3 ↦
  (pke.enc kDS.1 msg4).bind fun c4 ↦
  (pke.enc kAS.1 msg5).bind fun c5 ↦
  PMF.pure
    ((pke.dec kAS.2 c1 == some msg1) &&
     (compass.dec ck c2 == msg2) &&
     (pke.dec kSA.2 c3 == some msg3) &&
     sig.verify kSig.1 cTn sigma &&
     (pke.dec kSA.2 cTn == some msgTn) &&
     (pke.dec kDS.2 c4 == some msg4) &&
     (pke.dec kAS.2 c5 == some msg5))

private theorem pmf_eq_pure_of_support {α : Type*} {p : PMF α} {a : α}
    (h : ∀ x ∈ p.support, x = a) : p = PMF.pure a := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    have hsum : ∑' y, p y = 1 := p.tsum_coe
    have hzero : ∀ y ≠ x, p y = 0 := by
      intro y hy
      by_contra hne
      have hmem : y ∈ p.support := (PMF.mem_support_iff p y).mpr hne
      exact hy (h y hmem)
    rw [tsum_eq_single x hzero] at hsum
    simp only [hsum, PMF.pure_apply, ↓reduceIte]
  · have hpx : p x = 0 := by
      by_contra hne
      have hmem : x ∈ p.support := (PMF.mem_support_iff p x).mpr hne
      exact hxa (h x hmem)
    simp only [hpx, PMF.pure_apply, hxa, ↓reduceIte]

/-- End-to-end probabilistic round-trip theorem (`main.tex:135, 149–154`): for any correct
`PublicKeyEncScheme`, `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, and `DigitalSigScheme`,
the five-message ASOP cryptographic execution recovers all plaintexts and verifies `A`'s signature
with probability 1 (`asopProbRoundtrip ... = PMF.pure true`). -/
theorem asop_pmf_roundtrip_eq_pure_true {PK SK M C SymK SymC VK SSK Sig : Type*}
    [DecidableEq M]
    (pke : PublicKeyEncScheme PK SK M C)
    (compass : Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme M SymK SymC)
    (sig : DigitalSigScheme VK SSK C Sig)
    (msg1 msgTn msg2 msg3 msg4 msg5 : M) :
    asopProbRoundtrip pke compass sig msg1 msgTn msg2 msg3 msg4 msg5 = PMF.pure true := by
  apply pmf_eq_pure_of_support
  intro b hb
  simp only [asopProbRoundtrip, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hb
  rcases hb with ⟨kSA, hkSA, kAS, hkAS, kDS, hkDS, kSig, hkSig, ck, hck,
    c1, hc1, cTn, hcTn, sigma, hsigma, c2, hc2, c3, hc3, c4, hc4, c5, hc5, rfl⟩
  have hd1 := pke.correct kAS hkAS msg1 c1 hc1
  have hdTn := pke.correct kSA hkSA msgTn cTn hcTn
  have hvs := sig.correct kSig hkSig cTn sigma hsigma
  have hd2 := compass.correct ck hck msg2 c2 hc2
  have hd3 := pke.correct kSA hkSA msg3 c3 hc3
  have hd4 := pke.correct kDS hkDS msg4 c4 hc4
  have hd5 := pke.correct kAS hkAS msg5 c5 hc5
  simp only [hd1, hdTn, hvs, hd2, hd3, hd4, hd5, beq_self_eq_true, Bool.and_self]

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete honest key identifier `S^A` (Server for Authenticator, epoch 0). -/
@[expose]
def sampleKeySA : KeyId := ⟨.honest .server, .honest .authenticator, 0⟩

/-- Concrete honest key identifier `A^S` (Authenticator for Server, epoch 0). -/
@[expose]
def sampleKeyAS : KeyId := ⟨.honest .authenticator, .honest .server, 0⟩

/-- Concrete honest key identifier `D^S` (Device for Server, epoch 0). -/
@[expose]
def sampleKeyDS : KeyId := ⟨.honest .device, .honest .server, 0⟩

/-- Concrete honest key identifier `S^D` (Server for Device, epoch 0). -/
@[expose]
def sampleKeySD : KeyId := ⟨.honest .server, .honest .device, 0⟩

/-- Concrete compromised manufacturer/OEM key identifier used to witness sovereignty. -/
@[expose]
def sampleKeyMfg : KeyId := ⟨.adversary 1, .honest .device, 0⟩

/-- Concrete attacker key identifier used to witness active attack theorems. -/
@[expose]
def sampleKeyAdv : KeyId := ⟨.adversary 2, .honest .server, 0⟩

/-- Concrete non-degenerate ASOP session with four distinct honest key pairs, a 1-hour ERK window
`[1000, 4600]`, RFC 6238 30-second TOTP step, and a realistic adversary knowing all public
server/authenticator/device-metadata terms plus a fully compromised manufacturer key pair. -/
@[expose]
def canonicalSession : AsopSession where
  kSA := sampleKeySA
  kAS := sampleKeyAS
  kDS := sampleKeyDS
  kSD := sampleKeySD
  compassKey := 77
  totpToken := 123456
  longToken := 987654
  apiAddr := 443
  deviceUuid := 9001
  erkWindow := ⟨1000, 3600⟩
  totpEpoch := 0
  totpStep := defaultTotpStep
  initialIntruder :=
    { .pubKey sampleKeySA, .pubKey sampleKeyAS, .pubKey sampleKeySD,
      .apiAddr 443, .uuid 9001, .connectedTag,
      .privKey sampleKeyMfg, .pubKey sampleKeyMfg }

/-- Unconditional non-degenerate joint-hypothesis witness for all positive ASOP theorems:
`canonicalSession` simultaneously inhabits `InitialKnowledgeSafe ... true`,
`InitialKnowledgeSafe ... false`, `TotpSafe`, valid ERK window at `t0 = 1020`, positive RFC 6238
30-second TOTP step, honest onboarding reachability, and sovereignty under compromised OEM keys. -/
theorem canonical_session_security_witness :
    canonicalSession.erkWindow.IsValidAt 1020 ∧
    0 < canonicalSession.totpStep ∧
    canonicalSession.totpEpoch ≤ 1020 ∧
    InitialKnowledgeSafe canonicalSession true ∧
    InitialKnowledgeSafe canonicalSession false ∧
    (∀ t ∈ canonicalSession.initialIntruder, TotpSafe canonicalSession t) ∧
    (∃ sFinal, (asopLTS canonicalSession true).MTr (initSnapshot canonicalSession 1020)
      (honestTrace canonicalSession) sFinal ∧
      sFinal.server.registered = some (9001, sampleKeyDS) ∧
      sFinal.device.onboarded = some (987654, sampleKeySD) ∧
      sFinal.auth.deviceConnected = some 9001) := by
  have herk : canonicalSession.erkWindow.IsValidAt 1020 := ⟨by decide, by decide⟩
  have hstep : 0 < canonicalSession.totpStep := by decide
  have ht0 : canonicalSession.totpEpoch ≤ 1020 := by decide
  have hinitTrue : InitialKnowledgeSafe canonicalSession true := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rintro ((h | h | h) | ⟨_, h⟩)
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · injection h with hk; cases hk
    · rintro ((h | h | h) | ⟨_, h⟩)
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · injection h with hk; cases hk
    · rintro ((h | h | h) | ⟨_, h⟩)
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · injection h with hk; cases hk
    · rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
    · rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
    · rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
    · refine ⟨?_, ?_⟩
      · rintro (h | h | h) <;> cases h
      · rintro ((h | h | h) | ⟨_, h⟩) <;> exact Term.noConfusion h
    · rintro ((h | h | h) | ⟨_, h⟩)
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · exact Term.noConfusion h
      · injection h with hk; cases hk
  have hinitFalse : InitialKnowledgeSafe canonicalSession false := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rintro ((h | h | h) | ⟨h, _⟩) <;>
        first | exact Term.noConfusion h | exact Bool.noConfusion h
    · rintro ((h | h | h) | ⟨h, _⟩) <;>
        first | exact Term.noConfusion h | exact Bool.noConfusion h
    · rintro ((h | h | h) | ⟨h, _⟩) <;>
        first | exact Term.noConfusion h | exact Bool.noConfusion h
    · rintro ((h | h | h) | ⟨h, _⟩) <;>
        first | exact Term.noConfusion h | exact Bool.noConfusion h
    · rintro ((h | h | h) | ⟨h, _⟩) <;>
        first | exact Term.noConfusion h | exact Bool.noConfusion h
    · rintro ((h | h | h) | ⟨h, _⟩) <;>
        first | exact Term.noConfusion h | exact Bool.noConfusion h
    · refine ⟨?_, ?_⟩
      · rintro (h | h | h) <;> cases h
      · rintro ((h | h | h) | ⟨h, _⟩) <;>
          first | exact Term.noConfusion h | exact Bool.noConfusion h
    · rintro ((h | h | h) | ⟨h, _⟩) <;>
        first | exact Term.noConfusion h | exact Bool.noConfusion h
  have htotp : ∀ t ∈ canonicalSession.initialIntruder, TotpSafe canonicalSession t := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Term.noConfusion
    · exact Term.noConfusion
    · exact Term.noConfusion
    · exact Term.noConfusion
    · exact Term.noConfusion
    · exact Term.noConfusion
    · refine ⟨?_, Term.noConfusion⟩
      rintro (h | h) <;> cases h
    · exact Term.noConfusion
  obtain ⟨sFinal, hmtr, hreg, _, _, honb, hconn⟩ :=
    honest_onboarding_mTr canonicalSession true 1020 herk hstep ht0
  exact ⟨herk, hstep, ht0, hinitTrue, hinitFalse, htotp, ⟨sFinal, hmtr, hreg, honb, hconn⟩⟩

/-- Unconditional non-degenerate witness for all three active-attacker counterexample theorems
(showing each attack produces an attacker-chosen key/UUID genuinely distinct from the honest
credentials). -/
theorem canonical_session_attacks_witness :
    (∃ s1, (asopLTS
        { canonicalSession with
          initialIntruder := insert (.pubKey sampleKeyDS)
            (insert (.longLivedToken 555)
              (insert (.pubKey sampleKeyAdv) canonicalSession.initialIntruder)) } true).CanReach
        (initSnapshot
          { canonicalSession with
            initialIntruder := insert (.pubKey sampleKeyDS)
              (insert (.longLivedToken 555)
                (insert (.pubKey sampleKeyAdv) canonicalSession.initialIntruder)) } 1020) s1 ∧
      s1.device.onboarded = some (555, sampleKeyAdv) ∧
      sampleKeyAdv ≠ sampleKeySD ∧
      s1.server.registered = none) ∧
    (∃ s2, (asopLTS
        { canonicalSession with
          initialIntruder := insert (.symKey 77)
            (insert (.pubKey sampleKeyAdv)
              (insert (.privKey sampleKeyAdv)
                (insert (.uuid 6666) canonicalSession.initialIntruder))) } true).CanReach
        (initSnapshot
          { canonicalSession with
            initialIntruder := insert (.symKey 77)
              (insert (.pubKey sampleKeyAdv)
                (insert (.privKey sampleKeyAdv)
                  (insert (.uuid 6666) canonicalSession.initialIntruder))) } 1020) s2 ∧
      s2.server.registered = some (6666, sampleKeyAdv) ∧
      sampleKeyAdv ≠ sampleKeyDS ∧
      Derivable s2.intruder (.longLivedToken 987654)) ∧
    (∃ s3, (asopLTS canonicalSession false).CanReach (initSnapshot canonicalSession 1020) s3 ∧
      s3.auth.deviceConnected = some 9001 ∧
      s3.server.registered = none) := by
  have herk : canonicalSession.erkWindow.IsValidAt 1020 := ⟨by decide, by decide⟩
  have hstep : 0 < canonicalSession.totpStep := by decide
  have ht0 : canonicalSession.totpEpoch ≤ 1020 := by decide
  refine ⟨?_, ?_, ?_⟩
  · let cfg1 : AsopSession :=
      { canonicalSession with
        initialIntruder := insert (.pubKey sampleKeyDS)
          (insert (.longLivedToken 555)
            (insert (.pubKey sampleKeyAdv) canonicalSession.initialIntruder)) }
    obtain ⟨s1, hr1, honb1, hreg1⟩ :=
      attack_server_spoofing_when_devPubKey_public cfg1 1020 555 sampleKeyAdv herk
        (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    exact ⟨s1, hr1, honb1, (fun h ↦ by cases h), hreg1⟩
  · let cfg2 : AsopSession :=
      { canonicalSession with
        initialIntruder := insert (.symKey 77)
          (insert (.pubKey sampleKeyAdv)
            (insert (.privKey sampleKeyAdv)
              (insert (.uuid 6666) canonicalSession.initialIntruder))) }
    obtain ⟨s2, hr2, hreg2, _, _, hsteal⟩ :=
      attack_key_substitution_when_compassKey_compromised cfg2 1020 6666 sampleKeyAdv
        herk hstep ht0
        (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert _ _))))
    exact ⟨s2, hr2, hreg2, (fun h ↦ by cases h), hsteal⟩
  · obtain ⟨s3, hr3, hconn3, _, hreg3⟩ :=
      attack_fake_connected_without_tls canonicalSession 1020 9001
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
    exact ⟨s3, hr3, hconn3, hreg3⟩

/-- Unconditional witness for the FIDO Ownership Voucher chain theorems: constructs a concrete
two-hop supply chain (Manufacturer → Distributor → User) that validates honestly, fails when the
distributor signs with a wrong key, and fails when the distributor withholds the final hop. -/
theorem canonical_fido_voucher_witness :
    let kDist : KeyId := ⟨.adversary 3, .honest .device, 0⟩
    let kUser : KeyId := ⟨.honest .user, .honest .device, 0⟩
    let hop1 : VoucherHop :=
      ⟨9001, sampleKeyMfg, kDist,
        .sign (.privKey sampleKeyMfg) (.pair (.uuid 9001) (.pubKey kDist))⟩
    let hop2 : VoucherHop :=
      ⟨9001, kDist, kUser,
        .sign (.privKey kDist) (.pair (.uuid 9001) (.pubKey kUser))⟩
    let badHop2 : VoucherHop :=
      ⟨9001, kDist, kUser,
        .sign (.privKey sampleKeyAdv) (.pair (.uuid 9001) (.pubKey kUser))⟩
    ValidVoucherChain 9001 sampleKeyMfg kUser [hop1, hop2] ∧
    ¬ ValidVoucherChain 9001 sampleKeyMfg kUser [hop1, badHop2] ∧
    ¬ ValidVoucherChain 9001 sampleKeyMfg kUser [hop1] := by
  intro kDist kUser hop1 hop2 badHop2
  have h1 : ValidVoucherChain 9001 sampleKeyMfg kDist [hop1] :=
    ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  refine ⟨⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · exact fido_voucher_fails_on_wrong_key 9001 sampleKeyMfg kUser sampleKeyAdv [hop1] [] badHop2
      rfl (fun kMid hpre hEq ↦ by
        rcases hpre with ⟨_, rfl⟩
        cases hEq)
  · exact fido_voucher_fails_on_rejected_handover 9001 sampleKeyMfg kDist kUser [hop1] h1
      (fun h ↦ by dsimp only [kDist, kUser] at h; cases h)

/-- Unconditional non-degenerate witness for `asop_pmf_roundtrip_eq_pure_true` using
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure` (XOR cipher on `BitVec 8`) paired with
non-trivial `PublicKeyEncScheme` and `DigitalSigScheme` instances on `BitVec 8`. -/
theorem asop_pmf_roundtrip_witness :
    let compass : Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (BitVec 8) (BitVec 8)
        (BitVec 8) :=
      Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure (PMF.pure 0xA5#8)
        (fun k m ↦ m ^^^ k) (fun k c ↦ c ^^^ k)
        (fun k m ↦ by simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
    let pke : PublicKeyEncScheme (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) :=
      { keyGen := PMF.pure (0x3C#8, 0x3C#8)
        enc := fun pk m ↦ PMF.pure (m ^^^ pk)
        dec := fun sk c ↦ some (c ^^^ sk)
        correct := fun kp hkp m c hc ↦ by
          rw [PMF.mem_support_pure_iff] at hkp hc
          subst hkp; subst hc
          simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] }
    let sig : DigitalSigScheme (BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) :=
      { keyGen := PMF.pure (0x5A#8, 0x5A#8)
        sign := fun ssk m ↦ PMF.pure (m ^^^ ssk)
        verify := fun vk m σ ↦ (σ ^^^ vk) == m
        correct := fun kp hkp m σ hσ ↦ by
          rw [PMF.mem_support_pure_iff] at hkp hσ
          subst hkp; subst hσ
          simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, beq_self_eq_true] }
    asopProbRoundtrip pke compass sig 1#8 2#8 3#8 4#8 5#8 6#8 = PMF.pure true :=
  asop_pmf_roundtrip_eq_pure_true _ _ _ 1#8 2#8 3#8 4#8 5#8 6#8

end Papers.arxiv_2403_13020

end
