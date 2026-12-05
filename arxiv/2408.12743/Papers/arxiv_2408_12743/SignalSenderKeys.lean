module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Cristina Nita-Rotaru, "The
   Matrix Reloaded: A Mechanized Formal Analysis of the Matrix Cryptographic Suite",
   arXiv:2408.12743, https://arxiv.org/abs/2408.12743. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12743.DolevYao
public import Papers.arxiv_2408_12743.Olm

/-!
# Symbolic Model of Signal X3DH and Sender Keys

This module formalizes Signal's Extended Triple Diffie-Hellman (X3DH) handshake (Section 2.1,
`main.tex:221-225`) and the Sender Keys group encryption protocol distributed over Signal
(Section 2.1, Section 4.2.6, Section 4.3.2, `main.tex:227-231,445-447,461-462`) in
`arXiv:2408.12743`.

Unlike Olm, Signal X3DH always mandates a signed medium-term pre-key `S_B` authenticated by Bob's
identity key `b`, alongside an optional unsigned one-time pre-key `O_B`. Consequently, even if an
active attacker substitutes `O_B` and later compromises both long-term identity keys `(a, b)`, the
DH term `S_B ^ e_A` protects the X3DH master key and the transmitted Sender Keys session.

## Main definitions

- `SignalKeys`, `SignalX3DHExec`: Signal X3DH key material and active-attacker executions with all
  four DH exchanges `(B ^ e_A, S_B ^ a, S_B ^ e_A, O_B ^ e_A)` and mandatory signed pre-key.
- `SenderKeysSession`, `SignalSenderKeysExec`: Sender Keys group session (`senderSk`, symmetric
  HMAC chain `symChainKey`, `msgs`) distributed over Signal X3DH.

## Main results

- `signal_x3dh_honest_agreement`: Honest Signal X3DH peers derive equivalent master and message
  keys (`main.tex:221-222`).
- `signal_signed_prekey_authentic`: With guarded identity keys, any active attacker must deliver
  Bob's authentic signed pre-key `G ^ bobSignedPrekey`.
- `signal_x3dh_forward_secrecy`: Signal X3DH forward secrecy under compromise of both identity keys
  and active tampering with the unsigned one-time pre-key (`main.tex:223,462`).
- `signal_x3dh_unknown_key_share_without_oob`: Unknown key-share attack on Signal without
  out-of-band identity key verification (`main.tex:223`).
- `signal_id_compromise_preserves_senderKeys` and `senderKeys_confidentiality_and_authentication`:
  Compromising Signal identity keys does NOT compromise the reliant Sender Keys session against
  either an active or passive attacker (`main.tex:227,461-462`).
- `senderKeys_forward_secrecy`: Forward secrecy of the Sender Keys symmetric HMAC chain
  (`main.tex:227`).
- `senderKeys_injection_after_sender_key_compromise`: Message injection in Sender Keys after
  compromising the unratcheted sender signing key (`main.tex:445-447`).
-/

public section

namespace Papers.arxiv_2408_12743

universe u

/-! ## Signal X3DH Primitives and Active-Attacker Executions (`main.tex:221-225`) -/

/-- Domain-separation salt for Signal X3DH master key derivation. -/
@[expose] def signalMasterSalt {Atom : Type u} : Term Atom := .pubConst 400
/-- Domain-separation info tag for Signal X3DH master key derivation. -/
@[expose] def signalMasterInfo {Atom : Type u} : Term Atom := .pubConst 401
/-- Domain-separation salt for Signal initial root key derivation. -/
@[expose] def signalRootSalt {Atom : Type u} : Term Atom := .pubConst 402
/-- Domain-separation info tag for Signal initial root key derivation. -/
@[expose] def signalRootInfo {Atom : Type u} : Term Atom := .pubConst 403
/-- Domain-separation ikm tag for Signal chain key derivation. -/
@[expose] def signalChainIkm {Atom : Type u} : Term Atom := .pubConst 404
/-- Domain-separation info tag for Signal chain key derivation. -/
@[expose] def signalChainInfo {Atom : Type u} : Term Atom := .pubConst 405
/-- Domain-separation ikm tag for Signal message key derivation. -/
@[expose] def signalMsgIkm {Atom : Type u} : Term Atom := .pubConst 406
/-- Domain-separation info tag for Signal message key derivation. -/
@[expose] def signalMsgInfo {Atom : Type u} : Term Atom := .pubConst 407
/-- Associated data tag for Signal initial AEAD message. -/
@[expose] def signalAd0 {Atom : Type u} : Term Atom := .pubConst 408
/-- Index-tagged associated data for Sender Keys message `i`. -/
@[expose] def skAd {Atom : Type u} (i : ℕ) : Term Atom := .pair (.pubConst 410) (.pubConst i)

/-- Signal X3DH master key `HKDF(salt, (dh1, dh2, dh3, dh4), info)` (`main.tex:221`). -/
@[expose] def signalMasterOf {Atom : Type u} (dh1 dh2 dh3 dh4 : Term Atom) : Term Atom :=
  .hkdf signalMasterSalt (.pair4 dh1 dh2 dh3 dh4) signalMasterInfo

/-- Signal initial root key derived from the X3DH master key. -/
@[expose] def signalRootKey0 {Atom : Type u} (master : Term Atom) : Term Atom :=
  .hkdf signalRootSalt master signalRootInfo

/-- Signal initial chain key derived from the root key. -/
@[expose] def signalChainKeyOf {Atom : Type u} (rk : Term Atom) : Term Atom :=
  .hkdf rk signalChainIkm signalChainInfo

/-- Signal initial message key derived from the chain key. -/
@[expose] def signalMsgKeyOf {Atom : Type u} (ck : Term Atom) : Term Atom :=
  .hkdf ck signalMsgIkm signalMsgInfo

@[simp] theorem tag_signalMasterOf {Atom : Type u} (d1 d2 d3 d4 : Term Atom) :
    (signalMasterOf d1 d2 d3 d4).tag = .hkdf := Term.tag_hkdf _ _ _

@[simp] theorem tag_signalRootKey0 {Atom : Type u} (m : Term Atom) :
    (signalRootKey0 m).tag = .hkdf := Term.tag_hkdf _ _ _

@[simp] theorem tag_signalChainKeyOf {Atom : Type u} (rk : Term Atom) :
    (signalChainKeyOf rk).tag = .hkdf := Term.tag_hkdf _ _ _

@[simp] theorem tag_signalMsgKeyOf {Atom : Type u} (ck : Term Atom) :
    (signalMsgKeyOf ck).tag = .hkdf := Term.tag_hkdf _ _ _

/-- Honest secret atoms generated by Alice and Bob in a Signal X3DH handshake (`main.tex:221`). -/
@[ext]
structure SignalKeys (Atom : Type u) where
  /-- Alice's long-term X25519 identity key. -/
  aliceId : Atom
  /-- Alice's ephemeral X25519 key for X3DH. -/
  aliceEk : Atom
  /-- Bob's long-term X25519 identity key. -/
  bobId : Atom
  /-- Bob's medium-term signed pre-key `S_B` (always signed by `bobId`). -/
  bobSignedPrekey : Atom
  /-- Bob's unsigned one-time pre-key `O_B`. -/
  bobOneTimePrekey : Atom
  /-- Initial plaintext message sent in the X3DH handshake. -/
  msg0 : Atom
  /-- All six honest secret atoms are pairwise distinct. -/
  nodup : [aliceId, aliceEk, bobId, bobSignedPrekey, bobOneTimePrekey, msg0].Nodup

namespace SignalKeys

variable {Atom : Type u} (k : SignalKeys Atom)

/-- Disjointness of all six honest Signal secrets from a set `S`. -/
@[expose] def DisjointFrom (S : Set Atom) : Prop :=
  ∀ a ∈ [k.aliceId, k.aliceEk, k.bobId, k.bobSignedPrekey, k.bobOneTimePrekey, k.msg0], a ∉ S

/-- Alice's public identity key `G ^ aliceId`. -/
@[expose] def aliceIdPub : Term Atom := .pubKey (.atom k.aliceId)
/-- Alice's public ephemeral key `G ^ aliceEk`. -/
@[expose] def aliceEkPub : Term Atom := .pubKey (.atom k.aliceEk)
/-- Bob's public identity key `G ^ bobId`. -/
@[expose] def bobIdPub : Term Atom := .pubKey (.atom k.bobId)
/-- Bob's public signed pre-key `G ^ bobSignedPrekey`. -/
@[expose] def bobSpkPub : Term Atom := .pubKey (.atom k.bobSignedPrekey)
/-- Bob's mandatory signature over his signed pre-key `SIGN(bobId, G ^ bobSignedPrekey)`. -/
@[expose] def bobSpkSig : Term Atom := .sign (.atom k.bobId) k.bobSpkPub
/-- Bob's public one-time pre-key `G ^ bobOneTimePrekey`. -/
@[expose] def bobOpkPub : Term Atom := .pubKey (.atom k.bobOneTimePrekey)

/-- Alice's X3DH master key (`main.tex:221`):
`(1) bobIdRecv ^ aliceEk`, `(2) bobSpkRecv ^ aliceId`, `(3) bobSpkRecv ^ aliceEk`,
`(4) bobOpkRecv ^ aliceEk`. -/
@[expose] def aliceMaster (bobIdRecv bobSpkRecv bobOpkRecv : Term Atom) : Term Atom :=
  signalMasterOf
    (bobIdRecv.dhExp (.atom k.aliceEk))
    (bobSpkRecv.dhExp (.atom k.aliceId))
    (bobSpkRecv.dhExp (.atom k.aliceEk))
    (bobOpkRecv.dhExp (.atom k.aliceEk))

/-- Bob's X3DH master key (`main.tex:221`) upon receiving `(aliceIdRecv, aliceEkRecv)`:
`(1) aliceEkRecv ^ bobId`, `(2) aliceIdRecv ^ bobSignedPrekey`,
`(3) aliceEkRecv ^ bobSignedPrekey`, `(4) aliceEkRecv ^ bobOneTimePrekey`. -/
@[expose] def bobMaster (aliceIdRecv aliceEkRecv : Term Atom) : Term Atom :=
  signalMasterOf
    (aliceEkRecv.dhExp (.atom k.bobId))
    (aliceIdRecv.dhExp (.atom k.bobSignedPrekey))
    (aliceEkRecv.dhExp (.atom k.bobSignedPrekey))
    (aliceEkRecv.dhExp (.atom k.bobOneTimePrekey))

/-- Alice's initial Signal root key. -/
@[expose] def aliceRoot0 (bobIdRecv bobSpkRecv bobOpkRecv : Term Atom) : Term Atom :=
  signalRootKey0 (k.aliceMaster bobIdRecv bobSpkRecv bobOpkRecv)

/-- Alice's initial Signal chain key. -/
@[expose] def aliceChain0 (bobIdRecv bobSpkRecv bobOpkRecv : Term Atom) : Term Atom :=
  signalChainKeyOf (k.aliceRoot0 bobIdRecv bobSpkRecv bobOpkRecv)

/-- Alice's initial Signal message key. -/
@[expose] def aliceMsgKey0 (bobIdRecv bobSpkRecv bobOpkRecv : Term Atom) : Term Atom :=
  signalMsgKeyOf (k.aliceChain0 bobIdRecv bobSpkRecv bobOpkRecv)

/-- Bob's initial Signal message key. -/
@[expose] def bobMsgKey0 (aliceIdRecv aliceEkRecv : Term Atom) : Term Atom :=
  signalMsgKeyOf (signalChainKeyOf (signalRootKey0 (k.bobMaster aliceIdRecv aliceEkRecv)))

/-- Alice's initial Signal AEAD ciphertext encrypting payload `pt`. -/
@[expose] def aliceCipher0 (bobIdRecv bobSpkRecv bobOpkRecv pt : Term Atom) : Term Atom :=
  .aeadEnc (k.aliceMsgKey0 bobIdRecv bobSpkRecv bobOpkRecv) pt signalAd0

/-- Intruder knowledge from Bob's published Signal pre-key bundle. -/
@[expose] def prekeyBundleKnowledge (attackerAtoms : Set Atom) : Set (Term Atom) :=
  (Term.atom '' attackerAtoms) ∪ {k.bobIdPub, k.bobSpkPub, k.bobSpkSig, k.bobOpkPub}

/-- Intruder knowledge after Alice transmits her initial Signal X3DH message encrypting `pt`. -/
@[expose] def handshakeKnowledge (attackerAtoms : Set Atom)
    (bobIdRecv bobSpkRecv bobOpkRecv pt : Term Atom) : Set (Term Atom) :=
  k.prekeyBundleKnowledge attackerAtoms ∪
    {k.aliceIdPub, k.aliceEkPub, k.aliceCipher0 bobIdRecv bobSpkRecv bobOpkRecv pt}

end SignalKeys

/-- Active Dolev-Yao execution of a Signal X3DH handshake (`main.tex:221-225`). Pre-key signing of
`bobSignedPrekey` is ALWAYS mandatory, while `bobOneTimePrekey` is unsigned and may be mutated by
an active attacker; `guardedIds` controls whether identity keys are verified out-of-band. -/
structure SignalX3DHExec (Atom : Type u) (guardedIds : Bool) where
  /-- Honest Signal X3DH key material. -/
  keys : SignalKeys Atom
  /-- Arbitrary fresh atoms controlled initially by the attacker. -/
  attackerAtoms : Set Atom
  /-- Attacker atoms are disjoint from all six honest Signal secrets. -/
  attacker_disjoint : keys.DisjointFrom attackerAtoms
  /-- Identity public key delivered to Alice. -/
  bobIdRecv : Term Atom
  /-- Medium-term signed pre-key delivered to Alice. -/
  bobSpkRecv : Term Atom
  /-- Signature over `bobSpkRecv` delivered to Alice. -/
  bobSpkSigRecv : Term Atom
  /-- Unsigned one-time pre-key delivered to Alice (mutable by an active attacker). -/
  bobOpkRecv : Term Atom
  /-- When identity keys are guarded out-of-band, Alice receives Bob's authentic identity key. -/
  guarded_bobId : guardedIds = true → bobIdRecv = keys.bobIdPub
  /-- The delivered identity key is derivable by the active attacker. -/
  bobIdRecv_derivable : Derives (keys.prekeyBundleKnowledge attackerAtoms) bobIdRecv
  /-- The delivered signed pre-key is derivable by the active attacker. -/
  bobSpkRecv_derivable : Derives (keys.prekeyBundleKnowledge attackerAtoms) bobSpkRecv
  /-- The delivered signature is derivable by the active attacker. -/
  bobSpkSigRecv_derivable : Derives (keys.prekeyBundleKnowledge attackerAtoms) bobSpkSigRecv
  /-- The delivered one-time pre-key is derivable by the active attacker. -/
  bobOpkRecv_derivable : Derives (keys.prekeyBundleKnowledge attackerAtoms) bobOpkRecv
  /-- Signal mandates verifying `SIGNVERIF(bobIdRecv, bobSpkRecv, bobSpkSigRecv)`. -/
  signed_prekey_verif : SignVerif bobIdRecv bobSpkRecv bobSpkSigRecv

namespace SignalX3DHExec

variable {Atom : Type u} {g : Bool} (exec : SignalX3DHExec Atom g)

/-- Intruder knowledge after Alice sends her initial X3DH ciphertext encrypting `msg0`. -/
@[expose] def knowledge0 : Set (Term Atom) :=
  exec.keys.handshakeKnowledge exec.attackerAtoms exec.bobIdRecv exec.bobSpkRecv
    exec.bobOpkRecv (.atom exec.keys.msg0)

end SignalX3DHExec

/-! ## Signal X3DH Honest Agreement, Signed-Prekey Authenticity & Forward Secrecy -/

/-- Under honest delivery, Alice and Bob derive equivalent Signal X3DH master and message keys
(`main.tex:221-222`). -/
theorem signal_x3dh_honest_agreement {Atom : Type u} (k : SignalKeys Atom) :
    DHEquiv (k.aliceMaster k.bobIdPub k.bobSpkPub k.bobOpkPub)
      (k.bobMaster k.aliceIdPub k.aliceEkPub) ∧
    DHEquiv (k.aliceMsgKey0 k.bobIdPub k.bobSpkPub k.bobOpkPub)
      (k.bobMsgKey0 k.aliceIdPub k.aliceEkPub) := by
  have hM : DHEquiv (k.aliceMaster k.bobIdPub k.bobSpkPub k.bobOpkPub)
      (k.bobMaster k.aliceIdPub k.aliceEkPub) :=
    .congr_hkdf (.refl _)
      (.congr_pair (.dhComm .gen (.atom k.bobId) (.atom k.aliceEk))
        (.congr_pair (.dhComm .gen (.atom k.bobSignedPrekey) (.atom k.aliceId))
          (.congr_pair (.dhComm .gen (.atom k.bobSignedPrekey) (.atom k.aliceEk))
            (.dhComm .gen (.atom k.bobOneTimePrekey) (.atom k.aliceEk)))))
      (.refl _)
  exact ⟨hM, .congr_hkdf (.congr_hkdf (.congr_hkdf (.refl _) hM (.refl _)) (.refl _) (.refl _))
    (.refl _) (.refl _)⟩

private def signalSigForbid {Atom : Type u} (sk : Atom) (honestPk : Term Atom)
    (t : Term Atom) : Prop :=
  DHEquiv t (.atom sk) ∨ (∃ m, DHEquiv t (.sign (.atom sk) m) ∧ ¬ DHEquiv m honestPk)

private theorem not_signalSigForbid_of_tag {Atom : Type u} {sk : Atom} {honestPk t : Term Atom}
    (ha : t.tag ≠ .atom) (hs : t.tag ≠ .sign) : ¬ signalSigForbid sk honestPk t := by
  rintro (h | ⟨_, h, _⟩)
  · exact ha (h.tag_eq.trans (Term.tag_atom _))
  · exact hs (h.tag_eq.trans (Term.tag_sign _ _))

/-- With guarded identity keys, Signal's mandatory signed pre-key verification forces any active
attacker to deliver Bob's genuine signed pre-key `G ^ bobSignedPrekey`. -/
theorem signal_signed_prekey_authentic {Atom : Type u} (exec : SignalX3DHExec Atom true) :
    DHEquiv exec.bobSpkRecv exec.keys.bobSpkPub := by
  have hId : exec.bobIdRecv = exec.keys.bobIdPub := exec.guarded_bobId rfl
  have hver : SignVerif exec.keys.bobIdPub exec.bobSpkRecv exec.bobSpkSigRecv :=
    hId ▸ exec.signed_prekey_verif
  let S : ForbiddenSpec Atom := {
    forbid := signalSigForbid exec.keys.bobId exec.keys.bobSpkPub
    equiv_closed := fun heq h => by
      rcases h with h | ⟨m, h, hne⟩
      · exact Or.inl (heq.symm.trans h)
      · exact Or.inr ⟨m, heq.symm.trans h, hne⟩
    not_pubConst := fun _ => not_signalSigForbid_of_tag (by simp) (by simp)
    not_gen := not_signalSigForbid_of_tag (by simp) (by simp)
    not_pair := fun _ _ => not_signalSigForbid_of_tag (by simp) (by simp)
    dhExp_closed := fun h => absurd h (not_signalSigForbid_of_tag (by simp) (by simp))
    hash_closed := fun h => absurd h (not_signalSigForbid_of_tag (by simp) (by simp))
    hkdf_closed := fun h => absurd h (not_signalSigForbid_of_tag (by simp) (by simp))
    hmac_closed := fun h => absurd h (not_signalSigForbid_of_tag (by simp) (by simp))
    enc_closed := fun h => absurd h (not_signalSigForbid_of_tag (by simp) (by simp))
    aeadEnc_closed := fun h => absurd h (not_signalSigForbid_of_tag (by simp) (by simp))
    sign_closed := fun h => by
      rcases h with h | ⟨_, h, _⟩
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact Or.inl (Safe.not_of_forbid (Or.inl (DHEquiv.sign_inj h).1))
  }
  have hK : ∀ t ∈ exec.keys.prekeyBundleKnowledge exec.attackerAtoms, Safe S.forbid t := by
    intro t ht
    rcases ht with ⟨a, ha, rfl⟩ | (rfl | rfl | rfl | rfl)
    · rw [Safe.atom_eq]
      rintro (h | ⟨_, h, _⟩)
      · exact exec.attacker_disjoint exec.keys.bobId (by simp) (DHEquiv.atom_inj h ▸ ha)
      · exact DHEquiv.not_of_tag_ne (by simp) h
    · rw [SignalKeys.bobIdPub, Safe.dhExp_eq]; exact not_signalSigForbid_of_tag (by simp) (by simp)
    · rw [SignalKeys.bobSpkPub, Safe.dhExp_eq]; exact not_signalSigForbid_of_tag (by simp) (by simp)
    · rw [SignalKeys.bobSpkSig, Safe.sign_eq]
      rintro (h | ⟨_, h, hne⟩)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact hne (DHEquiv.sign_inj h).2.symm
    · rw [SignalKeys.bobOpkPub, Safe.dhExp_eq]; exact not_signalSigForbid_of_tag (by simp) (by simp)
  exact S.signVerif_authorized
    (Authorized := fun m => DHEquiv m exec.keys.bobSpkPub) hK
    (fun m hna => Or.inr ⟨m, .refl _, hna⟩) exec.bobSpkSigRecv_derivable hver

/-- **Signal X3DH Unknown Key-Share Attack Without Out-of-Band Verification** (`main.tex:223`):
when identity keys are not guarded out-of-band (`guardedIds = false`), an active attacker Mallory
replaces Bob's identity key, signed pre-key (re-signed under `mId`), and one-time pre-key, deriving
Alice's X3DH master key, initial message key, and plaintext `msg0`. -/
theorem signal_x3dh_unknown_key_share_without_oob {Atom : Type u}
    (k : SignalKeys Atom) (mId mSpk mOpk : Atom) (hdisj : k.DisjointFrom {mId, mSpk, mOpk}) :
    ∃ exec : SignalX3DHExec Atom false,
      exec.keys = k ∧
      exec.attackerAtoms = {mId, mSpk, mOpk} ∧
      Derives exec.knowledge0 (k.aliceMaster exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) ∧
      Derives exec.knowledge0 (k.aliceMsgKey0 exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) ∧
      Derives exec.knowledge0 (.atom k.msg0) := by
  have hmId : Derives (k.prekeyBundleKnowledge {mId, mSpk, mOpk}) (.atom mId) :=
    .mem (Or.inl ⟨mId, Or.inl rfl, rfl⟩)
  have hmSpk : Derives (k.prekeyBundleKnowledge {mId, mSpk, mOpk}) (.atom mSpk) :=
    .mem (Or.inl ⟨mSpk, Or.inr (Or.inl rfl), rfl⟩)
  have hmOpk : Derives (k.prekeyBundleKnowledge {mId, mSpk, mOpk}) (.atom mOpk) :=
    .mem (Or.inl ⟨mOpk, Or.inr (Or.inr rfl), rfl⟩)
  let exec : SignalX3DHExec Atom false := {
    keys := k
    attackerAtoms := {mId, mSpk, mOpk}
    attacker_disjoint := hdisj
    bobIdRecv := Term.pubKey (.atom mId)
    bobSpkRecv := Term.pubKey (.atom mSpk)
    bobSpkSigRecv := .sign (.atom mId) (Term.pubKey (.atom mSpk))
    bobOpkRecv := Term.pubKey (.atom mOpk)
    guarded_bobId := fun h => absurd h (by decide)
    bobIdRecv_derivable := Derives.pubKey hmId
    bobSpkRecv_derivable := Derives.pubKey hmSpk
    bobSpkSigRecv_derivable := .sign hmId (Derives.pubKey hmSpk)
    bobOpkRecv_derivable := Derives.pubKey hmOpk
    signed_prekey_verif := signVerif_self _ _
  }
  have hsub : k.prekeyBundleKnowledge {mId, mSpk, mOpk} ⊆ exec.knowledge0 := fun _ ht => Or.inl ht
  have hmId' := hmId.mono hsub
  have hmSpk' := hmSpk.mono hsub
  have hmOpk' := hmOpk.mono hsub
  have hA : Derives exec.knowledge0 k.aliceIdPub := .mem (Or.inr (Or.inl rfl))
  have hEA : Derives exec.knowledge0 k.aliceEkPub := .mem (Or.inr (Or.inr (Or.inl rfl)))
  have hc0 : Derives exec.knowledge0
      (k.aliceCipher0 exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv (.atom k.msg0)) :=
    .mem (Or.inr (Or.inr (Or.inr rfl)))
  have hdh1 : Derives exec.knowledge0 ((Term.pubKey (.atom mId)).dhExp (.atom k.aliceEk)) :=
    Derives.dhShared_of_right hEA hmId'
  have hdh2 : Derives exec.knowledge0 ((Term.pubKey (.atom mSpk)).dhExp (.atom k.aliceId)) :=
    Derives.dhShared_of_right hA hmSpk'
  have hdh3 : Derives exec.knowledge0 ((Term.pubKey (.atom mSpk)).dhExp (.atom k.aliceEk)) :=
    Derives.dhShared_of_right hEA hmSpk'
  have hdh4 : Derives exec.knowledge0 ((Term.pubKey (.atom mOpk)).dhExp (.atom k.aliceEk)) :=
    Derives.dhShared_of_right hEA hmOpk'
  have hM : Derives exec.knowledge0
      (k.aliceMaster exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) :=
    .hkdf (.pubConst _) (Derives.pair4 hdh1 hdh2 hdh3 hdh4) (.pubConst _)
  have hMk : Derives exec.knowledge0
      (k.aliceMsgKey0 exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) :=
    .hkdf (.hkdf (.hkdf (.pubConst _) hM (.pubConst _)) (.pubConst _) (.pubConst _))
      (.pubConst _) (.pubConst _)
  exact ⟨exec, rfl, rfl, hM, hMk, .aeadDec hc0 hMk⟩

/-! ## Sender Keys Definitions and Composition with Signal X3DH -/

/-- Honest cryptographic material for a Sender Keys / Sender Keys+ group session
(`main.tex:227-231,295,445-449`). -/
@[ext]
structure SenderKeysSession (Atom : Type u) where
  /-- Sender's initial signing key (`sk_0`). -/
  senderSk : Atom
  /-- Initial symmetric HMAC chain seed (`ck_0`). -/
  chainSeed : Atom
  /-- Indexed stream of group plaintext messages. -/
  msgs : ℕ → Atom
  /-- Signing key and chain seed are distinct. -/
  keys_nodup : senderSk ≠ chainSeed
  /-- Distinct message indices carry distinct plaintext atoms. -/
  msgs_inj : Function.Injective msgs
  /-- Plaintexts are disjoint from both `senderSk` and `chainSeed`. -/
  msgs_disjoint_keys : ∀ i, msgs i ≠ senderSk ∧ msgs i ≠ chainSeed

namespace SenderKeysSession

variable {Atom : Type u} (sk : SenderKeysSession Atom)

/-- Disjointness of all Sender Keys secrets (signing key, chain seed, and messages) from `S`. -/
@[expose] def DisjointFromSet (S : Set Atom) : Prop :=
  sk.senderSk ∉ S ∧ sk.chainSeed ∉ S ∧ ∀ i, sk.msgs i ∉ S

/-- Disjointness of all Sender Keys secrets from all six Signal X3DH secrets. -/
@[expose] def DisjointFromSignal (k : SignalKeys Atom) : Prop :=
  sk.DisjointFromSet
    {k.aliceId, k.aliceEk, k.bobId, k.bobSignedPrekey, k.bobOneTimePrekey, k.msg0}

/-- Static public verification key `G ^ senderSk` in standard Sender Keys. -/
@[expose] def senderPk : Term Atom := .pubKey (.atom sk.senderSk)

/-- Symmetric HMAC chain key `ck_i` at index `i` (reusing `symChainKey`). -/
@[expose] def chainAt (i : ℕ) : Term Atom := symChainKey (.atom sk.chainSeed) i

/-- Symmetric message encryption key `mk_i` at index `i` (reusing `symChainMsgKey`). -/
@[expose] def keyAt (i : ℕ) : Term Atom := symChainMsgKey (.atom sk.chainSeed) i

/-- Sender Keys distribution payload `(G ^ senderSk, ck_0)` transmitted over Signal X3DH. -/
@[expose] def sessionBundle : Term Atom := .pair sk.senderPk (.atom sk.chainSeed)

/-- Standard Sender Keys AEAD ciphertext for message index `i`. -/
@[expose] def cipherAt (i : ℕ) : Term Atom :=
  .aeadEnc (sk.keyAt i) (.atom (sk.msgs i)) (skAd i)

/-- Standard Sender Keys signature `SIGN(senderSk, cipherAt i)` for message index `i`. -/
@[expose] def sigAt (i : ℕ) : Term Atom := .sign (.atom sk.senderSk) (sk.cipherAt i)

/-- Full observable group traffic for standard Sender Keys. -/
@[expose] def traffic : Set (Term Atom) :=
  {t | ∃ i : ℕ, t = sk.cipherAt i ∨ t = sk.sigAt i}

@[simp] theorem tag_keyAt (i : ℕ) : (sk.keyAt i).tag = .hmac := Term.tag_hmac _ _

@[simp] theorem tag_chainAt_zero : (sk.chainAt 0).tag = .atom := Term.tag_atom _

@[simp] theorem tag_chainAt_succ (n : ℕ) : (sk.chainAt (n + 1)).tag = .hmac := Term.tag_hmac _ _

end SenderKeysSession

/-- Active Dolev-Yao execution composing Signal X3DH (transmitting `senderKeys.sessionBundle`)
with a Sender Keys group message stream. -/
structure SignalSenderKeysExec (Atom : Type u) (guardedIds : Bool) where
  /-- Underlying pairwise Signal X3DH execution. -/
  signal : SignalX3DHExec Atom guardedIds
  /-- Sender Keys group session distributed over Signal X3DH. -/
  senderKeys : SenderKeysSession Atom
  /-- All Sender Keys secrets are disjoint from the attacker's initial atoms. -/
  sk_disjoint_attacker : senderKeys.DisjointFromSet signal.attackerAtoms
  /-- All Sender Keys secrets are disjoint from the Signal X3DH secrets. -/
  sk_disjoint_signal : senderKeys.DisjointFromSignal signal.keys

namespace SignalSenderKeysExec

variable {Atom : Type u} {g : Bool} (exec : SignalSenderKeysExec Atom g)

/-- Intruder knowledge for standard Signal + Sender Keys. -/
@[expose] def knowledge : Set (Term Atom) :=
  exec.signal.keys.handshakeKnowledge exec.signal.attackerAtoms
    exec.signal.bobIdRecv exec.signal.bobSpkRecv exec.signal.bobOpkRecv
    exec.senderKeys.sessionBundle ∪
  exec.senderKeys.traffic

end SignalSenderKeysExec

/-! ## Shared Signal X3DH Protection Layer and Chain Helpers -/

/-- Injectivity of `symChainKey` up to `DHEquiv` (by strict term-size monotonicity). -/
theorem symChainKey_inj_of_dhEquiv {Atom : Type u} {ck0 : Term Atom} {i j : ℕ}
    (h : DHEquiv (symChainKey ck0 i) (symChainKey ck0 j)) : i = j := by
  have hs := h.size_eq
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hs (Nat.ne_of_lt (symChainKey_size_lt ck0 hlt))
  · exact heq
  · exact absurd hs (Nat.ne_of_gt (symChainKey_size_lt ck0 hgt))

/-- Tag classification for symmetric chain keys seeded from an atom. -/
theorem symChainKey_tag {Atom : Type u} (a : Atom) (n : ℕ) :
    (symChainKey (.atom a) n).tag = .atom ∨ (symChainKey (.atom a) n).tag = .hmac := by
  cases n <;> simp

/-- Signal X3DH protected-key layer driven by `dh3 = bobSpkRecv ^ aliceEk` (`secA, secB`). -/
@[expose] def IsSignalProtLayer {Atom : Type u} (secA secB : Atom) (t : Term Atom) : Prop :=
  DHEquiv t (.atom secA) ∨
  DHEquiv t (.atom secB) ∨
  HasDHExps secA secB t ∨
  (∃ d1 d2 d3 d4, DHEquiv t (signalMasterOf d1 d2 d3 d4) ∧ HasDHExps secA secB d3) ∨
  (∃ m, (∃ d1 d2 d3 d4, DHEquiv m (signalMasterOf d1 d2 d3 d4) ∧ HasDHExps secA secB d3) ∧
    DHEquiv t (signalRootKey0 m)) ∨
  (∃ rk, (∃ m, (∃ d1 d2 d3 d4, DHEquiv m (signalMasterOf d1 d2 d3 d4) ∧ HasDHExps secA secB d3) ∧
    DHEquiv rk (signalRootKey0 m)) ∧ DHEquiv t (signalChainKeyOf rk)) ∨
  (∃ ck, (∃ rk, (∃ m, (∃ d1 d2 d3 d4, DHEquiv m (signalMasterOf d1 d2 d3 d4) ∧
    HasDHExps secA secB d3) ∧ DHEquiv rk (signalRootKey0 m)) ∧
    DHEquiv ck (signalChainKeyOf rk)) ∧ DHEquiv t (signalMsgKeyOf ck))

/-- Tag classification for `IsSignalProtLayer`. -/
theorem signalProtLayer_tag {Atom : Type u} {secA secB : Atom} {t : Term Atom}
    (h : IsSignalProtLayer secA secB t) :
    t.tag = .atom ∨ t.tag = .dhExp ∨ t.tag = .hkdf := by
  rcases h with h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact Or.inl (h.tag_eq.trans (Term.tag_atom _))
  · exact Or.inl (h.tag_eq.trans (Term.tag_atom _))
  · exact Or.inr (Or.inl (Classical.byContradiction
      (fun hne => HasDHExps.not_of_tag_ne_dhExp hne h)))
  · exact Or.inr (Or.inr (h.tag_eq.trans (Term.tag_hkdf _ _ _)))
  · exact Or.inr (Or.inr (h.tag_eq.trans (Term.tag_hkdf _ _ _)))
  · exact Or.inr (Or.inr (h.tag_eq.trans (Term.tag_hkdf _ _ _)))
  · exact Or.inr (Or.inr (h.tag_eq.trans (Term.tag_hkdf _ _ _)))

/-- Equivalence closure of `IsSignalProtLayer`. -/
theorem signalProtLayer_equiv {Atom : Type u} {secA secB : Atom} {t₁ t₂ : Term Atom}
    (heq : DHEquiv t₁ t₂) (h : IsSignalProtLayer secA secB t₁) :
    IsSignalProtLayer secA secB t₂ := by
  rcases h with h | h | h | ⟨d1, d2, d3, d4, h, hp⟩ | ⟨m, hm, h⟩ | ⟨rk, hrk, h⟩ | ⟨ck, hck, h⟩
  · exact Or.inl (heq.symm.trans h)
  · exact Or.inr (Or.inl (heq.symm.trans h))
  · exact Or.inr (Or.inr (Or.inl (h.of_equiv heq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d1, d2, d3, d4, heq.symm.trans h, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, heq.symm.trans h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rk, hrk, heq.symm.trans h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ck, hck, heq.symm.trans h⟩)))))

/-- **Signal X3DH Forward Secrecy** (`main.tex:223,462`): even when BOTH long-term identity private
keys (`aliceId`, `bobId`) are leaked AND even if an active attacker replaces the unsigned one-time
pre-key `bobOpkRecv`, the signed pre-key term `dh3 = bobSpkRecv ^ aliceEk` protects the X3DH
master key, message key, and initial plaintext `msg0`. -/
theorem signal_x3dh_forward_secrecy {Atom : Type u} (exec : SignalX3DHExec Atom true) :
    let K := exec.knowledge0 ∪ {.atom exec.keys.aliceId, .atom exec.keys.bobId}
    ¬ Derives K (exec.keys.aliceMaster exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) ∧
    ¬ Derives K (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) ∧
    ¬ Derives K (.atom exec.keys.msg0) := by
  intro K
  have hspk : DHEquiv exec.bobSpkRecv exec.keys.bobSpkPub := signal_signed_prekey_authentic exec
  have hnodup := exec.keys.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at hnodup
  have hEkNeSpk : exec.keys.aliceEk ≠ exec.keys.bobSignedPrekey := hnodup.2.1.2.1
  let F : Term Atom → Prop := fun t =>
    IsSignalProtLayer exec.keys.aliceEk exec.keys.bobSignedPrekey t ∨
    DHEquiv t (.atom exec.keys.msg0)
  have hEquiv : ∀ {t₁ t₂ : Term Atom}, DHEquiv t₁ t₂ → F t₁ → F t₂ := by
    intro t₁ t₂ heq h
    rcases h with h | h
    · exact Or.inl (signalProtLayer_equiv heq h)
    · exact Or.inr (heq.symm.trans h)
  have hnotTag : ∀ {t : Term Atom}, t.tag ≠ .atom → t.tag ≠ .dhExp → t.tag ≠ .hkdf → ¬ F t := by
    intro t ha hd hh h
    rcases h with h | h
    · rcases signalProtLayer_tag h with ht | ht | ht
      · exact ha ht
      · exact hd ht
      · exact hh ht
    · exact ha (h.tag_eq.trans (Term.tag_atom _))
  let S : ForbiddenSpec Atom := {
    forbid := F
    equiv_closed := hEquiv
    not_pubConst := fun _ => hnotTag (by simp) (by simp) (by simp)
    not_gen := hnotTag (by simp) (by simp) (by simp)
    not_pair := fun _ _ => hnotTag (by simp) (by simp) (by simp)
    dhExp_closed := fun {b e} h => by
      rcases h with (h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | h
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · classical
        by_cases ha : DHEquiv e (.atom exec.keys.aliceEk)
        · exact Or.inr (Safe.not_of_forbid (Or.inl (Or.inl ha)))
        · by_cases hb : DHEquiv e (.atom exec.keys.bobSignedPrekey)
          · exact Or.inr (Safe.not_of_forbid (Or.inl (Or.inr (Or.inl hb))))
          · exact Or.inl (Safe.not_of_forbid
              (Or.inl (Or.inr (Or.inr (Or.inl (h.dhExp_inv ha hb))))))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    hash_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp))
    hkdf_closed := fun {salt ikm info} h => by
      rcases h with (h | h | h | ⟨d1, d2, d3, d4, heq, hd3⟩ | ⟨m, hm, heq⟩ | ⟨rk, hrk, heq⟩ |
        ⟨ck, hck, heq⟩) | h
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (HasDHExps.not_of_tag_ne_dhExp (by simp))
      · have hikm := (DHEquiv.hkdf_inj heq).2.1
        have huns : ¬ Safe F (.pair4 d1 d2 d3 d4) :=
          Safe.not_pair_right (Safe.not_pair_right (Safe.not_pair_left
            (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inl hd3)))))))
        exact Or.inr (Or.inl (Safe.not_of_equiv hEquiv hikm.symm huns))
      · have hikm := (DHEquiv.hkdf_inj heq).2.1
        exact Or.inr (Or.inl (Safe.not_of_equiv hEquiv hikm.symm
          (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hm))))))))
      · have hsalt := (DHEquiv.hkdf_inj heq).1
        exact Or.inl (Safe.not_of_equiv hEquiv hsalt.symm
          (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrk))))))))
      · have hsalt := (DHEquiv.hkdf_inj heq).1
        exact Or.inl (Safe.not_of_equiv hEquiv hsalt.symm
          (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hck)))))))))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    hmac_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp))
    enc_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp))
    aeadEnc_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp))
    sign_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp))
  }
  have hdh3 : HasDHExps exec.keys.aliceEk exec.keys.bobSignedPrekey
      (exec.bobSpkRecv.dhExp (.atom exec.keys.aliceEk)) :=
    HasDHExps.dhShared.of_equiv
      ((DHEquiv.dhComm .gen (.atom exec.keys.aliceEk) (.atom exec.keys.bobSignedPrekey)).trans
        (.congr_dhExp hspk.symm (.refl _)))
  have hMProt : IsSignalProtLayer exec.keys.aliceEk exec.keys.bobSignedPrekey
      (exec.keys.aliceMaster exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, .refl _, hdh3⟩)))
  have hMkProt : IsSignalProtLayer exec.keys.aliceEk exec.keys.bobSignedPrekey
      (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobSpkRecv exec.bobOpkRecv) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, ⟨_, ⟨_, ⟨_, _, _, _, .refl _, hdh3⟩, .refl _⟩, .refl _⟩, .refl _⟩)))))
  have hPubSafe : ∀ x : Term Atom, Safe S.forbid (.pubKey x) := by
    intro x; rw [Safe.dhExp_eq]
    rintro ((h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | h)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact HasDHExps.not_pubKey hEkNeSpk x h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hAtomSafe : ∀ a : Atom, a ≠ exec.keys.aliceEk → a ≠ exec.keys.bobSignedPrekey →
      a ≠ exec.keys.msg0 → Safe S.forbid (.atom a) := by
    intro a h1 h2 h3; rw [Safe.atom_eq]
    rintro ((h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | h)
    · exact h1 (DHEquiv.atom_inj h)
    · exact h2 (DHEquiv.atom_inj h)
    · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact h3 (DHEquiv.atom_inj h)
  have hK : ∀ t ∈ K, Safe S.forbid t := by
    intro t ht
    rcases ht with ((⟨a, ha, rfl⟩ | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl)
    · exact hAtomSafe a
        (fun h => exec.attacker_disjoint exec.keys.aliceEk (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.bobSignedPrekey (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.msg0 (by simp) (h ▸ ha))
    · exact hPubSafe _
    · exact hPubSafe _
    · rw [SignalKeys.bobSpkSig, Safe.sign_eq]; exact hnotTag (by simp) (by simp) (by simp)
    · exact hPubSafe _
    · exact hPubSafe _
    · exact hPubSafe _
    · exact Safe.aeadEnc_of_unsafe_key (hnotTag (by simp) (by simp) (by simp))
        (Safe.not_of_forbid (Or.inl hMkProt))
    · exact hAtomSafe _ hnodup.1.1 hnodup.1.2.2.1 hnodup.1.2.2.2.2
    · exact hAtomSafe _ (fun h => hnodup.2.1.1 h.symm) hnodup.2.2.1.1 hnodup.2.2.1.2.2
  exact ⟨S.not_derives hK (Or.inl hMProt), S.not_derives hK (Or.inl hMkProt),
    S.not_derives hK (Or.inr (.refl _))⟩

/-! ## Section 4.3.2 & Section 2.1: Signal + Sender Keys Security & Forward Secrecy -/

private def signalSKForbid {Atom : Type u} (secA secB : Atom) (sk : SenderKeysSession Atom)
    (t : Term Atom) : Prop :=
  IsSignalProtLayer secA secB t ∨
  (∃ n, DHEquiv t (sk.chainAt n)) ∨
  (∃ n, DHEquiv t (sk.keyAt n)) ∨
  (∃ n, DHEquiv t (.atom (sk.msgs n))) ∨
  DHEquiv t (.atom sk.senderSk) ∨
  (∃ m, DHEquiv t (.sign (.atom sk.senderSk) m) ∧ ¬ ∃ n, DHEquiv m (sk.cipherAt n)) ∨
  (∃ n m, DHEquiv t (.aeadEnc (sk.keyAt n) m (skAd n)) ∧ ¬ DHEquiv m (.atom (sk.msgs n)))

private theorem signalSKForbid_not_of_tag {Atom : Type u} {secA secB : Atom}
    {sk : SenderKeysSession Atom} {t : Term Atom}
    (hno : t.tag ≠ .atom ∧ t.tag ≠ .dhExp ∧ t.tag ≠ .hkdf ∧ t.tag ≠ .hmac ∧
      t.tag ≠ .sign ∧ t.tag ≠ .aeadEnc) :
    ¬ signalSKForbid secA secB sk t := by
  rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩)
  · rcases signalProtLayer_tag h with ht | ht | ht
    · exact hno.1 ht
    · exact hno.2.1 ht
    · exact hno.2.2.1 ht
  · rcases symChainKey_tag sk.chainSeed n with ht | ht
    · exact hno.1 (h.tag_eq.trans ht)
    · exact hno.2.2.2.1 (h.tag_eq.trans ht)
  · exact hno.2.2.2.1 (h.tag_eq.trans (Term.tag_hmac _ _))
  · exact hno.1 (h.tag_eq.trans (Term.tag_atom _))
  · exact hno.1 (h.tag_eq.trans (Term.tag_atom _))
  · exact hno.2.2.2.2.1 (h.tag_eq.trans (Term.tag_sign _ _))
  · exact hno.2.2.2.2.2 (h.tag_eq.trans (Term.tag_aeadEnc _ _ _))

/-- **Section 4.3.2: Signal Identity Key Compromise Does Not Compromise Sender Keys**
(`main.tex:461-462`): for ANY active-attacker (and hence also any passive-attacker) execution of
Signal X3DH + Sender Keys with guarded identity keys, even if BOTH Signal long-term identity
private keys (`aliceId` and `bobId`) are compromised, every Sender Keys encryption key and group
message remains confidential and authenticated. -/
theorem signal_id_compromise_preserves_senderKeys {Atom : Type u}
    (exec : SignalSenderKeysExec Atom true) :
    let K := exec.knowledge ∪ {.atom exec.signal.keys.aliceId, .atom exec.signal.keys.bobId}
    (∀ i : ℕ,
      ¬ Derives K (exec.senderKeys.keyAt i) ∧
      ¬ Derives K (.atom (exec.senderKeys.msgs i)) ∧
      ∀ (ct pt : Term Atom),
        Derives K ct →
        AeadAccepts (exec.senderKeys.keyAt i) (skAd i) ct pt →
        DHEquiv pt (.atom (exec.senderKeys.msgs i))) ∧
    (∀ (ct sig : Term Atom),
      Derives K ct → Derives K sig →
      SignVerif exec.senderKeys.senderPk ct sig →
      ∃ j : ℕ, DHEquiv ct (exec.senderKeys.cipherAt j)) := by
  intro K
  have hspk : DHEquiv exec.signal.bobSpkRecv exec.signal.keys.bobSpkPub :=
    signal_signed_prekey_authentic exec.signal
  have hnodup := exec.signal.keys.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at hnodup
  have hEkNeSpk : exec.signal.keys.aliceEk ≠ exec.signal.keys.bobSignedPrekey := hnodup.2.1.2.1
  let F := signalSKForbid exec.signal.keys.aliceEk exec.signal.keys.bobSignedPrekey exec.senderKeys
  have hEquiv : ∀ {t₁ t₂ : Term Atom}, DHEquiv t₁ t₂ → F t₁ → F t₂ := by
    intro t₁ t₂ heq h
    rcases h with h | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | h | ⟨m, h, hna⟩ | ⟨n, m, h, hna⟩
    · exact Or.inl (signalProtLayer_equiv heq h)
    · exact Or.inr (Or.inl ⟨n, heq.symm.trans h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, heq.symm.trans h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, heq.symm.trans h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq.symm.trans h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, heq.symm.trans h, hna⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, m, heq.symm.trans h, hna⟩)))))
  let S : ForbiddenSpec Atom := {
    forbid := F
    equiv_closed := hEquiv
    not_pubConst := fun _ => signalSKForbid_not_of_tag (by simp)
    not_gen := signalSKForbid_not_of_tag (by simp)
    not_pair := fun _ _ => signalSKForbid_not_of_tag (by simp)
    dhExp_closed := fun {b e} h => by
      rcases h with (h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) |
        ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · classical
        by_cases ha : DHEquiv e (.atom exec.signal.keys.aliceEk)
        · exact Or.inr (Safe.not_of_forbid (Or.inl (Or.inl ha)))
        · by_cases hb : DHEquiv e (.atom exec.signal.keys.bobSignedPrekey)
          · exact Or.inr (Safe.not_of_forbid (Or.inl (Or.inr (Or.inl hb))))
          · exact Or.inl (Safe.not_of_forbid
              (Or.inl (Or.inr (Or.inr (Or.inl (h.dhExp_inv ha hb))))))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    hash_closed := fun h => absurd h (signalSKForbid_not_of_tag (by simp))
    hkdf_closed := fun {salt ikm info} h => by
      rcases h with (h | h | h | ⟨d1, d2, d3, d4, heq, hd3⟩ | ⟨m, hm, heq⟩ | ⟨rk, hrk, heq⟩ |
        ⟨ck, hck, heq⟩) | ⟨n, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd h (HasDHExps.not_of_tag_ne_dhExp (by simp))
      · have hikm := (DHEquiv.hkdf_inj heq).2.1
        have huns : ¬ Safe F (.pair4 d1 d2 d3 d4) :=
          Safe.not_pair_right (Safe.not_pair_right (Safe.not_pair_left
            (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inl hd3)))))))
        exact Or.inr (Or.inl (Safe.not_of_equiv hEquiv hikm.symm huns))
      · have hikm := (DHEquiv.hkdf_inj heq).2.1
        exact Or.inr (Or.inl (Safe.not_of_equiv hEquiv hikm.symm
          (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hm))))))))
      · have hsalt := (DHEquiv.hkdf_inj heq).1
        exact Or.inl (Safe.not_of_equiv hEquiv hsalt.symm
          (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrk))))))))
      · have hsalt := (DHEquiv.hkdf_inj heq).1
        exact Or.inl (Safe.not_of_equiv hEquiv hsalt.symm
          (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hck)))))))))
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    hmac_closed := fun {k m} h => by
      rcases h with h | ⟨n, heq⟩ | ⟨n, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · cases n with
        | zero => exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
        | succ n =>
          exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inl ⟨n, (DHEquiv.hmac_inj heq).1⟩)))
      · exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inl ⟨n, (DHEquiv.hmac_inj heq).1⟩)))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    enc_closed := fun h => absurd h (signalSKForbid_not_of_tag (by simp))
    aeadEnc_closed := fun {k m a} h => by
      rcases h with h | ⟨n, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨n, _, heq, _⟩
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact Or.inl (Safe.not_of_forbid
          (Or.inr (Or.inr (Or.inl ⟨n, (DHEquiv.aeadEnc_inj heq).1⟩))))
    sign_closed := fun {k m} h => by
      rcases h with h | ⟨n, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact Or.inl (Safe.not_of_forbid
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (DHEquiv.sign_inj heq).1))))))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
  }
  have hdh3 : HasDHExps exec.signal.keys.aliceEk exec.signal.keys.bobSignedPrekey
      (exec.signal.bobSpkRecv.dhExp (.atom exec.signal.keys.aliceEk)) :=
    HasDHExps.dhShared.of_equiv
      ((DHEquiv.dhComm .gen (.atom exec.signal.keys.aliceEk)
        (.atom exec.signal.keys.bobSignedPrekey)).trans (.congr_dhExp hspk.symm (.refl _)))
  have hMkProt : IsSignalProtLayer exec.signal.keys.aliceEk exec.signal.keys.bobSignedPrekey
      (exec.signal.keys.aliceMsgKey0 exec.signal.bobIdRecv exec.signal.bobSpkRecv
        exec.signal.bobOpkRecv) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, ⟨_, ⟨_, ⟨_, _, _, _, .refl _, hdh3⟩, .refl _⟩, .refl _⟩, .refl _⟩)))))
  have hAtomSafe : ∀ a : Atom,
      a ≠ exec.signal.keys.aliceEk → a ≠ exec.signal.keys.bobSignedPrekey →
      a ≠ exec.senderKeys.senderSk → a ≠ exec.senderKeys.chainSeed →
      (∀ i, a ≠ exec.senderKeys.msgs i) → Safe S.forbid (.atom a) := by
    intro a h1 h2 h3 h4 h5; rw [Safe.atom_eq]
    rintro ((h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) |
      ⟨n, h⟩ | ⟨_, h⟩ | ⟨i, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩)
    · exact h1 (DHEquiv.atom_inj h)
    · exact h2 (DHEquiv.atom_inj h)
    · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · cases n with
      | zero => exact h4 (DHEquiv.atom_inj h)
      | succ _ => exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact h5 i (DHEquiv.atom_inj h)
    · exact h3 (DHEquiv.atom_inj h)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hPubSafe : ∀ x : Term Atom, Safe S.forbid (.pubKey x) := by
    intro x; rw [Safe.dhExp_eq]
    rintro ((h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) |
      ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact HasDHExps.not_pubKey hEkNeSpk x h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
      · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact absurd (h.tag_eq.trans ht) (by simp)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hK : ∀ t ∈ K, Safe S.forbid t := by
    intro t ht
    rcases ht with (((⟨a, ha, rfl⟩ | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      ⟨j, rfl | rfl⟩) | (rfl | rfl)
    · exact hAtomSafe a
        (fun h => exec.signal.attacker_disjoint exec.signal.keys.aliceEk (by simp) (h ▸ ha))
        (fun h => exec.signal.attacker_disjoint exec.signal.keys.bobSignedPrekey (by simp) (h ▸ ha))
        (fun h => exec.sk_disjoint_attacker.1 (h ▸ ha))
        (fun h => exec.sk_disjoint_attacker.2.1 (h ▸ ha))
        (fun i h => exec.sk_disjoint_attacker.2.2 i (h ▸ ha))
    · exact hPubSafe _
    · exact hPubSafe _
    · rw [SignalKeys.bobSpkSig, Safe.sign_eq]
      rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩)
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact exec.sk_disjoint_signal.1 (DHEquiv.atom_inj (DHEquiv.sign_inj h).1 ▸ by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact hPubSafe _
    · exact hPubSafe _
    · exact hPubSafe _
    · refine Safe.aeadEnc_of_unsafe_key ?_ (Safe.not_of_forbid (Or.inl hMkProt))
      rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩)
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp [SignalKeys.aliceMsgKey0]) (DHEquiv.aeadEnc_inj h).1
    · refine Safe.aeadEnc_of_unsafe_key ?_
        (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl ⟨j, .refl _⟩))))
      rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨i, m, h, hna⟩)
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · obtain ⟨_, hm, ha⟩ := DHEquiv.aeadEnc_inj h
        have hji : j = i := DHEquiv.pubConst_inj (DHEquiv.pair_inj ha).2
        subst hji
        exact hna hm.symm
    · rw [SenderKeysSession.sigAt, Safe.sign_eq]
      rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨m, h, hna⟩ | ⟨_, _, h, _⟩)
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact hna ⟨j, (DHEquiv.sign_inj h).2.symm⟩
      · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact hAtomSafe _ hnodup.1.1 hnodup.1.2.2.1
        (fun h => exec.sk_disjoint_signal.1 (h ▸ by simp))
        (fun h => exec.sk_disjoint_signal.2.1 (h ▸ by simp))
        (fun i h => exec.sk_disjoint_signal.2.2 i (h ▸ by simp))
    · exact hAtomSafe _ (fun h => hnodup.2.1.1 h.symm) hnodup.2.2.1.1
        (fun h => exec.sk_disjoint_signal.1 (h ▸ by simp))
        (fun h => exec.sk_disjoint_signal.2.1 (h ▸ by simp))
        (fun i h => exec.sk_disjoint_signal.2.2 i (h ▸ by simp))
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inl ⟨i, .refl _⟩)))
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, .refl _⟩))))
  · intro ct pt hct hacc
    have hauth := S.aeadAccepts_authorized
      (Authorized := fun m a => DHEquiv m (.atom (exec.senderKeys.msgs i)) ∨ ¬ DHEquiv a (skAd i))
      hK
      (fun m a hna => by
        obtain ⟨hm, ha⟩ := not_or.mp hna
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨i, m, .congr_aeadEnc (.refl _) (.refl _) (Classical.not_not.mp ha), hm⟩))))))
      hct hacc
    exact hauth.resolve_right (not_not.mpr (.refl _))
  · intro ct sig _ hsig hver
    exact S.signVerif_authorized
      (Authorized := fun m => ∃ j, DHEquiv m (exec.senderKeys.cipherAt j)) hK
      (fun m hna => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, .refl _, hna⟩))))))
      hsig hver

/-- **Sender Keys Confidentiality and Authentication** (`main.tex:227`): over Signal X3DH with
guarded identity keys, all Sender Keys messages are confidential and authenticated. -/
theorem senderKeys_confidentiality_and_authentication {Atom : Type u}
    (exec : SignalSenderKeysExec Atom true) :
    (∀ i : ℕ,
      ¬ Derives exec.knowledge (exec.senderKeys.keyAt i) ∧
      ¬ Derives exec.knowledge (.atom (exec.senderKeys.msgs i)) ∧
      ∀ (ct pt : Term Atom),
        Derives exec.knowledge ct →
        AeadAccepts (exec.senderKeys.keyAt i) (skAd i) ct pt →
        DHEquiv pt (.atom (exec.senderKeys.msgs i))) ∧
    (∀ (ct sig : Term Atom),
      Derives exec.knowledge ct → Derives exec.knowledge sig →
      SignVerif exec.senderKeys.senderPk ct sig →
      ∃ j : ℕ, DHEquiv ct (exec.senderKeys.cipherAt j)) := by
  have h := signal_id_compromise_preserves_senderKeys exec
  have hsub : exec.knowledge ⊆
      exec.knowledge ∪ {.atom exec.signal.keys.aliceId, .atom exec.signal.keys.bobId} :=
    fun _ ht => Or.inl ht
  refine ⟨fun i => ⟨fun d => (h.1 i).1 (d.mono hsub), fun d => (h.1 i).2.1 (d.mono hsub),
      fun ct pt hct hacc => (h.1 i).2.2 ct pt (hct.mono hsub) hacc⟩,
    fun ct sig hct hsig hver => h.2 ct sig (hct.mono hsub) (hsig.mono hsub) hver⟩

/-- **Sender Keys Forward Secrecy** (`main.tex:227`): leaking the Sender Keys chain key `ck_j` at
any future index `j > i` (even together with the sender signing key and the full group traffic)
never allows deriving any earlier message key `mk_i` or plaintext `msgs i`. -/
theorem senderKeys_forward_secrecy {Atom : Type u} (sk : SenderKeysSession Atom)
    (attackerAtoms : Set Atom) (hdisj : sk.DisjointFromSet attackerAtoms)
    {i j : ℕ} (hij : i < j) :
    let K : Set (Term Atom) :=
      (Term.atom '' attackerAtoms) ∪ {sk.senderPk, .atom sk.senderSk, sk.chainAt j} ∪ sk.traffic
    ¬ Derives K (sk.keyAt i) ∧ ¬ Derives K (.atom (sk.msgs i)) := by
  intro K
  let F : Term Atom → Prop := fun t =>
    (∃ n < j, DHEquiv t (sk.chainAt n)) ∨
    DHEquiv t (sk.keyAt i) ∨
    DHEquiv t (.atom (sk.msgs i))
  have hEquiv : ∀ {t₁ t₂ : Term Atom}, DHEquiv t₁ t₂ → F t₁ → F t₂ := by
    intro t₁ t₂ heq h
    rcases h with ⟨n, hn, h⟩ | h | h
    · exact Or.inl ⟨n, hn, heq.symm.trans h⟩
    · exact Or.inr (Or.inl (heq.symm.trans h))
    · exact Or.inr (Or.inr (heq.symm.trans h))
  have hnotTag : ∀ {t : Term Atom}, t.tag ≠ .atom → t.tag ≠ .hmac → ¬ F t := by
    intro t ha hh h
    rcases h with ⟨n, _, h⟩ | h | h
    · rcases symChainKey_tag sk.chainSeed n with ht | ht
      · exact ha (h.tag_eq.trans ht)
      · exact hh (h.tag_eq.trans ht)
    · exact hh (h.tag_eq.trans (Term.tag_hmac _ _))
    · exact ha (h.tag_eq.trans (Term.tag_atom _))
  let S : ForbiddenSpec Atom := {
    forbid := F
    equiv_closed := hEquiv
    not_pubConst := fun _ => hnotTag (by simp) (by simp)
    not_gen := hnotTag (by simp) (by simp)
    not_pair := fun _ _ => hnotTag (by simp) (by simp)
    dhExp_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    hash_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    hkdf_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    hmac_closed := fun {k m} h => by
      rcases h with ⟨n, hn, heq⟩ | heq | heq
      · cases n with
        | zero => exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
        | succ n =>
          exact Or.inl (Safe.not_of_forbid (Or.inl ⟨n, by omega, (DHEquiv.hmac_inj heq).1⟩))
      · exact Or.inl (Safe.not_of_forbid (Or.inl ⟨i, hij, (DHEquiv.hmac_inj heq).1⟩))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    enc_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    aeadEnc_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    sign_closed := fun h => absurd h (hnotTag (by simp) (by simp))
  }
  have hAtomSafe : ∀ a : Atom, a ≠ sk.chainSeed → a ≠ sk.msgs i → Safe S.forbid (.atom a) := by
    intro a h1 h2; rw [Safe.atom_eq]
    rintro (⟨n, _, h⟩ | h | h)
    · cases n with
      | zero => exact h1 (DHEquiv.atom_inj h)
      | succ _ => exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact h2 (DHEquiv.atom_inj h)
  have hK : ∀ t ∈ K, Safe S.forbid t := by
    intro t ht
    rcases ht with ((⟨a, ha, rfl⟩ | (rfl | rfl | rfl)) | ⟨n, rfl | rfl⟩)
    · exact hAtomSafe a (fun h => hdisj.2.1 (h ▸ ha)) (fun h => hdisj.2.2 i (h ▸ ha))
    · rw [SenderKeysSession.senderPk, Safe.dhExp_eq]; exact hnotTag (by simp) (by simp)
    · exact hAtomSafe _ sk.keys_nodup (fun h => (sk.msgs_disjoint_keys i).1 h.symm)
    · cases j with
      | zero => omega
      | succ j' =>
        rw [SenderKeysSession.chainAt, symChainKey_succ, Safe.hmac_eq]
        rintro (⟨n, hn, h⟩ | h | h)
        · have heq := symChainKey_inj_of_dhEquiv
            (show DHEquiv (symChainKey (.atom sk.chainSeed) (j' + 1)) (sk.chainAt n) from h)
          omega
        · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hmac_inj h).2) (by decide)
        · exact DHEquiv.not_of_tag_ne (by simp) h
    · classical
      by_cases hni : n = i
      · subst hni
        exact Safe.aeadEnc_of_unsafe_key (hnotTag (by simp) (by simp))
          (Safe.not_of_forbid (Or.inr (Or.inl (.refl _))))
      · rw [SenderKeysSession.cipherAt, Safe.aeadEnc_eq]
        exact ⟨hnotTag (by simp) (by simp), fun _ =>
          hAtomSafe _ (sk.msgs_disjoint_keys n).2 (fun h => hni (sk.msgs_inj h))⟩
    · rw [SenderKeysSession.sigAt, Safe.sign_eq]; exact hnotTag (by simp) (by simp)
  exact ⟨S.not_derives hK (Or.inr (Or.inl (.refl _))),
    S.not_derives hK (Or.inr (Or.inr (.refl _)))⟩

/-- **Section 4.2.6 Sender Keys Message Injection After Sender Key Compromise**
(`main.tex:445-447`): because standard Sender Keys does not ratchet the sender signing key,
compromising `senderSk` together with stored earlier chain material `chainSeed` allows an attacker
to forge a valid ciphertext and signature for `forged ≠ msgs i` at any earlier index `i < j`. -/
theorem senderKeys_injection_after_sender_key_compromise {Atom : Type u}
    (sk : SenderKeysSession Atom) (forged : Atom) {i j : ℕ} (_hij : i < j)
    (hne : forged ≠ sk.msgs i) :
    let K : Set (Term Atom) :=
      sk.traffic ∪ {.atom sk.senderSk, .atom sk.chainSeed, .atom forged}
    ∃ ct sig : Term Atom,
      Derives K ct ∧ Derives K sig ∧
      SignVerif sk.senderPk ct sig ∧
      AeadAccepts (sk.keyAt i) (skAd i) ct (.atom forged) ∧
      ¬ DHEquiv (.atom forged) (.atom (sk.msgs i)) := by
  intro K
  have hsk : Derives K (.atom sk.senderSk) := .mem (Or.inr (Or.inl rfl))
  have hck0 : Derives K (.atom sk.chainSeed) := .mem (Or.inr (Or.inr (Or.inl rfl)))
  have hforged : Derives K (.atom forged) := .mem (Or.inr (Or.inr (Or.inr rfl)))
  have hcki : Derives K (sk.chainAt i) := by
    clear _hij hne
    unfold SenderKeysSession.chainAt
    induction i with
    | zero => exact hck0
    | succ n ih => exact .hmac ih (.pubConst _)
  have hki : Derives K (sk.keyAt i) := .hmac hcki (.pubConst _)
  let ct : Term Atom := .aeadEnc (sk.keyAt i) (.atom forged) (skAd i)
  let sig : Term Atom := .sign (.atom sk.senderSk) ct
  have hct : Derives K ct := .aeadEnc hki hforged (.pair (.pubConst _) (.pubConst _))
  exact ⟨ct, sig, hct, .sign hsk hct, signVerif_self _ _, aeadAccepts_self _ _ _,
    fun h => hne (DHEquiv.atom_inj h)⟩

/-! ## Non-Vacuity Witness -/

/-- Concrete intended-domain witness over `ℕ` inhabiting `SignalSenderKeysExec ℕ true` and
verifying `signal_id_compromise_preserves_senderKeys`. -/
theorem signalSenderKeys_nonvacuity_witness :
    ∃ exec : SignalSenderKeysExec ℕ true,
      ¬ Derives (exec.knowledge ∪ {.atom exec.signal.keys.aliceId, .atom exec.signal.keys.bobId})
          (.atom (exec.senderKeys.msgs 0)) := by
  let skeys : SignalKeys ℕ := {
    aliceId := 0, aliceEk := 1, bobId := 2, bobSignedPrekey := 3, bobOneTimePrekey := 4, msg0 := 5,
    nodup := by decide
  }
  let sk : SenderKeysSession ℕ := {
    senderSk := 10, chainSeed := 11, msgs := fun i => 20 + i,
    keys_nodup := by decide,
    msgs_inj := fun _ _ h => by dsimp only at h; omega,
    msgs_disjoint_keys := fun i => by constructor <;> omega
  }
  have hAttSig : skeys.DisjointFrom {15} := by
    intro a ha hm; simp only [Set.mem_singleton_iff] at hm; subst hm; simp [skeys] at ha
  have hAttSk : sk.DisjointFromSet {15} := by
    refine ⟨?_, ?_, fun i hm => ?_⟩
    · simp [sk]
    · simp [sk]
    · simp only [Set.mem_singleton_iff, sk] at hm; omega
  have hSkSig : sk.DisjointFromSignal skeys := by
    refine ⟨?_, ?_, fun i hm => ?_⟩
    · simp [sk, skeys]
    · simp [sk, skeys]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sk, skeys] at hm; omega
  let sigExec : SignalX3DHExec ℕ true := {
    keys := skeys, attackerAtoms := {15}, attacker_disjoint := hAttSig,
    bobIdRecv := skeys.bobIdPub, bobSpkRecv := skeys.bobSpkPub,
    bobSpkSigRecv := skeys.bobSpkSig, bobOpkRecv := skeys.bobOpkPub,
    guarded_bobId := fun _ => rfl,
    bobIdRecv_derivable := .mem (Or.inr (Or.inl rfl)),
    bobSpkRecv_derivable := .mem (Or.inr (Or.inr (Or.inl rfl))),
    bobSpkSigRecv_derivable := .mem (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    bobOpkRecv_derivable := .mem (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
    signed_prekey_verif := signVerif_self _ _
  }
  let exec : SignalSenderKeysExec ℕ true := {
    signal := sigExec, senderKeys := sk,
    sk_disjoint_attacker := hAttSk, sk_disjoint_signal := hSkSig
  }
  exact ⟨exec, ((signal_id_compromise_preserves_senderKeys exec).1 0).2.1⟩

end Papers.arxiv_2408_12743
