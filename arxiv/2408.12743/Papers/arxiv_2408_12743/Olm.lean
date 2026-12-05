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

/-!
# Symbolic Model and Analysis of the Olm Protocol

This module formalizes the Matrix Olm pairwise cryptographic protocol (Section 2.2,
`main.tex:242-265`), its security properties of interest (Section 3.4 & Section 4.1,
`main.tex:394-400,416`), and the mechanized Olm attacks and security results in Section 4.2
(`main.tex:427-443`) of `arXiv:2408.12743`.

Olm combines a Triple Diffie-Hellman (3DH) handshake (`k1 = A ^ e_B`, `k2 = E_A ^ b`,
`k3 = E_A ^ e_B`) with a Double Ratchet advancing via fresh Diffie-Hellman exchanges `(r_A, r_B)`
and symmetric HMAC chains. Pre-key signing (`SIGN(b, G ^ e_B)`) is optional in the Olm
specification.

## Main definitions

- `OlmKeys`: Honest long-term identity keys, one-time pre-keys, Double Ratchet DH keys, and
  messages for an Olm exchange.
- `OlmHandshakeExec`: Active-attacker Olm execution parameterized by whether identity keys are
  out-of-band guarded (`guardedIds`) and whether Bob's pre-key is signed (`signedPrekey`).
- `symChainKey`, `symChainMsgKey`: Symmetric HMAC chain advancement and per-index message keys.

## Main results

- `olm_honest_key_agreement`: Honest Olm peers derive equivalent master, root, and message keys.
- `olm_session_key_confidentiality`: Olm session-key confidentiality (`main.tex:396,416`).
- `olm_message_confidentiality_and_authentication`: Olm message confidentiality and
  authentication with signed pre-keys against an active attacker (`main.tex:394,416`).
- `olm_forward_secrecy`: Olm forward secrecy when both identity keys and later Double Ratchet
  session keys are leaked, assuming signed pre-keys (`main.tex:398,416`).
- `olm_symChain_forward_secrecy`: Symmetric chain forward secrecy (`main.tex:398`).
- `olm_post_compromise_security`: Olm post-compromise security after a Double Ratchet DH
  advancement following identity and initial-session compromise (`main.tex:400,416`).
- `olm_unknown_key_share_attack`: Unknown key-share attack without out-of-band identity key
  verification (`main.tex:427-430`).
- `olm_unsigned_prekey_compromise_attack` and `olm_unsigned_prekey_compromise_attack_prose_3dh`:
  Compromising Bob's identity key without pre-key signing breaks initial Olm messages before the
  first ratchet advancement (`main.tex:437-439`).
- `olm_heals_after_ratchet_advancement`: Self-healing of Olm after the first Double Ratchet step
  following the unsigned-prekey compromise (`main.tex:439`).
- `olm_signed_prekey_preserves_pcs`: Signing Olm pre-keys prevents identity key compromise from
  breaking initial Olm session confidentiality (`main.tex:441-443`).
-/

public section

namespace Papers.arxiv_2408_12743

universe u

/-! ## Olm Key Derivation and Double Ratchet Primitives -/

/-- Domain-separation salt for Olm 3DH master key derivation. -/
@[expose] def olmMasterSalt {Atom : Type u} : Term Atom := .pubConst 100
/-- Domain-separation info tag for Olm 3DH master key derivation. -/
@[expose] def olmMasterInfo {Atom : Type u} : Term Atom := .pubConst 101
/-- Domain-separation salt for initial root key derivation. -/
@[expose] def olmRootSalt {Atom : Type u} : Term Atom := .pubConst 102
/-- Domain-separation info tag for initial root key derivation. -/
@[expose] def olmRootInfo {Atom : Type u} : Term Atom := .pubConst 103
/-- Domain-separation ikm tag for chain key derivation. -/
@[expose] def olmChainIkm {Atom : Type u} : Term Atom := .pubConst 104
/-- Domain-separation info tag for chain key derivation. -/
@[expose] def olmChainInfo {Atom : Type u} : Term Atom := .pubConst 105
/-- Domain-separation ikm tag for message key derivation. -/
@[expose] def olmMsgIkm {Atom : Type u} : Term Atom := .pubConst 106
/-- Domain-separation info tag for message key derivation. -/
@[expose] def olmMsgInfo {Atom : Type u} : Term Atom := .pubConst 107
/-- Domain-separation info tag for Double Ratchet DH root-key update. -/
@[expose] def olmRatchetInfo {Atom : Type u} : Term Atom := .pubConst 108
/-- Domain-separation tag for symmetric chain advancement. -/
@[expose] def olmChainStepTag {Atom : Type u} : Term Atom := .pubConst 109
/-- Domain-separation tag for per-index symmetric chain message key derivation. -/
@[expose] def olmChainMsgTag {Atom : Type u} : Term Atom := .pubConst 110
/-- Associated data tag for initial Olm AEAD message. -/
@[expose] def olmAd0 {Atom : Type u} : Term Atom := .pubConst 111
/-- Associated data tag for post-ratchet Olm AEAD message. -/
@[expose] def olmAd1 {Atom : Type u} : Term Atom := .pubConst 112

/-- Olm 3DH master key `HKDF(salt, (k1, k2, k3), info)` (`main.tex:246`). -/
@[expose] def olmMasterOf {Atom : Type u} (k1 k2 k3 : Term Atom) : Term Atom :=
  .hkdf olmMasterSalt (.pair3 k1 k2 k3) olmMasterInfo

/-- Initial root key derived from an Olm master key. -/
@[expose] def olmRootKey0 {Atom : Type u} (master : Term Atom) : Term Atom :=
  .hkdf olmRootSalt master olmRootInfo

/-- Chain key derived from a root key. -/
@[expose] def olmChainKeyOf {Atom : Type u} (rk : Term Atom) : Term Atom :=
  .hkdf rk olmChainIkm olmChainInfo

/-- Message encryption key derived from a chain key. -/
@[expose] def olmMsgKeyOf {Atom : Type u} (ck : Term Atom) : Term Atom :=
  .hkdf ck olmMsgIkm olmMsgInfo

/-- Double Ratchet root-key update mixing the previous root key with a fresh DH secret. -/
@[expose] def olmRatchetRootKey {Atom : Type u} (rk dhSecret : Term Atom) : Term Atom :=
  .hkdf rk dhSecret olmRatchetInfo

@[simp] theorem tag_olmMasterOf {Atom : Type u} (k1 k2 k3 : Term Atom) :
    (olmMasterOf k1 k2 k3).tag = .hkdf := Term.tag_hkdf _ _ _
@[simp] theorem tag_olmRootKey0 {Atom : Type u} (m : Term Atom) :
    (olmRootKey0 m).tag = .hkdf := Term.tag_hkdf _ _ _
@[simp] theorem tag_olmChainKeyOf {Atom : Type u} (rk : Term Atom) :
    (olmChainKeyOf rk).tag = .hkdf := Term.tag_hkdf _ _ _
@[simp] theorem tag_olmMsgKeyOf {Atom : Type u} (ck : Term Atom) :
    (olmMsgKeyOf ck).tag = .hkdf := Term.tag_hkdf _ _ _
@[simp] theorem tag_olmRatchetRootKey {Atom : Type u} (rk dh : Term Atom) :
    (olmRatchetRootKey rk dh).tag = .hkdf := Term.tag_hkdf _ _ _

/-- Symmetric HMAC chain advancement within an Olm/Signal ratchet epoch. -/
@[expose] def symChainKey {Atom : Type u} (ck0 : Term Atom) : ℕ → Term Atom
  | 0 => ck0
  | n + 1 => .hmac (symChainKey ck0 n) olmChainStepTag

/-- Message key at index `n` of a symmetric HMAC chain. -/
@[expose] def symChainMsgKey {Atom : Type u} (ck0 : Term Atom) (n : ℕ) : Term Atom :=
  .hmac (symChainKey ck0 n) olmChainMsgTag

@[simp] theorem symChainKey_zero {Atom : Type u} (ck0 : Term Atom) :
    symChainKey ck0 0 = ck0 := by rfl

@[simp] theorem symChainKey_succ {Atom : Type u} (ck0 : Term Atom) (n : ℕ) :
    symChainKey ck0 (n + 1) = .hmac (symChainKey ck0 n) olmChainStepTag := by rfl

/-- `symChainKey` strictly increases term size at each step. -/
theorem symChainKey_size_lt {Atom : Type u} (ck0 : Term Atom) {i j : ℕ} (h : i < j) :
    (symChainKey ck0 i).size < (symChainKey ck0 j).size := by
  induction j with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ j ih =>
    simp only [symChainKey_succ, Term.size_hmac, olmChainStepTag, Term.size_pubConst]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (by omega)
    · omega

/-- Equivalent chain seeds produce equivalent chain keys at every index. -/
theorem symChainKey_equiv {Atom : Type u} {ck₁ ck₂ : Term Atom}
    (h : DHEquiv ck₁ ck₂) (n : ℕ) :
    DHEquiv (symChainKey ck₁ n) (symChainKey ck₂ n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .congr_hmac ih (.refl _)

/-! ## Olm Keys and Active-Attacker Executions -/

/-- Honest secret atoms generated by Alice and Bob in an Olm session (`main.tex:244-249`). -/
@[ext]
structure OlmKeys (Atom : Type u) where
  /-- Alice's long-term Curve25519 identity key. -/
  aliceId : Atom
  /-- Alice's one-time / ephemeral key for the 3DH handshake. -/
  aliceEk : Atom
  /-- Bob's long-term Curve25519 identity key. -/
  bobId : Atom
  /-- Bob's one-time pre-key for the 3DH handshake. -/
  bobPrekey : Atom
  /-- Alice's fresh Double Ratchet DH private key for the healing ratchet step. -/
  aliceRatchet : Atom
  /-- Bob's fresh Double Ratchet DH private key for the healing ratchet step. -/
  bobRatchet : Atom
  /-- Initial plaintext message sent before the first ratchet advancement. -/
  msg0 : Atom
  /-- Future plaintext message sent after the first Double Ratchet advancement. -/
  msg1 : Atom
  /-- All eight honest secret atoms are pairwise distinct. -/
  nodup : [aliceId, aliceEk, bobId, bobPrekey, aliceRatchet, bobRatchet, msg0, msg1].Nodup

namespace OlmKeys

variable {Atom : Type u} (k : OlmKeys Atom)

/-- Predicate asserting that attacker initial atoms contain none of the eight honest secrets. -/
@[expose] def DisjointFrom (S : Set Atom) : Prop :=
  ∀ a ∈ [k.aliceId, k.aliceEk, k.bobId, k.bobPrekey,
    k.aliceRatchet, k.bobRatchet, k.msg0, k.msg1], a ∉ S

/-- Alice's public identity key `G ^ aliceId`. -/
@[expose] def aliceIdPub : Term Atom := .pubKey (.atom k.aliceId)
/-- Alice's public one-time key `G ^ aliceEk`. -/
@[expose] def aliceEkPub : Term Atom := .pubKey (.atom k.aliceEk)
/-- Bob's public identity key `G ^ bobId`. -/
@[expose] def bobIdPub : Term Atom := .pubKey (.atom k.bobId)
/-- Bob's public one-time pre-key `G ^ bobPrekey`. -/
@[expose] def bobPrekeyPub : Term Atom := .pubKey (.atom k.bobPrekey)
/-- Bob's signature over his one-time pre-key `SIGN(bobId, G ^ bobPrekey)`. -/
@[expose] def bobPrekeySig : Term Atom := .sign (.atom k.bobId) k.bobPrekeyPub
/-- Alice's public Double Ratchet key `G ^ aliceRatchet`. -/
@[expose] def aliceRatchetPub : Term Atom := .pubKey (.atom k.aliceRatchet)
/-- Bob's public Double Ratchet key `G ^ bobRatchet`. -/
@[expose] def bobRatchetPub : Term Atom := .pubKey (.atom k.bobRatchet)

/-- Alice's Olm 3DH master key (`main.tex:246`):
`(1) bobPrekeyRecv ^ aliceId`, `(2) bobIdRecv ^ aliceEk`, `(3) bobPrekeyRecv ^ aliceEk`. -/
@[expose] def aliceMaster (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmMasterOf
    (bobPrekeyRecv.dhExp (.atom k.aliceId))
    (bobIdRecv.dhExp (.atom k.aliceEk))
    (bobPrekeyRecv.dhExp (.atom k.aliceEk))

/-- Bob's Olm 3DH master key (`main.tex:246`) upon receiving `aliceIdRecv` and `aliceEkRecv`:
`(1) aliceIdRecv ^ bobPrekey`, `(2) aliceEkRecv ^ bobId`, `(3) aliceEkRecv ^ bobPrekey`. -/
@[expose] def bobMaster (aliceIdRecv aliceEkRecv : Term Atom) : Term Atom :=
  olmMasterOf
    (aliceIdRecv.dhExp (.atom k.bobPrekey))
    (aliceEkRecv.dhExp (.atom k.bobId))
    (aliceEkRecv.dhExp (.atom k.bobPrekey))

/-- Alice's initial Olm root key `rk₀`. -/
@[expose] def aliceRoot0 (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmRootKey0 (k.aliceMaster bobIdRecv bobPrekeyRecv)

/-- Alice's initial Olm chain key `ck₀`. -/
@[expose] def aliceChain0 (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmChainKeyOf (k.aliceRoot0 bobIdRecv bobPrekeyRecv)

/-- Alice's initial Olm message key `mk₀`. -/
@[expose] def aliceMsgKey0 (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmMsgKeyOf (k.aliceChain0 bobIdRecv bobPrekeyRecv)

/-- Alice's initial Olm AEAD ciphertext encrypting payload `pt`. -/
@[expose] def aliceCipher0 (bobIdRecv bobPrekeyRecv pt : Term Atom) : Term Atom :=
  .aeadEnc (k.aliceMsgKey0 bobIdRecv bobPrekeyRecv) pt olmAd0

/-- Bob's initial Olm message key `mk₀`. -/
@[expose] def bobMsgKey0 (aliceIdRecv aliceEkRecv : Term Atom) : Term Atom :=
  olmMsgKeyOf (olmChainKeyOf (olmRootKey0 (k.bobMaster aliceIdRecv aliceEkRecv)))

/-- Post-ratchet root key `rk₁` after exchanging fresh DH ratchet keys `(r_A, r_B)`. -/
@[expose] def aliceRoot1 (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmRatchetRootKey (k.aliceRoot0 bobIdRecv bobPrekeyRecv)
    (k.bobRatchetPub.dhExp (.atom k.aliceRatchet))

/-- Post-ratchet chain key `ck₁`. -/
@[expose] def aliceChain1 (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmChainKeyOf (k.aliceRoot1 bobIdRecv bobPrekeyRecv)

/-- Post-ratchet message key `mk₁`. -/
@[expose] def aliceMsgKey1 (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmMsgKeyOf (k.aliceChain1 bobIdRecv bobPrekeyRecv)

/-- Post-ratchet AEAD ciphertext encrypting payload `pt`. -/
@[expose] def aliceCipher1 (bobIdRecv bobPrekeyRecv pt : Term Atom) : Term Atom :=
  .aeadEnc (k.aliceMsgKey1 bobIdRecv bobPrekeyRecv) pt olmAd1

/-- Bob's post-ratchet root key `rk₁`. -/
@[expose] def bobRoot1 (aliceIdRecv aliceEkRecv : Term Atom) : Term Atom :=
  olmRatchetRootKey (olmRootKey0 (k.bobMaster aliceIdRecv aliceEkRecv))
    (k.aliceRatchetPub.dhExp (.atom k.bobRatchet))

/-- Bob's post-ratchet message key `mk₁`. -/
@[expose] def bobMsgKey1 (aliceIdRecv aliceEkRecv : Term Atom) : Term Atom :=
  olmMsgKeyOf (olmChainKeyOf (k.bobRoot1 aliceIdRecv aliceEkRecv))

/-- Prose 3DH variant appearing in `main.tex:439,459`: `(A^b, A^e_B, E_A^b)` computed by Alice
from `bobIdRecv` and `bobPrekeyRecv`. -/
@[expose] def aliceMasterProse3DH (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmMasterOf
    (bobIdRecv.dhExp (.atom k.aliceId))
    (bobPrekeyRecv.dhExp (.atom k.aliceId))
    (bobIdRecv.dhExp (.atom k.aliceEk))

/-- Message key derived from the prose 3DH master key (`main.tex:439`). -/
@[expose] def aliceMsgKey0Prose3DH (bobIdRecv bobPrekeyRecv : Term Atom) : Term Atom :=
  olmMsgKeyOf (olmChainKeyOf (olmRootKey0 (k.aliceMasterProse3DH bobIdRecv bobPrekeyRecv)))

/-- Initial ciphertext under the prose 3DH variant (`main.tex:439`). -/
@[expose] def aliceCipher0Prose3DH (bobIdRecv bobPrekeyRecv pt : Term Atom) : Term Atom :=
  .aeadEnc (k.aliceMsgKey0Prose3DH bobIdRecv bobPrekeyRecv) pt olmAd0

/-- Intruder knowledge when Bob publishes his pre-key bundle (optionally signed). -/
@[expose] def prekeyBundleKnowledge (attackerAtoms : Set Atom) (signedPrekey : Bool) :
    Set (Term Atom) :=
  (Term.atom '' attackerAtoms) ∪
    if signedPrekey then {k.bobIdPub, k.bobPrekeyPub, k.bobPrekeySig}
    else {k.bobIdPub, k.bobPrekeyPub}

/-- Intruder knowledge after Alice transmits her initial Olm message `c₀` (with payload `pt`). -/
@[expose] def handshakeKnowledge (attackerAtoms : Set Atom) (signedPrekey : Bool)
    (bobIdRecv bobPrekeyRecv pt : Term Atom) : Set (Term Atom) :=
  k.prekeyBundleKnowledge attackerAtoms signedPrekey ∪
    {k.aliceIdPub, k.aliceEkPub, k.aliceCipher0 bobIdRecv bobPrekeyRecv pt}

/-- Intruder knowledge after a Double Ratchet exchange and post-ratchet ciphertext `c₁`. -/
@[expose] def ratchetKnowledge (attackerAtoms : Set Atom) (signedPrekey : Bool)
    (bobIdRecv bobPrekeyRecv pt0 pt1 : Term Atom) : Set (Term Atom) :=
  k.handshakeKnowledge attackerAtoms signedPrekey bobIdRecv bobPrekeyRecv pt0 ∪
    {k.aliceRatchetPub, k.bobRatchetPub, k.aliceCipher1 bobIdRecv bobPrekeyRecv pt1}

end OlmKeys

private theorem olm_ne_of_nodup {Atom : Type u} (k : OlmKeys Atom) :
    k.aliceId ≠ k.aliceEk ∧ k.aliceId ≠ k.bobId ∧ k.aliceId ≠ k.bobPrekey ∧
    k.aliceId ≠ k.aliceRatchet ∧ k.aliceId ≠ k.bobRatchet ∧ k.aliceId ≠ k.msg0 ∧
    k.aliceId ≠ k.msg1 ∧ k.aliceEk ≠ k.bobId ∧ k.aliceEk ≠ k.bobPrekey ∧
    k.aliceEk ≠ k.aliceRatchet ∧ k.aliceEk ≠ k.bobRatchet ∧ k.aliceEk ≠ k.msg0 ∧
    k.aliceEk ≠ k.msg1 ∧ k.bobId ≠ k.bobPrekey ∧ k.bobId ≠ k.aliceRatchet ∧
    k.bobId ≠ k.bobRatchet ∧ k.bobId ≠ k.msg0 ∧ k.bobId ≠ k.msg1 ∧
    k.bobPrekey ≠ k.aliceRatchet ∧ k.bobPrekey ≠ k.bobRatchet ∧ k.bobPrekey ≠ k.msg0 ∧
    k.bobPrekey ≠ k.msg1 ∧ k.aliceRatchet ≠ k.bobRatchet ∧ k.aliceRatchet ≠ k.msg0 ∧
    k.aliceRatchet ≠ k.msg1 ∧ k.bobRatchet ≠ k.msg0 ∧ k.bobRatchet ≠ k.msg1 ∧
    k.msg0 ≠ k.msg1 := by
  have h := k.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at h
  rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13⟩,
    ⟨h14, h15, h16, h17, h18⟩, ⟨h19, h20, h21, h22⟩, ⟨h23, h24, h25⟩, ⟨h26, h27⟩, h28⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28.1⟩

/-- An active Dolev-Yao execution of an Olm handshake, parameterized by whether identity keys are
guarded out-of-band (`guardedIds`) and whether Bob's pre-key is signed (`signedPrekey`). -/
structure OlmHandshakeExec (Atom : Type u) (guardedIds signedPrekey : Bool) where
  /-- Honest Olm secret atoms. -/
  keys : OlmKeys Atom
  /-- Arbitrary fresh atoms controlled initially by the attacker. -/
  attackerAtoms : Set Atom
  /-- Attacker atoms are disjoint from all honest secrets. -/
  attacker_disjoint : keys.DisjointFrom attackerAtoms
  /-- Identity public key delivered to Alice. -/
  bobIdRecv : Term Atom
  /-- One-time pre-key delivered to Alice. -/
  bobPrekeyRecv : Term Atom
  /-- Optional pre-key signature delivered to Alice. -/
  bobSigRecv : Term Atom
  /-- If identity keys are guarded, Alice receives Bob's authentic identity key. -/
  guarded_bobId : guardedIds = true → bobIdRecv = keys.bobIdPub
  /-- The delivered identity key is derivable by the active attacker. -/
  bobIdRecv_derivable :
    Derives (keys.prekeyBundleKnowledge attackerAtoms signedPrekey) bobIdRecv
  /-- The delivered pre-key is derivable by the active attacker. -/
  bobPrekeyRecv_derivable :
    Derives (keys.prekeyBundleKnowledge attackerAtoms signedPrekey) bobPrekeyRecv
  /-- The delivered signature is derivable by the active attacker. -/
  bobSigRecv_derivable :
    Derives (keys.prekeyBundleKnowledge attackerAtoms signedPrekey) bobSigRecv
  /-- When pre-key signing is enabled, Alice checks `SIGNVERIF(bobIdRecv, bobPrekeyRecv, sig)`. -/
  signed_prekey_verif :
    signedPrekey = true → SignVerif bobIdRecv bobPrekeyRecv bobSigRecv

namespace OlmHandshakeExec

variable {Atom : Type u} {g s : Bool} (exec : OlmHandshakeExec Atom g s)

/-- Intruder knowledge after Alice's initial Olm ciphertext encrypting `msg0`. -/
@[expose] def knowledge0 : Set (Term Atom) :=
  exec.keys.handshakeKnowledge exec.attackerAtoms s exec.bobIdRecv exec.bobPrekeyRecv
    (.atom exec.keys.msg0)

/-- Intruder knowledge after an additional Double Ratchet step encrypting `msg1`. -/
@[expose] def knowledge1 : Set (Term Atom) :=
  exec.keys.ratchetKnowledge exec.attackerAtoms s exec.bobIdRecv exec.bobPrekeyRecv
    (.atom exec.keys.msg0) (.atom exec.keys.msg1)

end OlmHandshakeExec

/-! ## Honest Olm Key Agreement -/

/-- Under honest delivery, Alice and Bob compute equivalent Olm 3DH master, initial message, and
post-ratchet message keys (`main.tex:242-246`). -/
theorem olm_honest_key_agreement {Atom : Type u} (k : OlmKeys Atom) :
    DHEquiv (k.aliceMaster k.bobIdPub k.bobPrekeyPub)
      (k.bobMaster k.aliceIdPub k.aliceEkPub) ∧
    DHEquiv (k.aliceMsgKey0 k.bobIdPub k.bobPrekeyPub)
      (k.bobMsgKey0 k.aliceIdPub k.aliceEkPub) ∧
    DHEquiv (k.aliceMsgKey1 k.bobIdPub k.bobPrekeyPub)
      (k.bobMsgKey1 k.aliceIdPub k.aliceEkPub) := by
  have hMaster : DHEquiv (k.aliceMaster k.bobIdPub k.bobPrekeyPub)
      (k.bobMaster k.aliceIdPub k.aliceEkPub) :=
    .congr_hkdf (.refl _)
      (.congr_pair (.dhComm .gen (.atom k.bobPrekey) (.atom k.aliceId))
        (.congr_pair (.dhComm .gen (.atom k.bobId) (.atom k.aliceEk))
          (.dhComm .gen (.atom k.bobPrekey) (.atom k.aliceEk))))
      (.refl _)
  have hRoot0 : DHEquiv (k.aliceRoot0 k.bobIdPub k.bobPrekeyPub)
      (olmRootKey0 (k.bobMaster k.aliceIdPub k.aliceEkPub)) :=
    .congr_hkdf (.refl _) hMaster (.refl _)
  have hMsg0 : DHEquiv (k.aliceMsgKey0 k.bobIdPub k.bobPrekeyPub)
      (k.bobMsgKey0 k.aliceIdPub k.aliceEkPub) :=
    .congr_hkdf (.congr_hkdf hRoot0 (.refl _) (.refl _)) (.refl _) (.refl _)
  have hRoot1 : DHEquiv (k.aliceRoot1 k.bobIdPub k.bobPrekeyPub)
      (k.bobRoot1 k.aliceIdPub k.aliceEkPub) :=
    .congr_hkdf hRoot0 (.dhComm .gen (.atom k.bobRatchet) (.atom k.aliceRatchet)) (.refl _)
  have hMsg1 : DHEquiv (k.aliceMsgKey1 k.bobIdPub k.bobPrekeyPub)
      (k.bobMsgKey1 k.aliceIdPub k.aliceEkPub) :=
    .congr_hkdf (.congr_hkdf hRoot1 (.refl _) (.refl _)) (.refl _) (.refl _)
  exact ⟨hMaster, hMsg0, hMsg1⟩

/-! ## Core Signed-Prekey Unforgeability Lemma -/

private def olmSigForbid {Atom : Type u} (sk : Atom) (honestPk : Term Atom)
    (t : Term Atom) : Prop :=
  DHEquiv t (.atom sk) ∨ (∃ m, DHEquiv t (.sign (.atom sk) m) ∧ ¬ DHEquiv m honestPk)

private theorem not_olmSigForbid_of_tag {Atom : Type u} {sk : Atom} {honestPk t : Term Atom}
    (ha : t.tag ≠ .atom) (hs : t.tag ≠ .sign) : ¬ olmSigForbid sk honestPk t := by
  rintro (h | ⟨_, h, _⟩)
  · exact ha (h.tag_eq.trans (Term.tag_atom _))
  · exact hs (h.tag_eq.trans (Term.tag_sign _ _))

private def olmSigSpec {Atom : Type u} (sk : Atom) (honestPk : Term Atom) :
    ForbiddenSpec Atom where
  forbid := olmSigForbid sk honestPk
  equiv_closed heq h := by
    rcases h with h | ⟨m, h, hne⟩
    · exact Or.inl (heq.symm.trans h)
    · exact Or.inr ⟨m, heq.symm.trans h, hne⟩
  not_pubConst _ := not_olmSigForbid_of_tag (by simp) (by simp)
  not_gen := not_olmSigForbid_of_tag (by simp) (by simp)
  not_pair _ _ := not_olmSigForbid_of_tag (by simp) (by simp)
  dhExp_closed h := absurd h (not_olmSigForbid_of_tag (by simp) (by simp))
  hash_closed h := absurd h (not_olmSigForbid_of_tag (by simp) (by simp))
  hkdf_closed h := absurd h (not_olmSigForbid_of_tag (by simp) (by simp))
  hmac_closed h := absurd h (not_olmSigForbid_of_tag (by simp) (by simp))
  enc_closed h := absurd h (not_olmSigForbid_of_tag (by simp) (by simp))
  aeadEnc_closed h := absurd h (not_olmSigForbid_of_tag (by simp) (by simp))
  sign_closed h := by
    rcases h with h | ⟨_, h, _⟩
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact Or.inl (Safe.not_of_forbid (Or.inl (DHEquiv.sign_inj h).1))

/-- When identity keys are guarded and pre-keys are signed, no active attacker can substitute
Bob's one-time pre-key with a different term that passes `SIGNVERIF`. -/
theorem olm_signed_prekey_authentic {Atom : Type u}
    (exec : OlmHandshakeExec Atom true true) :
    DHEquiv exec.bobPrekeyRecv exec.keys.bobPrekeyPub := by
  have hid : exec.bobIdRecv = exec.keys.bobIdPub := exec.guarded_bobId rfl
  have hver : SignVerif exec.keys.bobIdPub exec.bobPrekeyRecv exec.bobSigRecv := by
    rw [← hid]; exact exec.signed_prekey_verif rfl
  let S := olmSigSpec exec.keys.bobId exec.keys.bobPrekeyPub
  refine S.signVerif_authorized (sk := .atom exec.keys.bobId)
    (Authorized := fun m => DHEquiv m exec.keys.bobPrekeyPub) ?_
    (fun m hne => Or.inr ⟨m, .refl _, hne⟩) exec.bobSigRecv_derivable hver
  intro t ht
  rcases ht with ⟨a, ha, rfl⟩ | (rfl | rfl | rfl)
  · rw [Safe.atom_eq]
    rintro (h | ⟨_, h, _⟩)
    · exact exec.attacker_disjoint exec.keys.bobId (by simp) (DHEquiv.atom_inj h ▸ ha)
    · exact DHEquiv.not_of_tag_ne (by simp) h
  · rw [OlmKeys.bobIdPub, Safe.dhExp_eq]; exact not_olmSigForbid_of_tag (by simp) (by simp)
  · rw [OlmKeys.bobPrekeyPub, Safe.dhExp_eq]; exact not_olmSigForbid_of_tag (by simp) (by simp)
  · rw [OlmKeys.bobPrekeySig, Safe.sign_eq]
    rintro (h | ⟨_, h, hne⟩)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact hne (DHEquiv.sign_inj h).2.symm

/-! ## Universal Key-Hierarchy Forbidden Specs (Initial Handshake & Double Ratchet) -/

private def IsProtectedMaster {Atom : Type u} (secA secB : Atom) (t : Term Atom) : Prop :=
  ∃ k1 k2 k3, DHEquiv t (olmMasterOf k1 k2 k3) ∧
    (HasDHExps secA secB k1 ∨ HasDHExps secA secB k2 ∨ HasDHExps secA secB k3)

private def IsProtectedRoot0 {Atom : Type u} (secA secB : Atom) (t : Term Atom) : Prop :=
  ∃ m, IsProtectedMaster secA secB m ∧ DHEquiv t (olmRootKey0 m)

private def IsProtectedChain0 {Atom : Type u} (secA secB : Atom) (t : Term Atom) : Prop :=
  ∃ rk, IsProtectedRoot0 secA secB rk ∧ DHEquiv t (olmChainKeyOf rk)

private def IsProtectedMsgKey0 {Atom : Type u} (secA secB : Atom) (t : Term Atom) : Prop :=
  ∃ ck, IsProtectedChain0 secA secB ck ∧ DHEquiv t (olmMsgKeyOf ck)

private def olmInitForbid {Atom : Type u} (secA secB : Atom)
    (secretPts : Term Atom → Prop)
    (authAead : Term Atom → Term Atom → Term Atom → Prop)
    (forbidUnauthAead : Bool) (t : Term Atom) : Prop :=
  DHEquiv t (.atom secA) ∨
    DHEquiv t (.atom secB) ∨
    HasDHExps secA secB t ∨
    IsProtectedMaster secA secB t ∨
    IsProtectedRoot0 secA secB t ∨
    IsProtectedChain0 secA secB t ∨
    IsProtectedMsgKey0 secA secB t ∨
    secretPts t ∨
    (forbidUnauthAead = true ∧ ∃ key m ad,
      IsProtectedMsgKey0 secA secB key ∧
      DHEquiv t (.aeadEnc key m ad) ∧
      ¬ authAead key m ad)

private theorem olmInitForbid_tag {Atom : Type u} {secA secB : Atom}
    {secretPts : Term Atom → Prop} (hspAtom : ∀ {t}, secretPts t → t.tag = .atom)
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool} {t : Term Atom}
    (h : olmInitForbid secA secB secretPts authAead f t) :
    t.tag = .atom ∨ t.tag = .dhExp ∨ t.tag = .hkdf ∨ t.tag = .aeadEnc := by
  rcases h with h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
    ⟨_, _, _, _, _, h, _⟩
  · exact Or.inl (h.tag_eq.trans (Term.tag_atom _))
  · exact Or.inl (h.tag_eq.trans (Term.tag_atom _))
  · classical
    by_contra hne
    exact HasDHExps.not_of_tag_ne_dhExp (fun ht => hne (Or.inr (Or.inl ht))) h
  · exact Or.inr (Or.inr (Or.inl (h.tag_eq.trans (Term.tag_hkdf _ _ _))))
  · exact Or.inr (Or.inr (Or.inl (h.tag_eq.trans (Term.tag_hkdf _ _ _))))
  · exact Or.inr (Or.inr (Or.inl (h.tag_eq.trans (Term.tag_hkdf _ _ _))))
  · exact Or.inr (Or.inr (Or.inl (h.tag_eq.trans (Term.tag_hkdf _ _ _))))
  · exact Or.inl (hspAtom h)
  · exact Or.inr (Or.inr (Or.inr (h.tag_eq.trans (Term.tag_aeadEnc _ _ _))))

private theorem not_olmInitForbid_of_tag {Atom : Type u} {secA secB : Atom}
    {secretPts : Term Atom → Prop} (hspAtom : ∀ {t}, secretPts t → t.tag = .atom)
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool} {t : Term Atom}
    (ht : t.tag ≠ .atom ∧ t.tag ≠ .dhExp ∧ t.tag ≠ .hkdf ∧ t.tag ≠ .aeadEnc) :
    ¬ olmInitForbid secA secB secretPts authAead f t := fun h => by
  rcases olmInitForbid_tag hspAtom h with h1 | h2 | h3 | h4
  · exact ht.1 h1
  · exact ht.2.1 h2
  · exact ht.2.2.1 h3
  · exact ht.2.2.2 h4

private theorem olmInitForbid_equiv {Atom : Type u} {secA secB : Atom}
    {secretPts : Term Atom → Prop}
    (hspEquiv : ∀ {u v}, DHEquiv u v → secretPts u → secretPts v)
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool}
    {t₁ t₂ : Term Atom} (heq : DHEquiv t₁ t₂)
    (h : olmInitForbid secA secB secretPts authAead f t₁) :
    olmInitForbid secA secB secretPts authAead f t₂ := by
  rcases h with h | h | h | ⟨k1, k2, k3, h, hdh⟩ | ⟨m, hm, h⟩ | ⟨rk, hrk, h⟩ |
    ⟨ck, hck, h⟩ | h | ⟨hf, key, m, ad, hkey, h, hna⟩
  · exact Or.inl (heq.symm.trans h)
  · exact Or.inr (Or.inl (heq.symm.trans h))
  · exact Or.inr (Or.inr (Or.inl (h.of_equiv heq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, k2, k3, heq.symm.trans h, hdh⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, heq.symm.trans h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rk, hrk, heq.symm.trans h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ck, hck, heq.symm.trans h⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hspEquiv heq h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hf, key, m, ad, hkey, heq.symm.trans h, hna⟩)))))))

private def olmInitSpec {Atom : Type u} (secA secB : Atom)
    (secretPts : Term Atom → Prop)
    (hspEquiv : ∀ {u v}, DHEquiv u v → secretPts u → secretPts v)
    (hspAtom : ∀ {t}, secretPts t → t.tag = .atom)
    (authAead : Term Atom → Term Atom → Term Atom → Prop)
    (forbidUnauthAead : Bool) : ForbiddenSpec Atom where
  forbid := olmInitForbid secA secB secretPts authAead forbidUnauthAead
  equiv_closed := olmInitForbid_equiv hspEquiv
  not_pubConst _ := not_olmInitForbid_of_tag hspAtom (by simp)
  not_gen := not_olmInitForbid_of_tag hspAtom (by simp)
  not_pair _ _ := not_olmInitForbid_of_tag hspAtom (by simp)
  dhExp_closed {b e} h := by
    rcases h with h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
      ⟨_, _, _, _, _, h, _⟩
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · classical
      by_cases ha : DHEquiv e (.atom secA)
      · exact Or.inr (Safe.not_of_forbid (Or.inl ha))
      · by_cases hb : DHEquiv e (.atom secB)
        · exact Or.inr (Safe.not_of_forbid (Or.inr (Or.inl hb)))
        · exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl (h.dhExp_inv ha hb)))))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmMasterOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmRootKey0]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]))
    · have ht := hspAtom h; simp at ht
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
  hash_closed h := absurd h (not_olmInitForbid_of_tag hspAtom (by simp))
  hkdf_closed {s i f} h := by
    rcases h with h | h | h | ⟨k1, k2, k3, h, hdh⟩ | ⟨m, hm, h⟩ | ⟨rk, hrk, h⟩ |
      ⟨ck, hck, h⟩ | h | ⟨_, _, _, _, _, h, _⟩
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (HasDHExps.not_of_tag_ne_dhExp (by simp))
    · have hi := (DHEquiv.hkdf_inj h).2.1
      have hunsafe : ¬ Safe
          (olmInitForbid secA secB secretPts authAead forbidUnauthAead) (.pair3 k1 k2 k3) := by
        rcases hdh with h1 | h2 | h3
        · exact Safe.not_pair_left (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl h1))))
        · exact Safe.not_pair_right (Safe.not_pair_left
            (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl h2)))))
        · exact Safe.not_pair_right (Safe.not_pair_right
            (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl h3)))))
      exact Or.inr (Or.inl (Safe.not_of_equiv (olmInitForbid_equiv hspEquiv) hi.symm hunsafe))
    · have hi := (DHEquiv.hkdf_inj h).2.1
      rcases hm with ⟨k1, k2, k3, hm', hdh⟩
      exact Or.inr (Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, k2, k3, hi.trans hm', hdh⟩))))))
    · have hs := (DHEquiv.hkdf_inj h).1
      rcases hrk with ⟨m, hm, hrk'⟩
      exact Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, hs.trans hrk'⟩))))))
    · have hs := (DHEquiv.hkdf_inj h).1
      rcases hck with ⟨rk, hrk, hck'⟩
      exact Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rk, hrk, hs.trans hck'⟩)))))))
    · have ht := hspAtom h; simp at ht
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
  hmac_closed h := absurd h (not_olmInitForbid_of_tag hspAtom (by simp))
  enc_closed h := absurd h (not_olmInitForbid_of_tag hspAtom (by simp))
  aeadEnc_closed {key m ad} h := by
    rcases h with h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
      ⟨_, key₀, _, _, ⟨ck, hck, hkey₀⟩, h, _⟩
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (HasDHExps.not_of_tag_ne_dhExp (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmMasterOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmRootKey0]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]))
    · have ht := hspAtom h; simp at ht
    · have hk := (DHEquiv.aeadEnc_inj h).1
      exact Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ck, hck, hk.trans hkey₀⟩))))))))
  sign_closed h := absurd h (not_olmInitForbid_of_tag hspAtom (by simp))

private theorem olmInit_pubKey_safe {Atom : Type u} {secA secB : Atom} (hne : secA ≠ secB)
    {secretPts : Term Atom → Prop} (hspAtom : ∀ {t}, secretPts t → t.tag = .atom)
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool} (x : Term Atom) :
    Safe (olmInitForbid secA secB secretPts authAead f) (.pubKey x) := by
  rw [Safe.dhExp_eq]
  rintro (h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
    ⟨_, _, _, _, _, h, _⟩)
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact HasDHExps.not_pubKey hne x h
  · exact DHEquiv.not_of_tag_ne (by simp [olmMasterOf]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmRootKey0]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]) h
  · have ht := hspAtom h; simp at ht
  · exact DHEquiv.not_of_tag_ne (by simp) h

private theorem olmInit_atom_safe {Atom : Type u} {secA secB : Atom}
    {secretPts : Term Atom → Prop}
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool} {a : Atom}
    (ha : a ≠ secA) (hb : a ≠ secB) (hsp : ¬ secretPts (.atom a)) :
    Safe (olmInitForbid secA secB secretPts authAead f) (.atom a) := by
  rw [Safe.atom_eq]
  rintro (h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
    ⟨_, _, _, _, _, h, _⟩)
  · exact ha (DHEquiv.atom_inj h)
  · exact hb (DHEquiv.atom_inj h)
  · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmMasterOf]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmRootKey0]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]) h
  · exact hsp h
  · exact DHEquiv.not_of_tag_ne (by simp) h

private theorem olmInit_aead_safe {Atom : Type u} {secA secB : Atom}
    {secretPts : Term Atom → Prop} (hspAtom : ∀ {t}, secretPts t → t.tag = .atom)
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool}
    {key pt ad : Term Atom} (hkeyProt : IsProtectedMsgKey0 secA secB key)
    (hauth : f = true → ∀ k' m' a', DHEquiv k' key → DHEquiv m' pt → DHEquiv a' ad →
      authAead k' m' a') :
    Safe (olmInitForbid secA secB secretPts authAead f) (.aeadEnc key pt ad) := by
  refine Safe.aeadEnc_of_unsafe_key ?_
    (Safe.not_of_forbid (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hkeyProt))))))))
  rintro (h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
    ⟨hf, k', m', a', _, h, hna⟩)
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmMasterOf]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmRootKey0]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]) h
  · exact DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]) h
  · have ht := hspAtom h; simp at ht
  · obtain ⟨hk, hm, ha⟩ := DHEquiv.aeadEnc_inj h
    exact hna (hauth hf k' m' a' hk.symm hm.symm ha.symm)

private theorem olmInit_ratchetKeys_safe {Atom : Type u} {secA secB : Atom}
    {secretPts : Term Atom → Prop} (hspAtom : ∀ {t}, secretPts t → t.tag = .atom)
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool}
    (rk dhS : Term Atom) :
    Safe (olmInitForbid secA secB secretPts authAead f) (olmRatchetRootKey rk dhS) ∧
    Safe (olmInitForbid secA secB secretPts authAead f)
      (olmChainKeyOf (olmRatchetRootKey rk dhS)) ∧
    Safe (olmInitForbid secA secB secretPts authAead f)
      (olmMsgKeyOf (olmChainKeyOf (olmRatchetRootKey rk dhS))) := by
  have hnotRoot0 : ¬ IsProtectedRoot0 secA secB (olmRatchetRootKey rk dhS) := by
    rintro ⟨_, _, h⟩
    exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
  have hnotChain0 : ¬ IsProtectedChain0 secA secB (olmChainKeyOf (olmRatchetRootKey rk dhS)) := by
    rintro ⟨rk', ⟨m, hm, hrk''⟩, h⟩
    exact hnotRoot0 ⟨m, hm, (DHEquiv.hkdf_inj h).1.trans hrk''⟩
  have hnotMsg0 : ¬ IsProtectedMsgKey0 secA secB
      (olmMsgKeyOf (olmChainKeyOf (olmRatchetRootKey rk dhS))) := by
    rintro ⟨ck', ⟨rk', hrk', hck''⟩, h⟩
    exact hnotChain0 ⟨rk', hrk', (DHEquiv.hkdf_inj h).1.trans hck''⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [olmRatchetRootKey, Safe.hkdf_eq]
    rintro (h | h | h | ⟨_, _, _, h, _⟩ | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
      ⟨_, _, _, _, _, h, _⟩)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · exact hnotRoot0 h
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · have ht := hspAtom h; simp at ht
    · exact DHEquiv.not_of_tag_ne (by simp) h
  · rw [olmChainKeyOf, Safe.hkdf_eq]
    rintro (h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩ | h |
      ⟨_, _, _, _, _, h, _⟩)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · exact hnotChain0 h
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · have ht := hspAtom h; simp at ht
    · exact DHEquiv.not_of_tag_ne (by simp) h
  · rw [olmMsgKeyOf, Safe.hkdf_eq]
    rintro (h | h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | h |
      ⟨_, _, _, _, _, h, _⟩)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj h).2.2) (by decide)
    · exact hnotMsg0 h
    · have ht := hspAtom h; simp at ht
    · exact DHEquiv.not_of_tag_ne (by simp) h

/-! ## Section 3.4 & 4.1: Proven Properties of Interest for Olm -/

/-- **Olm Session Key Confidentiality** (`main.tex:396,416`): with guarded identity keys,
against any active attacker (whether or not pre-keys are signed, prior to identity-key leakage),
Alice's Olm master key, initial root key, and initial session/message key remain confidential. -/
theorem olm_session_key_confidentiality {Atom : Type u} {signedPrekey : Bool}
    (exec : OlmHandshakeExec Atom true signedPrekey) :
    ¬ Derives exec.knowledge0 (exec.keys.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives exec.knowledge0 (exec.keys.aliceRoot0 exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives exec.knowledge0 (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) := by
  have hid : exec.bobIdRecv = exec.keys.bobIdPub := exec.guarded_bobId rfl
  have hne := olm_ne_of_nodup exec.keys
  have hAtomTag : ∀ {t : Term Atom}, DHEquiv t (.atom exec.keys.msg0) → t.tag = .atom :=
    fun h => h.tag_eq.trans (Term.tag_atom _)
  have hMasterProt : IsProtectedMaster exec.keys.bobId exec.keys.aliceEk
      (exec.keys.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) :=
    ⟨_, _, _, .refl _, Or.inr (Or.inl (by rw [hid]; exact HasDHExps.dhShared))⟩
  have hRootProt : IsProtectedRoot0 exec.keys.bobId exec.keys.aliceEk
      (exec.keys.aliceRoot0 exec.bobIdRecv exec.bobPrekeyRecv) :=
    ⟨_, hMasterProt, .refl _⟩
  have hMsgProt : IsProtectedMsgKey0 exec.keys.bobId exec.keys.aliceEk
      (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) :=
    ⟨_, ⟨_, hRootProt, .refl _⟩, .refl _⟩
  let S := olmInitSpec exec.keys.bobId exec.keys.aliceEk
    (fun t => DHEquiv t (.atom exec.keys.msg0))
    (fun heq h => heq.symm.trans h) hAtomTag (fun _ _ _ => True) false
  have hK : ∀ t ∈ exec.knowledge0, Safe S.forbid t := by
    intro t ht
    rcases ht with (⟨a, ha, rfl⟩ | hbundle) | (rfl | rfl | rfl)
    · exact olmInit_atom_safe
        (fun h => exec.attacker_disjoint exec.keys.bobId (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.aliceEk (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.msg0 (by simp) (DHEquiv.atom_inj h ▸ ha))
    · cases signedPrekey
      · rcases hbundle with rfl | rfl <;>
          exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.1.symm hAtomTag _
      · rcases hbundle with rfl | rfl | rfl
        · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.1.symm hAtomTag _
        · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.1.symm hAtomTag _
        · rw [OlmKeys.bobPrekeySig, Safe.sign_eq]
          exact not_olmInitForbid_of_tag hAtomTag (by simp)
    · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.1.symm hAtomTag _
    · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.1.symm hAtomTag _
    · exact olmInit_aead_safe hAtomTag hMsgProt (fun h => absurd h (by decide))
  refine ⟨?_, ?_, ?_⟩
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inl hMasterProt))))
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRootProt)))))
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMsgProt)))))))

/-- **Olm Message Confidentiality and Authentication** (`main.tex:394,416`): assuming guarded
identity keys and signed pre-keys, against any active Dolev-Yao attacker:
1. Alice's initial Olm message `msg0` is confidential (`¬ Derives knowledge0 msg0`).
2. Any ciphertext `ct` derivable from `knowledge0` and accepted by Bob under Bob's derived key
   `bobMsgKey0 aliceIdPub aliceEkRecv` must equal Alice's honest ciphertext and authenticate
   `msg0`. -/
theorem olm_message_confidentiality_and_authentication {Atom : Type u}
    (exec : OlmHandshakeExec Atom true true) :
    ¬ Derives exec.knowledge0 (.atom exec.keys.msg0) ∧
    ∀ (aliceEkRecv ct pt : Term Atom),
      Derives exec.knowledge0 ct →
      AeadAccepts (exec.keys.bobMsgKey0 exec.keys.aliceIdPub aliceEkRecv) olmAd0 ct pt →
      DHEquiv pt (.atom exec.keys.msg0) ∧
      DHEquiv ct
        (exec.keys.aliceCipher0 exec.bobIdRecv exec.bobPrekeyRecv (.atom exec.keys.msg0)) := by
  have hpk : DHEquiv exec.bobPrekeyRecv exec.keys.bobPrekeyPub := olm_signed_prekey_authentic exec
  have hne := olm_ne_of_nodup exec.keys
  have hAtomTag : ∀ {t : Term Atom}, DHEquiv t (.atom exec.keys.msg0) → t.tag = .atom :=
    fun h => h.tag_eq.trans (Term.tag_atom _)
  have hAliceMasterProt : IsProtectedMaster exec.keys.aliceId exec.keys.bobPrekey
      (exec.keys.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) := by
    refine ⟨_, _, _, .refl _, Or.inl ?_⟩
    exact HasDHExps.dhShared.of_equiv
      ((DHEquiv.dhComm .gen (.atom exec.keys.aliceId) (.atom exec.keys.bobPrekey)).trans
        (.congr_dhExp hpk.symm (.refl _)))
  have hAliceMsgProt : IsProtectedMsgKey0 exec.keys.aliceId exec.keys.bobPrekey
      (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) :=
    ⟨_, ⟨_, ⟨_, hAliceMasterProt, .refl _⟩, .refl _⟩, .refl _⟩
  let S := olmInitSpec exec.keys.aliceId exec.keys.bobPrekey
    (fun t => DHEquiv t (.atom exec.keys.msg0))
    (fun heq h => heq.symm.trans h) hAtomTag
    (fun k' m' a' => DHEquiv k' (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) ∧
      DHEquiv m' (.atom exec.keys.msg0) ∧ DHEquiv a' olmAd0) true
  have hK : ∀ t ∈ exec.knowledge0, Safe S.forbid t := by
    intro t ht
    rcases ht with (⟨a, ha, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact olmInit_atom_safe
        (fun h => exec.attacker_disjoint exec.keys.aliceId (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.bobPrekey (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.msg0 (by simp) (DHEquiv.atom_inj h ▸ ha))
    · exact olmInit_pubKey_safe hne.2.2.1 hAtomTag _
    · exact olmInit_pubKey_safe hne.2.2.1 hAtomTag _
    · rw [OlmKeys.bobPrekeySig, Safe.sign_eq]; exact not_olmInitForbid_of_tag hAtomTag (by simp)
    · exact olmInit_pubKey_safe hne.2.2.1 hAtomTag _
    · exact olmInit_pubKey_safe hne.2.2.1 hAtomTag _
    · exact olmInit_aead_safe hAtomTag hAliceMsgProt (fun _ _ _ _ hk hm ha => ⟨hk, hm, ha⟩)
  constructor
  · exact S.not_derives hK
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (.refl _)))))))))
  · intro aliceEkRecv ct pt hct hacc
    have hBobMsgProt : IsProtectedMsgKey0 exec.keys.aliceId exec.keys.bobPrekey
        (exec.keys.bobMsgKey0 exec.keys.aliceIdPub aliceEkRecv) :=
      ⟨_, ⟨_, ⟨_, ⟨_, _, _, .refl _, Or.inl HasDHExps.dhShared⟩, .refl _⟩, .refl _⟩, .refl _⟩
    have hauth := S.aeadAccepts_authorized
      (Authorized := fun m a =>
        DHEquiv (exec.keys.bobMsgKey0 exec.keys.aliceIdPub aliceEkRecv)
          (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) ∧
        DHEquiv m (.atom exec.keys.msg0) ∧ DHEquiv a olmAd0)
      hK
      (fun m a hna =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, exec.keys.bobMsgKey0 exec.keys.aliceIdPub aliceEkRecv, m, a,
            hBobMsgProt, .refl _, hna⟩))))))))
      hct hacc
    exact ⟨hauth.2.1, hacc.toDHEquiv.trans (.congr_aeadEnc hauth.1 hauth.2.1 (.refl _))⟩

/-- Compositional forward-secrecy theorem for an arbitrary payload `pt` transmitted over an initial
signed-prekey Olm channel: even if both identity keys (`aliceId`, `bobId`) and the next Double
Ratchet keys (`rk₁`, `ck₁`, `mk₁`) leak, any secret atom `s` protected by `pt` (disjoint from
attacker atoms and identity keys) as well as the initial Olm keys remain confidential. -/
theorem olm_initial_channel_protects_payload {Atom : Type u}
    (exec : OlmHandshakeExec Atom true true) (pt : Term Atom) (secretAtom : Atom)
    (hsecAtt : secretAtom ∉ exec.attackerAtoms)
    (hsecA : secretAtom ≠ exec.keys.aliceId) (hsecB : secretAtom ≠ exec.keys.bobId) :
    let K_leaked :=
      exec.keys.handshakeKnowledge exec.attackerAtoms true exec.bobIdRecv exec.bobPrekeyRecv pt ∪
      {.atom exec.keys.aliceId, .atom exec.keys.bobId,
       exec.keys.aliceRoot1 exec.bobIdRecv exec.bobPrekeyRecv,
       exec.keys.aliceChain1 exec.bobIdRecv exec.bobPrekeyRecv,
       exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv}
    ¬ Derives K_leaked (exec.keys.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives K_leaked (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives K_leaked (.atom secretAtom) := by
  intro K_leaked
  have hpk : DHEquiv exec.bobPrekeyRecv exec.keys.bobPrekeyPub := olm_signed_prekey_authentic exec
  have hne := olm_ne_of_nodup exec.keys
  have hAtomTag : ∀ {t : Term Atom}, DHEquiv t (.atom secretAtom) → t.tag = .atom :=
    fun h => h.tag_eq.trans (Term.tag_atom _)
  have hMasterProt : IsProtectedMaster exec.keys.aliceEk exec.keys.bobPrekey
      (exec.keys.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) := by
    refine ⟨_, _, _, .refl _, Or.inr (Or.inr ?_)⟩
    exact HasDHExps.dhShared.of_equiv
      ((DHEquiv.dhComm .gen (.atom exec.keys.aliceEk) (.atom exec.keys.bobPrekey)).trans
        (.congr_dhExp hpk.symm (.refl _)))
  have hMsgProt : IsProtectedMsgKey0 exec.keys.aliceEk exec.keys.bobPrekey
      (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) :=
    ⟨_, ⟨_, ⟨_, hMasterProt, .refl _⟩, .refl _⟩, .refl _⟩
  let S := olmInitSpec exec.keys.aliceEk exec.keys.bobPrekey
    (fun t => DHEquiv t (.atom secretAtom))
    (fun heq h => heq.symm.trans h) hAtomTag (fun _ _ _ => True) false
  have hRatSafe := olmInit_ratchetKeys_safe
    (secA := exec.keys.aliceEk) (secB := exec.keys.bobPrekey)
    (secretPts := fun t => DHEquiv t (.atom secretAtom)) hAtomTag
    (authAead := fun _ _ _ => True) (f := false)
    (exec.keys.aliceRoot0 exec.bobIdRecv exec.bobPrekeyRecv)
    (exec.keys.bobRatchetPub.dhExp (.atom exec.keys.aliceRatchet))
  have hK : ∀ t ∈ K_leaked, Safe S.forbid t := by
    intro t ht
    rcases ht with (((⟨a, ha, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl))
    · exact olmInit_atom_safe
        (fun h => exec.attacker_disjoint exec.keys.aliceEk (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.bobPrekey (by simp) (h ▸ ha))
        (fun h => hsecAtt (DHEquiv.atom_inj h ▸ ha))
    · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.2.1 hAtomTag _
    · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.2.1 hAtomTag _
    · rw [OlmKeys.bobPrekeySig, Safe.sign_eq]; exact not_olmInitForbid_of_tag hAtomTag (by simp)
    · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.2.1 hAtomTag _
    · exact olmInit_pubKey_safe hne.2.2.2.2.2.2.2.2.1 hAtomTag _
    · exact olmInit_aead_safe hAtomTag hMsgProt (fun h => absurd h (by decide))
    · exact olmInit_atom_safe hne.1 hne.2.2.1 (fun h => hsecA (DHEquiv.atom_inj h).symm)
    · exact olmInit_atom_safe hne.2.2.2.2.2.2.2.1.symm hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun h => hsecB (DHEquiv.atom_inj h).symm)
    · exact hRatSafe.1
    · exact hRatSafe.2.1
    · exact hRatSafe.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inl hMasterProt))))
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMsgProt)))))))
  · exact S.not_derives hK
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (.refl _)))))))))

/-- **Olm Forward Secrecy** (`main.tex:398,416`): assuming guarded identity keys and signed
pre-keys, even if the active attacker later learns BOTH long-term identity private keys
(`aliceId`, `bobId`) AND the subsequent Double Ratchet session keys (`rk₁`, `ck₁`, `mk₁`),
earlier Olm messages (`msg0`) and initial session keys (`master`, `mk₀`) remain confidential. -/
theorem olm_forward_secrecy {Atom : Type u}
    (exec : OlmHandshakeExec Atom true true) :
    let K_leaked := exec.knowledge0 ∪
      {.atom exec.keys.aliceId, .atom exec.keys.bobId,
       exec.keys.aliceRoot1 exec.bobIdRecv exec.bobPrekeyRecv,
       exec.keys.aliceChain1 exec.bobIdRecv exec.bobPrekeyRecv,
       exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv}
    ¬ Derives K_leaked (exec.keys.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives K_leaked (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives K_leaked (.atom exec.keys.msg0) := by
  have hne := olm_ne_of_nodup exec.keys
  exact olm_initial_channel_protects_payload exec (.atom exec.keys.msg0) exec.keys.msg0
    (exec.attacker_disjoint exec.keys.msg0 (by simp))
    hne.2.2.2.2.2.1.symm hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm

/-- **Section 4.2.5 (`main.tex:441-443`)**: Compromising Bob's Olm identity key when Olm pre-keys
are signed preserves security of the initial Olm session and messages against any active (and
hence also passive) attacker. -/
theorem olm_signed_prekey_preserves_pcs {Atom : Type u}
    (exec : OlmHandshakeExec Atom true true) :
    ¬ Derives (exec.knowledge0 ∪ {.atom exec.keys.bobId}) (.atom exec.keys.msg0) := by
  have hfs := (olm_forward_secrecy exec).2.2
  intro hd
  exact hfs (hd.mono (fun _ ht => by
    rcases ht with ht | rfl
    · exact Or.inl ht
    · exact Or.inr (Or.inr (Or.inl rfl))))

/-! ## Symmetric Chain Forward Secrecy -/

private def symChainForbid {Atom : Type u} (ck0 : Atom) (msgs : ℕ → Atom) (cut : ℕ)
    (t : Term Atom) : Prop :=
  (∃ i < cut, DHEquiv t (symChainKey (.atom ck0) i)) ∨
    (∃ i < cut, DHEquiv t (symChainMsgKey (.atom ck0) i)) ∨
    (∃ i < cut, DHEquiv t (.atom (msgs i)))

private theorem not_symChainForbid_of_tag {Atom : Type u} {ck0 : Atom} {msgs : ℕ → Atom}
    {cut : ℕ} {t : Term Atom} (ha : t.tag ≠ .atom) (hh : t.tag ≠ .hmac) :
    ¬ symChainForbid ck0 msgs cut t := by
  rintro (⟨i, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
  · cases i with
    | zero => exact ha (h.tag_eq.trans (Term.tag_atom _))
    | succ _ => exact hh (h.tag_eq.trans (Term.tag_hmac _ _))
  · exact hh (h.tag_eq.trans (Term.tag_hmac _ _))
  · exact ha (h.tag_eq.trans (Term.tag_atom _))

private def symChainSpec {Atom : Type u} (ck0 : Atom) (msgs : ℕ → Atom) (cut : ℕ) :
    ForbiddenSpec Atom where
  forbid := symChainForbid ck0 msgs cut
  equiv_closed heq h := by
    rcases h with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · exact Or.inl ⟨i, hi, heq.symm.trans h⟩
    · exact Or.inr (Or.inl ⟨i, hi, heq.symm.trans h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, heq.symm.trans h⟩)
  not_pubConst _ := not_symChainForbid_of_tag (by simp) (by simp)
  not_gen := not_symChainForbid_of_tag (by simp) (by simp)
  not_pair _ _ := not_symChainForbid_of_tag (by simp) (by simp)
  dhExp_closed h := absurd h (not_symChainForbid_of_tag (by simp) (by simp))
  hash_closed h := absurd h (not_symChainForbid_of_tag (by simp) (by simp))
  hkdf_closed h := absurd h (not_symChainForbid_of_tag (by simp) (by simp))
  hmac_closed h := by
    rcases h with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨_, _, h⟩
    · cases i with
      | zero => exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      | succ j =>
        exact Or.inl (Safe.not_of_forbid (Or.inl ⟨j, Nat.lt_of_succ_lt hi, (DHEquiv.hmac_inj h).1⟩))
    · exact Or.inl (Safe.not_of_forbid (Or.inl ⟨i, hi, (DHEquiv.hmac_inj h).1⟩))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
  enc_closed h := absurd h (not_symChainForbid_of_tag (by simp) (by simp))
  aeadEnc_closed h := absurd h (not_symChainForbid_of_tag (by simp) (by simp))
  sign_closed h := absurd h (not_symChainForbid_of_tag (by simp) (by simp))

/-- **Symmetric HMAC chain forward secrecy** (`main.tex:219,231,398`): leaking the chain key at
step `cut` together with all ciphertexts encrypted at indices `i < cut` never allows the intruder
to derive any prior message `msgs i` (`i < cut`). -/
theorem olm_symChain_forward_secrecy {Atom : Type u} (ck0 : Atom) (msgs : ℕ → Atom)
    (attackerAtoms : Set Atom) (ad : ℕ → Term Atom) (cut : ℕ)
    (hck : ck0 ∉ attackerAtoms) (hmsgs : ∀ i < cut, msgs i ∉ attackerAtoms) :
    let K : Set (Term Atom) :=
      (Term.atom '' attackerAtoms) ∪
      {symChainKey (.atom ck0) cut} ∪
      {t | ∃ i < cut, t = .aeadEnc (symChainMsgKey (.atom ck0) i) (.atom (msgs i)) (ad i)}
    ∀ i < cut, ¬ Derives K (.atom (msgs i)) := by
  intro K i hi
  let S := symChainSpec ck0 msgs cut
  refine S.not_derives ?_ (Or.inr (Or.inr ⟨i, hi, .refl _⟩))
  intro t ht
  rcases ht with (⟨a, ha, rfl⟩ | rfl) | ⟨j, hj, rfl⟩
  · rw [Safe.atom_eq]
    rintro (⟨j, _, h⟩ | ⟨_, _, h⟩ | ⟨j, hj, h⟩)
    · cases j with
      | zero => exact hck (DHEquiv.atom_inj h ▸ ha)
      | succ _ => exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp [symChainMsgKey]) h
    · exact hmsgs j hj (DHEquiv.atom_inj h ▸ ha)
  · cases cut with
    | zero =>
      rw [symChainKey_zero, Safe.atom_eq]
      rintro (⟨j, hj, _⟩ | ⟨j, hj, _⟩ | ⟨j, hj, _⟩) <;> exact absurd hj (Nat.not_lt_zero j)
    | succ c =>
      rw [symChainKey_succ, Safe.hmac_eq]
      rintro (⟨j, hj, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
      · exact Nat.ne_of_lt (symChainKey_size_lt (.atom ck0) hj) h.size_eq.symm
      · exact absurd (DHEquiv.pubConst_inj (DHEquiv.hmac_inj h).2) (by decide)
      · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact Safe.aeadEnc_of_unsafe_key (not_symChainForbid_of_tag (by simp) (by simp))
      (Safe.not_of_forbid (Or.inr (Or.inl ⟨j, hj, .refl _⟩)))

/-! ## Double Ratchet Post-Compromise Security & Self-Healing -/

private def IsProtectedRatchetRoot {Atom : Type u} (rA rB : Atom) (t : Term Atom) : Prop :=
  ∃ rk dhS, DHEquiv t (olmRatchetRootKey rk dhS) ∧ HasDHExps rA rB dhS

private def IsProtectedRatchetChain {Atom : Type u} (rA rB : Atom) (t : Term Atom) : Prop :=
  ∃ rk, IsProtectedRatchetRoot rA rB rk ∧ DHEquiv t (olmChainKeyOf rk)

private def IsProtectedRatchetMsgKey {Atom : Type u} (rA rB : Atom) (t : Term Atom) : Prop :=
  ∃ ck, IsProtectedRatchetChain rA rB ck ∧ DHEquiv t (olmMsgKeyOf ck)

private def olmRatchetForbid {Atom : Type u} (rA rB secretMsg : Atom)
    (authAead : Term Atom → Term Atom → Term Atom → Prop) (forbidUnauthAead : Bool)
    (t : Term Atom) : Prop :=
  DHEquiv t (.atom rA) ∨
    DHEquiv t (.atom rB) ∨
    HasDHExps rA rB t ∨
    IsProtectedRatchetRoot rA rB t ∨
    IsProtectedRatchetChain rA rB t ∨
    IsProtectedRatchetMsgKey rA rB t ∨
    DHEquiv t (.atom secretMsg) ∨
    (forbidUnauthAead = true ∧ ∃ key m ad,
      IsProtectedRatchetMsgKey rA rB key ∧
      DHEquiv t (.aeadEnc key m ad) ∧
      ¬ authAead key m ad)

private theorem not_olmRatchetForbid_of_tag {Atom : Type u} {rA rB secretMsg : Atom}
    {authAead : Term Atom → Term Atom → Term Atom → Prop} {f : Bool} {t : Term Atom}
    (ht : t.tag ≠ .atom ∧ t.tag ≠ .dhExp ∧ t.tag ≠ .hkdf ∧ t.tag ≠ .aeadEnc) :
    ¬ olmRatchetForbid rA rB secretMsg authAead f t := by
  rintro (h | h | h | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, _, _, _, h, _⟩)
  · exact ht.1 (h.tag_eq.trans (Term.tag_atom _))
  · exact ht.1 (h.tag_eq.trans (Term.tag_atom _))
  · exact HasDHExps.not_of_tag_ne_dhExp ht.2.1 h
  · exact ht.2.2.1 (h.tag_eq.trans (Term.tag_hkdf _ _ _))
  · exact ht.2.2.1 (h.tag_eq.trans (Term.tag_hkdf _ _ _))
  · exact ht.2.2.1 (h.tag_eq.trans (Term.tag_hkdf _ _ _))
  · exact ht.1 (h.tag_eq.trans (Term.tag_atom _))
  · exact ht.2.2.2 (h.tag_eq.trans (Term.tag_aeadEnc _ _ _))

private def olmRatchetSpec {Atom : Type u} (rA rB secretMsg : Atom)
    (authAead : Term Atom → Term Atom → Term Atom → Prop) (forbidUnauthAead : Bool) :
    ForbiddenSpec Atom where
  forbid := olmRatchetForbid rA rB secretMsg authAead forbidUnauthAead
  equiv_closed heq h := by
    rcases h with h | h | h | ⟨rk, dhS, h, hdh⟩ | ⟨rk, hrk, h⟩ | ⟨ck, hck, h⟩ | h |
      ⟨hf, key, m, ad, hkey, h, hna⟩
    · exact Or.inl (heq.symm.trans h)
    · exact Or.inr (Or.inl (heq.symm.trans h))
    · exact Or.inr (Or.inr (Or.inl (h.of_equiv heq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rk, dhS, heq.symm.trans h, hdh⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rk, hrk, heq.symm.trans h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ck, hck, heq.symm.trans h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq.symm.trans h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hf, key, m, ad, hkey, heq.symm.trans h, hna⟩))))))
  not_pubConst _ := not_olmRatchetForbid_of_tag (by simp)
  not_gen := not_olmRatchetForbid_of_tag (by simp)
  not_pair _ _ := not_olmRatchetForbid_of_tag (by simp)
  dhExp_closed {b e} h := by
    rcases h with h | h | h | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, _, _, _, h, _⟩
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · classical
      by_cases ha : DHEquiv e (.atom rA)
      · exact Or.inr (Safe.not_of_forbid (Or.inl ha))
      · by_cases hb : DHEquiv e (.atom rB)
        · exact Or.inr (Safe.not_of_forbid (Or.inr (Or.inl hb)))
        · exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl (h.dhExp_inv ha hb)))))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmRatchetRootKey]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
  hash_closed h := absurd h (not_olmRatchetForbid_of_tag (by simp))
  hkdf_closed h := by
    rcases h with h | h | h | ⟨_, _, h, hdh⟩ | ⟨rk, hrk, h⟩ | ⟨ck, hck, h⟩ | h |
      ⟨_, _, _, _, _, h, _⟩
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (HasDHExps.not_of_tag_ne_dhExp (by simp))
    · exact Or.inr (Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inl (hdh.of_equiv (DHEquiv.hkdf_inj h).2.1.symm))))))
    · rcases hrk with ⟨rk', dhS, hrk', hdh⟩
      exact Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rk', dhS, (DHEquiv.hkdf_inj h).1.trans hrk', hdh⟩)))))
    · rcases hck with ⟨rk', hrk', hck'⟩
      exact Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rk', hrk', (DHEquiv.hkdf_inj h).1.trans hck'⟩))))))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
  hmac_closed h := absurd h (not_olmRatchetForbid_of_tag (by simp))
  enc_closed h := absurd h (not_olmRatchetForbid_of_tag (by simp))
  aeadEnc_closed h := by
    rcases h with h | h | h | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
      ⟨_, _, _, _, ⟨ck, hck, hkey₀⟩, h, _⟩
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (HasDHExps.not_of_tag_ne_dhExp (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmRatchetRootKey]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨ck, hck, (DHEquiv.aeadEnc_inj h).1.trans hkey₀⟩)))))))
  sign_closed h := absurd h (not_olmRatchetForbid_of_tag (by simp))

/-- Structural predicate for an initial Olm payload `pt0` that contains no post-ratchet secret
keys `rA`, `rB` or post-ratchet target atom `sec` (covering both atomic messages and Megolm
session bundles `(G ^ sk_s, r0, r1, r2, r3)`). -/
inductive OlmRatchetDisjoint {Atom : Type u} (rA rB sec : Atom) : Term Atom → Prop where
  /-- An atomic value distinct from `rA`, `rB`, and `sec`. -/
  | atom {a : Atom} : a ≠ rA → a ≠ rB → a ≠ sec → OlmRatchetDisjoint rA rB sec (.atom a)
  /-- Any public constant tag. -/
  | pubConst (c : ℕ) : OlmRatchetDisjoint rA rB sec (.pubConst c)
  /-- Any single-exponent public key `G ^ x`. -/
  | pubKey (x : Term Atom) : OlmRatchetDisjoint rA rB sec (.pubKey x)
  /-- Pairing of two ratchet-disjoint payloads. -/
  | pair {x y : Term Atom} :
      OlmRatchetDisjoint rA rB sec x → OlmRatchetDisjoint rA rB sec y →
      OlmRatchetDisjoint rA rB sec (.pair x y)

/-- Compositional post-compromise security theorem for an arbitrary post-ratchet payload `pt1`
protecting `secretAtom` (used both for Olm PCS and for Section 4.4 multi-epoch Megolm healing):
even after `aliceId`, `bobId`, `aliceEk`, `bobPrekey`, and `pt0` are exposed, a fresh Double
Ratchet step protects `aliceMsgKey1`, `secretAtom`, and AEAD authentication of `pt1`. -/
theorem olm_healed_channel_protects_payload {Atom : Type u} {g s : Bool}
    (exec : OlmHandshakeExec Atom g s) (pt0 pt1 : Term Atom) (secretAtom : Atom)
    (hsecAtt : secretAtom ∉ exec.attackerAtoms)
    (hsecDisj : secretAtom ≠ exec.keys.aliceId ∧ secretAtom ≠ exec.keys.bobId ∧
      secretAtom ≠ exec.keys.aliceEk ∧ secretAtom ≠ exec.keys.bobPrekey ∧
      secretAtom ≠ exec.keys.msg0)
    (hpt0Disj : OlmRatchetDisjoint exec.keys.aliceRatchet exec.keys.bobRatchet secretAtom pt0) :
    let K_pcs :=
      exec.keys.ratchetKnowledge exec.attackerAtoms s exec.bobIdRecv exec.bobPrekeyRecv pt0 pt1 ∪
      {.atom exec.keys.aliceId, .atom exec.keys.bobId,
       .atom exec.keys.aliceEk, .atom exec.keys.bobPrekey, .atom exec.keys.msg0}
    ¬ Derives K_pcs (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives K_pcs (.atom secretAtom) ∧
    ∀ (ct pt : Term Atom),
      Derives K_pcs ct →
      AeadAccepts (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv) olmAd1 ct pt →
      DHEquiv pt pt1 := by
  intro K_pcs
  have hne := olm_ne_of_nodup exec.keys
  have hRoot1Prot : IsProtectedRatchetRoot exec.keys.aliceRatchet exec.keys.bobRatchet
      (exec.keys.aliceRoot1 exec.bobIdRecv exec.bobPrekeyRecv) :=
    ⟨_, _, .refl _,
      HasDHExps.dhShared.of_equiv
        (.dhComm .gen (.atom exec.keys.aliceRatchet) (.atom exec.keys.bobRatchet))⟩
  have hMsg1Prot : IsProtectedRatchetMsgKey exec.keys.aliceRatchet exec.keys.bobRatchet
      (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv) :=
    ⟨_, ⟨_, hRoot1Prot, .refl _⟩, .refl _⟩
  let S := olmRatchetSpec exec.keys.aliceRatchet exec.keys.bobRatchet secretAtom
    (fun k' m' a' => DHEquiv k' (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv) ∧
      DHEquiv m' pt1 ∧ DHEquiv a' olmAd1) true
  have hAtomSafe : ∀ a : Atom, a ≠ exec.keys.aliceRatchet → a ≠ exec.keys.bobRatchet →
      a ≠ secretAtom → Safe S.forbid (.atom a) := by
    intro a h1 h2 h3
    rw [Safe.atom_eq]
    rintro (h | h | h | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, _, _, _, h, _⟩)
    · exact h1 (DHEquiv.atom_inj h)
    · exact h2 (DHEquiv.atom_inj h)
    · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp [olmRatchetRootKey]) h
    · exact DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]) h
    · exact DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]) h
    · exact h3 (DHEquiv.atom_inj h)
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hPubSafe : ∀ x : Term Atom, Safe S.forbid (.pubKey x) := by
    intro x
    rw [Safe.dhExp_eq]
    rintro (h | h | h | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, _, _, _, h, _⟩)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact HasDHExps.not_pubKey hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x h
    · exact DHEquiv.not_of_tag_ne (by simp [olmRatchetRootKey]) h
    · exact DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]) h
    · exact DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hpt0Safe : Safe S.forbid pt0 := by
    induction hpt0Disj with
    | atom h1 h2 h3 => exact hAtomSafe _ h1 h2 h3
    | pubConst c => rw [Safe.pubConst_eq]; exact S.not_pubConst c
    | pubKey x => exact hPubSafe x
    | pair _ _ ih1 ih2 => rw [Safe.pair_eq]; exact ⟨S.not_pair _ _, ih1, ih2⟩
  have hNotRatMsg0 : ¬ IsProtectedRatchetMsgKey exec.keys.aliceRatchet exec.keys.bobRatchet
      (exec.keys.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) := by
    rintro ⟨ck', ⟨rk', ⟨_, _, hrk', _⟩, hck'⟩, hmk'⟩
    have h1 := (DHEquiv.hkdf_inj hmk').1
    have h2 := (DHEquiv.hkdf_inj (h1.trans hck')).1
    exact absurd (DHEquiv.pubConst_inj (DHEquiv.hkdf_inj (h2.trans hrk')).2.2) (by decide)
  have hK : ∀ t ∈ K_pcs, Safe S.forbid t := by
    intro t ht
    rcases ht with (((((⟨a, ha, rfl⟩ | hbundle) | (rfl | rfl | rfl)) | (rfl | rfl | rfl))) |
      (rfl | rfl | rfl | rfl | rfl))
    · exact hAtomSafe a
        (fun h => exec.attacker_disjoint exec.keys.aliceRatchet (by simp) (h ▸ ha))
        (fun h => exec.attacker_disjoint exec.keys.bobRatchet (by simp) (h ▸ ha))
        (fun h => hsecAtt (h ▸ ha))
    · cases s
      · rcases hbundle with rfl | rfl <;> exact hPubSafe _
      · rcases hbundle with rfl | rfl | rfl
        · exact hPubSafe _
        · exact hPubSafe _
        · rw [OlmKeys.bobPrekeySig, Safe.sign_eq]; exact not_olmRatchetForbid_of_tag (by simp)
    · exact hPubSafe _
    · exact hPubSafe _
    · rw [OlmKeys.aliceCipher0, Safe.aeadEnc_eq]
      refine ⟨?_, fun _ => hpt0Safe⟩
      rintro (h | h | h | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h |
        ⟨_, _, _, _, ⟨ck', hck', hkey'⟩, h, _⟩)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp [olmRatchetRootKey]) h
      · exact DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]) h
      · exact DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact hNotRatMsg0 ⟨ck', hck', (DHEquiv.aeadEnc_inj h).1.trans hkey'⟩
    · exact hPubSafe _
    · exact hPubSafe _
    · refine Safe.aeadEnc_of_unsafe_key ?_
        (Safe.not_of_forbid (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMsg1Prot)))))))
      rintro (h | h | h | ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, _, _, _, h, hna⟩)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp [olmRatchetRootKey]) h
      · exact DHEquiv.not_of_tag_ne (by simp [olmChainKeyOf]) h
      · exact DHEquiv.not_of_tag_ne (by simp [olmMsgKeyOf]) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · obtain ⟨hk, hm, ha⟩ := DHEquiv.aeadEnc_inj h
        exact hna ⟨hk.symm, hm.symm, ha.symm⟩
    · exact hAtomSafe _ hne.2.2.2.1 hne.2.2.2.2.1 hsecDisj.1.symm
    · exact hAtomSafe _ hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hsecDisj.2.1.symm
    · exact hAtomSafe _ hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.1 hsecDisj.2.2.1.symm
    · exact hAtomSafe _ hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsecDisj.2.2.2.1.symm
    · exact hAtomSafe _ hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hsecDisj.2.2.2.2.symm
  refine ⟨?_, ?_, ?_⟩
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hMsg1Prot))))))
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (.refl _))))))))
  · intro ct pt hct hacc
    have hauth := S.aeadAccepts_authorized
      (Authorized := fun m a =>
        DHEquiv (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv)
          (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv) ∧
        DHEquiv m pt1 ∧ DHEquiv a olmAd1)
      hK
      (fun m a hna =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv, m, a,
            hMsg1Prot, .refl _, hna⟩)))))))
      hct hacc
    exact hauth.2.1

/-- **Olm Post-Compromise Security & Self-Healing** (`main.tex:400,416,439`): even when BOTH
long-term identity private keys (`aliceId`, `bobId`), both initial pre-keys (`aliceEk`,
`bobPrekey`), and the initial plaintext (`msg0`) have all been leaked to the attacker, once Alice
and Bob advance the Double Ratchet with fresh DH ratchet keys `(aliceRatchet, bobRatchet)`,
all future Olm keys (`mk₁`) and messages (`msg1`) are confidential and authenticated. -/
theorem olm_post_compromise_security {Atom : Type u} {g s : Bool}
    (exec : OlmHandshakeExec Atom g s) :
    let K_pcs := exec.knowledge1 ∪
      {.atom exec.keys.aliceId, .atom exec.keys.bobId,
       .atom exec.keys.aliceEk, .atom exec.keys.bobPrekey,
       .atom exec.keys.msg0}
    ¬ Derives K_pcs (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv) ∧
    ¬ Derives K_pcs (.atom exec.keys.msg1) ∧
    ∀ (ct pt : Term Atom),
      Derives K_pcs ct →
      AeadAccepts (exec.keys.aliceMsgKey1 exec.bobIdRecv exec.bobPrekeyRecv) olmAd1 ct pt →
      DHEquiv pt (.atom exec.keys.msg1) := by
  have hne := olm_ne_of_nodup exec.keys
  refine olm_healed_channel_protects_payload exec (.atom exec.keys.msg0) (.atom exec.keys.msg1)
    exec.keys.msg1 (exec.attacker_disjoint exec.keys.msg1 (by simp))
    ⟨hne.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
     hne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
     hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩ ?_
  exact .atom hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **Olm self-healing after the first ratchet advancement** (`main.tex:439`): even after the
unsigned-prekey compromise in Section 4.2.4, a fresh Double Ratchet DH advancement restores
confidentiality of subsequent messages (`msg1`). -/
theorem olm_heals_after_ratchet_advancement {Atom : Type u}
    (exec : OlmHandshakeExec Atom true false) :
    ¬ Derives (exec.knowledge1 ∪ {.atom exec.keys.bobId, .atom exec.keys.msg0})
      (.atom exec.keys.msg1) := by
  have hpcs := (olm_post_compromise_security exec).2.1
  intro hd
  exact hpcs (hd.mono (fun _ ht => by
    rcases ht with ht | (rfl | rfl)
    · exact Or.inl ht
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-! ## Section 4.2.2 & 4.2.4: Mechanized Attacks on Olm -/

/-- **Section 4.2.2 Unknown Key-Share Attack in Olm** (`main.tex:427-430`): without out-of-band
identity verification (`guardedIds = false`), whether pre-keys are signed or unsigned, an active
attacker Mallory with fresh keys `(mId, mPk)` substitutes Bob's identity key and pre-key with her
own (signed by `mId` when `signedPrekey = true`), causing Alice to accept and enabling Mallory to
derive the Olm master key, initial message key, and plaintext `msg0`. -/
theorem olm_unknown_key_share_attack {Atom : Type u} (signedPrekey : Bool)
    (k : OlmKeys Atom) (mId mPk : Atom) (hdisj : k.DisjointFrom {mId, mPk}) :
    ∃ exec : OlmHandshakeExec Atom false signedPrekey,
      exec.keys = k ∧
      exec.attackerAtoms = {mId, mPk} ∧
      Derives exec.knowledge0 (k.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) ∧
      Derives exec.knowledge0 (k.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) ∧
      Derives exec.knowledge0 (.atom k.msg0) := by
  have hmId : Derives (k.prekeyBundleKnowledge {mId, mPk} signedPrekey) (.atom mId) :=
    .mem (Or.inl ⟨mId, Or.inl rfl, rfl⟩)
  have hmPk : Derives (k.prekeyBundleKnowledge {mId, mPk} signedPrekey) (.atom mPk) :=
    .mem (Or.inl ⟨mPk, Or.inr rfl, rfl⟩)
  let exec : OlmHandshakeExec Atom false signedPrekey := {
    keys := k
    attackerAtoms := {mId, mPk}
    attacker_disjoint := hdisj
    bobIdRecv := Term.pubKey (.atom mId)
    bobPrekeyRecv := Term.pubKey (.atom mPk)
    bobSigRecv := .sign (.atom mId) (Term.pubKey (.atom mPk))
    guarded_bobId := fun h => absurd h (by decide)
    bobIdRecv_derivable := Derives.pubKey hmId
    bobPrekeyRecv_derivable := Derives.pubKey hmPk
    bobSigRecv_derivable := .sign hmId (Derives.pubKey hmPk)
    signed_prekey_verif := fun _ => signVerif_self _ _
  }
  have hsub : k.prekeyBundleKnowledge {mId, mPk} signedPrekey ⊆ exec.knowledge0 :=
    fun _ ht => Or.inl ht
  have hmId' : Derives exec.knowledge0 (.atom mId) := hmId.mono hsub
  have hmPk' : Derives exec.knowledge0 (.atom mPk) := hmPk.mono hsub
  have hA : Derives exec.knowledge0 k.aliceIdPub := .mem (Or.inr (Or.inl rfl))
  have hEA : Derives exec.knowledge0 k.aliceEkPub := .mem (Or.inr (Or.inr (Or.inl rfl)))
  have hc0 : Derives exec.knowledge0
      (k.aliceCipher0 (Term.pubKey (.atom mId)) (Term.pubKey (.atom mPk)) (.atom k.msg0)) :=
    .mem (Or.inr (Or.inr (Or.inr rfl)))
  have hk1 : Derives exec.knowledge0 ((Term.pubKey (.atom mPk)).dhExp (.atom k.aliceId)) :=
    Derives.dhShared_of_right hA hmPk'
  have hk2 : Derives exec.knowledge0 ((Term.pubKey (.atom mId)).dhExp (.atom k.aliceEk)) :=
    Derives.dhShared_of_right hEA hmId'
  have hk3 : Derives exec.knowledge0 ((Term.pubKey (.atom mPk)).dhExp (.atom k.aliceEk)) :=
    Derives.dhShared_of_right hEA hmPk'
  have hMaster : Derives exec.knowledge0 (k.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) :=
    .hkdf (.pubConst _) (Derives.pair3 hk1 hk2 hk3) (.pubConst _)
  have hMsgKey : Derives exec.knowledge0 (k.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) :=
    .hkdf (.hkdf (.hkdf (.pubConst _) hMaster (.pubConst _)) (.pubConst _) (.pubConst _))
      (.pubConst _) (.pubConst _)
  exact ⟨exec, rfl, rfl, hMaster, hMsgKey, .aeadDec hc0 hMsgKey⟩

/-- **Section 4.2.4 Attack: Olm Identity Key Compromise Without Pre-Key Signing**
(`main.tex:437-439`): even with out-of-band guarded identity keys (`guardedIds = true`), if Olm
pre-keys are unsigned (`signedPrekey = false`), an active attacker Mallory replaces Bob's pre-key
with `G ^ mPk`, captures Alice's handshake message `c₀`, and once Bob's private identity key
`bobId` is leaked, derives all three Olm 3DH terms, the Olm master key, message key, and initial
plaintext `msg0`. -/
theorem olm_unsigned_prekey_compromise_attack {Atom : Type u}
    (k : OlmKeys Atom) (mPk : Atom) (hdisj : k.DisjointFrom {mPk}) :
    ∃ exec : OlmHandshakeExec Atom true false,
      exec.keys = k ∧
      exec.attackerAtoms = {mPk} ∧
      Derives (exec.knowledge0 ∪ {.atom k.bobId})
        (k.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) ∧
      Derives (exec.knowledge0 ∪ {.atom k.bobId})
        (k.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) ∧
      Derives (exec.knowledge0 ∪ {.atom k.bobId}) (.atom k.msg0) := by
  have hmPk : Derives (k.prekeyBundleKnowledge {mPk} false) (.atom mPk) :=
    .mem (Or.inl ⟨mPk, rfl, rfl⟩)
  let exec : OlmHandshakeExec Atom true false := {
    keys := k
    attackerAtoms := {mPk}
    attacker_disjoint := hdisj
    bobIdRecv := k.bobIdPub
    bobPrekeyRecv := Term.pubKey (.atom mPk)
    bobSigRecv := .pubConst 0
    guarded_bobId := fun _ => rfl
    bobIdRecv_derivable := .mem (Or.inr (Or.inl rfl))
    bobPrekeyRecv_derivable := Derives.pubKey hmPk
    bobSigRecv_derivable := .pubConst 0
    signed_prekey_verif := fun h => absurd h (by decide)
  }
  let K := exec.knowledge0 ∪ {.atom k.bobId}
  have hmPk' : Derives K (.atom mPk) := hmPk.mono (fun _ ht => Or.inl (Or.inl ht))
  have hb : Derives K (.atom k.bobId) := .mem (Or.inr rfl)
  have hA : Derives K k.aliceIdPub := .mem (Or.inl (Or.inr (Or.inl rfl)))
  have hEA : Derives K k.aliceEkPub := .mem (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hc0 : Derives K (k.aliceCipher0 k.bobIdPub (Term.pubKey (.atom mPk)) (.atom k.msg0)) :=
    .mem (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have hk1 : Derives K ((Term.pubKey (.atom mPk)).dhExp (.atom k.aliceId)) :=
    Derives.dhShared_of_right hA hmPk'
  have hk2 : Derives K (k.bobIdPub.dhExp (.atom k.aliceEk)) :=
    Derives.dhShared_of_right hEA hb
  have hk3 : Derives K ((Term.pubKey (.atom mPk)).dhExp (.atom k.aliceEk)) :=
    Derives.dhShared_of_right hEA hmPk'
  have hMaster : Derives K (k.aliceMaster exec.bobIdRecv exec.bobPrekeyRecv) :=
    .hkdf (.pubConst _) (Derives.pair3 hk1 hk2 hk3) (.pubConst _)
  have hMsgKey : Derives K (k.aliceMsgKey0 exec.bobIdRecv exec.bobPrekeyRecv) :=
    .hkdf (.hkdf (.hkdf (.pubConst _) hMaster (.pubConst _)) (.pubConst _) (.pubConst _))
      (.pubConst _) (.pubConst _)
  exact ⟨exec, rfl, rfl, hMaster, hMsgKey, .aeadDec hc0 hMsgKey⟩

/-- **Section 4.2.4 Attack under the prose 3DH formula** (`main.tex:439`): verifies that the exact
same unsigned-prekey injection plus `bobId` compromise also decrypts Alice's initial ciphertext
under the prose 3DH triple `(A^b, A^m, E_A^b)` explicitly enumerated in `main.tex:439`. -/
theorem olm_unsigned_prekey_compromise_attack_prose_3dh {Atom : Type u}
    (k : OlmKeys Atom) (mPk : Atom) :
    let K : Set (Term Atom) :=
      {.atom mPk, k.bobIdPub, k.bobPrekeyPub, k.aliceIdPub, k.aliceEkPub,
       k.aliceCipher0Prose3DH k.bobIdPub (Term.pubKey (.atom mPk)) (.atom k.msg0),
       .atom k.bobId}
    Derives K (k.aliceMasterProse3DH k.bobIdPub (Term.pubKey (.atom mPk))) ∧
    Derives K (.atom k.msg0) := by
  intro K
  have hmPk : Derives K (.atom mPk) := .mem (Or.inl rfl)
  have hb : Derives K (.atom k.bobId) :=
    .mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hA : Derives K k.aliceIdPub := .mem (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hEA : Derives K k.aliceEkPub := .mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hc0 : Derives K
      (k.aliceCipher0Prose3DH k.bobIdPub (Term.pubKey (.atom mPk)) (.atom k.msg0)) :=
    .mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hk1 : Derives K (k.bobIdPub.dhExp (.atom k.aliceId)) := Derives.dhShared_of_right hA hb
  have hk2 : Derives K ((Term.pubKey (.atom mPk)).dhExp (.atom k.aliceId)) :=
    Derives.dhShared_of_right hA hmPk
  have hk3 : Derives K (k.bobIdPub.dhExp (.atom k.aliceEk)) := Derives.dhShared_of_right hEA hb
  have hMaster : Derives K (k.aliceMasterProse3DH k.bobIdPub (Term.pubKey (.atom mPk))) :=
    .hkdf (.pubConst _) (Derives.pair3 hk1 hk2 hk3) (.pubConst _)
  have hMsgKey : Derives K (k.aliceMsgKey0Prose3DH k.bobIdPub (Term.pubKey (.atom mPk))) :=
    .hkdf (.hkdf (.hkdf (.pubConst _) hMaster (.pubConst _)) (.pubConst _) (.pubConst _))
      (.pubConst _) (.pubConst _)
  exact ⟨hMaster, .aeadDec hc0 hMsgKey⟩

/-! ## Non-Vacuity Witness -/

/-- Concrete intended-domain witness inhabiting `OlmKeys` and `OlmHandshakeExec` over `ℕ` and
verifying forward secrecy and post-compromise security simultaneously on a non-degenerate model. -/
theorem olm_nonvacuity_witness :
    ∃ exec : OlmHandshakeExec ℕ true true,
      ¬ Derives exec.knowledge0 (.atom exec.keys.msg0) ∧
      ¬ Derives (exec.knowledge0 ∪ {.atom exec.keys.bobId}) (.atom exec.keys.msg0) := by
  let k : OlmKeys ℕ := {
    aliceId := 0, aliceEk := 1, bobId := 2, bobPrekey := 3,
    aliceRatchet := 4, bobRatchet := 5, msg0 := 6, msg1 := 7, nodup := by decide
  }
  have hdisj : k.DisjointFrom {8} := by
    intro a ha hmem; simp only [Set.mem_singleton_iff] at hmem; subst hmem; simp [k] at ha
  let exec : OlmHandshakeExec ℕ true true := {
    keys := k, attackerAtoms := {8}, attacker_disjoint := hdisj,
    bobIdRecv := k.bobIdPub, bobPrekeyRecv := k.bobPrekeyPub, bobSigRecv := k.bobPrekeySig,
    guarded_bobId := fun _ => rfl,
    bobIdRecv_derivable := .mem (Or.inr (Or.inl rfl)),
    bobPrekeyRecv_derivable := .mem (Or.inr (Or.inr (Or.inl rfl))),
    bobSigRecv_derivable := .mem (Or.inr (Or.inr (Or.inr rfl))),
    signed_prekey_verif := fun _ => signVerif_self _ _
  }
  exact ⟨exec, (olm_message_confidentiality_and_authentication exec).1,
    olm_signed_prekey_preserves_pcs exec⟩

end Papers.arxiv_2408_12743
