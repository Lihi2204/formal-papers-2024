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
public import Papers.arxiv_2408_12743.MegolmRatchet

/-!
# Symbolic Model and Analysis of Megolm and Olm+Megolm Composition

This module formalizes the Matrix Megolm group encryption protocol and its composition with Olm as
its peer-to-peer session distribution channel, covering Sections 2.2, 3.4, 4.1, 4.2.1, 4.2.3,
4.2.6, 4.3.1, and 4.4 of `arXiv:2408.12743` (`main.tex:267-286,402-476`).

In Matrix, a sender initializes a Megolm session consisting of an Ed25519 signing key pair and a
four-component Megolm ratchet `R_0 = (r0, r1, r2, r3)`, encrypts the session bundle
`(G ^ senderSk, R_0)` over an Olm pairwise channel to each group peer, and then sends each group
message `i` encrypted under `K_i = HASH(R_i)` with a sender signature `SIGN(senderSk, c_i)`.

## Main definitions

- `MegolmSession`: Honest sender signing key, four initial Megolm ratchet seeds, and indexed group
  plaintext stream, together with `sessionBundle`, `stateAt`, `keyAt`, `cipherAt`, `sigAt`, and
  `megolmTraffic`.
- `OlmMegolmExec`: Active Dolev-Yao execution composing an `OlmHandshakeExec` transmitting
  `megolm.sessionBundle` with the Megolm group message stream.

## Main results

- `matrix_signed_prekeys_unaffected`: When Olm pre-keys are signed (`signedPrekey = true`, as
  mandated by the Matrix protocol), even leaking both Olm identity keys preserves confidentiality
  and authentication of all Megolm keys and messages (`main.tex:476`).
- `megolm_message_confidentiality_and_authentication`: Confidentiality and authentication of all
  Megolm group messages over a signed-prekey Olm channel (`main.tex:402,416`).
- `megolm_forward_secrecy`: Leaking the complete Megolm ratchet state `R_j` at index `j > i`
  (and even the sender signing key) preserves confidentiality of all earlier messages `msgs i`
  across the full Megolm transcript (`main.tex:404,416`).
- `megolm_session_compromise_attack`: Compromising a Megolm session at index `k` allows deriving
  all encryption keys and plaintexts for indices `j ≥ k` (`main.tex:423-425`).
- `megolm_unknown_key_share_attack`: Propagation of the Olm unknown key-share attack through
  Megolm compromises all group messages (`main.tex:432-435`).
- `megolm_sender_key_injection_attack`: Compromising the sender signing key with stored prior
  ratchet material enables forging authenticated messages for past indices (`main.tex:445-447`).
- `olm_id_compromise_without_signing_breaks_megolm`: Without pre-key signing in Olm, compromising
  Bob's identity key allows an active attacker to decrypt the Megolm session bundle and read all
  past recorded and future Megolm messages (`main.tex:455-460`).
- `megolm_only_first_epoch_compromised`, `megolm_multi_peer_shared_id_impact`, and
  `megolm_new_joiner_vs_existing_peer`: Multi-epoch self-healing and multi-peer shared-identity
  impact theorems (`main.tex:464-476`).
-/

public section

namespace Papers.arxiv_2408_12743

universe u v

/-! ## Megolm Session Primitives and Composition with Olm -/

/-- Index-tagged associated data for Megolm message `i`. -/
@[expose] def megolmAd {Atom : Type u} (i : ℕ) : Term Atom := .pubConst (300 + i)

/-- Honest cryptographic material for a Megolm group session (`main.tex:267-284,435,447,459`):
an Ed25519 sender signing key, four initial Megolm ratchet seeds, and an indexed stream of
distinct group plaintext messages. -/
@[ext]
structure MegolmSession (Atom : Type u) where
  /-- Sender's Ed25519 signing private key for authenticating Megolm messages. -/
  senderSk : Atom
  /-- Initial ratchet seed `R_{0,0}`. -/
  seed0 : Atom
  /-- Initial ratchet seed `R_{0,1}`. -/
  seed1 : Atom
  /-- Initial ratchet seed `R_{0,2}`. -/
  seed2 : Atom
  /-- Initial ratchet seed `R_{0,3}`. -/
  seed3 : Atom
  /-- Stream of plaintext messages sent under this Megolm session. -/
  msgs : ℕ → Atom
  /-- Signing key and all four initial ratchet seeds are pairwise distinct. -/
  keys_nodup : [senderSk, seed0, seed1, seed2, seed3].Nodup
  /-- Distinct message indices carry distinct plaintext atoms. -/
  msgs_inj : Function.Injective msgs
  /-- Plaintext atoms are disjoint from the signing key and ratchet seeds. -/
  msgs_disjoint_keys : ∀ i, msgs i ∉ [senderSk, seed0, seed1, seed2, seed3]

namespace MegolmSession

variable {Atom : Type u} (sess : MegolmSession Atom)

/-- List of the five session key atoms (signing key and four initial ratchet seeds). -/
@[expose] def keyAtoms : List Atom :=
  [sess.senderSk, sess.seed0, sess.seed1, sess.seed2, sess.seed3]

/-- Disjointness of all Megolm session atoms (keys and every message) from a set `S`. -/
@[expose] def DisjointFromSet (S : Set Atom) : Prop :=
  (∀ a ∈ sess.keyAtoms, a ∉ S) ∧ (∀ i, sess.msgs i ∉ S)

/-- Disjointness of all Megolm session atoms from all eight Olm secret atoms. -/
@[expose] def DisjointFromOlm (k : OlmKeys Atom) : Prop :=
  sess.DisjointFromSet
    {k.aliceId, k.aliceEk, k.bobId, k.bobPrekey, k.aliceRatchet, k.bobRatchet, k.msg0, k.msg1}

/-- Disjointness of all Megolm session atoms from another Megolm session `other`. -/
@[expose] def DisjointFromSession (other : MegolmSession Atom) : Prop :=
  sess.DisjointFromSet {a | a ∈ other.keyAtoms ∨ ∃ j, a = other.msgs j}

/-- Sender's public Ed25519 verification key `G ^ senderSk`. -/
@[expose] def senderPk : Term Atom := .pubKey (.atom sess.senderSk)

/-- Initial four-component Megolm ratchet state `R_0`. -/
@[expose] def initState : MegolmRatchetState (Term Atom) :=
  ⟨.atom sess.seed0, .atom sess.seed1, .atom sess.seed2, .atom sess.seed3⟩

/-- Megolm ratchet state `R_i` at message index `i`. -/
@[expose] def stateAt (i : ℕ) : MegolmRatchetState (Term Atom) :=
  megolmRatchet megolmTermHashes sess.initState i

/-- Megolm symmetric encryption key `K_i = HASH(R_i)` at message index `i`. -/
@[expose] def keyAt (i : ℕ) : Term Atom := megolmKeyOfState (sess.stateAt i)

@[simp] theorem tag_keyAt (i : ℕ) : (sess.keyAt i).tag = .hash := Term.tag_hash _

/-- Megolm session distribution payload `(G ^ senderSk, R_0)` transmitted over Olm. -/
@[expose] def sessionBundle : Term Atom := .pair sess.senderPk sess.initState.toTerm

/-- Megolm AEAD ciphertext for message index `i`. -/
@[expose] def cipherAt (i : ℕ) : Term Atom :=
  .aeadEnc (sess.keyAt i) (.atom (sess.msgs i)) (megolmAd i)

/-- Megolm sender signature `SIGN(senderSk, cipherAt i)` for message index `i`. -/
@[expose] def sigAt (i : ℕ) : Term Atom :=
  .sign (.atom sess.senderSk) (sess.cipherAt i)

/-- Complete set of Megolm ciphertexts and signatures observable on the group channel. -/
@[expose] def megolmTraffic : Set (Term Atom) :=
  {t | ∃ i : ℕ, t = sess.cipherAt i ∨ t = sess.sigAt i}

end MegolmSession

/-- Active Dolev-Yao execution composing an Olm handshake (which encrypts `megolm.sessionBundle`
as Alice's initial Olm payload) with the resulting Megolm group message stream. -/
structure OlmMegolmExec (Atom : Type u) (guardedIds signedPrekey : Bool) where
  /-- Underlying pairwise Olm handshake execution. -/
  olm : OlmHandshakeExec Atom guardedIds signedPrekey
  /-- Megolm group session distributed over the Olm channel. -/
  megolm : MegolmSession Atom
  /-- All Megolm secrets are disjoint from the attacker's initial atoms. -/
  megolm_disjoint_attacker : megolm.DisjointFromSet olm.attackerAtoms
  /-- All Megolm secrets are disjoint from the Olm session secrets. -/
  megolm_disjoint_olm : megolm.DisjointFromOlm olm.keys

namespace OlmMegolmExec

variable {Atom : Type u} {g s : Bool} (exec : OlmMegolmExec Atom g s)

/-- Full intruder knowledge from the Olm session setup (transmitting `megolm.sessionBundle`)
together with all transmitted Megolm ciphertexts and signatures. -/
@[expose] def knowledge : Set (Term Atom) :=
  exec.olm.keys.handshakeKnowledge exec.olm.attackerAtoms s
    exec.olm.bobIdRecv exec.olm.bobPrekeyRecv exec.megolm.sessionBundle ∪
  exec.megolm.megolmTraffic

end OlmMegolmExec

/-! ## Shared Structural Lemmas for Megolm Ratchet Terms -/

/-- Terms built exclusively from a Megolm session's four initial seeds via `megolmHashTerm`. -/
private inductive IsMegolmNode {Atom : Type u} (sess : MegolmSession Atom) : Term Atom → Prop where
  | seed0 : IsMegolmNode sess (.atom sess.seed0)
  | seed1 : IsMegolmNode sess (.atom sess.seed1)
  | seed2 : IsMegolmNode sess (.atom sess.seed2)
  | seed3 : IsMegolmNode sess (.atom sess.seed3)
  | hash (c : Fin 4) {x : Term Atom} :
      IsMegolmNode sess x → IsMegolmNode sess (megolmHashTerm c x)

private theorem IsMegolmNode.tag_eq {Atom : Type u} {sess : MegolmSession Atom} {u : Term Atom}
    (h : IsMegolmNode sess u) : u.tag = .atom ∨ u.tag = .hash := by
  cases h <;> simp

private theorem IsMegolmNode.seed_mem {Atom : Type u} {sess : MegolmSession Atom} {a : Atom}
    (h : IsMegolmNode sess (.atom a)) :
    a ∈ [sess.seed0, sess.seed1, sess.seed2, sess.seed3] := by
  cases h <;> simp

private theorem IsMegolmNode.tag_ne_pubConst {Atom : Type u} {sess : MegolmSession Atom}
    {u : Term Atom} (h : IsMegolmNode sess u) : u.tag ≠ .pubConst := by
  cases h <;> simp

private theorem megolmSession_stateAt_isNode {Atom : Type u} (sess : MegolmSession Atom) (n : ℕ) :
    IsMegolmNode sess (sess.stateAt n).r0 ∧ IsMegolmNode sess (sess.stateAt n).r1 ∧
    IsMegolmNode sess (sess.stateAt n).r2 ∧ IsMegolmNode sess (sess.stateAt n).r3 :=
  megolmRatchet_step_prop megolmTermHashes (IsMegolmNode sess)
    (fun _ => .hash 0) (fun _ => .hash 1) (fun _ => .hash 2) (fun _ => .hash 3)
    ⟨.seed0, .seed1, .seed2, .seed3⟩ n

private theorem IsMegolmNode.not_dhEquiv_of_disjoint {Atom : Type u}
    {sess0 sess1 : MegolmSession Atom} (hdisj : sess1.DisjointFromSession sess0)
    {u v : Term Atom} (hu : IsMegolmNode sess0 u) (hv : IsMegolmNode sess1 v) :
    ¬ DHEquiv u v := by
  induction hu generalizing v with
  | seed0 =>
    intro heq
    cases hv with
    | seed0 =>
      exact hdisj.1 sess1.seed0 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed1 =>
      exact hdisj.1 sess1.seed1 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed2 =>
      exact hdisj.1 sess1.seed2 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed3 =>
      exact hdisj.1 sess1.seed3 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | hash _ _ => exact DHEquiv.not_of_tag_ne (by simp) heq
  | seed1 =>
    intro heq
    cases hv with
    | seed0 =>
      exact hdisj.1 sess1.seed0 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed1 =>
      exact hdisj.1 sess1.seed1 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed2 =>
      exact hdisj.1 sess1.seed2 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed3 =>
      exact hdisj.1 sess1.seed3 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | hash _ _ => exact DHEquiv.not_of_tag_ne (by simp) heq
  | seed2 =>
    intro heq
    cases hv with
    | seed0 =>
      exact hdisj.1 sess1.seed0 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed1 =>
      exact hdisj.1 sess1.seed1 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed2 =>
      exact hdisj.1 sess1.seed2 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed3 =>
      exact hdisj.1 sess1.seed3 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | hash _ _ => exact DHEquiv.not_of_tag_ne (by simp) heq
  | seed3 =>
    intro heq
    cases hv with
    | seed0 =>
      exact hdisj.1 sess1.seed0 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed1 =>
      exact hdisj.1 sess1.seed1 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed2 =>
      exact hdisj.1 sess1.seed2 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | seed3 =>
      exact hdisj.1 sess1.seed3 (by simp [MegolmSession.keyAtoms])
        (Or.inl (DHEquiv.atom_inj heq ▸ by simp [MegolmSession.keyAtoms]))
    | hash _ _ => exact DHEquiv.not_of_tag_ne (by simp) heq
  | hash _ _ ih =>
    intro heq
    cases hv with
    | seed0 | seed1 | seed2 | seed3 =>
      exact DHEquiv.not_of_tag_ne (by simp) heq
    | hash _ hvx =>
      exact ih hvx (DHEquiv.pair_inj (DHEquiv.hash_inj heq)).2

/-- Generic Olm+Megolm forbidden predicate parameterized by `healed : Bool`:
- `healed = false`: protects the initial Olm 3DH channel via `(secA, secB)`,
- `healed = true`: protects the post-ratchet Olm channel via `(secA, secB)`,
together with all Megolm ratchet nodes, keys, plaintexts, sender signing key, forged signatures,
and forged AEAD ciphertexts of `sess`. -/
private def IsOlmProtLayer {Atom : Type u} (healed : Bool) (secA secB : Atom) :
    Term Atom → Prop :=
  fun t =>
    DHEquiv t (.atom secA) ∨
    DHEquiv t (.atom secB) ∨
    HasDHExps secA secB t ∨
    (if healed then
      -- Healed Double Ratchet chain: rk1 -> ck1 -> mk1
      (∃ rk dh, DHEquiv t (olmRatchetRootKey rk dh) ∧ HasDHExps secA secB dh) ∨
      (∃ rk, (∃ rk0 dh, DHEquiv rk (olmRatchetRootKey rk0 dh) ∧ HasDHExps secA secB dh) ∧
        DHEquiv t (olmChainKeyOf rk)) ∨
      (∃ ck, (∃ rk, (∃ rk0 dh, DHEquiv rk (olmRatchetRootKey rk0 dh) ∧ HasDHExps secA secB dh) ∧
        DHEquiv ck (olmChainKeyOf rk)) ∧ DHEquiv t (olmMsgKeyOf ck))
    else
      -- Initial 3DH chain: master -> rk0 -> ck0 -> mk0
      (∃ k1 k2 k3, DHEquiv t (olmMasterOf k1 k2 k3) ∧ HasDHExps secA secB k3) ∨
      (∃ m, (∃ k1 k2 k3, DHEquiv m (olmMasterOf k1 k2 k3) ∧ HasDHExps secA secB k3) ∧
        DHEquiv t (olmRootKey0 m)) ∨
      (∃ rk, (∃ m, (∃ k1 k2 k3, DHEquiv m (olmMasterOf k1 k2 k3) ∧ HasDHExps secA secB k3) ∧
        DHEquiv rk (olmRootKey0 m)) ∧ DHEquiv t (olmChainKeyOf rk)) ∨
      (∃ ck, (∃ rk, (∃ m, (∃ k1 k2 k3, DHEquiv m (olmMasterOf k1 k2 k3) ∧
        HasDHExps secA secB k3) ∧ DHEquiv rk (olmRootKey0 m)) ∧
        DHEquiv ck (olmChainKeyOf rk)) ∧ DHEquiv t (olmMsgKeyOf ck)))

private def IsMegolmProtLayer {Atom : Type u} (sess : MegolmSession Atom) (t : Term Atom) : Prop :=
  (∃ u, DHEquiv t u ∧ IsMegolmNode sess u) ∨
  (∃ i, DHEquiv t (sess.keyAt i)) ∨
  (∃ i, DHEquiv t (.atom (sess.msgs i))) ∨
  DHEquiv t (.atom sess.senderSk) ∨
  (∃ m, DHEquiv t (.sign (.atom sess.senderSk) m) ∧ ¬ ∃ i, DHEquiv m (sess.cipherAt i)) ∨
  (∃ i m, DHEquiv t (.aeadEnc (sess.keyAt i) m (megolmAd i)) ∧
    ¬ DHEquiv m (.atom (sess.msgs i)))

private def olmMegolmForbid {Atom : Type u} (healed : Bool) (secA secB : Atom)
    (sess : MegolmSession Atom) (t : Term Atom) : Prop :=
  IsOlmProtLayer healed secA secB t ∨ IsMegolmProtLayer sess t

private theorem olmProtLayer_tag {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {t : Term Atom} (h : IsOlmProtLayer healed secA secB t) :
    t.tag = .atom ∨ t.tag = .dhExp ∨ t.tag = .hkdf := by
  rcases h with h | h | h | h
  · exact Or.inl (h.tag_eq.trans (Term.tag_atom _))
  · exact Or.inl (h.tag_eq.trans (Term.tag_atom _))
  · exact Or.inr (Or.inl (Classical.byContradiction
      (fun hne => HasDHExps.not_of_tag_ne_dhExp hne h)))
  · cases healed
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        exact Or.inr (Or.inr (h.tag_eq.trans (Term.tag_hkdf _ _ _)))
    · rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        exact Or.inr (Or.inr (h.tag_eq.trans (Term.tag_hkdf _ _ _)))

private theorem megolmProtLayer_tag {Atom : Type u} {sess : MegolmSession Atom}
    {t : Term Atom} (h : IsMegolmProtLayer sess t) :
    t.tag = .atom ∨ t.tag = .hash ∨ t.tag = .sign ∨ t.tag = .aeadEnc := by
  rcases h with ⟨u, heq, hu⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩
  · rcases hu.tag_eq with ht | ht
    · exact Or.inl (heq.tag_eq.trans ht)
    · exact Or.inr (Or.inl (heq.tag_eq.trans ht))
  · exact Or.inr (Or.inl (heq.tag_eq.trans (Term.tag_hash _)))
  · exact Or.inl (heq.tag_eq.trans (Term.tag_atom _))
  · exact Or.inl (heq.tag_eq.trans (Term.tag_atom _))
  · exact Or.inr (Or.inr (Or.inl (heq.tag_eq.trans (Term.tag_sign _ _))))
  · exact Or.inr (Or.inr (Or.inr (heq.tag_eq.trans (Term.tag_aeadEnc _ _ _))))

private theorem olmMegolmForbid_equiv {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} {t₁ t₂ : Term Atom} (heq : DHEquiv t₁ t₂)
    (h : olmMegolmForbid healed secA secB sess t₁) :
    olmMegolmForbid healed secA secB sess t₂ := by
  rcases h with (h | h | h | h) |
    (⟨u, h, hu⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | ⟨m, h, hna⟩ | ⟨i, m, h, hna⟩)
  · exact Or.inl (Or.inl (heq.symm.trans h))
  · exact Or.inl (Or.inr (Or.inl (heq.symm.trans h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (h.of_equiv heq))))
  · refine Or.inl (Or.inr (Or.inr (Or.inr ?_)))
    cases healed
    · rcases h with ⟨k1, k2, k3, h, hp⟩ | ⟨m, hm, h⟩ | ⟨rk, hrk, h⟩ | ⟨ck, hck, h⟩
      · exact Or.inl ⟨k1, k2, k3, heq.symm.trans h, hp⟩
      · exact Or.inr (Or.inl ⟨m, hm, heq.symm.trans h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rk, hrk, heq.symm.trans h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ck, hck, heq.symm.trans h⟩))
    · rcases h with ⟨rk, dh, h, hp⟩ | ⟨rk, hrk, h⟩ | ⟨ck, hck, h⟩
      · exact Or.inl ⟨rk, dh, heq.symm.trans h, hp⟩
      · exact Or.inr (Or.inl ⟨rk, hrk, heq.symm.trans h⟩)
      · exact Or.inr (Or.inr ⟨ck, hck, heq.symm.trans h⟩)
  · exact Or.inr (Or.inl ⟨u, heq.symm.trans h, hu⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, heq.symm.trans h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, heq.symm.trans h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq.symm.trans h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, heq.symm.trans h, hna⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, m, heq.symm.trans h, hna⟩)))))

private theorem olmMegolmForbid_not_of_tag {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} {t : Term Atom}
    (hno : t.tag ≠ .atom ∧ t.tag ≠ .dhExp ∧ t.tag ≠ .hkdf ∧ t.tag ≠ .hash ∧
      t.tag ≠ .sign ∧ t.tag ≠ .aeadEnc) :
    ¬ olmMegolmForbid healed secA secB sess t := by
  rintro (h | h)
  · rcases olmProtLayer_tag h with ht | ht | ht
    · exact hno.1 ht
    · exact hno.2.1 ht
    · exact hno.2.2.1 ht
  · rcases megolmProtLayer_tag h with ht | ht | ht | ht
    · exact hno.1 ht
    · exact hno.2.2.2.1 ht
    · exact hno.2.2.2.2.1 ht
    · exact hno.2.2.2.2.2 ht

private def olmMegolmSpec {Atom : Type u} (healed : Bool) (secA secB : Atom)
    (sess : MegolmSession Atom) : ForbiddenSpec Atom where
  forbid := olmMegolmForbid healed secA secB sess
  equiv_closed := olmMegolmForbid_equiv
  not_pubConst _ := olmMegolmForbid_not_of_tag (by simp)
  not_gen := olmMegolmForbid_not_of_tag (by simp)
  not_pair _ _ := olmMegolmForbid_not_of_tag (by simp)
  dhExp_closed {b e} h := by
    rcases h with (h | h | h | h) | h
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · classical
      by_cases ha : DHEquiv e (.atom secA)
      · exact Or.inr (Safe.not_of_forbid (Or.inl (Or.inl ha)))
      · by_cases hb : DHEquiv e (.atom secB)
        · exact Or.inr (Safe.not_of_forbid (Or.inl (Or.inr (Or.inl hb))))
        · exact Or.inl (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inl (h.dhExp_inv ha hb))))))
    · cases healed
      · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          exact absurd h (DHEquiv.not_of_tag_ne (by simp))
      · rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
          exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · rcases megolmProtLayer_tag h with ht | ht | ht | ht <;> simp at ht
  hash_closed {x} h := by
    rcases h with h | (⟨u, heq, hu⟩ | ⟨i, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩)
    · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
    · cases hu with
      | seed0 | seed1 | seed2 | seed3 =>
        exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      | hash c hy =>
        have harg := DHEquiv.hash_inj heq
        have huns : ¬ Safe (olmMegolmForbid healed secA secB sess)
            (.pair (.pubConst (200 + c.val)) _) :=
          Safe.not_pair_right (Safe.not_of_forbid (Or.inr (Or.inl ⟨_, .refl _, hy⟩)))
        exact Safe.not_of_equiv olmMegolmForbid_equiv harg.symm huns
    · have harg := DHEquiv.hash_inj heq
      have hr0 := (megolmSession_stateAt_isNode sess i).1
      have huns : ¬ Safe (olmMegolmForbid healed secA secB sess) (sess.stateAt i).toTerm :=
        Safe.not_pair_left (Safe.not_of_forbid (Or.inr (Or.inl ⟨_, .refl _, hr0⟩)))
      exact Safe.not_of_equiv olmMegolmForbid_equiv harg.symm huns
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
  hkdf_closed {salt ikm info} h := by
    rcases h with (h | h | h | h) | h
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd h (HasDHExps.not_of_tag_ne_dhExp (by simp))
    · cases healed
      · rcases h with ⟨k1, k2, k3, heq, hk3⟩ | ⟨m, hm, heq⟩ | ⟨rk, hrk, heq⟩ | ⟨ck, hck, heq⟩
        · have hikm := (DHEquiv.hkdf_inj heq).2.1
          have huns : ¬ Safe (olmMegolmForbid false secA secB sess) (.pair3 k1 k2 k3) :=
            Safe.not_pair_right (Safe.not_pair_right
              (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inl hk3))))))
          exact Or.inr (Or.inl (Safe.not_of_equiv olmMegolmForbid_equiv hikm.symm huns))
        · have hikm := (DHEquiv.hkdf_inj heq).2.1
          exact Or.inr (Or.inl (Safe.not_of_equiv olmMegolmForbid_equiv hikm.symm
            (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hm))))))))
        · have hsalt := (DHEquiv.hkdf_inj heq).1
          exact Or.inl (Safe.not_of_equiv olmMegolmForbid_equiv hsalt.symm
            (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrk))))))))
        · have hsalt := (DHEquiv.hkdf_inj heq).1
          exact Or.inl (Safe.not_of_equiv olmMegolmForbid_equiv hsalt.symm
            (Safe.not_of_forbid
              (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hck)))))))))
      · rcases h with ⟨rk, dh, heq, hdh⟩ | ⟨rk, hrk, heq⟩ | ⟨ck, hck, heq⟩
        · have hikm := (DHEquiv.hkdf_inj heq).2.1
          exact Or.inr (Or.inl (Safe.not_of_equiv olmMegolmForbid_equiv hikm.symm
            (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inl hdh)))))))
        · have hsalt := (DHEquiv.hkdf_inj heq).1
          exact Or.inl (Safe.not_of_equiv olmMegolmForbid_equiv hsalt.symm
            (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hrk)))))))
        · have hsalt := (DHEquiv.hkdf_inj heq).1
          exact Or.inl (Safe.not_of_equiv olmMegolmForbid_equiv hsalt.symm
            (Safe.not_of_forbid (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hck))))))))
    · rcases megolmProtLayer_tag h with ht | ht | ht | ht <;> simp at ht
  hmac_closed h := absurd h (olmMegolmForbid_not_of_tag (by simp))
  enc_closed h := absurd h (olmMegolmForbid_not_of_tag (by simp))
  aeadEnc_closed {k m a} h := by
    rcases h with h | (⟨u, heq, hu⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ |
      ⟨i, _, heq, _⟩)
    · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
    · rcases hu.tag_eq with ht | ht
      · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd (heq.tag_eq.trans ht) (by simp)
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl ⟨i, (DHEquiv.aeadEnc_inj heq).1⟩))))
  sign_closed {k m} h := by
    rcases h with h | (⟨u, heq, hu⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | heq | ⟨_, heq, _⟩ |
      ⟨_, _, heq, _⟩)
    · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
    · rcases hu.tag_eq with ht | ht
      · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd (heq.tag_eq.trans ht) (by simp)
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    · exact Or.inl (Safe.not_of_forbid
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (DHEquiv.sign_inj heq).1))))))
    · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))

private theorem olmMegolm_atom_safe {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} {a : Atom}
    (hA : a ≠ secA) (hB : a ≠ secB)
    (hkeys : a ∉ sess.keyAtoms) (hmsgs : ∀ i, a ≠ sess.msgs i) :
    Safe (olmMegolmSpec healed secA secB sess).forbid (.atom a) := by
  rw [Safe.atom_eq]
  rintro ((h | h | h | h) | (⟨u, h, hu⟩ | ⟨_, h⟩ | ⟨i, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩))
  · exact hA (DHEquiv.atom_inj h)
  · exact hB (DHEquiv.atom_inj h)
  · exact HasDHExps.not_of_tag_ne_dhExp (by simp) h
  · cases healed
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        exact DHEquiv.not_of_tag_ne (by simp) h
    · rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        exact DHEquiv.not_of_tag_ne (by simp) h
  · cases hu with
    | seed0 => exact hkeys (DHEquiv.atom_inj h ▸ by simp [MegolmSession.keyAtoms])
    | seed1 => exact hkeys (DHEquiv.atom_inj h ▸ by simp [MegolmSession.keyAtoms])
    | seed2 => exact hkeys (DHEquiv.atom_inj h ▸ by simp [MegolmSession.keyAtoms])
    | seed3 => exact hkeys (DHEquiv.atom_inj h ▸ by simp [MegolmSession.keyAtoms])
    | hash _ _ => exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact hmsgs i (DHEquiv.atom_inj h)
  · exact hkeys (DHEquiv.atom_inj h ▸ by simp [MegolmSession.keyAtoms])
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h

private theorem olmMegolm_pubKey_safe {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} (hne : secA ≠ secB) (x : Term Atom) :
    Safe (olmMegolmSpec healed secA secB sess).forbid (.pubKey x) := by
  rw [Safe.dhExp_eq]
  rintro ((h | h | h | h) | h)
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact HasDHExps.not_pubKey hne x h
  · cases healed
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        exact DHEquiv.not_of_tag_ne (by simp) h
    · rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        exact DHEquiv.not_of_tag_ne (by simp) h
  · rcases megolmProtLayer_tag h with ht | ht | ht | ht <;> simp at ht

private theorem olmMegolm_sign_safe {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} {sk : Atom} {m : Term Atom} (hsk : sk ≠ sess.senderSk) :
    Safe (olmMegolmSpec healed secA secB sess).forbid (.sign (.atom sk) m) := by
  rw [Safe.sign_eq]
  rintro (h | (⟨u, h, hu⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩))
  · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
  · rcases hu.tag_eq with ht | ht
    · exact absurd (h.tag_eq.trans ht) (by simp)
    · exact absurd (h.tag_eq.trans ht) (by simp)
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact hsk (DHEquiv.atom_inj (DHEquiv.sign_inj h).1)
  · exact DHEquiv.not_of_tag_ne (by simp) h

private theorem olmMegolm_traffic_safe {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} {t : Term Atom} (ht : t ∈ sess.megolmTraffic) :
    Safe (olmMegolmSpec healed secA secB sess).forbid t := by
  rcases ht with ⟨j, rfl | rfl⟩
  · refine Safe.aeadEnc_of_unsafe_key ?_
      (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl ⟨j, .refl _⟩))))
    rintro (h | (⟨u, h, hu⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨i, m, h, hna⟩))
    · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
    · rcases hu.tag_eq with ht | ht
      · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact absurd (h.tag_eq.trans ht) (by simp)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · obtain ⟨_, hm, ha⟩ := DHEquiv.aeadEnc_inj h
      have hji : j = i := by
        have := DHEquiv.pubConst_inj ha
        omega
      subst hji
      exact hna hm.symm
  · rw [MegolmSession.sigAt, Safe.sign_eq]
    rintro (h | (⟨u, h, hu⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨m, h, hna⟩ | ⟨_, _, h, _⟩))
    · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
    · rcases hu.tag_eq with ht | ht
      · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact absurd (h.tag_eq.trans ht) (by simp)
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact hna ⟨j, (DHEquiv.sign_inj h).2.symm⟩
    · exact DHEquiv.not_of_tag_ne (by simp) h

private theorem olmMegolm_aead_hkdf_not_forbid {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} {salt ikm info pt ad : Term Atom} :
    ¬ olmMegolmForbid healed secA secB sess (.aeadEnc (.hkdf salt ikm info) pt ad) := by
  rintro (h | (⟨u, h, hu⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨i, _, h, _⟩))
  · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
  · rcases hu.tag_eq with ht | ht
    · exact absurd (h.tag_eq.trans ht) (by simp)
    · exact absurd (h.tag_eq.trans ht) (by simp)
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp) h
  · exact DHEquiv.not_of_tag_ne (by simp)
      (DHEquiv.aeadEnc_inj h).1

private theorem olmMegolm_extract_security {Atom : Type u} {healed : Bool} {secA secB : Atom}
    {sess : MegolmSession Atom} {K : Set (Term Atom)}
    (hK : ∀ t ∈ K, Safe (olmMegolmSpec healed secA secB sess).forbid t) :
    (∀ i : ℕ,
      ¬ Derives K (sess.keyAt i) ∧
      ¬ Derives K (.atom (sess.msgs i)) ∧
      ∀ (ct pt : Term Atom),
        Derives K ct →
        AeadAccepts (sess.keyAt i) (megolmAd i) ct pt →
        DHEquiv pt (.atom (sess.msgs i))) ∧
    (∀ (ct sig : Term Atom),
      Derives K ct → Derives K sig →
      SignVerif sess.senderPk ct sig →
      ∃ j : ℕ, DHEquiv ct (sess.cipherAt j)) := by
  let S := olmMegolmSpec healed secA secB sess
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inl ⟨i, .refl _⟩)))
  · exact S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, .refl _⟩))))
  · intro ct pt hct hacc
    have hauth := S.aeadAccepts_authorized
      (Authorized := fun m a => DHEquiv m (.atom (sess.msgs i)) ∨ ¬ DHEquiv a (megolmAd i))
      hK
      (fun m a hna => by
        obtain ⟨hm, ha⟩ := not_or.mp hna
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨i, m, .congr_aeadEnc (.refl _) (.refl _) (Classical.not_not.mp ha), hm⟩))))))
      hct hacc
    exact hauth.resolve_right (not_not.mpr (.refl _))
  · intro ct sig _ hsig hver
    exact S.signVerif_authorized
      (Authorized := fun m => ∃ j, DHEquiv m (sess.cipherAt j))
      hK
      (fun m hna => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, .refl _, hna⟩))))))
      hsig hver

/-! ## Sections 3.4, 4.1 & 4.4: Megolm Security Under Signed Olm Pre-Keys -/

/-- **Matrix Protocol Immunity When Olm Pre-Keys Are Signed** (`main.tex:476`): when Olm pre-keys
are signed (`signedPrekey = true`, as mandated by the Matrix client-server specification) and
identity keys are guarded (`guardedIds = true`), even if BOTH Olm long-term identity private keys
(`aliceId` and `bobId`) are subsequently compromised, every Megolm session key and group message
remains confidential and authenticated (both via AEAD and Ed25519 sender signatures). -/
theorem matrix_signed_prekeys_unaffected {Atom : Type u}
    (exec : OlmMegolmExec Atom true true) :
    let K := exec.knowledge ∪ {.atom exec.olm.keys.aliceId, .atom exec.olm.keys.bobId}
    (∀ i : ℕ,
      ¬ Derives K (exec.megolm.keyAt i) ∧
      ¬ Derives K (.atom (exec.megolm.msgs i)) ∧
      ∀ (ct pt : Term Atom),
        Derives K ct →
        AeadAccepts (exec.megolm.keyAt i) (megolmAd i) ct pt →
        DHEquiv pt (.atom (exec.megolm.msgs i))) ∧
    (∀ (ct sig : Term Atom),
      Derives K ct → Derives K sig →
      SignVerif exec.megolm.senderPk ct sig →
      ∃ j : ℕ, DHEquiv ct (exec.megolm.cipherAt j)) := by
  intro K
  have hpk : DHEquiv exec.olm.bobPrekeyRecv exec.olm.keys.bobPrekeyPub :=
    olm_signed_prekey_authentic exec.olm
  have hnodup := exec.olm.keys.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at hnodup
  have hEkNePk : exec.olm.keys.aliceEk ≠ exec.olm.keys.bobPrekey := hnodup.2.1.2.1
  have hAIdNeEk : exec.olm.keys.aliceId ≠ exec.olm.keys.aliceEk := hnodup.1.1
  have hAIdNePk : exec.olm.keys.aliceId ≠ exec.olm.keys.bobPrekey := hnodup.1.2.2.1
  have hBIdNeEk : exec.olm.keys.bobId ≠ exec.olm.keys.aliceEk :=
    fun h => hnodup.2.1.1 h.symm
  have hBIdNePk : exec.olm.keys.bobId ≠ exec.olm.keys.bobPrekey := hnodup.2.2.1.1
  have hMsg0Prot : IsOlmProtLayer false exec.olm.keys.aliceEk exec.olm.keys.bobPrekey
      (exec.olm.keys.aliceMsgKey0 exec.olm.bobIdRecv exec.olm.bobPrekeyRecv) := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    refine ⟨_, ⟨_, ⟨_, ⟨_, _, _, .refl _, ?_⟩, .refl _⟩, .refl _⟩, .refl _⟩
    exact HasDHExps.dhShared.of_equiv
      ((DHEquiv.dhComm .gen (.atom exec.olm.keys.aliceEk) (.atom exec.olm.keys.bobPrekey)).trans
        (.congr_dhExp hpk.symm (.refl _)))
  have hK : ∀ t ∈ K,
      Safe (olmMegolmSpec false exec.olm.keys.aliceEk exec.olm.keys.bobPrekey exec.megolm).forbid
        t := by
    intro t ht
    rcases ht with (((⟨a, ha, rfl⟩ | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | hmeg) | (rfl | rfl)
    · exact olmMegolm_atom_safe
        (fun h => exec.olm.attacker_disjoint exec.olm.keys.aliceEk (by simp) (h ▸ ha))
        (fun h => exec.olm.attacker_disjoint exec.olm.keys.bobPrekey (by simp) (h ▸ ha))
        (fun h => exec.megolm_disjoint_attacker.1 a h ha)
        (fun i h => exec.megolm_disjoint_attacker.2 i (h ▸ ha))
    · exact olmMegolm_pubKey_safe hEkNePk _
    · exact olmMegolm_pubKey_safe hEkNePk _
    · exact olmMegolm_sign_safe (fun h =>
        exec.megolm_disjoint_olm.1 exec.megolm.senderSk (by simp [MegolmSession.keyAtoms])
          (h ▸ by simp))
    · exact olmMegolm_pubKey_safe hEkNePk _
    · exact olmMegolm_pubKey_safe hEkNePk _
    · exact Safe.aeadEnc_of_unsafe_key olmMegolm_aead_hkdf_not_forbid
        (Safe.not_of_forbid (Or.inl hMsg0Prot))
    · exact olmMegolm_traffic_safe hmeg
    · exact olmMegolm_atom_safe hAIdNeEk hAIdNePk
        (fun h => exec.megolm_disjoint_olm.1 _ h (by simp))
        (fun i h => exec.megolm_disjoint_olm.2 i (h ▸ by simp))
    · exact olmMegolm_atom_safe hBIdNeEk hBIdNePk
        (fun h => exec.megolm_disjoint_olm.1 _ h (by simp))
        (fun i h => exec.megolm_disjoint_olm.2 i (h ▸ by simp))
  exact olmMegolm_extract_security hK

/-- **Megolm Message Confidentiality and Authentication** (`main.tex:402,416`): over a guarded,
signed-prekey Olm channel, against an active Dolev-Yao attacker, every Megolm group message and
ratchet encryption key is confidential, and every accepted ciphertext/signature pair authenticates
Alice's honest Megolm message. -/
theorem megolm_message_confidentiality_and_authentication {Atom : Type u}
    (exec : OlmMegolmExec Atom true true) :
    (∀ i : ℕ,
      ¬ Derives exec.knowledge (exec.megolm.keyAt i) ∧
      ¬ Derives exec.knowledge (.atom (exec.megolm.msgs i)) ∧
      ∀ (ct pt : Term Atom),
        Derives exec.knowledge ct →
        AeadAccepts (exec.megolm.keyAt i) (megolmAd i) ct pt →
        DHEquiv pt (.atom (exec.megolm.msgs i))) ∧
    (∀ (ct sig : Term Atom),
      Derives exec.knowledge ct → Derives exec.knowledge sig →
      SignVerif exec.megolm.senderPk ct sig →
      ∃ j : ℕ, DHEquiv ct (exec.megolm.cipherAt j)) := by
  have h := matrix_signed_prekeys_unaffected exec
  have hsub : exec.knowledge ⊆
      exec.knowledge ∪ {.atom exec.olm.keys.aliceId, .atom exec.olm.keys.bobId} :=
    fun _ ht => Or.inl ht
  refine ⟨fun i => ⟨fun d => (h.1 i).1 (d.mono hsub), fun d => (h.1 i).2.1 (d.mono hsub),
      fun ct pt hct hacc => (h.1 i).2.2 ct pt (hct.mono hsub) hacc⟩,
    fun ct sig hct hsig hver => h.2 ct sig (hct.mono hsub) (hsig.mono hsub) hver⟩

/-- **Megolm Forward Secrecy Over the Full Group Transcript** (`main.tex:404,416`): leaking the
complete Megolm ratchet state `R_j` at index `j > i` — together with the entire stream of Megolm
ciphertexts and signatures (and even the sender signing key) — never allows deriving the past key
`K_i` or past message `msgs i`. -/
theorem megolm_forward_secrecy {Atom : Type u} (sess : MegolmSession Atom)
    (attackerAtoms : Set Atom) (hdisj : sess.DisjointFromSet attackerAtoms)
    {i j : ℕ} (hij : i < j) :
    let stj := sess.stateAt j
    let K : Set (Term Atom) :=
      (Term.atom '' attackerAtoms) ∪
      {sess.senderPk, .atom sess.senderSk, stj.r0, stj.r1, stj.r2, stj.r3} ∪
      sess.megolmTraffic
    ¬ Derives K (sess.keyAt i) ∧ ¬ Derives K (.atom (sess.msgs i)) := by
  intro stj K
  have hkeysNodup := sess.keys_nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at hkeysNodup
  have hmsgDisj := sess.msgs_disjoint_keys i
  simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hmsgDisj
  have hnodup5 : [sess.seed0, sess.seed1, sess.seed2, sess.seed3, sess.msgs i].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true]
    exact ⟨⟨hkeysNodup.2.1.1, hkeysNodup.2.1.2.1, hkeysNodup.2.1.2.2,
        fun h => hmsgDisj.2.1 h.symm⟩,
      ⟨hkeysNodup.2.2.1.1, hkeysNodup.2.2.1.2, fun h => hmsgDisj.2.2.1 h.symm⟩,
      ⟨hkeysNodup.2.2.2.1, fun h => hmsgDisj.2.2.2.1 h.symm⟩,
      ⟨fun h => hmsgDisj.2.2.2.2 h.symm, trivial, List.nodup_nil⟩⟩
  let extraAtoms : Set Atom := attackerAtoms ∪ {sess.senderSk}
  have hseedsExtra : ∀ a ∈ [sess.seed0, sess.seed1, sess.seed2, sess.seed3], a ∉ extraAtoms := by
    intro a ha hmem
    have hka : a ∈ sess.keyAtoms := by
      simp only [MegolmSession.keyAtoms, List.mem_cons] at ha ⊢
      exact Or.inr ha
    rcases hmem with haAtt | rfl
    · exact hdisj.1 a hka haAtt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h | h
      · exact hkeysNodup.1.1 h
      · exact hkeysNodup.1.2.1 h
      · exact hkeysNodup.1.2.2.1 h
      · exact hkeysNodup.1.2.2.2 h
  have hmiExtra : sess.msgs i ∉ extraAtoms := by
    rintro (h | h)
    · exact hdisj.2 i h
    · exact hmsgDisj.1 h
  let extraTraffic : Set (Term Atom) :=
    {t | (∃ n : ℕ, n ≠ i ∧ t = sess.cipherAt n) ∨ (∃ n : ℕ, t = sess.sigAt n)}
  have htr : ∀ t ∈ extraTraffic,
      (∃ k m ad, t = .aeadEnc k (.atom m) ad ∧
        m ∉ [sess.seed0, sess.seed1, sess.seed2, sess.seed3, sess.msgs i]) ∨
      (∃ sk m, t = .sign sk m) := by
    intro t ht
    rcases ht with ⟨n, hni, rfl⟩ | ⟨n, rfl⟩
    · refine Or.inl ⟨sess.keyAt n, sess.msgs n, megolmAd n, rfl, ?_⟩
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · exact sess.msgs_disjoint_keys n (by simp [h])
      · exact sess.msgs_disjoint_keys n (by simp [h])
      · exact sess.msgs_disjoint_keys n (by simp [h])
      · exact sess.msgs_disjoint_keys n (by simp [h])
      · exact hni (sess.msgs_inj h)
    · exact Or.inr ⟨.atom sess.senderSk, sess.cipherAt n, rfl⟩
  have hfs := megolmRatchet_forward_secrecy_with_traffic sess.seed0 sess.seed1 sess.seed2
    sess.seed3 (sess.msgs i) hnodup5 extraAtoms {sess.senderPk} extraTraffic
    (fun _ hp => ⟨.atom sess.senderSk, hp⟩) htr hseedsExtra hmiExtra (megolmAd i) hij
  have hsub : K ⊆ (Term.atom '' extraAtoms) ∪ {sess.senderPk} ∪ extraTraffic ∪
      {stj.r0, stj.r1, stj.r2, stj.r3, sess.cipherAt i} := by
    intro t ht
    rcases ht with ((⟨a, ha, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl)) | ⟨n, rfl | rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨a, Or.inl ha, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl ⟨sess.senderSk, Or.inr rfl, rfl⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · classical
      by_cases hni : n = i
      · subst hni; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inr (Or.inl ⟨n, hni, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨n, rfl⟩))
  exact ⟨fun d => hfs.1 (d.mono hsub), fun d => hfs.2 (d.mono hsub)⟩

/-! ## Sections 4.2.1, 4.2.3, 4.2.6 & 4.3.1: Mechanized Attacks on Megolm -/

/-- **Section 4.2.1 Megolm Session Compromise** (`main.tex:423-425`): compromising a Megolm
session's ratchet state `R_k` at index `k` allows a Dolev-Yao attacker to derive the ratchet state,
encryption key `K_j`, and plaintext message `msgs j` for EVERY index `j ≥ k`. -/
theorem megolm_session_compromise_attack {Atom : Type u} (sess : MegolmSession Atom) (k : ℕ) :
    let K : Set (Term Atom) := sess.megolmTraffic ∪ {(sess.stateAt k).toTerm}
    ∀ j : ℕ, k ≤ j →
      Derives K (sess.keyAt j) ∧ Derives K (.atom (sess.msgs j)) := by
  intro K j hkj
  have hst : Derives K (sess.stateAt k).toTerm := .mem (Or.inr rfl)
  have hr0 : Derives K (sess.stateAt k).r0 := .fst hst
  have hr1 : Derives K (sess.stateAt k).r1 := .fst (.snd hst)
  have hr2 : Derives K (sess.stateAt k).r2 := .fst (.snd (.snd hst))
  have hr3 : Derives K (sess.stateAt k).r3 := .snd (.snd (.snd hst))
  have hkjKey : Derives K (sess.keyAt j) :=
    (megolmRatchet_compromise_future sess.initState hkj hr0 hr1 hr2 hr3).2.2.2.2
  have hcj : Derives K (sess.cipherAt j) := .mem (Or.inl ⟨j, Or.inl rfl⟩)
  exact ⟨hkjKey, .aeadDec hcj hkjKey⟩

/-- **Section 4.2.3 Unknown Key-Share Attack in Megolm** (`main.tex:432-435`): without out-of-band
Olm identity verification (`guardedIds = false`), regardless of whether Olm pre-keys are signed,
propagating the Olm unknown key-share attack through Megolm allows Mallory to decrypt
`megolm.sessionBundle` and read EVERY Megolm group message (`∀ j, Derives knowledge (msgs j)`). -/
theorem megolm_unknown_key_share_attack {Atom : Type u} (signedPrekey : Bool)
    (olmKeys : OlmKeys Atom) (megolm : MegolmSession Atom)
    (hdisjOlm : megolm.DisjointFromOlm olmKeys)
    (mId mPk : Atom)
    (hdisjAttOlm : olmKeys.DisjointFrom {mId, mPk})
    (hdisjAttMeg : megolm.DisjointFromSet {mId, mPk}) :
    ∃ exec : OlmMegolmExec Atom false signedPrekey,
      exec.olm.keys = olmKeys ∧
      exec.megolm = megolm ∧
      exec.olm.attackerAtoms = {mId, mPk} ∧
      Derives exec.knowledge megolm.sessionBundle ∧
      ∀ j : ℕ, Derives exec.knowledge (megolm.keyAt j) ∧
        Derives exec.knowledge (.atom (megolm.msgs j)) := by
  have hmId : Derives (olmKeys.prekeyBundleKnowledge {mId, mPk} signedPrekey) (.atom mId) :=
    .mem (Or.inl ⟨mId, Or.inl rfl, rfl⟩)
  have hmPk : Derives (olmKeys.prekeyBundleKnowledge {mId, mPk} signedPrekey) (.atom mPk) :=
    .mem (Or.inl ⟨mPk, Or.inr rfl, rfl⟩)
  let olmExec : OlmHandshakeExec Atom false signedPrekey := {
    keys := olmKeys
    attackerAtoms := {mId, mPk}
    attacker_disjoint := hdisjAttOlm
    bobIdRecv := Term.pubKey (.atom mId)
    bobPrekeyRecv := Term.pubKey (.atom mPk)
    bobSigRecv := .sign (.atom mId) (Term.pubKey (.atom mPk))
    guarded_bobId := fun h => absurd h (by decide)
    bobIdRecv_derivable := Derives.pubKey hmId
    bobPrekeyRecv_derivable := Derives.pubKey hmPk
    bobSigRecv_derivable := .sign hmId (Derives.pubKey hmPk)
    signed_prekey_verif := fun _ => signVerif_self _ _
  }
  let exec : OlmMegolmExec Atom false signedPrekey := {
    olm := olmExec
    megolm := megolm
    megolm_disjoint_attacker := hdisjAttMeg
    megolm_disjoint_olm := hdisjOlm
  }
  have hmId' : Derives exec.knowledge (.atom mId) := hmId.mono (fun _ ht => Or.inl (Or.inl ht))
  have hmPk' : Derives exec.knowledge (.atom mPk) := hmPk.mono (fun _ ht => Or.inl (Or.inl ht))
  have hA : Derives exec.knowledge olmKeys.aliceIdPub :=
    .mem (Or.inl (Or.inr (Or.inl rfl)))
  have hEA : Derives exec.knowledge olmKeys.aliceEkPub :=
    .mem (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hc0 : Derives exec.knowledge
      (olmKeys.aliceCipher0 (Term.pubKey (.atom mId)) (Term.pubKey (.atom mPk))
        megolm.sessionBundle) :=
    .mem (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have hk1 : Derives exec.knowledge ((Term.pubKey (.atom mPk)).dhExp (.atom olmKeys.aliceId)) :=
    Derives.dhShared_of_right hA hmPk'
  have hk2 : Derives exec.knowledge ((Term.pubKey (.atom mId)).dhExp (.atom olmKeys.aliceEk)) :=
    Derives.dhShared_of_right hEA hmId'
  have hk3 : Derives exec.knowledge ((Term.pubKey (.atom mPk)).dhExp (.atom olmKeys.aliceEk)) :=
    Derives.dhShared_of_right hEA hmPk'
  have hMaster : Derives exec.knowledge
      (olmKeys.aliceMaster olmExec.bobIdRecv olmExec.bobPrekeyRecv) :=
    .hkdf (.pubConst _) (Derives.pair3 hk1 hk2 hk3) (.pubConst _)
  have hMsgKey : Derives exec.knowledge
      (olmKeys.aliceMsgKey0 olmExec.bobIdRecv olmExec.bobPrekeyRecv) :=
    .hkdf (.hkdf (.hkdf (.pubConst _) hMaster (.pubConst _)) (.pubConst _) (.pubConst _))
      (.pubConst _) (.pubConst _)
  have hBundle : Derives exec.knowledge megolm.sessionBundle := .aeadDec hc0 hMsgKey
  have hInit : Derives exec.knowledge megolm.initState.toTerm := .snd hBundle
  refine ⟨exec, rfl, rfl, rfl, hBundle, fun j => ?_⟩
  have hkj : Derives exec.knowledge (megolm.keyAt j) :=
    (megolmRatchet_compromise_future megolm.initState (Nat.zero_le j)
      (.fst hInit) (.fst (.snd hInit)) (.fst (.snd (.snd hInit)))
      (.snd (.snd (.snd hInit)))).2.2.2.2
  have hcj : Derives exec.knowledge (megolm.cipherAt j) := .mem (Or.inr ⟨j, Or.inl rfl⟩)
  exact ⟨hkj, .aeadDec hcj hkj⟩

/-- **Section 4.2.6 Megolm Message Injection After Sender Key Compromise** (`main.tex:445-447`):
because Megolm does not ratchet its Ed25519 sender signing key and peers retain the earliest known
ratchet state `R_0`, compromising `senderSk` (together with `R_0`) enables an attacker to forge a
valid ciphertext and signature for an arbitrary plaintext `forged ≠ msgs i` at ANY earlier message
index `i < j`, passing BOTH `SignVerif` and `AeadAccepts`. -/
theorem megolm_sender_key_injection_attack {Atom : Type u} (sess : MegolmSession Atom)
    (forged : Atom) {i j : ℕ} (_hij : i < j) (hne : forged ≠ sess.msgs i) :
    let K : Set (Term Atom) :=
      sess.megolmTraffic ∪ {.atom sess.senderSk, sess.initState.toTerm, .atom forged}
    ∃ ct sig : Term Atom,
      Derives K ct ∧ Derives K sig ∧
      SignVerif sess.senderPk ct sig ∧
      AeadAccepts (sess.keyAt i) (megolmAd i) ct (.atom forged) ∧
      ¬ DHEquiv (.atom forged) (.atom (sess.msgs i)) := by
  intro K
  have hInit : Derives K sess.initState.toTerm := .mem (Or.inr (Or.inr (Or.inl rfl)))
  have hsk : Derives K (.atom sess.senderSk) := .mem (Or.inr (Or.inl rfl))
  have hforged : Derives K (.atom forged) := .mem (Or.inr (Or.inr (Or.inr rfl)))
  have hki : Derives K (sess.keyAt i) :=
    (megolmRatchet_compromise_future sess.initState (Nat.zero_le i)
      (.fst hInit) (.fst (.snd hInit)) (.fst (.snd (.snd hInit)))
      (.snd (.snd (.snd hInit)))).2.2.2.2
  let ct : Term Atom := .aeadEnc (sess.keyAt i) (.atom forged) (megolmAd i)
  let sig : Term Atom := .sign (.atom sess.senderSk) ct
  refine ⟨ct, sig, .aeadEnc hki hforged (.pubConst _),
    .sign hsk (.aeadEnc hki hforged (.pubConst _)),
    signVerif_self _ _, aeadAccepts_self _ _ _, fun h => hne (DHEquiv.atom_inj h)⟩

/-- **Section 4.3.1 Attack: Olm Identity Key Compromise Without Pre-Key Signing Breaks Megolm**
(`main.tex:455-460`): even with out-of-band guarded Olm identity keys (`guardedIds = true`), if
Olm pre-keys are unsigned (`signedPrekey = false`), an active attacker Mallory substitutes Bob's
pre-key with `G ^ mPk`, captures Alice's Olm-encrypted Megolm session and Megolm messages up to
step `t`, and upon subsequent leakage of Bob's private identity key `bobId` decrypts
`megolm.sessionBundle`, obtaining `R_0` and decrypting ALL past recorded (`i ≤ t`) and ALL future
(`j > t`) Megolm messages. -/
theorem olm_id_compromise_without_signing_breaks_megolm {Atom : Type u}
    (olmKeys : OlmKeys Atom) (megolm : MegolmSession Atom)
    (hdisjOlm : megolm.DisjointFromOlm olmKeys)
    (mPk : Atom)
    (hdisjAttOlm : olmKeys.DisjointFrom {mPk})
    (hdisjAttMeg : megolm.DisjointFromSet {mPk}) :
    ∃ exec : OlmMegolmExec Atom true false,
      exec.olm.keys = olmKeys ∧
      exec.megolm = megolm ∧
      exec.olm.attackerAtoms = {mPk} ∧
      let K := exec.knowledge ∪ {.atom olmKeys.bobId}
      Derives K megolm.sessionBundle ∧
      (∀ t i : ℕ, i ≤ t → Derives K (.atom (megolm.msgs i))) ∧
      (∀ t j : ℕ, t < j → Derives K (.atom (megolm.msgs j))) ∧
      (∀ n : ℕ, Derives K (megolm.keyAt n) ∧ Derives K (.atom (megolm.msgs n))) := by
  have hmPk : Derives (olmKeys.prekeyBundleKnowledge {mPk} false) (.atom mPk) :=
    .mem (Or.inl ⟨mPk, rfl, rfl⟩)
  let olmExec : OlmHandshakeExec Atom true false := {
    keys := olmKeys
    attackerAtoms := {mPk}
    attacker_disjoint := hdisjAttOlm
    bobIdRecv := olmKeys.bobIdPub
    bobPrekeyRecv := Term.pubKey (.atom mPk)
    bobSigRecv := .pubConst 0
    guarded_bobId := fun _ => rfl
    bobIdRecv_derivable := .mem (Or.inr (Or.inl rfl))
    bobPrekeyRecv_derivable := Derives.pubKey hmPk
    bobSigRecv_derivable := .pubConst 0
    signed_prekey_verif := fun h => absurd h (by decide)
  }
  let exec : OlmMegolmExec Atom true false := {
    olm := olmExec
    megolm := megolm
    megolm_disjoint_attacker := hdisjAttMeg
    megolm_disjoint_olm := hdisjOlm
  }
  let K := exec.knowledge ∪ {.atom olmKeys.bobId}
  have hmPk' : Derives K (.atom mPk) := hmPk.mono (fun _ ht => Or.inl (Or.inl (Or.inl ht)))
  have hb : Derives K (.atom olmKeys.bobId) := .mem (Or.inr rfl)
  have hA : Derives K olmKeys.aliceIdPub := .mem (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have hEA : Derives K olmKeys.aliceEkPub := .mem (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have hc0 : Derives K
      (olmKeys.aliceCipher0 olmKeys.bobIdPub (Term.pubKey (.atom mPk)) megolm.sessionBundle) :=
    .mem (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  have hk1 : Derives K ((Term.pubKey (.atom mPk)).dhExp (.atom olmKeys.aliceId)) :=
    Derives.dhShared_of_right hA hmPk'
  have hk2 : Derives K (olmKeys.bobIdPub.dhExp (.atom olmKeys.aliceEk)) :=
    Derives.dhShared_of_right hEA hb
  have hk3 : Derives K ((Term.pubKey (.atom mPk)).dhExp (.atom olmKeys.aliceEk)) :=
    Derives.dhShared_of_right hEA hmPk'
  have hMaster : Derives K (olmKeys.aliceMaster olmExec.bobIdRecv olmExec.bobPrekeyRecv) :=
    .hkdf (.pubConst _) (Derives.pair3 hk1 hk2 hk3) (.pubConst _)
  have hMsgKey : Derives K (olmKeys.aliceMsgKey0 olmExec.bobIdRecv olmExec.bobPrekeyRecv) :=
    .hkdf (.hkdf (.hkdf (.pubConst _) hMaster (.pubConst _)) (.pubConst _) (.pubConst _))
      (.pubConst _) (.pubConst _)
  have hBundle : Derives K megolm.sessionBundle := .aeadDec hc0 hMsgKey
  have hInit : Derives K megolm.initState.toTerm := .snd hBundle
  have hall : ∀ n : ℕ, Derives K (megolm.keyAt n) ∧ Derives K (.atom (megolm.msgs n)) := by
    intro n
    have hkn : Derives K (megolm.keyAt n) :=
      (megolmRatchet_compromise_future megolm.initState (Nat.zero_le n)
        (.fst hInit) (.fst (.snd hInit)) (.fst (.snd (.snd hInit)))
        (.snd (.snd (.snd hInit)))).2.2.2.2
    have hcn : Derives K (megolm.cipherAt n) := .mem (Or.inl (Or.inr ⟨n, Or.inl rfl⟩))
    exact ⟨hkn, .aeadDec hcn hkn⟩
  exact ⟨exec, rfl, rfl, rfl, hBundle, fun _ i _ => (hall i).2, fun _ j _ => (hall j).2, hall⟩

/-! ## Section 4.4: Multi-Epoch Self-Healing and Multi-Peer Impact Theorems -/

/-- **Section 4.4 Multi-Epoch Self-Healing** (`main.tex:470`): because Olm's Double Ratchet heals
after advancing fresh DH ratchet keys `(aliceRatchet, bobRatchet)`, ONLY the first Megolm epoch
(`megolm0`) sent before the first Olm ratchet advancement can be compromised by an active attacker
exploiting an unsigned pre-key and leaked `bobId`. A second-epoch Megolm session (`megolm1`) sent
over the healed Olm channel remains completely confidential and authenticated — even if ALL secrets
of epoch 0 (`aliceId, bobId, aliceEk, bobPrekey, megolm0.senderSk, megolm0.seed0..3`, and all
`megolm0.msgs n`) are leaked to the attacker. -/
theorem megolm_only_first_epoch_compromised {Atom : Type u} {g s : Bool}
    (olm : OlmHandshakeExec Atom g s)
    (megolm0 megolm1 : MegolmSession Atom)
    (h1Att : megolm1.DisjointFromSet olm.attackerAtoms)
    (h1Olm : megolm1.DisjointFromOlm olm.keys)
    (h10 : megolm1.DisjointFromSession megolm0)
    (h0Rat : ∀ a ∈ megolm0.keyAtoms, a ≠ olm.keys.aliceRatchet ∧ a ≠ olm.keys.bobRatchet)
    (h0MsgRat : ∀ n, megolm0.msgs n ≠ olm.keys.aliceRatchet ∧
      megolm0.msgs n ≠ olm.keys.bobRatchet) :
    let K_epoch1 : Set (Term Atom) :=
      olm.keys.ratchetKnowledge olm.attackerAtoms s olm.bobIdRecv olm.bobPrekeyRecv
        megolm0.sessionBundle megolm1.sessionBundle ∪
      megolm0.megolmTraffic ∪ megolm1.megolmTraffic ∪
      {.atom olm.keys.aliceId, .atom olm.keys.bobId,
       .atom olm.keys.aliceEk, .atom olm.keys.bobPrekey,
       .atom megolm0.senderSk, .atom megolm0.seed0, .atom megolm0.seed1,
       .atom megolm0.seed2, .atom megolm0.seed3} ∪
      {t | ∃ n : ℕ, t = .atom (megolm0.msgs n)}
    (∀ i : ℕ,
      ¬ Derives K_epoch1 (megolm1.keyAt i) ∧
      ¬ Derives K_epoch1 (.atom (megolm1.msgs i)) ∧
      ∀ (ct pt : Term Atom),
        Derives K_epoch1 ct →
        AeadAccepts (megolm1.keyAt i) (megolmAd i) ct pt →
        DHEquiv pt (.atom (megolm1.msgs i))) ∧
    (∀ (ct sig : Term Atom),
      Derives K_epoch1 ct → Derives K_epoch1 sig →
      SignVerif megolm1.senderPk ct sig →
      ∃ j : ℕ, DHEquiv ct (megolm1.cipherAt j)) := by
  intro K_epoch1
  have hnodup := olm.keys.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at hnodup
  have hRatNe : olm.keys.aliceRatchet ≠ olm.keys.bobRatchet := hnodup.2.2.2.2.1.1
  have hMsg1Prot : IsOlmProtLayer true olm.keys.aliceRatchet olm.keys.bobRatchet
      (olm.keys.aliceMsgKey1 olm.bobIdRecv olm.bobPrekeyRecv) := by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    exact ⟨_, ⟨_, ⟨_, _, .refl _,
      HasDHExps.dhShared.of_equiv
        (.dhComm .gen (.atom olm.keys.aliceRatchet) (.atom olm.keys.bobRatchet))⟩,
      .refl _⟩, .refl _⟩
  let S := olmMegolmSpec true olm.keys.aliceRatchet olm.keys.bobRatchet megolm1
  have h0KeySafe : ∀ a ∈ megolm0.keyAtoms, Safe S.forbid (.atom a) := by
    intro a ha
    exact olmMegolm_atom_safe (h0Rat a ha).1 (h0Rat a ha).2
      (fun h1 => h10.1 a h1 (Or.inl ha))
      (fun i h1 => h10.2 i (Or.inl (h1 ▸ ha)))
  have h0MsgSafe : ∀ n : ℕ, Safe S.forbid (.atom (megolm0.msgs n)) := by
    intro n
    exact olmMegolm_atom_safe (h0MsgRat n).1 (h0MsgRat n).2
      (fun h1 => h10.1 (megolm0.msgs n) h1 (Or.inr ⟨n, rfl⟩))
      (fun i h1 => h10.2 i (Or.inr ⟨n, h1.symm⟩))
  have h0BundleSafe : Safe S.forbid megolm0.sessionBundle := by
    rw [MegolmSession.sessionBundle, Safe.pair_eq]
    refine ⟨S.not_pair _ _, olmMegolm_pubKey_safe hRatNe _, ?_⟩
    exact Safe.pair4 S.not_pair
      (h0KeySafe _ (by simp [MegolmSession.keyAtoms]))
      (h0KeySafe _ (by simp [MegolmSession.keyAtoms]))
      (h0KeySafe _ (by simp [MegolmSession.keyAtoms]))
      (h0KeySafe _ (by simp [MegolmSession.keyAtoms]))
  have h0TrafficSafe : ∀ t ∈ megolm0.megolmTraffic, Safe S.forbid t := by
    intro t ht
    rcases ht with ⟨n, rfl | rfl⟩
    · rw [MegolmSession.cipherAt, Safe.aeadEnc_eq]
      refine ⟨?_, fun _ => h0MsgSafe n⟩
      rintro (h | (⟨u, h, hu⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h, _⟩ | ⟨i, _, h, _⟩))
      · rcases olmProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases hu.tag_eq with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · have hk := (DHEquiv.aeadEnc_inj h).1
        have hr0 := (DHEquiv.pair_inj (DHEquiv.hash_inj hk)).1
        exact IsMegolmNode.not_dhEquiv_of_disjoint h10
          (megolmSession_stateAt_isNode megolm0 n).1
          (megolmSession_stateAt_isNode megolm1 i).1 hr0
    · exact olmMegolm_sign_safe (fun h =>
        h10.1 megolm1.senderSk (by simp [MegolmSession.keyAtoms])
          (Or.inl (h ▸ by simp [MegolmSession.keyAtoms])))
  have hK : ∀ t ∈ K_epoch1, Safe S.forbid t := by
    intro t ht
    rcases ht with ((((hRat | h0tr) | h1tr) | hleaks) | ⟨n, rfl⟩)
    · rcases hRat with (((⟨a, ha, rfl⟩ | hbundle) | (rfl | rfl | rfl)) | (rfl | rfl | rfl))
      · exact olmMegolm_atom_safe
          (fun h => olm.attacker_disjoint olm.keys.aliceRatchet (by simp) (h ▸ ha))
          (fun h => olm.attacker_disjoint olm.keys.bobRatchet (by simp) (h ▸ ha))
          (fun h => h1Att.1 a h ha)
          (fun i h => h1Att.2 i (h ▸ ha))
      · cases s
        · rcases hbundle with rfl | rfl <;> exact olmMegolm_pubKey_safe hRatNe _
        · rcases hbundle with rfl | rfl | rfl
          · exact olmMegolm_pubKey_safe hRatNe _
          · exact olmMegolm_pubKey_safe hRatNe _
          · exact olmMegolm_sign_safe (fun h =>
              h1Olm.1 megolm1.senderSk (by simp [MegolmSession.keyAtoms]) (h ▸ by simp))
      · exact olmMegolm_pubKey_safe hRatNe _
      · exact olmMegolm_pubKey_safe hRatNe _
      · exact Safe.aeadEnc_of_safe_pt olmMegolm_aead_hkdf_not_forbid h0BundleSafe
      · exact olmMegolm_pubKey_safe hRatNe _
      · exact olmMegolm_pubKey_safe hRatNe _
      · exact Safe.aeadEnc_of_unsafe_key olmMegolm_aead_hkdf_not_forbid
          (Safe.not_of_forbid (Or.inl hMsg1Prot))
    · exact h0TrafficSafe t h0tr
    · exact olmMegolm_traffic_safe h1tr
    · rcases hleaks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact olmMegolm_atom_safe hnodup.1.2.2.2.1 hnodup.1.2.2.2.2.1
          (fun h => h1Olm.1 _ h (by simp)) (fun i h => h1Olm.2 i (h ▸ by simp))
      · exact olmMegolm_atom_safe hnodup.2.2.1.2.1 hnodup.2.2.1.2.2.1
          (fun h => h1Olm.1 _ h (by simp)) (fun i h => h1Olm.2 i (h ▸ by simp))
      · exact olmMegolm_atom_safe hnodup.2.1.2.2.1 hnodup.2.1.2.2.2.1
          (fun h => h1Olm.1 _ h (by simp)) (fun i h => h1Olm.2 i (h ▸ by simp))
      · exact olmMegolm_atom_safe hnodup.2.2.2.1.1 hnodup.2.2.2.1.2.1
          (fun h => h1Olm.1 _ h (by simp)) (fun i h => h1Olm.2 i (h ▸ by simp))
      · exact h0KeySafe _ (by simp [MegolmSession.keyAtoms])
      · exact h0KeySafe _ (by simp [MegolmSession.keyAtoms])
      · exact h0KeySafe _ (by simp [MegolmSession.keyAtoms])
      · exact h0KeySafe _ (by simp [MegolmSession.keyAtoms])
      · exact h0KeySafe _ (by simp [MegolmSession.keyAtoms])
    · exact h0MsgSafe n
  exact olmMegolm_extract_security hK

/-- **Section 4.4 Multi-Peer Shared Olm Identity Key Impact** (`main.tex:472`): because a device
uses a single long-term Olm identity key `bobId` across all Olm peers (`∀ p, (olmKeys p).bobId =
bobId`), if Bob leaves Olm pre-keys unsigned, compromising that single `bobId` enables an active
attacker to compromise the first Megolm session of EVERY peer `p : Peer` that initiates an Olm
session with Bob. -/
theorem megolm_multi_peer_shared_id_impact {Atom : Type u} {Peer : Type v}
    (bobId : Atom) (olmKeys : Peer → OlmKeys Atom) (megolm : Peer → MegolmSession Atom)
    (mPk : Peer → Atom)
    (hshared : ∀ p : Peer, (olmKeys p).bobId = bobId)
    (hdisjOlm : ∀ p : Peer, (megolm p).DisjointFromOlm (olmKeys p))
    (hdisjAttOlm : ∀ p : Peer, (olmKeys p).DisjointFrom {mPk p})
    (hdisjAttMeg : ∀ p : Peer, (megolm p).DisjointFromSet {mPk p}) :
    ∀ p : Peer, ∃ exec : OlmMegolmExec Atom true false,
      exec.olm.keys = olmKeys p ∧
      exec.megolm = megolm p ∧
      ∀ n : ℕ, Derives (exec.knowledge ∪ {.atom bobId}) (.atom ((megolm p).msgs n)) := by
  intro p
  obtain ⟨exec, hkeys, hmeg, _, _, _, _, hall⟩ :=
    olm_id_compromise_without_signing_breaks_megolm (olmKeys p) (megolm p) (hdisjOlm p)
      (mPk p) (hdisjAttOlm p) (hdisjAttMeg p)
  rw [hshared p] at hall
  exact ⟨exec, hkeys, hmeg, fun n => (hall n).2⟩

/-- **Section 4.4 Newly Joining vs. Existing Room Peers** (`main.tex:474`): in a Megolm room where
Bob's Olm identity key `bobId` is compromised without pre-key signing:
1. An existing peer whose Olm channel with Bob has already advanced its Double Ratchet keeps its
   subsequent Megolm epoch (`existingNext`) completely confidential and authenticated.
2. A newly joining peer who initiates a fresh unsigned-prekey Olm session with Bob has their first
   Megolm epoch (`joinerEpoch0`) compromised by `bobId` leakage, while their subsequent post-ratchet
   epoch (`joinerEpoch1`) self-heals and remains confidential and authenticated. -/
theorem megolm_new_joiner_vs_existing_peer {Atom : Type u}
    (existingOlm : OlmHandshakeExec Atom true false)
    (existingEpoch0 existingNext : MegolmSession Atom)
    (hExAtt : existingNext.DisjointFromSet existingOlm.attackerAtoms)
    (hExOlm : existingNext.DisjointFromOlm existingOlm.keys)
    (hEx01 : existingNext.DisjointFromSession existingEpoch0)
    (hEx0Rat : ∀ a ∈ existingEpoch0.keyAtoms,
      a ≠ existingOlm.keys.aliceRatchet ∧ a ≠ existingOlm.keys.bobRatchet)
    (hEx0MsgRat : ∀ n, existingEpoch0.msgs n ≠ existingOlm.keys.aliceRatchet ∧
      existingEpoch0.msgs n ≠ existingOlm.keys.bobRatchet)
    (joinerKeys : OlmKeys Atom) (hSharedId : joinerKeys.bobId = existingOlm.keys.bobId)
    (joinerEpoch0 joinerEpoch1 : MegolmSession Atom) (mPk : Atom)
    (hJ0Olm : joinerEpoch0.DisjointFromOlm joinerKeys)
    (hJAttOlm : joinerKeys.DisjointFrom {mPk})
    (hJ0Att : joinerEpoch0.DisjointFromSet {mPk})
    (hJ1Att : joinerEpoch1.DisjointFromSet {mPk})
    (hJ1Olm : joinerEpoch1.DisjointFromOlm joinerKeys)
    (hJ10 : joinerEpoch1.DisjointFromSession joinerEpoch0)
    (hJ0Rat : ∀ a ∈ joinerEpoch0.keyAtoms,
      a ≠ joinerKeys.aliceRatchet ∧ a ≠ joinerKeys.bobRatchet)
    (hJ0MsgRat : ∀ n, joinerEpoch0.msgs n ≠ joinerKeys.aliceRatchet ∧
      joinerEpoch0.msgs n ≠ joinerKeys.bobRatchet) :
    -- (1) Existing healed peer's next epoch is secure despite `bobId` compromise:
    (∀ i : ℕ,
      ¬ Derives
        (existingOlm.keys.ratchetKnowledge existingOlm.attackerAtoms false
          existingOlm.bobIdRecv existingOlm.bobPrekeyRecv
          existingEpoch0.sessionBundle existingNext.sessionBundle ∪
        existingEpoch0.megolmTraffic ∪ existingNext.megolmTraffic ∪
        {.atom existingOlm.keys.aliceId, .atom existingOlm.keys.bobId,
         .atom existingOlm.keys.aliceEk, .atom existingOlm.keys.bobPrekey,
         .atom existingEpoch0.senderSk, .atom existingEpoch0.seed0, .atom existingEpoch0.seed1,
         .atom existingEpoch0.seed2, .atom existingEpoch0.seed3} ∪
        {t | ∃ n : ℕ, t = .atom (existingEpoch0.msgs n)})
        (.atom (existingNext.msgs i))) ∧
    -- (2) Newly joining peer's first epoch is compromised, while their post-ratchet epoch heals:
    ∃ joinerExec : OlmMegolmExec Atom true false,
      joinerExec.olm.keys = joinerKeys ∧
      joinerExec.megolm = joinerEpoch0 ∧
      (∀ n : ℕ, Derives (joinerExec.knowledge ∪ {.atom existingOlm.keys.bobId})
        (.atom (joinerEpoch0.msgs n))) ∧
      (∀ i : ℕ,
        ¬ Derives
          (joinerExec.olm.keys.ratchetKnowledge joinerExec.olm.attackerAtoms false
            joinerExec.olm.bobIdRecv joinerExec.olm.bobPrekeyRecv
            joinerEpoch0.sessionBundle joinerEpoch1.sessionBundle ∪
          joinerEpoch0.megolmTraffic ∪ joinerEpoch1.megolmTraffic ∪
          {.atom joinerExec.olm.keys.aliceId, .atom joinerExec.olm.keys.bobId,
           .atom joinerExec.olm.keys.aliceEk, .atom joinerExec.olm.keys.bobPrekey,
           .atom joinerEpoch0.senderSk, .atom joinerEpoch0.seed0, .atom joinerEpoch0.seed1,
           .atom joinerEpoch0.seed2, .atom joinerEpoch0.seed3} ∪
          {t | ∃ n : ℕ, t = .atom (joinerEpoch0.msgs n)})
          (.atom (joinerEpoch1.msgs i))) := by
  have hEx := megolm_only_first_epoch_compromised existingOlm existingEpoch0 existingNext
    hExAtt hExOlm hEx01 hEx0Rat hEx0MsgRat
  obtain ⟨jExec, hjk, hjm, hjAtt, _, _, _, hjAll⟩ :=
    olm_id_compromise_without_signing_breaks_megolm joinerKeys joinerEpoch0 hJ0Olm mPk
      hJAttOlm hJ0Att
  have hJ1 := megolm_only_first_epoch_compromised jExec.olm joinerEpoch0 joinerEpoch1
    (hjAtt ▸ hJ1Att) (hjk ▸ hJ1Olm) hJ10 (hjk ▸ hJ0Rat) (hjk ▸ hJ0MsgRat)
  rw [hSharedId] at hjAll
  exact ⟨fun i => (hEx.1 i).2.1, jExec, hjk, hjm, fun n => (hjAll n).2, fun i => (hJ1.1 i).2.1⟩

/-! ## Non-Vacuity Witness -/

/-- Concrete intended-domain witness inhabiting `OlmMegolmExec ℕ true true` and verifying both
`matrix_signed_prekeys_unaffected` and `olm_id_compromise_without_signing_breaks_megolm` on
explicit concrete keys over `ℕ`. -/
theorem megolm_nonvacuity_witness :
    (∃ exec : OlmMegolmExec ℕ true true,
      ¬ Derives (exec.knowledge ∪ {.atom exec.olm.keys.bobId}) (.atom (exec.megolm.msgs 0))) ∧
    (∃ exec : OlmMegolmExec ℕ true false,
      Derives (exec.knowledge ∪ {.atom exec.olm.keys.bobId}) (.atom (exec.megolm.msgs 0))) := by
  let ok : OlmKeys ℕ := {
    aliceId := 0, aliceEk := 1, bobId := 2, bobPrekey := 3,
    aliceRatchet := 4, bobRatchet := 5, msg0 := 6, msg1 := 7,
    nodup := by decide
  }
  let ms : MegolmSession ℕ := {
    senderSk := 10, seed0 := 11, seed1 := 12, seed2 := 13, seed3 := 14,
    msgs := fun i => 20 + i,
    keys_nodup := by decide,
    msgs_inj := fun _ _ h => by dsimp only at h; omega,
    msgs_disjoint_keys := fun i h => by simp at h; omega
  }
  have hdisjOlm : ms.DisjointFromOlm ok := by
    refine ⟨fun a ha hm => ?_, fun i hm => ?_⟩
    · simp only [MegolmSession.keyAtoms, List.mem_cons, List.not_mem_nil, or_false, ms] at ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ok] at hm
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ok, ms] at hm
      omega
  have hdisjAttOlm : ok.DisjointFrom {15} := by
    intro a ha hm
    simp only [Set.mem_singleton_iff] at hm; subst hm
    simp [ok] at ha
  have hdisjAttMeg : ms.DisjointFromSet {15} := by
    refine ⟨fun a ha hm => ?_, fun i hm => ?_⟩
    · simp only [Set.mem_singleton_iff] at hm; subst hm
      simp [MegolmSession.keyAtoms, ms] at ha
    · simp only [Set.mem_singleton_iff, ms] at hm; omega
  let olmSigned : OlmHandshakeExec ℕ true true := {
    keys := ok, attackerAtoms := {15}, attacker_disjoint := hdisjAttOlm,
    bobIdRecv := ok.bobIdPub, bobPrekeyRecv := ok.bobPrekeyPub, bobSigRecv := ok.bobPrekeySig,
    guarded_bobId := fun _ => rfl,
    bobIdRecv_derivable := .mem (Or.inr (Or.inl rfl)),
    bobPrekeyRecv_derivable := .mem (Or.inr (Or.inr (Or.inl rfl))),
    bobSigRecv_derivable := .mem (Or.inr (Or.inr (Or.inr rfl))),
    signed_prekey_verif := fun _ => signVerif_self _ _
  }
  let execSigned : OlmMegolmExec ℕ true true := {
    olm := olmSigned, megolm := ms,
    megolm_disjoint_attacker := hdisjAttMeg, megolm_disjoint_olm := hdisjOlm
  }
  have hsec := ((matrix_signed_prekeys_unaffected execSigned).1 0).2.1
  obtain ⟨execUns, hkeys, hmeg, _, _, _, _, hall⟩ :=
    olm_id_compromise_without_signing_breaks_megolm ok ms hdisjOlm 15 hdisjAttOlm hdisjAttMeg
  refine ⟨⟨execSigned, fun d => hsec (d.mono (fun _ ht => ?_))⟩,
    ⟨execUns, by simpa [hkeys, hmeg] using (hall 0).2⟩⟩
  rcases ht with h | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inr rfl)

end Papers.arxiv_2408_12743
