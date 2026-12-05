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
public import Papers.arxiv_2408_12743.Megolm
public import Papers.arxiv_2408_12743.SignalSenderKeys

/-!
# Sender Keys+ (Balbas et al.) and Comparative Security: Olm+Megolm vs. Signal+Sender Keys

This module formalizes the Sender Keys+ extension of Balbas et al. (Section 2.3 & Section 4.2.7,
`main.tex:295,449`) and the central comparative security theorems contrasting Olm+Megolm with
Signal+Sender Keys (Abstract & Section 4.3, `main.tex:167,453,476`) of `arXiv:2408.12743`.

Sender Keys+ augments Sender Keys with:
1. Hash-ratcheted sender signing keys `sk_{n+1} = HASH(tag, sk_n)` (restoring authentication
   forward secrecy so leaking `sk_j` at index `j > i` cannot forge past messages at index `i < j`);
2. Chain-key-hashed MAC keys `macKey_i = HASH(tag, ck_i)` with `HMAC(macKey_i, ENC(mk_i, m_i))`
   (so leaking a past message encryption key `mk_i` still cannot forge a valid message MAC).

## Main definitions

- `skPlusSignKey`, `skPlusSignPk`, `skPlusMacKey`, `skPlusCipherAt`, `skPlusMacAt`,
  `skPlusSigAt`, `skPlusTraffic`, `SignalSenderKeysExec.knowledgePlus`.

## Main results

- `senderKeysPlus_confidentiality_and_authentication`: Confidentiality, MAC authentication, and
  ratcheted signature authentication of Sender Keys+ over Signal X3DH (`main.tex:295,449`).
- `senderKeysPlus_authentication_forward_secrecy`: Authentication forward secrecy of Sender Keys+
  even when future ratcheted signing key `sk_j`, chain key `ck_j`, and past encryption key `mk_i`
  are all leaked (`main.tex:295,449`).
- `olm_megolm_unsigned_strictly_weaker_than_signal_senderKeys`: Separation theorem showing
  unsigned Olm+Megolm has strictly weaker post-compromise security than Signal+Sender Keys
  (`main.tex:167,453`).
- `olm_megolm_signed_matches_signal_senderKeys`: Parity theorem showing signed Olm+Megolm matches
  Signal+Sender Keys under long-term identity key compromise (`main.tex:167,476`).
-/

public section

namespace Papers.arxiv_2408_12743

universe u

/-! ## Sender Keys+ (Balbas et al.) Primitives (`main.tex:295,449`) -/

/-- Domain-separation tag for Sender Keys+ MAC key derivation (`HASH(tag, ck_i)`). -/
@[expose] def skPlusMacKeyTag {Atom : Type u} : Term Atom := .pubConst 411
/-- Domain-separation tag for Sender Keys+ signing key ratcheting (`HASH(tag, sk_i)`). -/
@[expose] def skPlusSigRatchetTag {Atom : Type u} : Term Atom := .pubConst 412

/-- Hash-ratcheted sender signing key `sk_n` in Sender Keys+ (`main.tex:295,449`):
`sk_0 = seed`, `sk_{n+1} = HASH((skPlusSigRatchetTag, sk_n))`. -/
@[expose] def skPlusSignKey {Atom : Type u} (sk0 : Term Atom) : ℕ → Term Atom
  | 0 => sk0
  | n + 1 => .hash (.pair skPlusSigRatchetTag (skPlusSignKey sk0 n))

@[simp] theorem skPlusSignKey_zero {Atom : Type u} (sk0 : Term Atom) :
    skPlusSignKey sk0 0 = sk0 := by rfl

@[simp] theorem skPlusSignKey_succ {Atom : Type u} (sk0 : Term Atom) (n : ℕ) :
    skPlusSignKey sk0 (n + 1) = .hash (.pair skPlusSigRatchetTag (skPlusSignKey sk0 n)) := by rfl

/-- `skPlusSignKey` strictly increases term size at every step. -/
theorem skPlusSignKey_size_lt {Atom : Type u} (sk0 : Term Atom) {i j : ℕ} (h : i < j) :
    (skPlusSignKey sk0 i).size < (skPlusSignKey sk0 j).size := by
  induction j with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ j ih =>
    simp only [skPlusSignKey_succ, Term.size_hash, Term.size_pair, skPlusSigRatchetTag,
      Term.size_pubConst]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (by omega)
    · omega

/-- Injectivity of `skPlusSignKey` up to `DHEquiv`. -/
theorem skPlusSignKey_inj_of_dhEquiv {Atom : Type u} {sk0 : Term Atom} {i j : ℕ}
    (h : DHEquiv (skPlusSignKey sk0 i) (skPlusSignKey sk0 j)) : i = j := by
  have hs := h.size_eq
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hs (Nat.ne_of_lt (skPlusSignKey_size_lt sk0 hlt))
  · exact heq
  · exact absurd hs (Nat.ne_of_gt (skPlusSignKey_size_lt sk0 hgt))

private theorem skPlusSignKey_tag {Atom : Type u} (a : Atom) (n : ℕ) :
    (skPlusSignKey (.atom a) n).tag = .atom ∨ (skPlusSignKey (.atom a) n).tag = .hash := by
  cases n <;> simp

/-- Per-index public verification key `G ^ sk_i` in Sender Keys+ (`main.tex:295,449`). -/
@[expose] def skPlusSignPk {Atom : Type u} (sk : SenderKeysSession Atom) (i : ℕ) : Term Atom :=
  .pubKey (skPlusSignKey (.atom sk.senderSk) i)

/-- Chain-key-hashed MAC key `HASH((skPlusMacKeyTag, ck_i))` (`main.tex:295,449`). -/
@[expose] def skPlusMacKey {Atom : Type u} (sk : SenderKeysSession Atom) (i : ℕ) : Term Atom :=
  .hash (.pair skPlusMacKeyTag (sk.chainAt i))

@[simp] theorem tag_skPlusMacKey {Atom : Type u} (sk : SenderKeysSession Atom) (i : ℕ) :
    (skPlusMacKey sk i).tag = .hash := Term.tag_hash _

/-- Symmetric ciphertext `ENC(mk_i, m_i)` in Sender Keys+ (`main.tex:449`). -/
@[expose] def skPlusCipherAt {Atom : Type u} (sk : SenderKeysSession Atom) (i : ℕ) : Term Atom :=
  .enc (sk.keyAt i) (.atom (sk.msgs i))

/-- Message MAC `HMAC(skPlusMacKey i, skPlusCipherAt i)` in Sender Keys+ (`main.tex:295,449`). -/
@[expose] def skPlusMacAt {Atom : Type u} (sk : SenderKeysSession Atom) (i : ℕ) : Term Atom :=
  .hmac (skPlusMacKey sk i) (skPlusCipherAt sk i)

/-- Ratcheted sender signature `SIGN(sk_i, (ct_i, mac_i))` in Sender Keys+ (`main.tex:295,449`). -/
@[expose] def skPlusSigAt {Atom : Type u} (sk : SenderKeysSession Atom) (i : ℕ) : Term Atom :=
  .sign (skPlusSignKey (.atom sk.senderSk) i) (.pair (skPlusCipherAt sk i) (skPlusMacAt sk i))

/-- Full observable group traffic for Sender Keys+. -/
@[expose] def skPlusTraffic {Atom : Type u} (sk : SenderKeysSession Atom) : Set (Term Atom) :=
  {t | ∃ i : ℕ, t = skPlusCipherAt sk i ∨ t = skPlusMacAt sk i ∨
    t = skPlusSigAt sk i ∨ t = skPlusSignPk sk i}

/-- Intruder knowledge for Signal + Sender Keys+ (Balbas et al.). -/
@[expose] def SignalSenderKeysExec.knowledgePlus {Atom : Type u} {g : Bool}
    (exec : SignalSenderKeysExec Atom g) : Set (Term Atom) :=
  exec.signal.keys.handshakeKnowledge exec.signal.attackerAtoms
    exec.signal.bobIdRecv exec.signal.bobSpkRecv exec.signal.bobOpkRecv
    exec.senderKeys.sessionBundle ∪
  skPlusTraffic exec.senderKeys

/-! ## Section 2.3 & Section 4.2.7: Sender Keys+ Security Proofs -/

private def skPlusFullForbid {Atom : Type u} (secA secB : Atom) (sk : SenderKeysSession Atom)
    (t : Term Atom) : Prop :=
  IsSignalProtLayer secA secB t ∨
  (∃ n, DHEquiv t (sk.chainAt n)) ∨
  (∃ n, DHEquiv t (sk.keyAt n)) ∨
  (∃ n, DHEquiv t (.atom (sk.msgs n))) ∨
  (∃ n, DHEquiv t (skPlusMacKey sk n)) ∨
  (∃ n ct, DHEquiv t (.hmac (skPlusMacKey sk n) ct) ∧ ¬ DHEquiv ct (skPlusCipherAt sk n)) ∨
  (∃ n, DHEquiv t (skPlusSignKey (.atom sk.senderSk) n)) ∨
  (∃ n m, DHEquiv t (.sign (skPlusSignKey (.atom sk.senderSk) n) m) ∧
    ¬ DHEquiv m (.pair (skPlusCipherAt sk n) (skPlusMacAt sk n)))

private theorem skPlusFullForbid_not_of_tag {Atom : Type u} {secA secB : Atom}
    {sk : SenderKeysSession Atom} {t : Term Atom}
    (hno : t.tag ≠ .atom ∧ t.tag ≠ .dhExp ∧ t.tag ≠ .hkdf ∧ t.tag ≠ .hmac ∧
      t.tag ≠ .hash ∧ t.tag ≠ .sign) :
    ¬ skPlusFullForbid secA secB sk t := by
  rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨n, h⟩ | ⟨_, _, h, _⟩)
  · rcases signalProtLayer_tag h with ht | ht | ht
    · exact hno.1 ht
    · exact hno.2.1 ht
    · exact hno.2.2.1 ht
  · rcases symChainKey_tag sk.chainSeed n with ht | ht
    · exact hno.1 (h.tag_eq.trans ht)
    · exact hno.2.2.2.1 (h.tag_eq.trans ht)
  · exact hno.2.2.2.1 (h.tag_eq.trans (Term.tag_hmac _ _))
  · exact hno.1 (h.tag_eq.trans (Term.tag_atom _))
  · exact hno.2.2.2.2.1 (h.tag_eq.trans (Term.tag_hash _))
  · exact hno.2.2.2.1 (h.tag_eq.trans (Term.tag_hmac _ _))
  · rcases skPlusSignKey_tag sk.senderSk n with ht | ht
    · exact hno.1 (h.tag_eq.trans ht)
    · exact hno.2.2.2.2.1 (h.tag_eq.trans ht)
  · exact hno.2.2.2.2.2 (h.tag_eq.trans (Term.tag_sign _ _))

/-- **Section 4.2.7: Sender Keys+ Confidentiality and Authentication** (`main.tex:295,449`):
over Signal X3DH with guarded identity keys, against an active (and hence also passive) attacker —
even after long-term Signal identity keys `(aliceId, bobId)` leak — Sender Keys+ satisfies message
confidentiality, chain-key-hashed MAC authentication, and ratcheted sender signature
authentication for every message index `i`. -/
theorem senderKeysPlus_confidentiality_and_authentication {Atom : Type u}
    (exec : SignalSenderKeysExec Atom true) :
    let K := exec.knowledgePlus ∪ {.atom exec.signal.keys.aliceId, .atom exec.signal.keys.bobId}
    ∀ i : ℕ,
      ¬ Derives K (exec.senderKeys.keyAt i) ∧
      ¬ Derives K (.atom (exec.senderKeys.msgs i)) ∧
      (∀ (ct tag : Term Atom),
        Derives K ct → Derives K tag →
        MacVerif (skPlusMacKey exec.senderKeys i) ct tag →
        DHEquiv ct (skPlusCipherAt exec.senderKeys i)) ∧
      (∀ (m sig : Term Atom),
        Derives K m → Derives K sig →
        SignVerif (skPlusSignPk exec.senderKeys i) m sig →
        DHEquiv m (.pair (skPlusCipherAt exec.senderKeys i) (skPlusMacAt exec.senderKeys i))) := by
  intro K
  have hspk : DHEquiv exec.signal.bobSpkRecv exec.signal.keys.bobSpkPub :=
    signal_signed_prekey_authentic exec.signal
  have hnodup := exec.signal.keys.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true] at hnodup
  have hEkNeSpk : exec.signal.keys.aliceEk ≠ exec.signal.keys.bobSignedPrekey := hnodup.2.1.2.1
  let F :=
    skPlusFullForbid exec.signal.keys.aliceEk exec.signal.keys.bobSignedPrekey exec.senderKeys
  have hEquiv : ∀ {t₁ t₂ : Term Atom}, DHEquiv t₁ t₂ → F t₁ → F t₂ := by
    intro t₁ t₂ heq h
    rcases h with h | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, ct, h, hna⟩ | ⟨n, h⟩ |
      ⟨n, m, h, hna⟩
    · exact Or.inl (signalProtLayer_equiv heq h)
    · exact Or.inr (Or.inl ⟨n, heq.symm.trans h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, heq.symm.trans h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, heq.symm.trans h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, heq.symm.trans h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, ct, heq.symm.trans h, hna⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, heq.symm.trans h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨n, m, heq.symm.trans h, hna⟩))))))
  let S : ForbiddenSpec Atom := {
    forbid := F
    equiv_closed := hEquiv
    not_pubConst := fun _ => skPlusFullForbid_not_of_tag (by simp)
    not_gen := skPlusFullForbid_not_of_tag (by simp)
    not_pair := fun _ _ => skPlusFullForbid_not_of_tag (by simp)
    dhExp_closed := fun {b e} h => by
      rcases h with (h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) |
        ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨n, h⟩ | ⟨_, _, h, _⟩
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
      · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact absurd h (DHEquiv.not_of_tag_ne (by simp))
    hash_closed := fun {x} h => by
      rcases h with h | ⟨n, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨n, heq⟩ | ⟨_, _, heq, _⟩ |
        ⟨n, heq⟩ | ⟨_, _, heq, _⟩
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · have harg := DHEquiv.hash_inj heq
        have huns : ¬ Safe F (.pair skPlusMacKeyTag (exec.senderKeys.chainAt n)) :=
          Safe.not_pair_right (Safe.not_of_forbid (Or.inr (Or.inl ⟨n, .refl _⟩)))
        exact Safe.not_of_equiv hEquiv harg.symm huns
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · cases n with
        | zero => exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
        | succ n =>
          have harg := DHEquiv.hash_inj heq
          have huns : ¬ Safe F (.pair skPlusSigRatchetTag
              (skPlusSignKey (.atom exec.senderKeys.senderSk) n)) :=
            Safe.not_pair_right (Safe.not_of_forbid
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, .refl _⟩))))))))
          exact Safe.not_of_equiv hEquiv harg.symm huns
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    hkdf_closed := fun {salt ikm info} h => by
      rcases h with (h | h | h | ⟨d1, d2, d3, d4, heq, hd3⟩ | ⟨m, hm, heq⟩ | ⟨rk, hrk, heq⟩ |
        ⟨ck, hck, heq⟩) | ⟨n, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩ |
        ⟨n, heq⟩ | ⟨_, _, heq, _⟩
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
      · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    hmac_closed := fun {k m} h => by
      rcases h with h | ⟨n, heq⟩ | ⟨n, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨n, _, heq, _⟩ |
        ⟨n, heq⟩ | ⟨_, _, heq, _⟩
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · cases n with
        | zero => exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
        | succ n =>
          exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inl ⟨n, (DHEquiv.hmac_inj heq).1⟩)))
      · exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inl ⟨n, (DHEquiv.hmac_inj heq).1⟩)))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact Or.inl (Safe.not_of_forbid
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, (DHEquiv.hmac_inj heq).1⟩))))))
      · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    enc_closed := fun h => absurd h (skPlusFullForbid_not_of_tag (by simp))
    aeadEnc_closed := fun h => absurd h (skPlusFullForbid_not_of_tag (by simp))
    sign_closed := fun {k m} h => by
      rcases h with h | ⟨n, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩ |
        ⟨n, heq⟩ | ⟨n, _, heq, _⟩
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact Or.inl (Safe.not_of_forbid
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨n, (DHEquiv.sign_inj heq).1⟩))))))))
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
      ⟨n, h⟩ | ⟨_, h⟩ | ⟨i, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨n, h⟩ | ⟨_, _, h, _⟩)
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
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · cases n with
      | zero => exact h3 (DHEquiv.atom_inj h)
      | succ _ => exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hPubSafe : ∀ x : Term Atom, Safe S.forbid (.pubKey x) := by
    intro x; rw [Safe.dhExp_eq]
    rintro ((h | h | h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) |
      ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨n, h⟩ | ⟨_, _, h, _⟩)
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
    · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
      · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact absurd (h.tag_eq.trans ht) (by simp)
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hK : ∀ t ∈ K, Safe S.forbid t := by
    intro t ht
    rcases ht with (((⟨a, ha, rfl⟩ | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      ⟨j, rfl | rfl | rfl | rfl⟩) | (rfl | rfl)
    · exact hAtomSafe a
        (fun h => exec.signal.attacker_disjoint exec.signal.keys.aliceEk (by simp) (h ▸ ha))
        (fun h => exec.signal.attacker_disjoint exec.signal.keys.bobSignedPrekey (by simp) (h ▸ ha))
        (fun h => exec.sk_disjoint_attacker.1 (h ▸ ha))
        (fun h => exec.sk_disjoint_attacker.2.1 (h ▸ ha))
        (fun i h => exec.sk_disjoint_attacker.2.2 i (h ▸ ha))
    · exact hPubSafe _
    · exact hPubSafe _
    · refine Safe.sign_of_not_forbid ?_
      rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨n, h⟩ | ⟨n, _, h, _⟩)
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · cases n with
        | zero =>
          exact exec.sk_disjoint_signal.1 (DHEquiv.atom_inj (DHEquiv.sign_inj h).1 ▸ by simp)
        | succ _ => exact DHEquiv.not_of_tag_ne (by simp) (DHEquiv.sign_inj h).1
    · exact hPubSafe _
    · exact hPubSafe _
    · exact hPubSafe _
    · exact Safe.aeadEnc_of_unsafe_key (skPlusFullForbid_not_of_tag (by simp))
        (Safe.not_of_forbid (Or.inl hMkProt))
    · exact Safe.enc_of_unsafe_key (skPlusFullForbid_not_of_tag (by simp))
        (Safe.not_of_forbid (Or.inr (Or.inr (Or.inl ⟨j, .refl _⟩))))
    · rw [skPlusMacAt, Safe.hmac_eq]
      rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨n, ct, h, hna⟩ | ⟨n, h⟩ | ⟨_, _, h, _⟩)
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · cases n with
        | zero => exact DHEquiv.not_of_tag_ne (by simp) h
        | succ m =>
          rcases symChainKey_tag exec.senderKeys.chainSeed m with ht | ht
          · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.trans ht) (by simp)
          · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.trans ht) (by simp)
      · rcases symChainKey_tag exec.senderKeys.chainSeed _ with ht | ht
        · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.trans ht) (by simp)
        · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · obtain ⟨hk, hct⟩ := DHEquiv.hmac_inj h
        have hjn : j = n :=
          symChainKey_inj_of_dhEquiv (DHEquiv.pair_inj (DHEquiv.hash_inj hk)).2
        subst hjn
        exact hna hct.symm
      · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
    · rw [skPlusSigAt, Safe.sign_eq]
      rintro (h | ⟨n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨n, h⟩ | ⟨n, m, h, hna⟩)
      · rcases signalProtLayer_tag h with ht | ht | ht <;> simp at ht
      · rcases symChainKey_tag exec.senderKeys.chainSeed n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · rcases skPlusSignKey_tag exec.senderKeys.senderSk n with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · obtain ⟨hk, hm⟩ := DHEquiv.sign_inj h
        have hjn : j = n := skPlusSignKey_inj_of_dhEquiv hk
        subst hjn
        exact hna hm.symm
    · exact hPubSafe _
    · exact hAtomSafe _ hnodup.1.1 hnodup.1.2.2.1
        (fun h => exec.sk_disjoint_signal.1 (h ▸ by simp))
        (fun h => exec.sk_disjoint_signal.2.1 (h ▸ by simp))
        (fun i h => exec.sk_disjoint_signal.2.2 i (h ▸ by simp))
    · exact hAtomSafe _ (fun h => hnodup.2.1.1 h.symm) hnodup.2.2.1.1
        (fun h => exec.sk_disjoint_signal.1 (h ▸ by simp))
        (fun h => exec.sk_disjoint_signal.2.1 (h ▸ by simp))
        (fun i h => exec.sk_disjoint_signal.2.2 i (h ▸ by simp))
  intro i
  refine ⟨S.not_derives hK (Or.inr (Or.inr (Or.inl ⟨i, .refl _⟩))),
    S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, .refl _⟩)))), ?_, ?_⟩
  · intro ct tag _ htag hver
    exact S.macVerif_authorized
      (Authorized := fun c => DHEquiv c (skPlusCipherAt exec.senderKeys i)) hK
      (fun c hna => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, c, .refl _, hna⟩))))))
      htag hver
  · intro m sig _ hsig hver
    exact S.signVerif_authorized
      (Authorized := fun u =>
        DHEquiv u (.pair (skPlusCipherAt exec.senderKeys i) (skPlusMacAt exec.senderKeys i))) hK
      (fun u hna =>
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, u, .refl _, hna⟩)))))))
      hsig hver

/-- **Section 2.3 & 4.2.7: Sender Keys+ Authentication Forward Secrecy** (`main.tex:295,449`):
even if at future index `j > i` the attacker compromises the current ratcheted signing key `sk_j`,
the current chain key `ck_j`, AND even the past message encryption key `mk_i`, the attacker STILL
cannot derive `skPlusMacKey i` or `sk_i`, and cannot forge either a valid MAC under
`skPlusMacKey i` or a valid signature under `skPlusSignPk i` for any past message index `i < j`. -/
theorem senderKeysPlus_authentication_forward_secrecy {Atom : Type u}
    (sk : SenderKeysSession Atom) (attackerAtoms : Set Atom)
    (hdisj : sk.DisjointFromSet attackerAtoms) {i j : ℕ} (hij : i < j) :
    let K : Set (Term Atom) :=
      (Term.atom '' attackerAtoms) ∪ skPlusTraffic sk ∪
      {skPlusSignKey (.atom sk.senderSk) j, sk.chainAt j, sk.keyAt i}
    ¬ Derives K (skPlusMacKey sk i) ∧
    (∀ (ct tag : Term Atom),
      Derives K ct → Derives K tag →
      MacVerif (skPlusMacKey sk i) ct tag →
      DHEquiv ct (skPlusCipherAt sk i)) ∧
    ¬ Derives K (skPlusSignKey (.atom sk.senderSk) i) ∧
    (∀ (m sig : Term Atom),
      Derives K m → Derives K sig →
      SignVerif (skPlusSignPk sk i) m sig →
      DHEquiv m (.pair (skPlusCipherAt sk i) (skPlusMacAt sk i))) := by
  intro K
  let F : Term Atom → Prop := fun t =>
    (∃ n < j, DHEquiv t (sk.chainAt n)) ∨
    DHEquiv t (skPlusMacKey sk i) ∨
    (∃ ct, DHEquiv t (.hmac (skPlusMacKey sk i) ct) ∧ ¬ DHEquiv ct (skPlusCipherAt sk i)) ∨
    (∃ n < j, DHEquiv t (skPlusSignKey (.atom sk.senderSk) n)) ∨
    (∃ m, DHEquiv t (.sign (skPlusSignKey (.atom sk.senderSk) i) m) ∧
      ¬ DHEquiv m (.pair (skPlusCipherAt sk i) (skPlusMacAt sk i)))
  have hEquiv : ∀ {t₁ t₂ : Term Atom}, DHEquiv t₁ t₂ → F t₁ → F t₂ := by
    intro t₁ t₂ heq h
    rcases h with ⟨n, hn, h⟩ | h | ⟨ct, h, hna⟩ | ⟨n, hn, h⟩ | ⟨m, h, hna⟩
    · exact Or.inl ⟨n, hn, heq.symm.trans h⟩
    · exact Or.inr (Or.inl (heq.symm.trans h))
    · exact Or.inr (Or.inr (Or.inl ⟨ct, heq.symm.trans h, hna⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, heq.symm.trans h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, heq.symm.trans h, hna⟩)))
  have hnotTag : ∀ {t : Term Atom},
      t.tag ≠ .atom → t.tag ≠ .hmac → t.tag ≠ .hash → t.tag ≠ .sign → ¬ F t := by
    intro t ha hhm hha hs h
    rcases h with ⟨n, _, h⟩ | h | ⟨_, h, _⟩ | ⟨n, _, h⟩ | ⟨_, h, _⟩
    · rcases symChainKey_tag sk.chainSeed n with ht | ht
      · exact ha (h.tag_eq.trans ht)
      · exact hhm (h.tag_eq.trans ht)
    · exact hha (h.tag_eq.trans (Term.tag_hash _))
    · exact hhm (h.tag_eq.trans (Term.tag_hmac _ _))
    · rcases skPlusSignKey_tag sk.senderSk n with ht | ht
      · exact ha (h.tag_eq.trans ht)
      · exact hha (h.tag_eq.trans ht)
    · exact hs (h.tag_eq.trans (Term.tag_sign _ _))
  let S : ForbiddenSpec Atom := {
    forbid := F
    equiv_closed := hEquiv
    not_pubConst := fun _ => hnotTag (by simp) (by simp) (by simp) (by simp)
    not_gen := hnotTag (by simp) (by simp) (by simp) (by simp)
    not_pair := fun _ _ => hnotTag (by simp) (by simp) (by simp) (by simp)
    dhExp_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp) (by simp))
    hash_closed := fun {x} h => by
      rcases h with ⟨n, _, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨n, hn, heq⟩ | ⟨_, heq, _⟩
      · rcases symChainKey_tag sk.chainSeed n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · have harg := DHEquiv.hash_inj heq
        have huns : ¬ Safe F (.pair skPlusMacKeyTag (sk.chainAt i)) :=
          Safe.not_pair_right (Safe.not_of_forbid (Or.inl ⟨i, hij, .refl _⟩))
        exact Safe.not_of_equiv hEquiv harg.symm huns
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · cases n with
        | zero => exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
        | succ n =>
          have harg := DHEquiv.hash_inj heq
          have huns : ¬ Safe F (.pair skPlusSigRatchetTag (skPlusSignKey (.atom sk.senderSk) n)) :=
            Safe.not_pair_right (Safe.not_of_forbid
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, by omega, .refl _⟩)))))
          exact Safe.not_of_equiv hEquiv harg.symm huns
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    hkdf_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp) (by simp))
    hmac_closed := fun {k m} h => by
      rcases h with ⟨n, hn, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨n, _, heq⟩ | ⟨_, heq, _⟩
      · cases n with
        | zero => exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
        | succ n =>
          exact Or.inl (Safe.not_of_forbid (Or.inl ⟨n, by omega, (DHEquiv.hmac_inj heq).1⟩))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact Or.inl (Safe.not_of_forbid (Or.inr (Or.inl (DHEquiv.hmac_inj heq).1)))
      · rcases skPlusSignKey_tag sk.senderSk n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    enc_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp) (by simp))
    aeadEnc_closed := fun h => absurd h (hnotTag (by simp) (by simp) (by simp) (by simp))
    sign_closed := fun {k m} h => by
      rcases h with ⟨n, _, heq⟩ | heq | ⟨_, heq, _⟩ | ⟨n, _, heq⟩ | ⟨_, heq, _⟩
      · rcases symChainKey_tag sk.chainSeed n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
      · rcases skPlusSignKey_tag sk.senderSk n with ht | ht
        · exact absurd (heq.tag_eq.trans ht) (by simp)
        · exact absurd (heq.tag_eq.trans ht) (by simp)
      · exact Or.inl (Safe.not_of_forbid
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hij, (DHEquiv.sign_inj heq).1⟩)))))
  }
  have hAtomSafe : ∀ a : Atom, a ≠ sk.chainSeed → a ≠ sk.senderSk → Safe S.forbid (.atom a) := by
    intro a h1 h2; rw [Safe.atom_eq]
    rintro (⟨n, _, h⟩ | h | ⟨_, h, _⟩ | ⟨n, _, h⟩ | ⟨_, h, _⟩)
    · cases n with
      | zero => exact h1 (DHEquiv.atom_inj h)
      | succ _ => exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
    · cases n with
      | zero => exact h2 (DHEquiv.atom_inj h)
      | succ _ => exact DHEquiv.not_of_tag_ne (by simp) h
    · exact DHEquiv.not_of_tag_ne (by simp) h
  have hK : ∀ t ∈ K, Safe S.forbid t := by
    intro t ht
    rcases ht with ((⟨a, ha, rfl⟩ | ⟨n, rfl | rfl | rfl | rfl⟩) | (rfl | rfl | rfl))
    · exact hAtomSafe a (fun h => hdisj.2.1 (h ▸ ha)) (fun h => hdisj.1 (h ▸ ha))
    · rw [skPlusCipherAt, Safe.enc_eq]
      exact ⟨hnotTag (by simp) (by simp) (by simp) (by simp), fun _ =>
        hAtomSafe _ (sk.msgs_disjoint_keys n).2 (sk.msgs_disjoint_keys n).1⟩
    · rw [skPlusMacAt, Safe.hmac_eq]
      rintro (⟨m, _, h⟩ | h | ⟨ct, h, hna⟩ | ⟨m, _, h⟩ | ⟨_, h, _⟩)
      · cases m with
        | zero => exact DHEquiv.not_of_tag_ne (by simp) h
        | succ m' =>
          rcases symChainKey_tag sk.chainSeed m' with ht | ht
          · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.trans ht) (by simp)
          · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · obtain ⟨hk, hct⟩ := DHEquiv.hmac_inj h
        have hni : n = i :=
          symChainKey_inj_of_dhEquiv (DHEquiv.pair_inj (DHEquiv.hash_inj hk)).2
        subst hni
        exact hna hct.symm
      · rcases skPlusSignKey_tag sk.senderSk m with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
    · rw [skPlusSigAt, Safe.sign_eq]
      rintro (⟨m, _, h⟩ | h | ⟨_, h, _⟩ | ⟨m, _, h⟩ | ⟨u, h, hna⟩)
      · rcases symChainKey_tag sk.chainSeed m with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · rcases skPlusSignKey_tag sk.senderSk m with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · obtain ⟨hk, hu⟩ := DHEquiv.sign_inj h
        have hni : n = i := skPlusSignKey_inj_of_dhEquiv hk
        subst hni
        exact hna hu.symm
    · rw [skPlusSignPk, Safe.dhExp_eq]; exact hnotTag (by simp) (by simp) (by simp) (by simp)
    · cases j with
      | zero => omega
      | succ j' =>
        rw [skPlusSignKey_succ, Safe.hash_eq]
        rintro (⟨m, _, h⟩ | h | ⟨_, h, _⟩ | ⟨m, hm, h⟩ | ⟨_, h, _⟩)
        · rcases symChainKey_tag sk.chainSeed m with ht | ht
          · exact absurd (h.tag_eq.trans ht) (by simp)
          · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (DHEquiv.pubConst_inj (DHEquiv.pair_inj (DHEquiv.hash_inj h)).1) (by decide)
        · exact DHEquiv.not_of_tag_ne (by simp) h
        · have heq := skPlusSignKey_inj_of_dhEquiv
            (show DHEquiv (skPlusSignKey (.atom sk.senderSk) (j' + 1))
              (skPlusSignKey (.atom sk.senderSk) m) from h)
          omega
        · exact DHEquiv.not_of_tag_ne (by simp) h
    · cases j with
      | zero => omega
      | succ j' =>
        refine Safe.hmac_of_not_forbid ?_
        rintro (⟨m, hm, h⟩ | h | ⟨_, h, _⟩ | ⟨m, _, h⟩ | ⟨_, h, _⟩)
        · have heq := symChainKey_inj_of_dhEquiv
            (show DHEquiv (symChainKey (.atom sk.chainSeed) (j' + 1)) (sk.chainAt m) from h)
          omega
        · exact DHEquiv.not_of_tag_ne (by simp) h
        · rcases symChainKey_tag sk.chainSeed j' with ht | ht
          · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.symm.trans ht) (by simp)
          · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.symm.trans ht) (by simp)
        · rcases skPlusSignKey_tag sk.senderSk m with ht | ht
          · exact absurd (h.tag_eq.trans ht) (by simp)
          · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact DHEquiv.not_of_tag_ne (by simp) h
    · refine Safe.hmac_of_not_forbid ?_
      rintro (⟨m, _, h⟩ | h | ⟨_, h, _⟩ | ⟨m, _, h⟩ | ⟨_, h, _⟩)
      · cases m with
        | zero => exact DHEquiv.not_of_tag_ne (by simp) h
        | succ _ => exact absurd (DHEquiv.pubConst_inj (DHEquiv.hmac_inj h).2) (by decide)
      · exact DHEquiv.not_of_tag_ne (by simp) h
      · rcases symChainKey_tag sk.chainSeed i with ht | ht
        · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.symm.trans ht) (by simp)
        · exact absurd ((DHEquiv.hmac_inj h).1.tag_eq.symm.trans ht) (by simp)
      · rcases skPlusSignKey_tag sk.senderSk m with ht | ht
        · exact absurd (h.tag_eq.trans ht) (by simp)
        · exact absurd (h.tag_eq.trans ht) (by simp)
      · exact DHEquiv.not_of_tag_ne (by simp) h
  refine ⟨S.not_derives hK (Or.inr (Or.inl (.refl _))), ?_,
    S.not_derives hK (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hij, .refl _⟩)))), ?_⟩
  · intro ct tag _ htag hver
    exact S.macVerif_authorized (Authorized := fun c => DHEquiv c (skPlusCipherAt sk i)) hK
      (fun c hna => Or.inr (Or.inr (Or.inl ⟨c, .refl _, hna⟩))) htag hver
  · intro m sig _ hsig hver
    exact S.signVerif_authorized
      (Authorized := fun u => DHEquiv u (.pair (skPlusCipherAt sk i) (skPlusMacAt sk i))) hK
      (fun u hna => Or.inr (Or.inr (Or.inr (Or.inr ⟨u, .refl _, hna⟩)))) hsig hver

/-! ## Master Comparative Theorems: Olm+Megolm vs. Signal+Sender Keys (`main.tex:167,453,476`) -/

/-- **Main Comparative Separation Theorem** (`main.tex:167,453`): when Olm pre-keys are NOT signed,
the post-compromise security of Olm+Megolm under long-term identity key compromise is strictly
weaker than Signal+Sender Keys:
1. For any Olm+Megolm keys (`guardedIds = true, signedPrekey = false`), there exists an active
   attacker execution where compromising Bob's identity key breaks confidentiality of EVERY
   Megolm message (`∀ n`).
2. For EVERY active attacker execution of Signal+Sender Keys (`guardedIds = true`), compromising
   BOTH Alice's and Bob's identity keys preserves confidentiality and authentication of EVERY
   Sender Keys message (`∀ n`). -/
theorem olm_megolm_unsigned_strictly_weaker_than_signal_senderKeys {Atom : Type u}
    (olmKeys : OlmKeys Atom) (megolm : MegolmSession Atom)
    (hdisjOlm : megolm.DisjointFromOlm olmKeys) (mPk : Atom)
    (hdisjAttOlm : olmKeys.DisjointFrom {mPk}) (hdisjAttMeg : megolm.DisjointFromSet {mPk}) :
    (∃ exec : OlmMegolmExec Atom true false,
      exec.olm.keys = olmKeys ∧ exec.megolm = megolm ∧
      ∀ n : ℕ, Derives (exec.knowledge ∪ {.atom olmKeys.bobId}) (.atom (megolm.msgs n))) ∧
    (∀ exec : SignalSenderKeysExec Atom true,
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
        ∃ j : ℕ, DHEquiv ct (exec.senderKeys.cipherAt j))) := by
  obtain ⟨exec, hkeys, hmeg, _, _, _, _, hall⟩ :=
    olm_id_compromise_without_signing_breaks_megolm olmKeys megolm hdisjOlm mPk
      hdisjAttOlm hdisjAttMeg
  exact ⟨⟨exec, hkeys, hmeg, fun n => (hall n).2⟩, signal_id_compromise_preserves_senderKeys⟩

/-- **Comparative Parity Theorem Under Signed Olm Pre-Keys** (`main.tex:167,476`): when Olm
pre-keys ARE signed (`signedPrekey = true`, as required by the Matrix specification), Olm+Megolm
matches Signal+Sender Keys under active attackers and long-term identity key compromise: both
preserve confidentiality and authentication of every group key and message. -/
theorem olm_megolm_signed_matches_signal_senderKeys {Atom : Type u}
    (omExec : OlmMegolmExec Atom true true) (ssExec : SignalSenderKeysExec Atom true) :
    (let Km := omExec.knowledge ∪ {.atom omExec.olm.keys.aliceId, .atom omExec.olm.keys.bobId}
     (∀ i : ℕ,
       ¬ Derives Km (omExec.megolm.keyAt i) ∧
       ¬ Derives Km (.atom (omExec.megolm.msgs i)) ∧
       ∀ (ct pt : Term Atom),
         Derives Km ct →
         AeadAccepts (omExec.megolm.keyAt i) (megolmAd i) ct pt →
         DHEquiv pt (.atom (omExec.megolm.msgs i))) ∧
     (∀ (ct sig : Term Atom),
       Derives Km ct → Derives Km sig →
       SignVerif omExec.megolm.senderPk ct sig →
       ∃ j : ℕ, DHEquiv ct (omExec.megolm.cipherAt j))) ∧
    (let Ks := ssExec.knowledge ∪ {.atom ssExec.signal.keys.aliceId, .atom ssExec.signal.keys.bobId}
     (∀ i : ℕ,
       ¬ Derives Ks (ssExec.senderKeys.keyAt i) ∧
       ¬ Derives Ks (.atom (ssExec.senderKeys.msgs i)) ∧
       ∀ (ct pt : Term Atom),
         Derives Ks ct →
         AeadAccepts (ssExec.senderKeys.keyAt i) (skAd i) ct pt →
         DHEquiv pt (.atom (ssExec.senderKeys.msgs i))) ∧
     (∀ (ct sig : Term Atom),
       Derives Ks ct → Derives Ks sig →
       SignVerif ssExec.senderKeys.senderPk ct sig →
       ∃ j : ℕ, DHEquiv ct (ssExec.senderKeys.cipherAt j))) :=
  ⟨matrix_signed_prekeys_unaffected omExec, signal_id_compromise_preserves_senderKeys ssExec⟩

/-! ## Non-Vacuity Witness -/

/-- Concrete intended-domain witness over `ℕ` verifying both
`senderKeysPlus_confidentiality_and_authentication` and
`senderKeysPlus_authentication_forward_secrecy`. -/
theorem senderKeysPlus_nonvacuity_witness :
    ∃ exec : SignalSenderKeysExec ℕ true,
      ¬ Derives
          (exec.knowledgePlus ∪ {.atom exec.signal.keys.aliceId, .atom exec.signal.keys.bobId})
          (.atom (exec.senderKeys.msgs 0)) ∧
      ¬ Derives
          ((Term.atom '' exec.signal.attackerAtoms) ∪ skPlusTraffic exec.senderKeys ∪
            {skPlusSignKey (.atom exec.senderKeys.senderSk) 1,
             exec.senderKeys.chainAt 1, exec.senderKeys.keyAt 0})
          (skPlusSignKey (.atom exec.senderKeys.senderSk) 0) := by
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
  exact ⟨exec, (senderKeysPlus_confidentiality_and_authentication exec 0).2.1,
    (senderKeysPlus_authentication_forward_secrecy sk {15} hAttSk (show 0 < 1 by omega)).2.2.1⟩

end Papers.arxiv_2408_12743
