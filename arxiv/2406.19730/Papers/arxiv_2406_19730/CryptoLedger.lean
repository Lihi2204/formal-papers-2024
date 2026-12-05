module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saiyam Sakhuja, S. Balakrishnan,
   "Quantum-Enhanced Secure Approval Voting Protocol", arXiv:2406.19730,
   https://arxiv.org/abs/2406.19730. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Binary One-Time Pad Encryption and Hash-Linked Quantum Blockchain

This module formalizes the classical-key cryptographic primitives and hash-linked ledger used in
Sections 2–3 of Saiyam Sakhuja and S. Balakrishnan,
*"Quantum-Enhanced Secure Approval Voting Protocol"* (`arXiv:2406.19730`,
`main.tex:113–145, 153–159`):

## Main definitions

* `KeyWord`, `otpEncrypt`, `otpDecrypt`: length-`m` QRNG binary key encryption (`K_{AB}`, `K_{AC}`)
  via bitwise XOR on `Fin m → ZMod 2` (`main.tex:114, 125–126, 142, 144`).
* `BlockNode`, `chainTipHash`, `IsValidChain`: blockchain nodes storing
  `(signingDetails, voterHashID, timestamp, prevHash)` (`main.tex:139`) and hash-linked chain
  validity.

## Main results

* `otpDecrypt_otpEncrypt`, `otpEncrypt_key_bijective`, `otpEncrypt_perfect_secrecy`,
  `qrngKeyScheme`, `qrngKeyScheme_ciphertextDist_uniform`, `qrngKeyScheme_perfectlySecret`:
  exact recovery and Shannon perfect secrecy (`Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad`).
* `isValidChain_append_node`, `validChain_unique_of_injective_hash`,
  `validChain_tamper_changes_tip`: hash-chain append preservation and tamper-evidence under a
  collision-free block hash function.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_19730

/-! ### 1. QRNG binary key one-time pad encryption (`K_{AB}`, `K_{AC}`) -/

/-- A binary string of length `m` (used for QRNG secret keys `K_{AB}`, `K_{AC}` and messages;
`main.tex:114`). -/
abbrev KeyWord (m : ℕ) := Fin m → ZMod 2

/-- Bitwise XOR one-time pad encryption with binary key `k : KeyWord m`. -/
def otpEncrypt {m : ℕ} (k msg : KeyWord m) : KeyWord m := msg + k

/-- Bitwise XOR one-time pad decryption with binary key `k : KeyWord m`. -/
def otpDecrypt {m : ℕ} (k ct : KeyWord m) : KeyWord m := ct + k

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma keyWord_add_self {m : ℕ} (x : KeyWord m) : x + x = 0 := by
  funext i
  exact zmod_two_add_self (x i)

/-- Exact decryption recovery for QRNG binary key encryption (`main.tex:125–126, 142–144`). -/
@[simp]
theorem otpDecrypt_otpEncrypt {m : ℕ} (k msg : KeyWord m) :
    otpDecrypt k (otpEncrypt k msg) = msg := by
  simp only [otpDecrypt, otpEncrypt, add_assoc, keyWord_add_self, add_zero]

/-- Re-encrypting a decrypted ciphertext recovers the ciphertext. -/
@[simp]
theorem otpEncrypt_otpDecrypt {m : ℕ} (k ct : KeyWord m) :
    otpEncrypt k (otpDecrypt k ct) = ct := by
  simp only [otpEncrypt, otpDecrypt, add_assoc, keyWord_add_self, add_zero]

/-- For a fixed plaintext `msg`, the encryption map `k ↦ otpEncrypt k msg` is a bijection on
`KeyWord m`. -/
theorem otpEncrypt_key_bijective {m : ℕ} (msg : KeyWord m) :
    Function.Bijective (fun k : KeyWord m ↦ otpEncrypt k msg) := by
  refine ⟨?_, ?_⟩
  · intro k₁ k₂ h
    have h1 : msg + k₁ = msg + k₂ := h
    exact add_left_cancel h1
  · intro ct
    refine ⟨msg + ct, ?_⟩
    simp only [otpEncrypt, ← add_assoc, keyWord_add_self, zero_add]

/-- Shannon perfect secrecy: for any plaintext `msg` and ciphertext `ct`, there is a unique key
`k ∈ KeyWord m` satisfying `otpEncrypt k msg = ct` (hence under a uniform QRNG key distribution,
every plaintext induces the identical uniform distribution over ciphertexts). -/
theorem otpEncrypt_perfect_secrecy {m : ℕ} (msg ct : KeyWord m) :
    (Finset.univ.filter fun k : KeyWord m ↦ otpEncrypt k msg = ct).card = 1 := by
  have hset : (Finset.univ.filter fun k : KeyWord m ↦ otpEncrypt k msg = ct) = {msg + ct} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    unfold otpEncrypt
    constructor
    · intro h
      calc k = (msg + msg) + k := by rw [keyWord_add_self, zero_add]
        _ = msg + (msg + k) := by rw [add_assoc]
        _ = msg + ct := by rw [h]
    · intro h
      rw [h, ← add_assoc, keyWord_add_self, zero_add]
  rw [hset, Finset.card_singleton]

/-- Equidistribution form of perfect secrecy: any two plaintexts `msg₁, msg₂` have the exact same
number of keys mapping them to any given ciphertext `ct`. -/
theorem otpEncrypt_plaintext_indistinguishable {m : ℕ} (msg₁ msg₂ ct : KeyWord m) :
    (Finset.univ.filter fun k : KeyWord m ↦ otpEncrypt k msg₁ = ct).card =
      (Finset.univ.filter fun k : KeyWord m ↦ otpEncrypt k msg₂ = ct).card := by
  rw [otpEncrypt_perfect_secrecy, otpEncrypt_perfect_secrecy]

/-- Canonical `Cslib` one-time pad encryption scheme over `l`-bit binary keys (`K_{AB}`, `K_{AC}`;
`main.tex:114, 125–126, 142–144`). -/
noncomputable abbrev qrngKeyScheme (l : ℕ) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp l

/-- Under a uniformly random QRNG `l`-bit key, the ciphertext distribution of `qrngKeyScheme l` is
uniform over `BitVec l` (`Cslib.Crypto.Protocols.PerfectSecrecy.otp_ciphertextDist_eq_uniform`). -/
theorem qrngKeyScheme_ciphertextDist_uniform (l : ℕ) (m : BitVec l) :
    (qrngKeyScheme l).ciphertextDist m = Cslib.Probability.PMF.uniformOfFintype (BitVec l) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_ciphertextDist_eq_uniform l m

/-- Shannon perfect secrecy of the QRNG binary key encryption scheme (`K_{AB}`, `K_{AC}`),
directly recalling `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`. -/
theorem qrngKeyScheme_perfectlySecret (l : ℕ) : (qrngKeyScheme l).PerfectlySecret :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret l

/-! ### 2. Hash-linked quantum blockchain ledger -/

/-- A node appended to the voting blockchain by `Charlie_i` (`main.tex:139`): contains Alice's
signing details, Alice's hash ID, a timestamp, and the hash of the previous node, while omitting
the vote message itself (`main.tex:158`). -/
@[ext]
structure BlockNode (Hash Sig Time : Type*) where
  /-- Alice's signing procedure details communicated to `Charlie_i`. -/
  signingDetails : Sig
  /-- Alice's hashed voter identifier. -/
  voterHashID : Hash
  /-- Timestamp recorded upon node addition. -/
  timestamp : Time
  /-- Hash of the preceding blockchain node (or genesis hash for the first node). -/
  prevHash : Hash

/-- Tip hash of a blockchain stored newest-first (`head :: tail`), returning `genesis` on the
empty chain. -/
def chainTipHash {Hash Sig Time : Type*}
    (blockHash : BlockNode Hash Sig Time → Hash) (genesis : Hash) :
    List (BlockNode Hash Sig Time) → Hash
  | [] => genesis
  | b :: _ => blockHash b

/-- Tip hash of the empty chain is `genesis`. -/
@[simp]
theorem chainTipHash_nil {Hash Sig Time : Type*}
    (blockHash : BlockNode Hash Sig Time → Hash) (genesis : Hash) :
    chainTipHash blockHash genesis [] = genesis := by rfl

/-- Tip hash of a nonempty chain `b :: bs` is `blockHash b`. -/
@[simp]
theorem chainTipHash_cons {Hash Sig Time : Type*}
    (blockHash : BlockNode Hash Sig Time → Hash) (genesis : Hash)
    (b : BlockNode Hash Sig Time) (bs : List (BlockNode Hash Sig Time)) :
    chainTipHash blockHash genesis (b :: bs) = blockHash b := by rfl

/-- Hash-link validity of a blockchain stored newest-first: each node's `prevHash` equals the
tip hash of the immediately preceding chain. -/
def IsValidChain {Hash Sig Time : Type*}
    (blockHash : BlockNode Hash Sig Time → Hash) (genesis : Hash) :
    List (BlockNode Hash Sig Time) → Prop
  | [] => True
  | b :: bs => b.prevHash = chainTipHash blockHash genesis bs ∧ IsValidChain blockHash genesis bs

/-- The empty chain is valid. -/
@[simp]
theorem isValidChain_nil {Hash Sig Time : Type*}
    (blockHash : BlockNode Hash Sig Time → Hash) (genesis : Hash) :
    IsValidChain blockHash genesis [] := trivial

/-- Appending a new node linked to `chainTipHash` preserves blockchain validity (`main.tex:139`). -/
theorem isValidChain_append_node {Hash Sig Time : Type*}
    (blockHash : BlockNode Hash Sig Time → Hash) (genesis : Hash)
    {bs : List (BlockNode Hash Sig Time)} (hvalid : IsValidChain blockHash genesis bs)
    (sig : Sig) (hID : Hash) (ts : Time) :
    IsValidChain blockHash genesis
      (⟨sig, hID, ts, chainTipHash blockHash genesis bs⟩ :: bs) :=
  ⟨rfl, hvalid⟩

/-- Blockchain tamper-evidence (`main.tex:139–141, 156`): if `blockHash` is injective
(collision-free) and `genesis` does not lie in the image of `blockHash`, then any two valid
chains sharing the same tip hash are identical node-for-node. -/
theorem validChain_unique_of_injective_hash {Hash Sig Time : Type*}
    {blockHash : BlockNode Hash Sig Time → Hash} {genesis : Hash}
    (hinj : Function.Injective blockHash)
    (hgen : ∀ b, blockHash b ≠ genesis) :
    ∀ {c₁ c₂ : List (BlockNode Hash Sig Time)},
      IsValidChain blockHash genesis c₁ →
      IsValidChain blockHash genesis c₂ →
      chainTipHash blockHash genesis c₁ = chainTipHash blockHash genesis c₂ →
      c₁ = c₂
  | [], [], _, _, _ => rfl
  | [], b₂ :: _, _, _, htip => (hgen b₂ htip.symm).elim
  | b₁ :: _, [], _, _, htip => (hgen b₁ htip).elim
  | b₁ :: t₁, b₂ :: t₂, ⟨hp₁, hv₁⟩, ⟨hp₂, hv₂⟩, htip => by
    have hb : b₁ = b₂ := hinj htip
    subst hb
    have htail : t₁ = t₂ :=
      validChain_unique_of_injective_hash hinj hgen hv₁ hv₂ (hp₁.symm.trans hp₂)
    rw [htail]

/-- Corollary: altering any node in a valid chain strictly changes its tip hash under a
collision-free block hash. -/
theorem validChain_tamper_changes_tip {Hash Sig Time : Type*}
    {blockHash : BlockNode Hash Sig Time → Hash} {genesis : Hash}
    (hinj : Function.Injective blockHash)
    (hgen : ∀ b, blockHash b ≠ genesis)
    {c₁ c₂ : List (BlockNode Hash Sig Time)}
    (hv₁ : IsValidChain blockHash genesis c₁)
    (hv₂ : IsValidChain blockHash genesis c₂)
    (hne : c₁ ≠ c₂) :
    chainTipHash blockHash genesis c₁ ≠ chainTipHash blockHash genesis c₂ :=
  fun htip ↦ hne (validChain_unique_of_injective_hash hinj hgen hv₁ hv₂ htip)

end Papers.arxiv_2406_19730
