module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Adrián Lizama-Pérez, "Introducing a
   Novel Quantum-Resistant Secret Key Establishment Method", arXiv:2403.00992 (v1),
   https://arxiv.org/abs/2403.00992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Key-Size Formulas and Bit-Length Bounds

This module formalizes the bit-length definitions, residue-ring bit-width bounds, and concrete
bit and byte key-size instantiations for the key establishment scheme of Luis Adrián
Lizama-Pérez (`arXiv:2403.00992v1`).

## Main declarations

* `bitLength`, `bitLength_def`: bit length `Nat.clog 2 p` of a natural-number modulus `p`.
* `secretKeyBits`, `secretKeyBits_def`: shared secret key bit length `bitLength p`.
* `publicKeyBits`, `publicKeyBits_def`: public key bit length `2 * bitLength p`.
* `privateKeyBits`, `privateKeyBits_def`: private key bit length `3 * bitLength p`.
* `bitsToBytes`, `bitsToBytes_def`: conversion from bits to whole 8-bit bytes.
* `lt_two_pow_bitLength`, `two_pow_pred_lt_bitLength`: power-of-two bounds for `bitLength p`.
* `zmod_val_lt_two_pow_bitLength`, `zmod_pred_val_lt_two_pow_bitLength`: bit-width bounds for
  canonical representatives in `ZMod p` and `ZMod (p - 1)`.
* `keySizes_of_bitLength`, `keySizes_128`, `keySizes_256`, `keyBytes_256`, `keySizes_512`:
  parametric and concrete bit- and byte-size evaluations.
* `bitLength_mersenne17`, `bitLength_257`: concrete prime bit-length witnesses.

## Source correspondence

* Key-size formulas and parametric/concrete bit and byte evaluations: Section "Key Sizes" of
  `SECRET.tex` (`arXiv:2403.00992v1`).
-/

@[expose] public section

namespace Papers.arxiv_2403_00992

/-- The bit length of a natural-number modulus `p`, defined as `Nat.clog 2 p`, the least
natural number `k` satisfying `p ≤ 2 ^ k`. -/
def bitLength (p : ℕ) : ℕ :=
  Nat.clog 2 p

/-- Unfolding lemma for `bitLength`. -/
theorem bitLength_def (p : ℕ) : bitLength p = Nat.clog 2 p :=
  rfl

/-- The shared secret key size in bits for a modulus `p`, equal to `bitLength p`. -/
def secretKeyBits (p : ℕ) : ℕ :=
  bitLength p

/-- Unfolding lemma for `secretKeyBits`. -/
theorem secretKeyBits_def (p : ℕ) : secretKeyBits p = bitLength p :=
  rfl

/-- The public key size in bits for a modulus `p`, equal to `2 * bitLength p` for the pair
of public elements in `ZMod p`. -/
def publicKeyBits (p : ℕ) : ℕ :=
  2 * bitLength p

/-- Unfolding lemma for `publicKeyBits`. -/
theorem publicKeyBits_def (p : ℕ) : publicKeyBits p = 2 * bitLength p :=
  rfl

/-- The private key size in bits for a modulus `p`, equal to `3 * bitLength p` for the triple
of secret exponents chosen at the bit width of `p`. -/
def privateKeyBits (p : ℕ) : ℕ :=
  3 * bitLength p

/-- Unfolding lemma for `privateKeyBits`. -/
theorem privateKeyBits_def (p : ℕ) : privateKeyBits p = 3 * bitLength p :=
  rfl

/-- Converts a bit count `bits` to whole 8-bit bytes via `bits / 8`. -/
def bitsToBytes (bits : ℕ) : ℕ :=
  bits / 8

/-- Unfolding lemma for `bitsToBytes`. -/
theorem bitsToBytes_def (bits : ℕ) : bitsToBytes bits = bits / 8 :=
  rfl

/-- Any positive modulus `p` satisfies `p ≤ 2 ^ bitLength p`. -/
theorem lt_two_pow_bitLength {p : ℕ} (hp : 0 < p) : p ≤ 2 ^ bitLength p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact Nat.le_pow_clog Nat.one_lt_two (k + 1)

/-- Any modulus `p > 1` strictly exceeds `2 ^ (bitLength p - 1)`. -/
theorem two_pow_pred_lt_bitLength {p : ℕ} (hp : 1 < p) : 2 ^ (bitLength p - 1) < p := by
  have hpos : 0 < bitLength p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by simpa using hp)
  exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).1 (Nat.sub_lt hpos zero_lt_one)

/-- Every canonical representative `x.val` in `ZMod p` (for nonzero `p`) fits strictly below
`2 ^ bitLength p`. -/
theorem zmod_val_lt_two_pow_bitLength {p : ℕ} [NeZero p] (x : ZMod p) :
    x.val < 2 ^ bitLength p :=
  lt_of_lt_of_le x.val_lt (lt_two_pow_bitLength (NeZero.pos p))

/-- For `p > 1`, every canonical representative `x.val` in `ZMod (p - 1)` fits strictly below
`2 ^ bitLength p`. -/
theorem zmod_pred_val_lt_two_pow_bitLength {p : ℕ} (hp : 1 < p) (x : ZMod (p - 1)) :
    x.val < 2 ^ bitLength p := by
  have hne : NeZero (p - 1) := ⟨by omega⟩
  exact lt_of_lt_of_le x.val_lt (le_trans (Nat.sub_le p 1) (lt_two_pow_bitLength (by omega)))

/-- Parametric key sizes in bits for any modulus `p` of bit length `b`. -/
theorem keySizes_of_bitLength {p b : ℕ} (hb : bitLength p = b) :
    privateKeyBits p = 3 * b ∧ publicKeyBits p = 2 * b ∧ secretKeyBits p = b := by
  rw [privateKeyBits_def, publicKeyBits_def, secretKeyBits_def, hb]
  exact ⟨rfl, rfl, rfl⟩

/-- Key sizes in bits when `bitLength p = 128`: `384`, `256`, and `128` bits. -/
theorem keySizes_128 {p : ℕ} (hb : bitLength p = 128) :
    privateKeyBits p = 384 ∧ publicKeyBits p = 256 ∧ secretKeyBits p = 128 := by
  rcases keySizes_of_bitLength hb with ⟨hpriv, hpub, hsec⟩
  exact ⟨by omega, by omega, hsec⟩

/-- Key sizes in bits when `bitLength p = 256`: `768`, `512`, and `256` bits. -/
theorem keySizes_256 {p : ℕ} (hb : bitLength p = 256) :
    privateKeyBits p = 768 ∧ publicKeyBits p = 512 ∧ secretKeyBits p = 256 := by
  rcases keySizes_of_bitLength hb with ⟨hpriv, hpub, hsec⟩
  exact ⟨by omega, by omega, hsec⟩

/-- Private and public key sizes in bytes when `bitLength p = 256`: `96` and `64` bytes. -/
theorem keyBytes_256 {p : ℕ} (hb : bitLength p = 256) :
    bitsToBytes (privateKeyBits p) = 96 ∧ bitsToBytes (publicKeyBits p) = 64 := by
  rcases keySizes_256 hb with ⟨hpriv, hpub, -⟩
  rw [bitsToBytes_def, bitsToBytes_def, hpriv, hpub]
  norm_num

/-- Key sizes in bits when `bitLength p = 512`: `1536`, `1024`, and `512` bits. -/
theorem keySizes_512 {p : ℕ} (hb : bitLength p = 512) :
    privateKeyBits p = 1536 ∧ publicKeyBits p = 1024 ∧ secretKeyBits p = 512 := by
  rcases keySizes_of_bitLength hb with ⟨hpriv, hpub, hsec⟩
  exact ⟨by omega, by omega, hsec⟩

private lemma bitLength_eq_succ_of_pow_lt_le {p k : ℕ}
    (hlo : 2 ^ k < p) (hhi : p ≤ 2 ^ (k + 1)) : bitLength p = k + 1 := by
  have hlt : k < bitLength p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 hlo
  have hle : bitLength p ≤ k + 1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 hhi
  omega

/-- Concrete prime witness `131071` (Mersenne prime `2 ^ 17 - 1`) having bit length `17` and
private, public, and secret key sizes `51`, `34`, and `17` bits. -/
theorem bitLength_mersenne17 :
    Nat.Prime 131071 ∧ bitLength 131071 = 17 ∧
      privateKeyBits 131071 = 51 ∧ publicKeyBits 131071 = 34 ∧ secretKeyBits 131071 = 17 := by
  have hprime : Nat.Prime 131071 := by norm_num
  have hlen : bitLength 131071 = 17 :=
    bitLength_eq_succ_of_pow_lt_le (by norm_num) (by norm_num)
  rcases keySizes_of_bitLength hlen with ⟨hpriv, hpub, hsec⟩
  exact ⟨hprime, hlen, by omega, by omega, hsec⟩

/-- Concrete prime witness `257` (`2 ^ 8 + 1`) having bit length `9`. -/
theorem bitLength_257 : Nat.Prime 257 ∧ bitLength 257 = 9 := by
  refine ⟨by norm_num, bitLength_eq_succ_of_pow_lt_le (by norm_num) (by norm_num)⟩

end Papers.arxiv_2403_00992
