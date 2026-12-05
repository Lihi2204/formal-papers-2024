module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Peralta Castro, "The Evolution of
   Cryptography through Number Theory", arXiv:2411.14451, https://arxiv.org/abs/2411.14451.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2411_14451.Alphabet
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Caesar Cipher: Modular Arithmetic, Invariants, and Perfect Secrecy

Formalization of the Caesar shift cipher from Fernando Peralta Castro, *"The Evolution of
Cryptography through Number Theory"* (`arXiv:2411.14451`, `paper.md:28–48`, Equations (1)–(3),
Tables 1–3):

* Equations (1)–(3) (`paper.md:31, 38, 44`): general shift encryption `c = (m + k) mod n` and
  decryption `m = (c - k) mod n` on `ZMod n`, specialized to `ZMod 26`, together with exact
  natural-number and integer modular arithmetic bridges.
* Monoalphabetic frequency-analysis vulnerabilities (`paper.md:47–48, 65`): symbol-equality
  preservation, pairwise-difference invariance, exact letter-frequency histogram shift, and
  single-pair known-plaintext key recovery.
* Information-theoretic security via `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`: the
  `L`-character Caesar cipher over `ZMod n` (`n ≥ 2`) is perfectly secret if and only if `L ≤ 1`
  (single-character shift is `additiveOTP (ZMod n)`, whereas `L ≥ 2` violates Shannon's
  key-space bound `|K| ≥ |M|`).
* Worked examples (`paper.md:28, 41, 172–216`): Table 1 full alphabet shift by `3`, Table 2
  encryption `'CIPHER' ↦ 'FLSKHU'`, and Table 3 decryption `'FLSKHU' ↦ 'CIPHER'`.

## Main definitions

* `Papers.arxiv_2411_14451.caesarEncryptChar`, `Papers.arxiv_2411_14451.caesarDecryptChar`:
  single-character shift encryption and decryption on `ZMod n` (Equations (1)–(3)).
* `Papers.arxiv_2411_14451.caesarEncrypt`, `Papers.arxiv_2411_14451.caesarDecrypt`:
  multi-character shift encryption and decryption on `Fin L → ZMod n`.
* `Papers.arxiv_2411_14451.caesarScheme`: `EncScheme` for the `L`-character Caesar cipher
  with a uniformly random shift key `k : ZMod n`.

## Main results

* `Papers.arxiv_2411_14451.caesarDecrypt_encrypt`,
  `Papers.arxiv_2411_14451.caesarEncrypt_bijective`: exact invertibility and bijectivity.
* `Papers.arxiv_2411_14451.caesarEncrypt_count_eq`: frequency-histogram shift invariance.
* `Papers.arxiv_2411_14451.caesarScheme_keySpace_card`,
  `Papers.arxiv_2411_14451.caesarScheme_perfectlySecret_iff`: keyspace size `n` and exact
  secrecy threshold `(caesarScheme n L).PerfectlySecret ↔ L ≤ 1` for `2 ≤ n`.
* `Papers.arxiv_2411_14451.caesarTable2_encrypt_cipher`,
  `Papers.arxiv_2411_14451.caesarTable3_decrypt_flskhu`: Tables 2–3 verification.
-/

public section

namespace Papers.arxiv_2411_14451

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-! ### Character-level Caesar cipher (Equations (1)–(3)) -/

/-- Single-character Caesar encryption `c = m + k` in `ZMod n`
(`paper.md:31, 38`, Equations (1) and (2)). -/
@[expose] def caesarEncryptChar (n : ℕ) (k m : ZMod n) : ZMod n :=
  m + k

/-- Single-character Caesar decryption `m = c - k` in `ZMod n`
(`paper.md:44`, Equation (3)). -/
@[expose] def caesarDecryptChar (n : ℕ) (k c : ZMod n) : ZMod n :=
  c - k

/-- Decryption is a left inverse of encryption for every shift `k : ZMod n`. -/
theorem caesarDecryptChar_encryptChar (n : ℕ) (k m : ZMod n) :
    caesarDecryptChar n k (caesarEncryptChar n k m) = m :=
  add_sub_cancel_right m k

/-- Encryption is a left inverse of decryption for every shift `k : ZMod n`. -/
theorem caesarEncryptChar_decryptChar (n : ℕ) (k c : ZMod n) :
    caesarEncryptChar n k (caesarDecryptChar n k c) = c :=
  sub_add_cancel c k

/-- Every Caesar shift is a bijection on `ZMod n`. -/
theorem caesarEncryptChar_bijective (n : ℕ) (k : ZMod n) :
    Function.Bijective (caesarEncryptChar n k) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨caesarDecryptChar n k, caesarDecryptChar_encryptChar n k, caesarEncryptChar_decryptChar n k⟩

/-- Composing two Caesar shifts with keys `k₁` and `k₂` equals shifting by `k₁ + k₂`. -/
theorem caesarEncryptChar_comp (n : ℕ) (k₁ k₂ m : ZMod n) :
    caesarEncryptChar n k₂ (caesarEncryptChar n k₁ m) = caesarEncryptChar n (k₁ + k₂) m := by
  simp only [caesarEncryptChar, add_assoc]

/-- Exact agreement with natural-number modular addition `c = (m + k) mod n`
(`paper.md:31`, Equation (1)). -/
theorem val_caesarEncryptChar (n : ℕ) (m k : ℕ) :
    (caesarEncryptChar n (k : ZMod n) (m : ZMod n)).val = (m + k) % n := by
  simp only [caesarEncryptChar, ← Nat.cast_add, ZMod.val_natCast]

/-- Natural-number round-trip for Equations (1)–(3) avoiding underflow via `n - k`. -/
theorem caesarEncryptChar_nat_roundtrip {n m k : ℕ} (hm : m < n) (hk : k < n) :
    ((m + k) % n + (n - k)) % n = m := by
  have h1 : ((m + k) % n + (n - k)) % n = (m + k + (n - k)) % n := by
    rw [Nat.mod_add_mod]
  rw [h1, show m + k + (n - k) = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]

/-- Integer modular arithmetic round-trip matching Equations (1) and (3):
`((m + k) mod n - k) mod n = m` for `0 ≤ m < n`. -/
theorem caesarDecryptChar_int_roundtrip {n : ℕ} {m k : ℤ} (hm0 : 0 ≤ m) (hmn : m < n) :
    ((m + k) % (n : ℤ) - k) % (n : ℤ) = m := by
  have h : ((m + k) % (n : ℤ) - k) % (n : ℤ) = (m + k - k) % (n : ℤ) := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [h, add_sub_cancel_right, Int.emod_eq_of_lt hm0 hmn]

/-- Cyclic wrap-around of the English alphabet (`paper.md:47`): shifting `Z` by `1` produces `A`,
and shifting `X, Y, Z` by `3` produces `A, B, C`. -/
theorem caesar_cyclic_wrap :
    caesarIndex.symm (caesarEncryptChar 26 1 (caesarIndex ⟨25, by decide⟩)) = ⟨0, by decide⟩ ∧
      caesarIndex.symm (caesarEncryptChar 26 3 (caesarIndex ⟨23, by decide⟩)) = ⟨0, by decide⟩ ∧
      caesarIndex.symm (caesarEncryptChar 26 3 (caesarIndex ⟨24, by decide⟩)) = ⟨1, by decide⟩ ∧
      caesarIndex.symm (caesarEncryptChar 26 3 (caesarIndex ⟨25, by decide⟩)) = ⟨2, by decide⟩ := by
  decide

/-! ### Multi-character Caesar cipher and monoalphabetic invariants -/

/-- Multi-character Caesar encryption on words `Fin L → ZMod n`, shifting every position by `k`. -/
@[expose] def caesarEncrypt (n L : ℕ) (k : ZMod n) (m : Fin L → ZMod n) : Fin L → ZMod n :=
  fun i ↦ caesarEncryptChar n k (m i)

/-- Coordinate evaluation of multi-character Caesar encryption:
`(caesarEncrypt n L k m) i = m i + k`. -/
theorem caesarEncrypt_apply (n L : ℕ) (k : ZMod n) (m : Fin L → ZMod n) (i : Fin L) :
    caesarEncrypt n L k m i = m i + k :=
  rfl

/-- Multi-character Caesar decryption on words `Fin L → ZMod n`,
subtracting `k` at every position. -/
@[expose] def caesarDecrypt (n L : ℕ) (k : ZMod n) (c : Fin L → ZMod n) : Fin L → ZMod n :=
  fun i ↦ caesarDecryptChar n k (c i)

/-- Multi-character Caesar decryption is a left inverse of encryption. -/
theorem caesarDecrypt_encrypt (n L : ℕ) (k : ZMod n) (m : Fin L → ZMod n) :
    caesarDecrypt n L k (caesarEncrypt n L k m) = m := by
  funext i
  exact caesarDecryptChar_encryptChar n k (m i)

/-- Multi-character Caesar encryption is a left inverse of decryption. -/
theorem caesarEncrypt_decrypt (n L : ℕ) (k : ZMod n) (c : Fin L → ZMod n) :
    caesarEncrypt n L k (caesarDecrypt n L k c) = c := by
  funext i
  exact caesarEncryptChar_decryptChar n k (c i)

/-- Multi-character Caesar encryption is a bijection on `Fin L → ZMod n`. -/
theorem caesarEncrypt_bijective (n L : ℕ) (k : ZMod n) :
    Function.Bijective (caesarEncrypt n L k) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨caesarDecrypt n L k, caesarDecrypt_encrypt n L k, caesarEncrypt_decrypt n L k⟩

/-- Monoalphabetic invariant (`paper.md:48, 65`): two positions hold equal ciphertext symbols
if and only if they held equal plaintext symbols. -/
theorem caesarEncrypt_eq_iff (n L : ℕ) (k : ZMod n) (m : Fin L → ZMod n) (i j : Fin L) :
    caesarEncrypt n L k m i = caesarEncrypt n L k m j ↔ m i = m j :=
  (caesarEncryptChar_bijective n k).injective.eq_iff

/-- Pairwise difference invariant: shifting every letter by the same key `k` leaves all
pairwise symbol differences unchanged. -/
theorem caesarEncrypt_sub_eq (n L : ℕ) (k : ZMod n) (m : Fin L → ZMod n) (i j : Fin L) :
    caesarEncrypt n L k m j - caesarEncrypt n L k m i = m j - m i := by
  simp only [caesarEncrypt, caesarEncryptChar, add_sub_add_right_eq_sub]

/-- Frequency-analysis invariance (`paper.md:48`): the count of symbol `a + k` in the Caesar
ciphertext equals the count of symbol `a` in the plaintext. -/
theorem caesarEncrypt_count_eq (n L : ℕ) (k : ZMod n) (m : Fin L → ZMod n) (a : ZMod n) :
    (Finset.univ.filter fun i : Fin L ↦ caesarEncrypt n L k m i = a + k).card =
      (Finset.univ.filter fun i : Fin L ↦ m i = a).card := by
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, caesarEncrypt, caesarEncryptChar,
    add_left_inj]

/-- Known-plaintext key recovery (`paper.md:47–48`): a single plaintext-ciphertext pair at any
position `i` uniquely recovers the shift key `k`. -/
theorem caesar_key_recovery (n L : ℕ) (k : ZMod n) (m : Fin L → ZMod n) (i : Fin L) :
    caesarEncrypt n L k m i - m i = k := by
  simp only [caesarEncrypt, caesarEncryptChar, add_sub_cancel_left]

/-! ### Information-theoretic security of the Caesar cipher -/

/-- The `L`-character Caesar cipher over `ZMod n` as an information-theoretic `EncScheme`
with a uniformly random shift key `k : ZMod n`. -/
@[expose] noncomputable def caesarScheme (n L : ℕ) [NeZero n] :
    EncScheme (Fin L → ZMod n) (ZMod n) (Fin L → ZMod n) :=
  .ofPure (uniformOfFintype (ZMod n)) (caesarEncrypt n L) (caesarDecrypt n L)
    (caesarDecrypt_encrypt n L)

/-- The key space of the Caesar cipher over `ZMod n` has cardinality `n`
(`26` for the English alphabet, `paper.md:47`). -/
theorem caesarScheme_keySpace_card (n : ℕ) [NeZero n] :
    Fintype.card (ZMod n) = n :=
  ZMod.card n

/-- The single-character additive shift cipher over `ZMod n` is perfectly secret, directly
instantiating `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP_perfectlySecret`. -/
theorem caesarSingleChar_perfectlySecret (n : ℕ) [NeZero n] :
    (additiveOTP (ZMod n)).PerfectlySecret :=
  additiveOTP_perfectlySecret (ZMod n)

/-- For messages of length `L ≤ 1`, the Caesar cipher over `ZMod n` is perfectly secret:
for `L = 0` there is a unique message, and for `L = 1` every message-ciphertext pair has a
unique key `k = c 0 - m 0`. -/
theorem caesarScheme_perfectlySecret_of_le_one (n L : ℕ) [NeZero n] (hL : L ≤ 1) :
    (caesarScheme n L).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL with rfl | rfl
  · intro m₀ m₁
    rw [Subsingleton.elim m₀ m₁]
  · refine EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique
      (caesarEncrypt n 1) (caesarDecrypt n 1) (caesarDecrypt_encrypt n 1) fun m c ↦ ?_
    refine ⟨c 0 - m 0, ?_, ?_⟩
    · funext i
      rw [Fin.eq_zero i]
      simp only [caesarEncrypt, caesarEncryptChar, add_sub_cancel]
    · intro k hk
      have h0 := congrFun hk 0
      simpa only [caesarEncrypt, caesarEncryptChar, add_sub_cancel_left] using
        congrArg (· - m 0) h0

/-- For any alphabet size `n ≥ 2` and message length `L ≥ 2`, the Caesar cipher is not
perfectly secret, by Shannon's key-space theorem (`|M| = n ^ L > n = |K|`). -/
theorem not_perfectlySecret_caesarScheme {n L : ℕ} [NeZero n] (hn : 2 ≤ n) (hL : 2 ≤ L) :
    ¬ (caesarScheme n L).PerfectlySecret := by
  intro hsec
  have hcard := EncScheme.perfectlySecret_keySpace_ge (caesarScheme n L) hsec
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  have hlt : n < n ^ L :=
    lt_of_lt_of_le (by nlinarith : n < n ^ 2) (Nat.pow_le_pow_right (by omega) hL)
  omega

/-- For any alphabet size `n ≥ 2` and message length `L ≥ 2`, the Caesar cipher fails
ciphertext indistinguishability. -/
theorem not_ciphertextIndist_caesarScheme {n L : ℕ} [NeZero n] (hn : 2 ≤ n) (hL : 2 ≤ L) :
    ¬ (caesarScheme n L).CiphertextIndist := by
  rw [← EncScheme.perfectlySecret_iff_ciphertextIndist]
  exact not_perfectlySecret_caesarScheme hn hL

/-- Exact perfect-secrecy classification for the Caesar cipher (`2 ≤ n`):
`(caesarScheme n L).PerfectlySecret ↔ L ≤ 1`. -/
theorem caesarScheme_perfectlySecret_iff {n L : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (caesarScheme n L).PerfectlySecret ↔ L ≤ 1 := by
  refine ⟨fun hsec ↦ ?_, caesarScheme_perfectlySecret_of_le_one n L⟩
  by_contra h
  exact not_perfectlySecret_caesarScheme hn (by omega) hsec

/-! ### Worked Examples (Tables 1, 2, and 3) -/

/-- Table 1 (`paper.md:172–177`): shifting every letter of the English alphabet by `3`
maps letter index `i` to `(i + 3) mod 26` (`a ↦ d, ..., w ↦ z, x ↦ a, y ↦ b, z ↦ c`). -/
theorem caesarTable1_shift3 (i : Fin 26) :
    (caesarIndex.symm (caesarEncryptChar 26 3 (caesarIndex i))).val = (i.val + 3) % 26 := by
  rw [caesarEncryptChar, caesarIndex_add_commute]
  change ((vigenereIndex i + (3 : ZMod 26)).val) = (i.val + 3) % 26
  rw [vigenereIndex_eq_natCast]
  simpa only [caesarEncryptChar, Nat.cast_ofNat] using val_caesarEncryptChar 26 i.val 3

/-- The 1-indexed numeric encoding of `'CIPHER'` (`C=3, I=9, P=16, H=8, E=5, R=18`)
from Table 2 (`paper.md:187–192`). -/
@[expose] def cipherPlaintext : Fin 6 → ZMod 26 :=
  ![3, 9, 16, 8, 5, 18]

/-- The 1-indexed numeric encoding of `'FLSKHU'` (`F=6, L=12, S=19, K=11, H=8, U=21`)
from Tables 2–3 (`paper.md:187–192, 205–210`). -/
@[expose] def cipherCiphertext : Fin 6 → ZMod 26 :=
  ![6, 12, 19, 11, 8, 21]

/-- Table 2 (`paper.md:183–195`): Caesar encryption with shift `k = 3` maps `'CIPHER'`
to `'FLSKHU'`. -/
theorem caesarTable2_encrypt_cipher :
    caesarEncrypt 26 6 3 cipherPlaintext = cipherCiphertext := by
  funext i
  fin_cases i <;> decide

/-- Table 3 (`paper.md:201–213`): Caesar decryption with shift `k = 3` maps `'FLSKHU'`
back to `'CIPHER'`. -/
theorem caesarTable3_decrypt_flskhu :
    caesarDecrypt 26 6 3 cipherCiphertext = cipherPlaintext := by
  funext i
  fin_cases i <;> decide

end Papers.arxiv_2411_14451
