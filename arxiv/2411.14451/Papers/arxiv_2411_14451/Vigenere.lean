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
public import Papers.arxiv_2411_14451.Caesar
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# The Vigenère Cipher: Square, Polyalphabetic Structure, and Perfect Secrecy

Formalization of the Vigenère cipher from Fernando Peralta Castro, *"The Evolution of
Cryptography through Number Theory"* (`arXiv:2411.14451`, `paper.md:50–66`, Equations (4)–(5),
Tables 5–6, Figure 1):

* The Vigenère Square (`paper.md:58, 298–338`, Figure 1): a symmetric Latin square on `ZMod n`
  whose rows enumerate all `n` Caesar shifts (`n = 26` for the English alphabet).
* Equations (4)–(5) (`paper.md:54, 61`): polyalphabetic encryption `c = (p + k) mod 26` and
  decryption `p = (c + (26 - k)) mod 26` with a repeated keyword of length `K > 0`.
* Polyalphabetic properties & coset reduction (`paper.md:64–65`): keyspace cardinality `26 ^ K`
  (`26 ^ 7 = 8,031,810,176`), breaking of monoalphabetic frequency equality, and reduction of
  each residue class modulo `K` to an individual Caesar cipher.
* Exact Shannon perfect-secrecy threshold via `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`:
  for `n ≥ 2` and `K ≥ 1`, `(vigenereScheme n K L).PerfectlySecret ↔ L ≤ K`, capturing both the
  vulnerability of repeated keys (`K < L`) and the perfect secrecy of a non-repeated random key
  (`L ≤ K`, e.g. `L = K = 150` in `paper.md:65`, where `L = K` matches `additiveOTP`).
* Worked examples (`paper.md:51, 57, 242–296`): Tables 5–6 (`'MATHISREALLYCOOL'` + `'DISCRETE'`
  `↔ 'PILJZWKIDTDATSHP'`) together with compiling disproofs for the Table 5/6 row-1 misprint
  listing `M = 11` instead of `M = 12`.

## Main definitions

* `Papers.arxiv_2411_14451.vigenereSquare`: the Vigenère square `(row, col) ↦ row + col`.
* `Papers.arxiv_2411_14451.vigenereEncrypt`, `Papers.arxiv_2411_14451.vigenereDecrypt`:
  polyalphabetic Vigenère encryption and decryption with keyword length `K > 0`.
* `Papers.arxiv_2411_14451.vigenereScheme`: `EncScheme` for Vigenère with uniform key in
  `Fin K → ZMod n`.

## Main results

* `Papers.arxiv_2411_14451.vigenereDecrypt_encrypt`,
  `Papers.arxiv_2411_14451.vigenereEncrypt_bijective`: invertibility and bijectivity.
* `Papers.arxiv_2411_14451.vigenere_keySpace_card`,
  `Papers.arxiv_2411_14451.vigenereEncrypt_coset_eq_caesar`: keyspace size `n ^ K` and coset
  restriction to a Caesar cipher when key length `K` is known.
* `Papers.arxiv_2411_14451.vigenereScheme_perfectlySecret_iff`: exact threshold
  `(vigenereScheme n K L).PerfectlySecret ↔ L ≤ K` for `2 ≤ n`.
* `Papers.arxiv_2411_14451.vigenereTable5_encrypt`,
  `Papers.arxiv_2411_14451.vigenereTable6_decrypt`,
  `Papers.arxiv_2411_14451.vigenereTable5_row1_misprint_refuted`,
  `Papers.arxiv_2411_14451.vigenereTable6_row1_misprint_refuted`: Tables 5–6 verification.
-/

public section

namespace Papers.arxiv_2411_14451

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-! ### The Vigenère Square (Figure 1) and character-level Equations (4)–(5) -/

/-- Entry `(row, col)` of the Vigenère square over `ZMod n` (`paper.md:58, 298–338`, Figure 1). -/
@[expose] def vigenereSquare (n : ℕ) (row col : ZMod n) : ZMod n :=
  row + col

/-- Every row `r` of the Vigenère square is the Caesar shift cipher with key `r`
(`paper.md:58, 65`). -/
theorem vigenereSquare_eq_caesarEncryptChar (n : ℕ) (row col : ZMod n) :
    vigenereSquare n row col = caesarEncryptChar n row col :=
  add_comm row col

/-- The Vigenère square is symmetric in its row and column indices. -/
theorem vigenereSquare_comm (n : ℕ) (row col : ZMod n) :
    vigenereSquare n row col = vigenereSquare n col row :=
  add_comm row col

/-- Each row of the Vigenère square is shifted one letter forward from the row above
(`paper.md:58`). -/
theorem vigenereSquare_row_succ (n : ℕ) (row col : ZMod n) :
    vigenereSquare n (row + 1) col = vigenereSquare n row col + 1 := by
  simp only [vigenereSquare, add_right_comm]

/-- Every row of the Vigenère square is a bijection on `ZMod n` (Latin-square row property). -/
theorem vigenereSquare_row_bijective (n : ℕ) (row : ZMod n) :
    Function.Bijective (vigenereSquare n row) := by
  have hfun : vigenereSquare n row = caesarEncryptChar n row :=
    funext (vigenereSquare_eq_caesarEncryptChar n row)
  rw [hfun]
  exact caesarEncryptChar_bijective n row

/-- Every column of the Vigenère square is a bijection on `ZMod n`
(Latin-square column property). -/
theorem vigenereSquare_col_bijective (n : ℕ) (col : ZMod n) :
    Function.Bijective (fun row ↦ vigenereSquare n row col) :=
  caesarEncryptChar_bijective n col

/-- Concrete Vigenère square lookup from `paper.md:58`: row `M` (`12`) and column `D` (`3`)
yields ciphertext `P` (`15`). -/
theorem vigenereSquare_example_M_D :
    vigenereSquare 26 (12 : ZMod 26) (3 : ZMod 26) = (15 : ZMod 26) := by
  decide

/-- Character-level Vigenère encryption `c = p + k` in `ZMod n`
(`paper.md:54`, Equation (4) for `n = 26`). -/
@[expose] def vigenereEncryptChar (n : ℕ) (k p : ZMod n) : ZMod n :=
  p + k

/-- Character-level Vigenère decryption `p = c - k` in `ZMod n`
(`paper.md:61`, Equation (5) for `n = 26`). -/
@[expose] def vigenereDecryptChar (n : ℕ) (k c : ZMod n) : ZMod n :=
  c - k

/-- Equivalence between Equation (5)'s `c + (26 - k) (mod 26)` formula (`paper.md:61`) and
subtraction `c - k` in `ZMod n` for any `k < n`. -/
theorem vigenereDecryptChar_eq_add_sub_nat {n k : ℕ} (hk : k < n) (c : ZMod n) :
    c + ((n - k : ℕ) : ZMod n) = vigenereDecryptChar n (k : ZMod n) c := by
  rw [vigenereDecryptChar, Nat.cast_sub (Nat.le_of_lt hk), ZMod.natCast_self, zero_sub,
    sub_eq_add_neg]

/-- Natural-number round-trip of Equations (4) and (5) (`paper.md:54, 61`):
`((p + k) mod 26 + (26 - k)) mod 26 = p` for `p, k < 26`. -/
theorem vigenereChar_nat_roundtrip_26 {p k : ℕ} (hp : p < 26) (hk : k < 26) :
    ((p + k) % 26 + (26 - k)) % 26 = p :=
  caesarEncryptChar_nat_roundtrip hp hk

/-! ### Message-level Vigenère cipher with repeated keyword -/

/-- Vigenère encryption of a length-`L` plaintext over `ZMod n` using a keyword of length `K > 0`
repeated cyclically across the message (`paper.md:54, 57`, Equation (4)). -/
@[expose] def vigenereEncrypt (n K L : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (pt : Fin L → ZMod n) : Fin L → ZMod n :=
  fun i ↦ vigenereEncryptChar n (key ⟨i.val % K, Nat.mod_lt _ (NeZero.pos K)⟩) (pt i)

/-- Vigenère decryption of a length-`L` ciphertext over `ZMod n` using a keyword of length `K > 0`
repeated cyclically across the message (`paper.md:61`, Equation (5)). -/
@[expose] def vigenereDecrypt (n K L : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (ct : Fin L → ZMod n) : Fin L → ZMod n :=
  fun i ↦ vigenereDecryptChar n (key ⟨i.val % K, Nat.mod_lt _ (NeZero.pos K)⟩) (ct i)

/-- Vigenère decryption is a left inverse of Vigenère encryption. -/
theorem vigenereDecrypt_encrypt (n K L : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (pt : Fin L → ZMod n) :
    vigenereDecrypt n K L key (vigenereEncrypt n K L key pt) = pt := by
  funext i
  exact add_sub_cancel_right _ _

/-- Vigenère encryption is a left inverse of Vigenère decryption. -/
theorem vigenereEncrypt_decrypt (n K L : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (ct : Fin L → ZMod n) :
    vigenereEncrypt n K L key (vigenereDecrypt n K L key ct) = ct := by
  funext i
  exact sub_add_cancel _ _

/-- For every fixed keyword `key`, Vigenère encryption is a bijection on `Fin L → ZMod n`. -/
theorem vigenereEncrypt_bijective (n K L : ℕ) [NeZero K] (key : Fin K → ZMod n) :
    Function.Bijective (vigenereEncrypt n K L key) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨vigenereDecrypt n K L key, vigenereDecrypt_encrypt n K L key,
      vigenereEncrypt_decrypt n K L key⟩

/-- A length-1 Vigenère keyword reduces identically to the Caesar shift cipher. -/
theorem vigenereEncrypt_one_eq_caesarEncrypt (n L : ℕ)
    (key : Fin 1 → ZMod n) (pt : Fin L → ZMod n) :
    vigenereEncrypt n 1 L key pt = caesarEncrypt n L (key 0) pt := by
  funext i
  rw [caesarEncrypt_apply]
  simp only [vigenereEncrypt, vigenereEncryptChar, Nat.mod_one, Fin.zero_eta]

/-- Keyspace cardinality (`paper.md:65`): there are `n ^ K` distinct keywords of length `K`
over an alphabet of size `n`. -/
theorem vigenere_keySpace_card (n K : ℕ) [NeZero n] :
    Fintype.card (Fin K → ZMod n) = n ^ K := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Exact 7-letter keyword count (`paper.md:65`): `26 ^ 7 = 8,031,810,176` (> 8 billion). -/
theorem vigenere_keySpace_seven :
    Fintype.card (Fin 7 → ZMod 26) = 8031810176 ∧ 8000000000 < Fintype.card (Fin 7 → ZMod 26) := by
  rw [vigenere_keySpace_card]
  decide

/-! ### Polyalphabetic properties and coset reduction to the Caesar cipher -/

/-- Polyalphabetic property (`paper.md:65`): identical plaintext letters at positions `i, j`
encrypt to distinct ciphertext letters whenever the corresponding key letters differ. -/
theorem vigenereEncrypt_ne_of_key_ne (n K L : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (pt : Fin L → ZMod n) (i j : Fin L)
    (hpt : pt i = pt j)
    (hkey : key ⟨i.val % K, Nat.mod_lt _ (NeZero.pos K)⟩ ≠
      key ⟨j.val % K, Nat.mod_lt _ (NeZero.pos K)⟩) :
    vigenereEncrypt n K L key pt i ≠ vigenereEncrypt n K L key pt j := by
  intro h
  simp only [vigenereEncrypt, vigenereEncryptChar, hpt] at h
  exact hkey (add_left_cancel h)

/-- Coset equality preservation (`paper.md:65`): positions in the same residue class modulo `K`
share the same key shift, so equal ciphertext symbols correspond to equal plaintext symbols. -/
theorem vigenereEncrypt_eq_iff_of_modEq (n K L : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (pt : Fin L → ZMod n) (i j : Fin L)
    (hmod : i.val % K = j.val % K) :
    vigenereEncrypt n K L key pt i = vigenereEncrypt n K L key pt j ↔ pt i = pt j := by
  have hfin : (⟨i.val % K, Nat.mod_lt _ (NeZero.pos K)⟩ : Fin K) =
      ⟨j.val % K, Nat.mod_lt _ (NeZero.pos K)⟩ := Fin.ext hmod
  simp only [vigenereEncrypt, vigenereEncryptChar, hfin, add_left_inj]

/-- Coset difference invariance (`paper.md:65`): positions `i ≡ j [MOD K]` preserve plaintext
differences identically to a Caesar cipher. -/
theorem vigenereEncrypt_sub_eq_of_modEq (n K L : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (pt : Fin L → ZMod n) (i j : Fin L)
    (hmod : i.val % K = j.val % K) :
    vigenereEncrypt n K L key pt j - vigenereEncrypt n K L key pt i = pt j - pt i := by
  have hfin : (⟨i.val % K, Nat.mod_lt _ (NeZero.pos K)⟩ : Fin K) =
      ⟨j.val % K, Nat.mod_lt _ (NeZero.pos K)⟩ := Fin.ext hmod
  simp only [vigenereEncrypt, vigenereEncryptChar, hfin, add_sub_add_right_eq_sub]

/-- Coset reduction to Caesar cipher (`paper.md:65`): given a known key length `K`, restricting
a Vigenère ciphertext to the arithmetic progression `r, r + K, ..., r + (M - 1) * K` acts as
a single Caesar cipher with shift `key r`. -/
theorem vigenereEncrypt_coset_eq_caesar (n K L M : ℕ) [NeZero K]
    (key : Fin K → ZMod n) (pt : Fin L → ZMod n) (r : Fin K)
    (hbound : ∀ q : Fin M, r.val + q.val * K < L) :
    (fun q : Fin M ↦ vigenereEncrypt n K L key pt ⟨r.val + q.val * K, hbound q⟩) =
      caesarEncrypt n M (key r) (fun q : Fin M ↦ pt ⟨r.val + q.val * K, hbound q⟩) := by
  funext q
  have hmod : (r.val + q.val * K) % K = r.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hfin : (⟨(r.val + q.val * K) % K, Nat.mod_lt _ (NeZero.pos K)⟩ : Fin K) = r :=
    Fin.ext hmod
  rw [caesarEncrypt_apply]
  simp only [vigenereEncrypt, vigenereEncryptChar, hfin]

/-! ### Information-theoretic security and exact perfect-secrecy threshold -/

/-- The Vigenère cipher with keyword length `K > 0` and message length `L` over `ZMod n`
as an information-theoretic `EncScheme` with a uniformly random keyword `Fin K → ZMod n`. -/
@[expose] noncomputable def vigenereScheme (n K L : ℕ) [NeZero n] [NeZero K] :
    EncScheme (Fin L → ZMod n) (Fin K → ZMod n) (Fin L → ZMod n) :=
  .ofPure (uniformOfFintype (Fin K → ZMod n)) (vigenereEncrypt n K L) (vigenereDecrypt n K L)
    (vigenereDecrypt_encrypt n K L)

/-- When the keyword is non-repeated (`L = K`), Vigenère encryption coincides pointwise with
the additive one-time pad `additiveOTP (Fin L → ZMod n)` from `CslibFrontier`. -/
theorem vigenereEncrypt_eq_add_of_eq (n L : ℕ) [NeZero L]
    (key pt : Fin L → ZMod n) :
    vigenereEncrypt n L L key pt = pt + key := by
  funext i
  have hfin : (⟨i.val % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [vigenereEncrypt, vigenereEncryptChar, Pi.add_apply, hfin]

/-- When `L = K`, the Vigenère scheme has the exact same ciphertext distribution as
`additiveOTP (Fin L → ZMod n)` and is uniformly distributed on `Fin L → ZMod n`. -/
theorem vigenereScheme_eq_len_ciphertextDist (n L : ℕ) [NeZero n] [NeZero L]
    (pt : Fin L → ZMod n) :
    (vigenereScheme n L L).ciphertextDist pt = uniformOfFintype (Fin L → ZMod n) := by
  have hfun : (fun key : Fin L → ZMod n ↦ vigenereEncrypt n L L key pt) =
      (fun key : Fin L → ZMod n ↦ pt + key) := by
    funext key
    exact vigenereEncrypt_eq_add_of_eq n L key pt
  rw [vigenereScheme, EncScheme.ciphertextDist_ofPure, hfun]
  exact additiveOTP_ciphertextDist_eq_uniform (Fin L → ZMod n) pt

/-- Non-repeated random key (`L ≤ K`) achieves Shannon perfect secrecy (`paper.md:65`):
for every plaintext `pt` and ciphertext `ct`, the fiber of keys encrypting `pt` to `ct` is
in bijection with keys vanishing on the first `L` positions, independent of `pt`. -/
theorem vigenereScheme_perfectlySecret_of_le (n K L : ℕ) [NeZero n] [NeZero K] (hLK : L ≤ K) :
    (vigenereScheme n K L).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist, vigenereScheme,
    EncScheme.ciphertextIndist_ofPure_uniformOfFintype_iff]
  intro ct
  refine ⟨Nat.card {k : Fin K → ZMod n // ∀ i : Fin L, k (Fin.castLE hLK i) = 0}, fun pt ↦ ?_⟩
  let shift : Fin K → ZMod n := fun j ↦
    if hj : j.val < L then ct ⟨j.val, hj⟩ - pt ⟨j.val, hj⟩ else 0
  refine Nat.card_congr
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k - shift, fun i ↦ ?_⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨k + shift, ?_⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (sub_add_cancel k shift)
      right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (add_sub_cancel_right k shift) }
  · have hi : (Fin.castLE hLK i).val < L := i.isLt
    have heq : (⟨(Fin.castLE hLK i).val, hi⟩ : Fin L) = i := Fin.ext rfl
    have hmod : (⟨i.val % K, Nat.mod_lt _ (NeZero.pos K)⟩ : Fin K) = Fin.castLE hLK i :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hLK))
    have hki := congrFun hk i
    simp only [vigenereEncrypt, vigenereEncryptChar, hmod] at hki
    simp only [Pi.sub_apply, shift, hi, dite_true, heq]
    rw [← hki, add_sub_cancel_left, sub_self]
  · funext i
    have hi : (Fin.castLE hLK i).val < L := i.isLt
    have heq : (⟨(Fin.castLE hLK i).val, hi⟩ : Fin L) = i := Fin.ext rfl
    have hmod : (⟨i.val % K, Nat.mod_lt _ (NeZero.pos K)⟩ : Fin K) = Fin.castLE hLK i :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hLK))
    simp only [vigenereEncrypt, vigenereEncryptChar, hmod, Pi.add_apply, hk i, zero_add,
      shift, hi, dite_true, heq, add_sub_cancel]

/-- Repeated-key vulnerability (`paper.md:65`): whenever `2 ≤ n` and `K < L`, the Vigenère
cipher is not perfectly secret, by Shannon's key-space bound (`|M| = n ^ L > n ^ K = |K|`). -/
theorem not_perfectlySecret_vigenereScheme_of_lt {n K L : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hKL : K < L) :
    ¬ (vigenereScheme n K L).PerfectlySecret := by
  intro hsec
  have hcard := EncScheme.perfectlySecret_keySpace_ge (vigenereScheme n K L) hsec
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card] at hcard
  have hlt : n ^ K < n ^ L := Nat.pow_lt_pow_right (by omega) hKL
  omega

/-- Exact perfect-secrecy classification for the Vigenère cipher (`2 ≤ n`, `K ≥ 1`):
`(vigenereScheme n K L).PerfectlySecret ↔ L ≤ K`. -/
theorem vigenereScheme_perfectlySecret_iff {n K L : ℕ} [NeZero n] [NeZero K] (hn : 2 ≤ n) :
    (vigenereScheme n K L).PerfectlySecret ↔ L ≤ K := by
  refine ⟨fun hsec ↦ ?_, vigenereScheme_perfectlySecret_of_le n K L⟩
  by_contra h
  exact not_perfectlySecret_vigenereScheme_of_lt hn (by omega) hsec

/-- Concrete non-repeated random key instance from `paper.md:65`: a 150-symbol message
encrypted with a 150-symbol uniform random key is perfectly secret. -/
theorem vigenereScheme_150_perfectlySecret :
    (vigenereScheme 26 150 150).PerfectlySecret :=
  vigenereScheme_perfectlySecret_of_le 26 150 150 (le_refl 150)

/-- Concrete repeated-key instance from Tables 5–6 (`paper.md:57, 65`): an 8-letter keyword
(`'DISCRETE'`) repeated over a 16-letter message (`'MATHISREALLYCOOL'`) is not perfectly secret. -/
theorem not_perfectlySecret_vigenereScheme_table5 :
    ¬ (vigenereScheme 26 8 16).PerfectlySecret :=
  not_perfectlySecret_vigenereScheme_of_lt (by omega) (by omega)

/-! ### Worked Examples (Tables 5 and 6) and Formalization Notes Disproofs -/

/-- The 0-indexed encoding of keyword `'DISCRETE'` (`[3, 8, 18, 2, 17, 4, 19, 4]`)
from Tables 5–6 (`paper.md:248–263`). -/
@[expose] def vigenereExampleKey : Fin 8 → ZMod 26 :=
  ![3, 8, 18, 2, 17, 4, 19, 4]

/-- The 0-indexed encoding of plaintext `'MATHISREALLYCOOL'`
(`M=12, A=0, T=19, H=7, I=8, S=18, R=17, E=4, A=0, L=11, L=11, Y=24, C=2, O=14, O=14, L=11`)
from `paper.md:51, 57` and Tables 5–6. -/
@[expose] def vigenereExamplePlaintext : Fin 16 → ZMod 26 :=
  ![12, 0, 19, 7, 8, 18, 17, 4, 0, 11, 11, 24, 2, 14, 14, 11]

/-- The 0-indexed encoding of ciphertext `'PILJZWKIDTDATSHP'`
(`P=15, I=8, L=11, J=9, Z=25, W=22, K=10, I=8, D=3, T=19, D=3, A=0, T=19, S=18, H=7, P=15`)
from `paper.md:57` and Tables 5–6. -/
@[expose] def vigenereExampleCiphertext : Fin 16 → ZMod 26 :=
  ![15, 8, 11, 9, 25, 22, 10, 8, 3, 19, 3, 0, 19, 18, 7, 15]

/-- Table 5 (`paper.md:244–266`): Vigenère encryption of `'MATHISREALLYCOOL'` with repeated
keyword `'DISCRETE'` yields `'PILJZWKIDTDATSHP'`. -/
theorem vigenereTable5_encrypt :
    vigenereEncrypt 26 8 16 vigenereExampleKey vigenereExamplePlaintext =
      vigenereExampleCiphertext := by
  funext i
  fin_cases i <;> decide

/-- Table 6 (`paper.md:272–294`): Vigenère decryption of `'PILJZWKIDTDATSHP'` with repeated
keyword `'DISCRETE'` recovers `'MATHISREALLYCOOL'`. -/
theorem vigenereTable6_decrypt :
    vigenereDecrypt 26 8 16 vigenereExampleKey vigenereExampleCiphertext =
      vigenereExamplePlaintext := by
  funext i
  fin_cases i <;> decide

/-- Concrete polyalphabetic witness from Table 5 (`paper.md:257–258, 261–262`): the repeated
plaintext letters `'L'` (positions 9 and 10) encrypt to distinct letters `'T'` (`19`) and `'D'`
(`3`), and `'O'` (positions 13 and 14) encrypt to `'S'` (`18`) and `'H'` (`7`). -/
theorem vigenereTable5_polyalphabetic_separation :
    vigenereExamplePlaintext ⟨9, by decide⟩ = vigenereExamplePlaintext ⟨10, by decide⟩ ∧
      vigenereExampleCiphertext ⟨9, by decide⟩ ≠ vigenereExampleCiphertext ⟨10, by decide⟩ ∧
      vigenereExamplePlaintext ⟨13, by decide⟩ = vigenereExamplePlaintext ⟨14, by decide⟩ ∧
      vigenereExampleCiphertext ⟨13, by decide⟩ ≠ vigenereExampleCiphertext ⟨14, by decide⟩ := by
  decide

/-- Disproof of the Table 5 row-1 numeric misprint (`paper.md:248`): under the paper's 0-indexed
alphabet (`A=0, ..., L=11, M=12, ..., Z=25`, `paper.md:57`), substituting the printed value `p = 11`
with key `k = 3` (`D`) gives `(11 + 3) mod 26 = 14 ≠ 15`, whereas the true value `M = 12` yields
`(12 + 3) mod 26 = 15` (`P`). -/
theorem vigenereTable5_row1_misprint_refuted :
    (11 + 3) % 26 ≠ 15 ∧ (12 + 3) % 26 = 15 := by
  decide

/-- Disproof of the Table 6 row-1 numeric misprint (`paper.md:276`): Equation (5) evaluated at
`c = 15` (`P`) and `k = 3` (`D`) gives `(15 + (26 - 3)) mod 26 = 12` (`M`), not `11` (`L`). -/
theorem vigenereTable6_row1_misprint_refuted :
    (15 + (26 - 3)) % 26 ≠ 11 ∧ (15 + (26 - 3)) % 26 = 12 := by
  decide

end Papers.arxiv_2411_14451
