module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Sykot, Md Shawmoon Azad, Wahida
   Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, M. R. C. Mahdy, "Multi-Layered
   Security System: Integrating Quantum Key Distribution with Classical Cryptography to Enhance
   Steganographic Security", arXiv:2408.06964, https://arxiv.org/abs/2408.06964, DOI:
   https://doi.org/10.1016/j.aej.2025.02.056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.Normed.Group.Basic
public import Papers.arxiv_2408_06964.AesCipher
public import Papers.arxiv_2408_06964.E91Protocol
import Mathlib.Data.BitVec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SHA-256 Key Derivation, Steganography Models, and End-to-End Multi-Layered System

Formalizes the SHA-256 key-hashing stage (`H = H'(E91_key)`), LSB and deep-learning steganography
models, and end-to-end correctness of the hybrid E91–SHA-256–AES-256–Steganography architecture of
Sykot et al. (`arXiv:2408.06964`, `main.tex` Sections 3.3–3.5, 4.6, and 7.6–7.8) on top of
`Cslib.Crypto.SHA2`, `Cslib.Crypto.cbcEncryptBlocks`, and `Cslib.Probability.PMF.entropy`.

## Main definitions

* `Papers.arxiv_2408_06964.encodeKeyBits`, `deriveHashedKey`: ASCII bitstring encoding and
  256-bit SHA-256 key derivation `H = H'(E91_key)` via `Cslib.Crypto.SHA2.sha256` (`main.tex:266`).
* `Papers.arxiv_2408_06964.ShaWorkingState`, `shaRoundStep`, `shaRoundInvStep`: FIPS 180-4
  SHA-256 compression round and its explicit inverse (`main.tex:841-856`).
* `Papers.arxiv_2408_06964.RgbPixel`, `lsbEmbedByte`, `lsbExtractByte`, `lsbEmbedPixel`,
  `lsbExtractPixel`: RGB pixel carrier and LSB steganography (`main.tex:878-882`).
* `Papers.arxiv_2408_06964.deepStegaLoss`: deep steganography reconstruction loss
  `L(c, c', s, s') = ‖c - c'‖ + β ‖s - s'‖` (`main.tex:886`).
* `Papers.arxiv_2408_06964.hybridEncryptBlock`, `hybridDecryptBlock`, `hybridEncryptCbc`,
  `hybridDecryptCbc`: end-to-end QKD-hashed AES-256 encryption/decryption (`main.tex:276-291`).

## Main results

* `Papers.arxiv_2408_06964.deriveHashedKey_length`, `sha256Pad_encodeKeyBits_length_mod`:
  SHA-256 always outputs a fixed 32-byte (256-bit) key independent of `E91_key` length and pads
  to a multiple of 64 bytes (`main.tex:243, 806, 871`).
* `Papers.arxiv_2408_06964.shaRoundInvStep_shaRoundStep`: each SHA-256 compression round is a
  bijection on `ShaWorkingState`.
* `Papers.arxiv_2408_06964.sha_shift_vs_rotr_discrepancy`: formal witness documenting the
  compiled-source notation discrepancy (`>>` vs `ROTR` in `main.tex:837, 852-853`).
* `Papers.arxiv_2408_06964.lsbExtractPixel_lsbEmbedPixel`, `lsbEmbedByte_distortion`,
  `lsbEmbedByte_ne_iff`: exact recovery, unit distortion bound, and alteration criterion for LSB
  steganography (`main.tex:878-884`).
* `Papers.arxiv_2408_06964.deepStegaLoss_eq_zero_iff`: lossless reconstruction criterion for
  `β > 0` (`main.tex:884-888`).
* `Papers.arxiv_2408_06964.multiLayeredSystem_end_to_end`: end-to-end lossless transmission
  integrating E91 singlet sifting, SHA-256 hashing, AES-256 CBC encryption/decryption, and
  steganography (`main.tex:181-186, 265-307`).
-/

public section

namespace Papers.arxiv_2408_06964

open Cslib Cslib.Crypto Cslib.Crypto.SHA2 Cslib.Probability.PMF Cslib.Quantum

/-! ### Sections 3.3, 4.6, 7.6–7.7: SHA-256 key derivation and round primitives -/

/-- ASCII `'0'`/`'1'` encoding of a sifted E91 bitstring as bytes (`0x30` for `false`, `0x31` for
`true`), matching the concrete SHA-256 key-hashing convention in `main.tex:245-262, 478`. -/
def encodeKeyBits (bits : List Bool) : List Byte :=
  bits.map fun b => if b then ⟨0x31, by decide⟩ else ⟨0x30, by decide⟩

@[simp] theorem length_encodeKeyBits (bits : List Bool) :
    (encodeKeyBits bits).length = bits.length := by
  simp [encodeKeyBits]

/-- `encodeKeyBits` is injective on arbitrary bitstrings. -/
theorem encodeKeyBits_injective : Function.Injective encodeKeyBits := by
  intro a b h
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp [encodeKeyBits] at h
  | cons x xs ih =>
      cases b with
      | nil => simp [encodeKeyBits] at h
      | cons y ys =>
          simp only [encodeKeyBits, List.map_cons, List.cons.injEq] at h
          have hxy : x = y := by
            cases x <;> cases y <;> simp_all
          exact congrArg₂ List.cons hxy (ih h.2)

/-- SHA-256 key derivation `H = H'(E91_key)` producing a fixed 256-bit (`32`-byte) AES-256 key
via `Cslib.Crypto.SHA2.sha256` (`main.tex:266`). -/
def deriveHashedKey (e91Key : List Bool) : FixedBytes 32 :=
  sha256 (encodeKeyBits e91Key)

/-- Regardless of the sifted E91 key length, `deriveHashedKey` produces an exact 32-byte
(256-bit) digest (`main.tex:243, 871`). -/
theorem deriveHashedKey_length (e91Key : List Bool) :
    (deriveHashedKey e91Key).toList.length = 32 :=
  FixedBytes.length_toList _

/-- Equivalently, `Cslib.Crypto.SHA2.sha256Bytes` on any encoded E91 key has length 32 bytes. -/
theorem sha256Bytes_encodeKeyBits_length (e91Key : List Bool) :
    (sha256Bytes (encodeKeyBits e91Key)).length = 32 := by
  rw [sha256Bytes_eq_toList, FixedBytes.length_toList]

/-- SHA-256 padding always yields a multiple of 64 bytes (512 bits; `main.tex:806`). -/
theorem sha256Pad_encodeKeyBits_length_mod (e91Key : List Bool) :
    (sha256Pad (encodeKeyBits e91Key)).length % 64 = 0 :=
  sha256Pad_length_mod (encodeKeyBits e91Key)

/-- Every E91 key of length `< 2^61` bytes satisfies the FIPS 180-4 SHA-256 input domain bound. -/
theorem validSHA256Input_encodeKeyBits {e91Key : List Bool} (h : e91Key.length < 2 ^ 61) :
    ValidSHA256Input (encodeKeyBits e91Key) := by
  simpa [ValidSHA256Input, length_encodeKeyBits] using h

/-- FIPS 180-4 SHA-256 choice function `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)` (`main.tex:854`). -/
def shaCh (x y z : Word32) : Word32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- FIPS 180-4 SHA-256 majority function `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`
(`main.tex:855`). -/
def shaMaj (x y z : Word32) : Word32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 SHA-256 `Σ₀(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)` (cf. `main.tex:852`). -/
def shaBigSigma0 (x : Word32) : Word32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

/-- FIPS 180-4 SHA-256 `Σ₁(x) = ROTR⁶(x) ⊕ ROTR¹¹(x) ⊕ ROTR²⁵(x)` (cf. `main.tex:853`). -/
def shaBigSigma1 (x : Word32) : Word32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- FIPS 180-4 SHA-256 `σ₀(x) = ROTR⁷(x) ⊕ ROTR¹⁸(x) ⊕ SHR³(x)` (cf. `main.tex:837`). -/
def shaSmallSigma0 (x : Word32) : Word32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

/-- FIPS 180-4 SHA-256 `σ₁(x) = ROTR¹⁷(x) ⊕ ROTR¹⁹(x) ⊕ SHR¹⁰(x)` (cf. `main.tex:837`). -/
def shaSmallSigma1 (x : Word32) : Word32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- The 8-word working state `(a, b, c, d, e, f, g, h)` of the SHA-256 compression loop
(`main.tex:842`). -/
@[ext]
structure ShaWorkingState where
  /-- Working register `a`. -/
  a : Word32
  /-- Working register `b`. -/
  b : Word32
  /-- Working register `c`. -/
  c : Word32
  /-- Working register `d`. -/
  d : Word32
  /-- Working register `e`. -/
  e : Word32
  /-- Working register `f`. -/
  f : Word32
  /-- Working register `g`. -/
  g : Word32
  /-- Working register `h`. -/
  h : Word32

/-- One SHA-256 compression round updating `(a, b, c, d, e, f, g, h)` with round constant `kt`
and message-schedule word `wt` (`main.tex:844-848`). -/
def shaRoundStep (kt wt : Word32) (s : ShaWorkingState) : ShaWorkingState :=
  let t1 := s.h + shaBigSigma1 s.e + shaCh s.e s.f s.g + kt + wt
  let t2 := shaBigSigma0 s.a + shaMaj s.a s.b s.c
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

/-- Explicit inverse of one SHA-256 compression round given `(kt, wt)`. -/
def shaRoundInvStep (kt wt : Word32) (s : ShaWorkingState) : ShaWorkingState :=
  let aOld := s.b
  let bOld := s.c
  let cOld := s.d
  let eOld := s.f
  let fOld := s.g
  let gOld := s.h
  let t2 := shaBigSigma0 aOld + shaMaj aOld bOld cOld
  let t1 := s.a - t2
  let dOld := s.e - t1
  let hOld := t1 - (shaBigSigma1 eOld + shaCh eOld fOld gOld + kt + wt)
  { a := aOld
    b := bOld
    c := cOld
    d := dOld
    e := eOld
    f := fOld
    g := gOld
    h := hOld }

/-- Each SHA-256 compression round is left-invertible given `(kt, wt)`. -/
@[simp] theorem shaRoundInvStep_shaRoundStep (kt wt : Word32) (s : ShaWorkingState) :
    shaRoundInvStep kt wt (shaRoundStep kt wt s) = s := by
  refine ShaWorkingState.ext rfl rfl rfl ?_ rfl rfl rfl ?_
  · dsimp only [shaRoundInvStep, shaRoundStep]
    simp only [add_sub_cancel_right]
  · dsimp only [shaRoundInvStep, shaRoundStep]
    rw [add_sub_cancel_right]
    simp only [add_assoc]
    rw [add_sub_cancel_right]

/-- Each SHA-256 compression round is right-invertible given `(kt, wt)`. -/
@[simp] theorem shaRoundStep_shaRoundInvStep (kt wt : Word32) (s : ShaWorkingState) :
    shaRoundStep kt wt (shaRoundInvStep kt wt s) = s := by
  refine ShaWorkingState.ext ?_ rfl rfl rfl ?_ rfl rfl rfl
  · dsimp only [shaRoundInvStep, shaRoundStep]
    simp only [add_assoc, sub_add_cancel]
  · dsimp only [shaRoundInvStep, shaRoundStep]
    simp only [add_assoc, sub_add_cancel]

/-- Source-discrepancy witness (`main.tex:837, 852-853`): replacing circular right rotations
`ROTR` with logical right shifts `>>>` in `Σ₀, Σ₁, σ₀, σ₁` changes the functions (witnessed at
`x = 1 : Word32`, where all pure logical right shifts vanish while `shaBigSigma0 1 ≠ 0`,
`shaBigSigma1 1 ≠ 0`, `shaSmallSigma0 1 ≠ 0`, and `shaSmallSigma1 1 ≠ 0`). -/
theorem sha_shift_vs_rotr_discrepancy :
    let x : Word32 := 1
    ((x >>> 2) ^^^ (x >>> 13) ^^^ (x >>> 22) = 0 ∧ shaBigSigma0 x ≠ 0) ∧
    ((x >>> 6) ^^^ (x >>> 11) ^^^ (x >>> 25) = 0 ∧ shaBigSigma1 x ≠ 0) ∧
    ((x >>> 7) ^^^ (x >>> 18) ^^^ (x >>> 3) = 0 ∧ shaSmallSigma0 x ≠ 0) ∧
    ((x >>> 17) ^^^ (x >>> 19) ^^^ (x >>> 10) = 0 ∧ shaSmallSigma1 x ≠ 0) := by
  decide

/-- The first 51-bit key `K1` from the key-sensitivity experiment (`main.tex:478`). -/
def paperKeyK1 : List Bool :=
  [false, false, false, false, true, false, false, true, false, true, true, false, false, true,
   true, true, true, false, true, false, true, false, true, true, true, true, true, false, true,
   false, true, true, true, false, true, true, true, false, true, false, true, true, true, true,
   true, false, true, false, true, true, true]

/-- The 1-bit-flipped 51-bit key `K2` from the key-sensitivity experiment (`main.tex:478`). -/
def paperKeyK2 : List Bool :=
  [true, false, false, false, true, false, false, true, false, true, true, false, false, true,
   true, true, true, false, true, false, true, false, true, true, true, true, true, false, true,
   false, true, true, true, false, true, true, true, false, true, false, true, true, true, true,
   true, false, true, false, true, true, true]

/-- `K1` and `K2` both have length `51`, differ in exactly `1` bit, and are valid SHA-256 inputs
(`main.tex:477-478`). -/
theorem paperKeyK1_paperKeyK2_props :
    paperKeyK1.length = 51 ∧ paperKeyK2.length = 51 ∧
    ((List.zipWith (fun a b => if a != b then 1 else 0) paperKeyK1 paperKeyK2).sum = 1) ∧
    ValidSHA256Input (encodeKeyBits paperKeyK1) ∧ ValidSHA256Input (encodeKeyBits paperKeyK2) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    exact validSHA256Input_encodeKeyBits (by decide)

/-! ### Section 7.8: LSB-based steganography and deep steganography loss -/

/-- An 8-bit RGB image pixel `(R, G, B)` (`main.tex:880`). -/
@[ext]
structure RgbPixel where
  /-- Red channel intensity in `{0, …, 255}`. -/
  r : Byte
  /-- Green channel intensity in `{0, …, 255}`. -/
  g : Byte
  /-- Blue channel intensity in `{0, …, 255}`. -/
  b : Byte

/-- Embed one secret bit into the least significant bit of an 8-bit channel intensity
(`main.tex:878-882`). -/
def lsbEmbedByte (v : Byte) (bit : Bool) : Byte :=
  ⟨2 * (v.val / 2) + if bit then 1 else 0, by
    have := v.isLt
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

/-- Extract the least significant bit of an 8-bit channel intensity. -/
def lsbExtractByte (v : Byte) : Bool :=
  v.val % 2 == 1

/-- Extracting the LSB recovers the exact embedded bit. -/
@[simp] theorem lsbExtractByte_lsbEmbedByte (v : Byte) (bit : Bool) :
    lsbExtractByte (lsbEmbedByte v bit) = bit := by
  simp only [lsbExtractByte, lsbEmbedByte]
  cases bit <;> simp

/-- LSB embedding alters a byte intensity by at most `1` unit. -/
theorem lsbEmbedByte_distortion (v : Byte) (bit : Bool) :
    |((lsbEmbedByte v bit).val : ℤ) - (v.val : ℤ)| ≤ 1 := by
  simp only [lsbEmbedByte]
  rw [abs_le]
  cases bit <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero] <;>
    constructor <;> omega

/-- LSB embedding modifies a byte if and only if the embedded bit differs from its original LSB
(`main.tex:884`). -/
theorem lsbEmbedByte_ne_iff (v : Byte) (bit : Bool) :
    lsbEmbedByte v bit ≠ v ↔ lsbExtractByte v ≠ bit := by
  simp only [ne_eq, Fin.ext_iff, lsbEmbedByte, lsbExtractByte]
  cases bit <;> simp <;> omega

/-- Embed three secret bits `(br, bg, bb)` into the LSBs of an RGB pixel (`main.tex:880-882`). -/
def lsbEmbedPixel (p : RgbPixel) (br bg bb : Bool) : RgbPixel where
  r := lsbEmbedByte p.r br
  g := lsbEmbedByte p.g bg
  b := lsbEmbedByte p.b bb

/-- Extract the three embedded LSB bits from an RGB pixel. -/
def lsbExtractPixel (p : RgbPixel) : Bool × Bool × Bool :=
  (lsbExtractByte p.r, lsbExtractByte p.g, lsbExtractByte p.b)

/-- LSB extraction recovers all three secret bits embedded in an RGB pixel. -/
@[simp] theorem lsbExtractPixel_lsbEmbedPixel (p : RgbPixel) (br bg bb : Bool) :
    lsbExtractPixel (lsbEmbedPixel p br bg bb) = (br, bg, bb) := by
  simp [lsbExtractPixel, lsbEmbedPixel]

/-- Deep steganography reconstruction loss `L(c, c', s, s') = ‖c - c'‖ + β ‖s - s'‖`
(`main.tex:886`). -/
noncomputable def deepStegaLoss {E : Type*} [SeminormedAddCommGroup E]
    (β : ℝ) (c c' s s' : E) : ℝ :=
  ‖c - c'‖ + β * ‖s - s'‖

/-- Deep steganography loss is nonnegative whenever the trade-off parameter `β ≥ 0`. -/
theorem deepStegaLoss_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {β : ℝ} (hβ : 0 ≤ β) (c c' s s' : E) :
    0 ≤ deepStegaLoss β c c' s s' := by
  rw [deepStegaLoss]
  have h1 : 0 ≤ ‖c - c'‖ := norm_nonneg _
  have h2 : 0 ≤ β * ‖s - s'‖ := mul_nonneg hβ (norm_nonneg _)
  linarith

/-- Lossless reconstruction characterization (`main.tex:884-888`): for `β > 0` in any normed
space, `L(c, c', s, s') = 0` if and only if both cover and secret images are reconstructed
losslessly (`c = c'` and `s = s'`). -/
theorem deepStegaLoss_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    {β : ℝ} (hβ : 0 < β) (c c' s s' : E) :
    deepStegaLoss β c c' s s' = 0 ↔ c = c' ∧ s = s' := by
  rw [deepStegaLoss]
  constructor
  · intro h
    have h1 : 0 ≤ ‖c - c'‖ := norm_nonneg _
    have h2 : 0 ≤ β * ‖s - s'‖ := mul_nonneg hβ.le (norm_nonneg _)
    have hc0 : ‖c - c'‖ = 0 := by linarith
    have hs0 : β * ‖s - s'‖ = 0 := by linarith
    have hs0' : ‖s - s'‖ = 0 := (mul_eq_zero.mp hs0).resolve_left hβ.ne'
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hc0), sub_eq_zero.mp (norm_eq_zero.mp hs0')⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Deep steganography loss is monotone in the trade-off weight `β`. -/
theorem deepStegaLoss_mono_beta {E : Type*} [SeminormedAddCommGroup E]
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (c c' s s' : E) :
    deepStegaLoss β₁ c c' s s' ≤ deepStegaLoss β₂ c c' s s' := by
  rw [deepStegaLoss, deepStegaLoss]
  have h := mul_le_mul_of_nonneg_right hβ (norm_nonneg (s - s'))
  linarith

/-! ### Sections 3.1–3.5: End-to-end Multi-Layered Hybrid Security System -/

/-- Hybrid single-block encryption `C = AES_encrypt(I, H'(E91_key))` (`main.tex:276, 283`). -/
noncomputable def hybridEncryptBlock (stego : AesState) (e91Key : List Bool) : AesState :=
  aes256Encrypt stego (deriveHashedKey e91Key)

/-- Hybrid single-block decryption `I = AES_decrypt(C, H'(E91_key))` (`main.tex:289`). -/
noncomputable def hybridDecryptBlock (cipher : AesState) (e91Key : List Bool) : AesState :=
  aes256Decrypt cipher (deriveHashedKey e91Key)

/-- Exact single-block roundtrip for the QKD–SHA-256–AES-256 system (`main.tex:276-291`). -/
@[simp] theorem hybridDecryptBlock_hybridEncryptBlock (stego : AesState) (e91Key : List Bool) :
    hybridDecryptBlock (hybridEncryptBlock stego e91Key) e91Key = stego :=
  aes256Decrypt_aes256Encrypt stego (deriveHashedKey e91Key)

/-- Exact reverse single-block roundtrip. -/
@[simp] theorem hybridEncryptBlock_hybridDecryptBlock (cipher : AesState) (e91Key : List Bool) :
    hybridEncryptBlock (hybridDecryptBlock cipher e91Key) e91Key = cipher :=
  aes256Encrypt_aes256Decrypt cipher (deriveHashedKey e91Key)

/-- Hybrid block encryption is a bijection on `AesState`, hence preserves the Shannon entropy of
any distribution over 128-bit stego-image blocks. -/
theorem hybridEncryptBlock_preserves_entropy (e91Key : List Bool) (p : PMF AesState) :
    entropy (p.map (fun s => hybridEncryptBlock s e91Key)) = entropy p := by
  refine entropy_map_of_injective p ?_
  intro s₁ s₂ h
  have := congr_arg (fun c => hybridDecryptBlock c e91Key) h
  simpa only [hybridDecryptBlock_hybridEncryptBlock] using this

/-- Hybrid multi-block CBC-mode encryption of serialized stego-image blocks using the SHA-256
hashed E91 key. -/
noncomputable def hybridEncryptCbc (e91Key : List Bool) (iv : BitString 128)
    (stegoBlocks : List (BitString 128)) : List (BitString 128) :=
  aes256CbcEncrypt (deriveHashedKey e91Key) iv stegoBlocks

/-- Hybrid multi-block CBC-mode decryption using the SHA-256 hashed E91 key. -/
noncomputable def hybridDecryptCbc (e91Key : List Bool) (iv : BitString 128)
    (cipherBlocks : List (BitString 128)) : List (BitString 128) :=
  aes256CbcDecrypt (deriveHashedKey e91Key) iv cipherBlocks

/-- End-to-end correctness of the multi-layered QKD–SHA-256–AES-256–Steganography system
(`main.tex:181-186, 265-307`):
1. Under an eavesdropper-free pure singlet channel (`p = 1`), the E91 CHSH test achieves maximal
   violation `-2√2` and matched bases exhibit perfect anti-correlation, so Alice's key `e91Key`
   and Bob's bit-flipped sifted key agree identically (`bobKey = aliceKey`).
2. Both parties derive the identical fixed 32-byte (256-bit) key `H = deriveHashedKey e91Key`.
3. Encrypting any stego-image `hide c s` in AES-256 CBC mode under `H` and decrypting under `H`
   recovers `hide c s` identically, introducing zero additional distortion to the revealing network
   or its deep-steganography loss `L(c, c', s, s')`. -/
theorem multiLayeredSystem_end_to_end {E : Type*} [SeminormedAddCommGroup E]
    (aliceKey bobRawKey : List Bool) (hAnticorr : bobRawKey = aliceKey.map Bool.not)
    (iv : BitString 128)
    (hide : E → E → List (BitString 128)) (reveal : List (BitString 128) → E × E)
    (β : ℝ) (c s : E) :
    let bobKey := bobRawKey.map Bool.not
    let transmitted := hybridDecryptCbc bobKey iv (hybridEncryptCbc aliceKey iv (hide c s))
    e91CHSH (fun i j =>
      pureCorrelation bellPsiMinus (spinObs (e91AliceAngle i)) (spinObs (e91BobAngle j))) =
      -(2 * Real.sqrt 2) ∧
    (∀ θ a, (POVM.kronecker (spinPOVM θ) (spinPOVM θ)).prob bellPsiMinus (a, a) = 0) ∧
    bobKey = aliceKey ∧
    (deriveHashedKey aliceKey).toList.length = 32 ∧
    transmitted = hide c s ∧
    deepStegaLoss β c (reveal transmitted).1 s (reveal transmitted).2 =
      deepStegaLoss β c (reveal (hide c s)).1 s (reveal (hide c s)).2 := by
  have hbob : bobRawKey.map Bool.not = aliceKey := by
    rw [hAnticorr, List.map_map]
    have hcomp : Bool.not ∘ Bool.not = id := by funext b; cases b <;> rfl
    simp [hcomp]
  dsimp only
  rw [hbob]
  have htrans : hybridDecryptCbc aliceKey iv (hybridEncryptCbc aliceKey iv (hide c s)) =
      hide c s := aes256CbcDecrypt_aes256CbcEncrypt (deriveHashedKey aliceKey) iv (hide c s)
  have hanti : ∀ θ a, (POVM.kronecker (spinPOVM θ) (spinPOVM θ)).prob bellPsiMinus (a, a) = 0 := by
    intro θ a
    simp [singlet_matched_anticorrelation]
  exact ⟨e91CHSH_singlet, hanti, rfl, deriveHashedKey_length aliceKey, htrans, by rw [htrans]⟩

/-- Concrete non-degenerate joint witness inhabiting the full multi-layered pipeline on
`paperKeyK1`, a nontrivial `RgbPixel`, a nontrivial `AesState`, and a nonzero `ℝ` image vector. -/
theorem multiLayeredSystem_nonvacuity_witness :
    let bobRaw := paperKeyK1.map Bool.not
    let iv : BitString 128 := fun i => i.val % 2 == 1
    let stegoBlock : AesState := Matrix.of fun r c => ⟨(16 * r.val + c.val + 1) % 256, by omega⟩
    let p : RgbPixel := ⟨⟨120, by decide⟩, ⟨45, by decide⟩, ⟨200, by decide⟩⟩
    bobRaw.map Bool.not = paperKeyK1 ∧
    hybridDecryptBlock (hybridEncryptBlock stegoBlock paperKeyK1) (bobRaw.map Bool.not) =
      stegoBlock ∧
    hybridDecryptCbc (bobRaw.map Bool.not) iv
        (hybridEncryptCbc paperKeyK1 iv [aesStateEquivBitString stegoBlock]) =
      [aesStateEquivBitString stegoBlock] ∧
    lsbExtractPixel (lsbEmbedPixel p true false true) = (true, false, true) ∧
    deepStegaLoss (1 : ℝ) (3 : ℝ) (3 : ℝ) (5 : ℝ) (5 : ℝ) = 0 := by
  have hbob : (paperKeyK1.map Bool.not).map Bool.not = paperKeyK1 := by
    rw [List.map_map]
    have hcomp : Bool.not ∘ Bool.not = id := by funext b; cases b <;> rfl
    simp [hcomp]
  dsimp only
  rw [hbob]
  refine ⟨rfl, hybridDecryptBlock_hybridEncryptBlock _ _,
    aes256CbcDecrypt_aes256CbcEncrypt _ _ _,
    lsbExtractPixel_lsbEmbedPixel _ _ _ _, ?_⟩
  exact (deepStegaLoss_eq_zero_iff (by norm_num : (0 : ℝ) < 1) _ _ _ _).mpr ⟨rfl, rfl⟩

end Papers.arxiv_2408_06964
