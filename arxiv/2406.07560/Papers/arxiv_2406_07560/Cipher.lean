module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dr Chandra Sekhar Sanaboina, Tejaswini
   Yadla, "An Effective Approach to Scramble Multiple Diagnostic Imageries Using Chaos-Based
   Cryptography", arXiv:2406.07560, https://arxiv.org/abs/2406.07560, DOI:
   https://doi.org/10.47164/ijngc.v13i4.867. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic
import Cslib.Probability.PMF
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.NormNum

/-!
# Split-Confusion-Diffusion Image Cipher of `arXiv:2406.07560` (Section 3.2 & Section 4.1)

This module formalizes the image-splitting, quantization, bitwise XOR diffusion, and two-round
permutation architecture of Section 3.2 (Algorithms 1–2, Eqs. (3)–(8), `paper.md` lines 90–179)
and histogram / cryptographic properties related to Section 4.1 (`paper.md` lines 201–212) of
Dr Chandra Sekhar Sanaboina and Tejaswini Yadla, *"An Effective Approach to Scramble Multiple
Diagnostic Imageries Using Chaos-Based Cryptography"* (`arXiv:2406.07560`), connected directly
to `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` and `Cslib.Crypto.Cipher`.

## Main definitions

- `Papers.arxiv_2406_07560.Image`, `GrayImage`, `HalfVec`: 8-bit (`BitVec 8`) pixel image
  carriers of dimensions `D × H × W` (with `D = 1` for grayscale, `D = 3` for color)
- `Papers.arxiv_2406_07560.quantizeByte`: Eq. (3) real-to-byte quantization
  `mod (round (10^12 * z), 256)`
- `Papers.arxiv_2406_07560.flattenSplitEquiv`: canonical bijection between `Image D H W` and
  paired halves `HalfVec m × HalfVec m` whenever `D * H * W = 2 * m`
- `Papers.arxiv_2406_07560.SchemeKey`: structured symmetric key holding both diffusion
  keystream pairs and both half-permutation pairs
- `Papers.arxiv_2406_07560.encrypt`, `decrypt`: Algorithm 1 encryption and exact inverse
  Algorithm 2 decryption
- `Papers.arxiv_2406_07560.toCslibCipher`, `toEncScheme`: upstream `Cslib.Crypto.Cipher` and
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` instantiations
- `Papers.arxiv_2406_07560.pixelHistogram`, `hammingDist`: intensity histogram and pixel
  Hamming distance

## Main results

- `not_injective_byteKeystream`, `literal_eq5_not_bijective`: Formalization Note 2 proving by
  pigeonhole that literal mod-256 indexing from Eq. (3) cannot induce a bijection in Eq. (5)
  whenever `m > 256`
- `decrypt_encrypt`, `encrypt_decrypt`, `encrypt_bijective`, `toCslibCipher_correct`: exact
  round-trip invertibility and `Cslib.Crypto.Cipher.Correct`
- `ciphertextDist_eq_uniform`, `toEncScheme_perfectlySecret`,
  `advantage_oneTimeExperiment_eq_zero`: exact ciphertext uniformity, information-theoretic
  perfect secrecy (`EncScheme.PerfectlySecret`), and zero one-time semantic-security advantage
  under a uniformly sampled key
- `pixelHistogram_comp_equiv`, `sum_pixelHistogram`: exact intensity-histogram preservation
  under coordinate permutations
- `hammingDist_encrypt`: exact preservation of pixel Hamming distance under fixed key (showing
  that Algorithm 1's pixelwise XOR + permutation without ciphertext chaining maps single-pixel
  plaintext changes to single-pixel ciphertext changes)
- `decryptStep5ExtraXor_ne_of_extra_ne_zero`: Formalization Note 3 proving that inserting an
  extra non-zero XOR step as printed in Algorithm 2 Step 5 breaks decryption recovery
-/

public section

namespace Papers.arxiv_2406_07560

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability

/-! ### Pixel Image Carriers & Eq. (3) Byte Quantization -/

/-- An 8-bit `D × H × W` image (`D = 1` for grayscale, `D = 3` for color; Section 3.2,
`paper.md` line 98). -/
abbrev Image (D H W : ℕ) : Type :=
  Fin D × Fin H × Fin W → BitVec 8

/-- A 2D 8-bit grayscale image (`D = 1`, size `H × W`). -/
abbrev GrayImage (H W : ℕ) : Type :=
  Image 1 H W

/-- A 1D half-image byte vector of length `m = (D * H * W) / 2`. -/
abbrev HalfVec (m : ℕ) : Type :=
  Fin m → BitVec 8

/-- Eq. (3) (`paper.md`, line 120): quantize a real chaotic state `z` to an 8-bit byte via
`mod (round (10^12 * z), 256)`. -/
noncomputable def quantizeByte (z : ℝ) : BitVec 8 :=
  BitVec.ofInt 8 (round ((10 : ℝ) ^ 12 * z))

/-- Every quantized byte lies in `[0, 255]`. -/
theorem quantizeByte_toNat_lt (z : ℝ) : (quantizeByte z).toNat < 256 :=
  (quantizeByte z).isLt

/-- The natural value of `quantizeByte z` equals `(round (10^12 * z) % 256).toNat`. -/
theorem quantizeByte_toNat_eq (z : ℝ) :
    (quantizeByte z).toNat = (round ((10 : ℝ) ^ 12 * z) % 256).toNat := by
  simp only [quantizeByte, BitVec.toNat_ofInt]
  norm_num

/-! ### Formalization Note 2: Pigeonhole Obstruction for Literal Eq. (3) + Eq. (5) -/

/-- The cardinality of `BitVec 8` is `256`. -/
theorem card_bitVec_eight : Fintype.card (BitVec 8) = 256 := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  norm_num

/-- **Formalization Note 2 (Pigeonhole obstruction for Eq. (3) + Eq. (5))**:
Any byte keystream `K : Fin m → BitVec 8` of length `m > 256` fails to be injective. -/
theorem not_injective_byteKeystream {m : ℕ} (hm : 256 < m) (K : Fin m → BitVec 8) :
    ¬ Function.Injective K := by
  intro hinj
  have hle : Fintype.card (Fin m) ≤ Fintype.card (BitVec 8) :=
    Fintype.card_le_of_injective K hinj
  rw [Fintype.card_fin, card_bitVec_eight] at hle
  omega

/-- Consequently, literally indexing a half-image of length `m > 256` through a mod-256 byte
keystream (Eq. (3) plugged directly into Eq. (5)) can never yield a bijection on `Fin m`. -/
theorem literal_eq5_not_bijective {m : ℕ} (hm : 256 < m) (K : Fin m → BitVec 8)
    (idx : BitVec 8 → Fin m) : ¬ Function.Bijective (idx ∘ K) := by
  intro hbij
  exact not_injective_byteKeystream hm K (Function.Injective.of_comp hbij.1)

/-- Concrete non-degenerate witness of the pigeonhole obstruction at `m = 257`. -/
theorem literal_eq5_obstruction_witness (K : Fin 257 → BitVec 8) (idx : BitVec 8 → Fin 257) :
    ¬ Function.Bijective (idx ∘ K) :=
  literal_eq5_not_bijective (by omega) K idx

/-! ### Canonical Flattening & Image Splitting (`D × H × W = 2 * m`) -/

/-- Index-level equivalence flattening `Fin D × Fin H × Fin W` into `Fin m ⊕ Fin m` when
`D * H * W = 2 * m` (Section 3.2, Algorithm 1 Step 2, `paper.md` lines 98–100, 115). -/
def indexSplitEquiv {D H W m : ℕ} (h : D * H * W = 2 * m) :
    Fin D × Fin H × Fin W ≃ Fin m ⊕ Fin m :=
  let e1 : Fin D × (Fin H × Fin W) ≃ Fin D × Fin (H * W) :=
    Equiv.prodCongr (Equiv.refl (Fin D)) finProdFinEquiv
  let e2 : Fin D × Fin (H * W) ≃ Fin (D * (H * W)) := finProdFinEquiv
  let hsum : D * (H * W) = m + m := by rw [← mul_assoc, h, two_mul]
  let e3 : Fin (D * (H * W)) ≃ Fin (m + m) := finCongr hsum
  (e1.trans (e2.trans e3)).trans finSumFinEquiv.symm

/-- Canonical equivalence between `Image D H W` and a pair of half-image vectors
`HalfVec m × HalfVec m` whenever `D * H * W = 2 * m` (Algorithm 1 Steps 2 & 9, Eq. (6)). -/
def flattenSplitEquiv {D H W m : ℕ} (h : D * H * W = 2 * m) :
    Image D H W ≃ HalfVec m × HalfVec m :=
  (Equiv.arrowCongr (indexSplitEquiv h) (Equiv.refl (BitVec 8))).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (BitVec 8))

/-! ### Key Structure & Two-Round Confusion-Diffusion Operations (Eqs. (4)–(8)) -/

/-- Structured symmetric key for the two-round split-confusion-diffusion cipher
(Section 3.2, Algorithms 1–2, `paper.md` lines 112–179). -/
@[ext]
structure SchemeKey (m : ℕ) where
  /-- Round-1 bitwise XOR diffusion keystreams for the two halves (Eq. (4)). -/
  diffKey1 : HalfVec m × HalfVec m
  /-- Round-1 half-image permutations derived from the 1st vectors of Eqs. (1)–(2) (Eq. (5)). -/
  perm1 : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
  /-- Round-2 bitwise XOR diffusion keystreams applied after swapping halves (Step 7). -/
  diffKey2 : HalfVec m × HalfVec m
  /-- Round-2 half-image re-permutations applied 3 times (Step 8, Eq. (5)). -/
  perm2 : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)

/-- Product-type auxiliary key holding all fields of `SchemeKey m` except `diffKey2`. -/
abbrev SchemeKeyPrefix (m : ℕ) : Type :=
  (HalfVec m × HalfVec m) ×
    (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) ×
    (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))

/-- Canonical equivalence decomposing `SchemeKey m` into `(prefix, diffKey2)`. -/
def schemeKeyEquiv (m : ℕ) :
    SchemeKey m ≃ SchemeKeyPrefix m × (HalfVec m × HalfVec m) where
  toFun k := ((k.diffKey1, k.perm1, k.perm2), k.diffKey2)
  invFun p := ⟨p.1.1, p.1.2.1, p.2, p.1.2.2⟩
  left_inv k := by cases k; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl

instance instFintypeSchemeKey (m : ℕ) : Fintype (SchemeKey m) :=
  Fintype.ofEquiv _ (schemeKeyEquiv m).symm

instance instNonemptySchemeKey (m : ℕ) : Nonempty (SchemeKey m) :=
  ⟨⟨(0, 0), (1, 1), (0, 0), (1, 1)⟩⟩

/-- Bitwise XOR diffusion on a half-image vector (Eq. (4), `paper.md` line 126). -/
def xorVec {m : ℕ} (k v : HalfVec m) : HalfVec m :=
  fun i ↦ v i ^^^ k i

/-- Bitwise XOR diffusion applied independently to both image halves. -/
def xorHalves {m : ℕ} (k h : HalfVec m × HalfVec m) : HalfVec m × HalfVec m :=
  (xorVec k.1 h.1, xorVec k.2 h.2)

/-- Coordinate permutation on a half-image vector (Eq. (5), `paper.md` line 134). -/
def permuteVec {m : ℕ} (π : Equiv.Perm (Fin m)) (v : HalfVec m) : HalfVec m :=
  v ∘ π

/-- Coordinate permutations applied independently to both image halves. -/
def permuteHalves {m : ℕ} (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (h : HalfVec m × HalfVec m) : HalfVec m × HalfVec m :=
  (permuteVec π.1 h.1, permuteVec π.2 h.2)

/-- `xorVec k` is an involution (Eq. (8) inverts Eq. (4)). -/
theorem xorVec_involutive {m : ℕ} (k : HalfVec m) : Function.Involutive (xorVec k) := by
  intro v
  funext i
  simp only [xorVec, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `xorHalves k` is an involution on paired halves. -/
theorem xorHalves_involutive {m : ℕ} (k : HalfVec m × HalfVec m) :
    Function.Involutive (xorHalves k) := by
  intro h
  exact Prod.ext (xorVec_involutive k.1 h.1) (xorVec_involutive k.2 h.2)

/-- `permuteVec π⁻¹` is a left inverse of `permuteVec π`. -/
theorem permuteVec_inv_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (v : HalfVec m) :
    permuteVec π⁻¹ (permuteVec π v) = v := by
  funext i
  simp only [permuteVec, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- `permuteVec π` is a left inverse of `permuteVec π⁻¹`. -/
theorem permuteVec_apply_inv {m : ℕ} (π : Equiv.Perm (Fin m)) (v : HalfVec m) :
    permuteVec π (permuteVec π⁻¹ v) = v := by
  funext i
  simp only [permuteVec, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- `permuteHalves (π.1⁻¹, π.2⁻¹)` is a left inverse of `permuteHalves π`. -/
theorem permuteHalves_inv_apply {m : ℕ} (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (h : HalfVec m × HalfVec m) :
    permuteHalves (π.1⁻¹, π.2⁻¹) (permuteHalves π h) = h :=
  Prod.ext (permuteVec_inv_apply π.1 h.1) (permuteVec_inv_apply π.2 h.2)

/-- `permuteHalves π` is a left inverse of `permuteHalves (π.1⁻¹, π.2⁻¹)`. -/
theorem permuteHalves_apply_inv {m : ℕ} (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (h : HalfVec m × HalfVec m) :
    permuteHalves π (permuteHalves (π.1⁻¹, π.2⁻¹) h) = h :=
  Prod.ext (permuteVec_apply_inv π.1 h.1) (permuteVec_apply_inv π.2 h.2)

/-- Iterating `permuteHalves` `k` times agrees with applying the `k`-th group power of each
permutation. -/
theorem permuteHalves_iterate {m : ℕ} (π : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (k : ℕ) (h : HalfVec m × HalfVec m) :
    (permuteHalves π)^[k] h = permuteHalves (π.1 ^ k, π.2 ^ k) h := by
  induction k generalizing h with
  | zero =>
    exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp only [permuteHalves, permuteVec, Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]

/-- Core half-vector encryption pipeline (Algorithm 1 Steps 5–8, `paper.md` lines 123–138):
Round-1 XOR (`diffKey1`), Round-1 permutation (`perm1`), split swap (`Prod.swap`), Round-2 XOR
(`diffKey2`), and 3-fold Round-2 re-permutation (`perm2`). -/
def encryptHalves {m : ℕ} (key : SchemeKey m) (h : HalfVec m × HalfVec m) :
    HalfVec m × HalfVec m :=
  (permuteHalves key.perm2)^[3]
    (xorHalves key.diffKey2
      (Prod.swap
        (permuteHalves key.perm1
          (xorHalves key.diffKey1 h))))

/-- Core half-vector decryption pipeline (Algorithm 2 exact inverse of Algorithm 1,
`paper.md` lines 148–178): 3-fold inverse permutation (`perm2⁻¹`), Round-2 XOR (`diffKey2`),
split unswap (`Prod.swap`), inverse Round-1 permutation (`perm1⁻¹`), and Round-1 XOR
(`diffKey1`). -/
def decryptHalves {m : ℕ} (key : SchemeKey m) (c : HalfVec m × HalfVec m) :
    HalfVec m × HalfVec m :=
  xorHalves key.diffKey1
    (permuteHalves (key.perm1.1⁻¹, key.perm1.2⁻¹)
      (Prod.swap
        (xorHalves key.diffKey2
          ((permuteHalves (key.perm2.1⁻¹, key.perm2.2⁻¹))^[3] c))))

/-- `decryptHalves key` is a left inverse of `encryptHalves key`. -/
theorem decryptHalves_encryptHalves {m : ℕ} (key : SchemeKey m) (h : HalfVec m × HalfVec m) :
    decryptHalves key (encryptHalves key h) = h := by
  simp only [decryptHalves, encryptHalves, permuteHalves_iterate]
  have hinv : permuteHalves ((key.perm2.1⁻¹) ^ 3, (key.perm2.2⁻¹) ^ 3)
      (permuteHalves (key.perm2.1 ^ 3, key.perm2.2 ^ 3)
        (xorHalves key.diffKey2 (Prod.swap (permuteHalves key.perm1 (xorHalves key.diffKey1 h))))) =
      xorHalves key.diffKey2 (Prod.swap (permuteHalves key.perm1 (xorHalves key.diffKey1 h))) := by
    rw [inv_pow, inv_pow]
    exact permuteHalves_inv_apply (key.perm2.1 ^ 3, key.perm2.2 ^ 3) _
  rw [hinv, xorHalves_involutive, Prod.swap_swap, permuteHalves_inv_apply, xorHalves_involutive]

/-- `encryptHalves key` is a left inverse of `decryptHalves key`. -/
theorem encryptHalves_decryptHalves {m : ℕ} (key : SchemeKey m) (c : HalfVec m × HalfVec m) :
    encryptHalves key (decryptHalves key c) = c := by
  simp only [decryptHalves, encryptHalves, permuteHalves_iterate]
  rw [xorHalves_involutive, permuteHalves_apply_inv, Prod.swap_swap, xorHalves_involutive,
    inv_pow, inv_pow]
  exact permuteHalves_apply_inv (key.perm2.1 ^ 3, key.perm2.2 ^ 3) c

/-- Full Algorithm 1 image encryption on `Image D H W` (`D * H * W = 2 * m`). -/
def encrypt {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m) (P : Image D H W) :
    Image D H W :=
  (flattenSplitEquiv h).symm (encryptHalves key (flattenSplitEquiv h P))

/-- Full Algorithm 2 image decryption on `Image D H W` (`D * H * W = 2 * m`). -/
def decrypt {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m) (C : Image D H W) :
    Image D H W :=
  (flattenSplitEquiv h).symm (decryptHalves key (flattenSplitEquiv h C))

/-- Exact round-trip correctness: decryption recovers every plaintext image identically. -/
theorem decrypt_encrypt {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m)
    (P : Image D H W) : decrypt h key (encrypt h key P) = P := by
  simp only [decrypt, encrypt, Equiv.apply_symm_apply, decryptHalves_encryptHalves,
    Equiv.symm_apply_apply]

/-- Exact reverse round-trip: encrypting a decrypted ciphertext recovers the ciphertext. -/
theorem encrypt_decrypt {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m)
    (C : Image D H W) : encrypt h key (decrypt h key C) = C := by
  simp only [decrypt, encrypt, Equiv.apply_symm_apply, encryptHalves_decryptHalves,
    Equiv.symm_apply_apply]

/-- For every fixed key, `encrypt h key` is a bijection on `Image D H W`. -/
theorem encrypt_bijective {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m) :
    Function.Bijective (encrypt h key) :=
  Function.bijective_iff_has_inverse.mpr ⟨decrypt h key, decrypt_encrypt h key,
    encrypt_decrypt h key⟩

/-! ### Upstream `Cslib.Crypto.Cipher` & `PerfectSecrecy` Integration -/

/-- Package the split-confusion-diffusion cipher as an upstream `Cslib.Crypto.Cipher`. -/
def toCslibCipher {D H W m : ℕ} (h : D * H * W = 2 * m) :
    Cipher (SchemeKey m) (Image D H W) (Image D H W) :=
  Cipher.ofPure (encrypt h) (decrypt h)

/-- Upstream `Cslib.Crypto.Cipher.Correct` holds unconditionally for `toCslibCipher h`. -/
theorem toCslibCipher_correct {D H W m : ℕ} (h : D * H * W = 2 * m) :
    (toCslibCipher h).Correct :=
  Cipher.ofPure_correct (encrypt h) (decrypt h) (decrypt_encrypt h)

/-- Package the split-confusion-diffusion cipher with a uniformly sampled `SchemeKey m` as an
upstream `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`. -/
noncomputable def toEncScheme {D H W m : ℕ} (h : D * H * W = 2 * m) :
    EncScheme (Image D H W) (SchemeKey m) (Image D H W) :=
  EncScheme.ofPure (PMF.uniformOfFintype (SchemeKey m)) (encrypt h) (decrypt h) (decrypt_encrypt h)

private def fixedPrefixEncryptEquiv {D H W m : ℕ} (h : D * H * W = 2 * m)
    (pref : SchemeKeyPrefix m) (P : Image D H W) :
    (HalfVec m × HalfVec m) ≃ Image D H W :=
  let pre := Prod.swap (permuteHalves pref.2.1 (xorHalves pref.1 (flattenSplitEquiv h P)))
  let xorEquiv : (HalfVec m × HalfVec m) ≃ (HalfVec m × HalfVec m) :=
    { toFun := fun k2 ↦ xorHalves k2 pre
      invFun := fun y ↦ xorHalves y pre
      left_inv := fun k2 ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · change pre.1 i ^^^ (pre.1 i ^^^ k2.1 i) = k2.1 i
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        · change pre.2 i ^^^ (pre.2 i ^^^ k2.2 i) = k2.2 i
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      right_inv := fun y ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · change pre.1 i ^^^ (pre.1 i ^^^ y.1 i) = y.1 i
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        · change pre.2 i ^^^ (pre.2 i ^^^ y.2 i) = y.2 i
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] }
  let perm3Equiv : (HalfVec m × HalfVec m) ≃ (HalfVec m × HalfVec m) :=
    { toFun := (permuteHalves pref.2.2)^[3]
      invFun := (permuteHalves (pref.2.2.1⁻¹, pref.2.2.2⁻¹))^[3]
      left_inv := fun v ↦ by
        rw [permuteHalves_iterate, permuteHalves_iterate, inv_pow, inv_pow]
        exact permuteHalves_inv_apply (pref.2.2.1 ^ 3, pref.2.2.2 ^ 3) v
      right_inv := fun v ↦ by
        rw [permuteHalves_iterate, permuteHalves_iterate, inv_pow, inv_pow]
        exact permuteHalves_apply_inv (pref.2.2.1 ^ 3, pref.2.2.2 ^ 3) v }
  (xorEquiv.trans perm3Equiv).trans (flattenSplitEquiv h).symm

/-- **Exact ciphertext uniformity (Section 4.1 ideal uniform-histogram guarantee)**:
When `SchemeKey m` is sampled uniformly, the ciphertext distribution for every plaintext image
`P` is the exact uniform distribution on `Image D H W`. -/
theorem ciphertextDist_eq_uniform {D H W m : ℕ} (h : D * H * W = 2 * m) (P : Image D H W) :
    (toEncScheme h).ciphertextDist P = PMF.uniformOfFintype (Image D H W) := by
  have hunif : PMF.uniformOfFintype (SchemeKey m) =
      (PMF.uniformOfFintype (SchemeKeyPrefix m × (HalfVec m × HalfVec m))).map
        (schemeKeyEquiv m).symm :=
    (Cslib.Probability.PMF.uniformOfFintype_map_equiv (schemeKeyEquiv m).symm).symm
  have hprod : PMF.uniformOfFintype (SchemeKeyPrefix m × (HalfVec m × HalfVec m)) =
      (PMF.uniformOfFintype (SchemeKeyPrefix m)).bind fun pref ↦
        (PMF.uniformOfFintype (HalfVec m × HalfVec m)).map fun k2 ↦ (pref, k2) :=
    (Cslib.Probability.PMF.uniformOfFintype_prod _ _).symm
  change (PMF.uniformOfFintype (SchemeKey m)).bind (fun k ↦ PMF.pure (encrypt h k P)) = _
  rw [hunif, hprod, PMF.map_bind, PMF.bind_bind]
  have hinner : ∀ pref : SchemeKeyPrefix m,
      (((PMF.uniformOfFintype (HalfVec m × HalfVec m)).map fun k2 ↦ (pref, k2)).map
        (schemeKeyEquiv m).symm).bind (fun k ↦ PMF.pure (encrypt h k P)) =
      PMF.uniformOfFintype (Image D H W) := by
    intro pref
    rw [PMF.map_comp]
    change ((PMF.uniformOfFintype (HalfVec m × HalfVec m)).map
        ((schemeKeyEquiv m).symm ∘ fun k2 ↦ (pref, k2))).bind (PMF.pure ∘ fun k ↦ encrypt h k P) =
      PMF.uniformOfFintype (Image D H W)
    rw [PMF.bind_pure_comp, PMF.map_comp]
    have hfn : ((fun k ↦ encrypt h k P) ∘
        ((schemeKeyEquiv m).symm ∘ fun k2 ↦ (pref, k2))) =
        fixedPrefixEncryptEquiv h pref P := by
      funext k2
      rfl
    rw [hfn]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (fixedPrefixEncryptEquiv h pref P)
  simp only [hinner, PMF.bind_const]

/-- **Information-theoretic perfect secrecy**:
Under a fresh uniformly sampled `SchemeKey m`, `toEncScheme h` satisfies
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`. -/
theorem toEncScheme_perfectlySecret {D H W m : ℕ} (h : D * H * W = 2 * m) :
    (toEncScheme h).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun P₀ P₁ ↦
    (ciphertextDist_eq_uniform h P₀).trans (ciphertextDist_eq_uniform h P₁).symm

/-- **Zero one-time semantic-security advantage**:
Against every two-stage adversary `A`, the `Cslib.Crypto.Cipher.oneTimeExperiment` advantage of
`toCslibCipher h` with uniformly sampled `SchemeKey m` is identically `0`. -/
theorem advantage_oneTimeExperiment_eq_zero {D H W m : ℕ} {σ : Type}
    (h : D * H * W = 2 * m) (valid : Image D H W → Image D H W → Bool)
    (A : TwoStage Unit (MessagePair (Image D H W)) (Image D H W) Bool σ) :
    Experiment.advantage
        ((toCslibCipher h).oneTimeExperiment (ProbComp.uniform (SchemeKey m)) valid A false)
        ((toCslibCipher h).oneTimeExperiment (ProbComp.uniform (SchemeKey m)) valid A true) =
      0 :=
  Cipher.advantage_oneTimeExperiment_eq_zero_of_perfectlySecret
    (toCslibCipher h) (ProbComp.uniform (SchemeKey m)) (toEncScheme h)
    (ProbComp.eval_uniform (SchemeKey m)).symm (fun _ _ ↦ ProbComp.eval_pure _)
    (toEncScheme_perfectlySecret h) valid A

/-! ### Histogram Preservation & Exact Pixel Hamming Distance (Section 4.1) -/

/-- Grayscale intensity histogram (Section 4.1, `paper.md` lines 201–212): count of pixels in
`I` taking byte value `v : BitVec 8`. -/
def pixelHistogram {D H W : ℕ} (I : Image D H W) (v : BitVec 8) : ℕ :=
  (Finset.univ.filter fun p ↦ I p = v).card

/-- The pixel histogram entries sum to the total pixel count `D * H * W`. -/
theorem sum_pixelHistogram {D H W : ℕ} (I : Image D H W) :
    ∑ v : BitVec 8, pixelHistogram I v = D * H * W := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin D × Fin H × Fin W)))
    (t := (Finset.univ : Finset (BitVec 8))) (f := I) (fun _ _ ↦ Finset.mem_univ _)
  simpa only [pixelHistogram, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    mul_assoc] using hpart.symm

/-- Pure coordinate permutation preserves the pixel histogram identically at every intensity. -/
theorem pixelHistogram_comp_equiv {D H W : ℕ} (σ : Equiv.Perm (Fin D × Fin H × Fin W))
    (I : Image D H W) (v : BitVec 8) :
    pixelHistogram (I ∘ σ) v = pixelHistogram I v := by
  refine Finset.card_bij (fun p _ ↦ σ p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun q hq ↦ ⟨σ.symm q, ?_, σ.apply_symm_apply q⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hp ⊢
    exact hp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hq ⊢
    rwa [σ.apply_symm_apply]

/-- Pixelwise Hamming distance between two images: number of coordinates where they differ. -/
def hammingDist {D H W : ℕ} (I₁ I₂ : Image D H W) : ℕ :=
  (Finset.univ.filter fun p ↦ I₁ p ≠ I₂ p).card

private theorem hammingDist_eq_halves {D H W m : ℕ} (h : D * H * W = 2 * m)
    (I₁ I₂ : Image D H W) :
    hammingDist I₁ I₂ =
      (Finset.univ.filter fun i : Fin m ↦
          (flattenSplitEquiv h I₁).1 i ≠ (flattenSplitEquiv h I₂).1 i).card +
        (Finset.univ.filter fun i : Fin m ↦
          (flattenSplitEquiv h I₁).2 i ≠ (flattenSplitEquiv h I₂).2 i).card := by
  let e := indexSplitEquiv h
  have hsum : hammingDist I₁ I₂ =
      (Finset.univ.filter fun s : Fin m ⊕ Fin m ↦ I₁ (e.symm s) ≠ I₂ (e.symm s)).card := by
    refine Finset.card_bij (fun p _ ↦ e p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, ?_, e.apply_symm_apply s⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [e.symm_apply_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
  rw [hsum]
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin m ↦ I₁ (e.symm (Sum.inl i)) ≠ I₂ (e.symm (Sum.inl i))).map
        ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter fun i : Fin m ↦ I₁ (e.symm (Sum.inr i)) ≠ I₂ (e.symm (Sum.inr i))).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, hEq⟩
    cases hEq
  have hunion : (Finset.univ.filter fun s : Fin m ⊕ Fin m ↦ I₁ (e.symm s) ≠ I₂ (e.symm s)) =
      ((Finset.univ.filter fun i : Fin m ↦ I₁ (e.symm (Sum.inl i)) ≠ I₂ (e.symm (Sum.inl i))).map
        ⟨Sum.inl, Sum.inl_injective⟩) ∪
      ((Finset.univ.filter fun i : Fin m ↦ I₁ (e.symm (Sum.inr i)) ≠ I₂ (e.symm (Sum.inr i))).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext s
    cases s <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rfl

private theorem card_filter_xorVec_ne {m : ℕ} (k u v : HalfVec m) :
    (Finset.univ.filter fun i : Fin m ↦ xorVec k u i ≠ xorVec k v i).card =
      (Finset.univ.filter fun i : Fin m ↦ u i ≠ v i).card := by
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, xorVec, ne_eq]
  constructor <;> intro h hEq
  · exact h (congrArg (· ^^^ k i) hEq)
  · have hcancel := congrArg (· ^^^ k i) hEq
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at hcancel
    exact h hcancel

private theorem card_filter_permuteVec_ne {m : ℕ} (π : Equiv.Perm (Fin m)) (u v : HalfVec m) :
    (Finset.univ.filter fun i : Fin m ↦ permuteVec π u i ≠ permuteVec π v i).card =
      (Finset.univ.filter fun i : Fin m ↦ u i ≠ v i).card := by
  refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
    (fun j hj ↦ ⟨π.symm j, ?_, π.apply_symm_apply j⟩)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [permuteVec, Function.comp_apply, π.apply_symm_apply] using hj.2

/-- **Exact Hamming-distance preservation under Algorithm 1**:
For every fixed key `key`, encrypting two plaintexts `P₁, P₂` preserves their pixel Hamming
distance exactly. In particular, changing `1` plaintext pixel changes strictly `1` ciphertext
pixel (because Algorithm 1 Eqs. (4)–(5) contain no ciphertext-chaining feedback). -/
theorem hammingDist_encrypt {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m)
    (P₁ P₂ : Image D H W) :
    hammingDist (encrypt h key P₁) (encrypt h key P₂) = hammingDist P₁ P₂ := by
  rw [hammingDist_eq_halves h (encrypt h key P₁) (encrypt h key P₂),
    hammingDist_eq_halves h P₁ P₂]
  simp only [encrypt, Equiv.apply_symm_apply, encryptHalves, permuteHalves_iterate,
    permuteHalves, xorHalves, Prod.swap_prod_mk]
  rw [card_filter_permuteVec_ne, card_filter_permuteVec_ne,
    card_filter_xorVec_ne, card_filter_xorVec_ne, add_comm,
    card_filter_permuteVec_ne, card_filter_permuteVec_ne,
    card_filter_xorVec_ne, card_filter_xorVec_ne]

/-! ### Formalization Note 3: Algorithm 2 Step 5 Extra-XOR Obstruction -/

/-- Decryption variant inserting an extra XOR mask `extra` between Round-2 un-diffusion and
split unswapping (reflecting the extra XOR step printed in Algorithm 2 Step 5, `paper.md`
line 174). -/
def decryptWithStep5ExtraXor {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m)
    (extra : HalfVec m × HalfVec m) (C : Image D H W) : Image D H W :=
  let cHalves := flattenSplitEquiv h C
  let afterR2 := xorHalves key.diffKey2
    ((permuteHalves (key.perm2.1⁻¹, key.perm2.2⁻¹))^[3] cHalves)
  let afterExtra := xorHalves extra afterR2
  let afterR1 := xorHalves key.diffKey1
    (permuteHalves (key.perm1.1⁻¹, key.perm1.2⁻¹) (Prod.swap afterExtra))
  (flattenSplitEquiv h).symm afterR1

/-- When the extra Step-5 XOR mask is zero, `decryptWithStep5ExtraXor` reduces identically to
`decrypt`. -/
theorem decryptWithStep5ExtraXor_zero {D H W m : ℕ} (h : D * H * W = 2 * m) (key : SchemeKey m)
    (C : Image D H W) :
    decryptWithStep5ExtraXor h key (0, 0) C = decrypt h key C := by
  have hzero : ∀ v : HalfVec m × HalfVec m, xorHalves (0, 0) v = v := fun v ↦
    Prod.ext (funext fun _ ↦ BitVec.xor_zero) (funext fun _ ↦ BitVec.xor_zero)
  simp only [decryptWithStep5ExtraXor, decrypt, decryptHalves, hzero]

/-- **Formalization Note 3**: whenever Algorithm 2 Step 5 applies any non-zero extra XOR mask
`extra ≠ (0, 0)`, decryption fails to recover every plaintext image `P`. -/
theorem decryptWithStep5ExtraXor_ne_of_extra_ne_zero {D H W m : ℕ} (h : D * H * W = 2 * m)
    (key : SchemeKey m) {extra : HalfVec m × HalfVec m} (hextra : extra ≠ (0, 0))
    (P : Image D H W) :
    decryptWithStep5ExtraXor h key extra (encrypt h key P) ≠ P := by
  intro heq
  have hhalves := congrArg (flattenSplitEquiv h) heq
  simp only [decryptWithStep5ExtraXor, encrypt, Equiv.apply_symm_apply, encryptHalves,
    permuteHalves_iterate] at hhalves
  have hinv : permuteHalves ((key.perm2.1⁻¹) ^ 3, (key.perm2.2⁻¹) ^ 3)
      (permuteHalves (key.perm2.1 ^ 3, key.perm2.2 ^ 3)
        (xorHalves key.diffKey2
          (Prod.swap (permuteHalves key.perm1 (xorHalves key.diffKey1 (flattenSplitEquiv h P)))))) =
      xorHalves key.diffKey2
        (Prod.swap (permuteHalves key.perm1 (xorHalves key.diffKey1 (flattenSplitEquiv h P)))) := by
    rw [inv_pow, inv_pow]
    exact permuteHalves_inv_apply (key.perm2.1 ^ 3, key.perm2.2 ^ 3) _
  rw [hinv, xorHalves_involutive] at hhalves
  have h1 := congrArg (xorHalves key.diffKey1) hhalves
  rw [xorHalves_involutive] at h1
  have h2 := congrArg (permuteHalves key.perm1) h1
  rw [permuteHalves_apply_inv] at h2
  have h3 := congrArg Prod.swap h2
  rw [Prod.swap_swap] at h3
  set target := Prod.swap (permuteHalves key.perm1 (xorHalves key.diffKey1 (flattenSplitEquiv h P)))
  have hzero : extra = (0, 0) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hc := congrFun (congrArg Prod.fst h3) i
      simp only [xorHalves, xorVec] at hc
      have hcancel := congrArg (target.1 i ^^^ ·) hc
      simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hcancel
      exact hcancel
    · have hc := congrFun (congrArg Prod.snd h3) i
      simp only [xorHalves, xorVec] at hc
      have hcancel := congrArg (target.2 i ^^^ ·) hc
      simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hcancel
      exact hcancel
  exact hextra hzero

/-! ### Non-Degenerate Concrete Joint-Hypothesis Witness (`1 × 2 × 2` Grayscale Image) -/

/-- Unconditional non-degenerate witness on a `1 × 2 × 2` grayscale image (`m = 2`) with
non-identity permutations and non-zero diffusion keys, witnessing round-trip correctness,
Hamming-distance preservation, and Algorithm 2 Step 5 recovery failure. -/
theorem cipher_nonvacuity_witness :
    let h : 1 * 2 * 2 = 2 * 2 := rfl
    let swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let key : SchemeKey 2 :=
      ⟨(fun i ↦ BitVec.ofNat 8 (i.val + 17), fun i ↦ BitVec.ofNat 8 (i.val + 53)),
       (swap2, Equiv.refl _),
       (fun i ↦ BitVec.ofNat 8 (3 * i.val + 91), fun i ↦ BitVec.ofNat 8 (5 * i.val + 12)),
       (Equiv.refl _, swap2)⟩
    let P : GrayImage 2 2 := fun p ↦ BitVec.ofNat 8 (40 * p.2.1.val + 13 * p.2.2.val + 7)
    let extra : HalfVec 2 × HalfVec 2 := (fun _ ↦ 1#8, 0)
    decrypt h key (encrypt h key P) = P ∧
      hammingDist (encrypt h key P) (encrypt h key P) = 0 ∧
      decryptWithStep5ExtraXor h key extra (encrypt h key P) ≠ P := by
  intro h swap2 key P extra
  have hextra : extra ≠ (0, 0) := by
    intro heq
    have h0 : (1#8 : BitVec 8) = 0#8 := congrFun (congrArg Prod.fst heq) 0
    exact absurd h0 (by decide)
  refine ⟨decrypt_encrypt h key P, ?_,
    decryptWithStep5ExtraXor_ne_of_extra_ne_zero h key hextra P⟩
  rw [hammingDist_encrypt]
  simp only [hammingDist, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty]

end Papers.arxiv_2406_07560
