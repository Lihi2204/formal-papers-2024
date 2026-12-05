module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Amaithi Rajan, Vetriselvi V,
   "QMedShield: A Novel Quantum Chaos-based Image Encryption Scheme for Secure Medical Image
   Storage in the Cloud", arXiv:2405.09191, https://arxiv.org/abs/2405.09191, DOI:
   https://doi.org/10.1080/09500340.2024.2436521. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.FinCases

/-!
# Bit-Plane Scrambling and DNA Encoding Algebra for QMedShield

Formalizes Section 3.1 (Bit Plane Scrambling, `main.tex:137-146`), Section 3.4 (DNA Encoding
Rules in Table 2 and DNA XOR Truth Table in Table 3, `main.tex:287-321`), and the 2-bit DNA
plane decomposition used in Steps 1, 4, 7, 9, 10, and 11 of QMedShield (`main.tex:339-359`)
from `arXiv:2405.09191`.

## Main definitions

- `GrayscaleImage`: 8-bit grayscale image represented as `ι → BitVec 8`.
- `bitPlanesEquiv`: bijection between an 8-bit grayscale image and its 8 binary bit planes.
- `scramblePixel`, `scrambleBitPlanes`: bit-plane scrambling under a key permutation
  `σ : Equiv.Perm (Fin 8)`.
- `pixelToQuadsEquiv`: bijection splitting an 8-bit pixel into four 2-bit DNA planes.
- `DNABase`, `dnaComplement`, `table2Encode`, `table2Decode`, `dnaXor`: exact DNA alphabet,
  Table 2 encoding rules, and Table 3 XOR operation.
- `canonicalDNAEncode`: the 8 distinct Watson–Crick complementary 2-bit encoding rules.
- `dnaConfuseQuad`, `dnaConfusePixel`: DNA encode–XOR–decode confusion layer.

## Main results

- `scramblePixel_xor`, `scramblePixel_hammingDist_zero`, `scrambleBitPlanes_inv_left`:
  bit-plane scrambling is an invertible $\mathbb{F}_2$-linear Hamming-weight-preserving map
  fixing pure black (`0#8`) and pure white (`allOnes 8`).
- `table2Encode_complement`, `table2_rule_iii_eq_vii`, `isWatsonCrickRule_iff_exists_canonical`:
  every Table 2 rule is a Watson–Crick complementary bijection, rules `iii` and `vii` in Table 2
  are identical, and `canonicalDNAEncode` exhaustively lists all 8 distinct Watson–Crick rules.
- `dnaXor_comm`, `dnaXor_assoc`, `dnaXor_self`, `table2Encode_zero_xor`: Table 3 DNA XOR forms
  an elementary abelian 2-group isomorphic to `(BitVec 2, ^^^)` via Rule `i`.
- `bitVec2_equiv_affine`, `dnaConfuseQuad_xor_diff`, `dnaConfuseQuad_xor_diff_same_rule`:
  every bijection `BitVec 2 ≃ BitVec 2` is $\mathbb{F}_2$-affine, so the DNA confusion layer is
  always $\mathbb{F}_2$-affine with key-independent linear part (and XOR-difference preserving
  when encoding and decoding rules coincide).
-/

public section

namespace Papers.arxiv_2405_09191

open Cslib.BitString

/-! ### Section 3.1: 8-Bit Grayscale Images and Bit-Plane Scrambling -/

/-- An 8-bit grayscale digital image indexed by pixel coordinates `ι` (e.g. `Fin W × Fin H`),
matching Section 3.1 (`main.tex:139`) and Step 1 (`main.tex:339`). -/
abbrev GrayscaleImage (ι : Type*) : Type _ :=
  ι → BitVec 8

/-- Extracts the 8 binary bit planes `{b₀, …, b₇}` of an 8-bit grayscale image
(Section 3.1, `main.tex:139`; Step 1, `main.tex:339`). -/
def bitPlanes {ι : Type*} (img : GrayscaleImage ι) : Fin 8 → (ι → Bool) :=
  fun k p ↦ equivBitVec.symm (img p) k

/-- Reconstructs an 8-bit grayscale image from its 8 binary bit planes. -/
def fromBitPlanes {ι : Type*} (planes : Fin 8 → (ι → Bool)) : GrayscaleImage ι :=
  fun p ↦ equivBitVec (fun k ↦ planes k p)

/-- Reconstructing from extracted bit planes recovers the original image. -/
@[simp]
theorem fromBitPlanes_bitPlanes {ι : Type*} (img : GrayscaleImage ι) :
    fromBitPlanes (bitPlanes img) = img := by
  funext p
  exact equivBitVec.apply_symm_apply (img p)

/-- Extracting bit planes from a reconstructed image recovers the bit planes. -/
@[simp]
theorem bitPlanes_fromBitPlanes {ι : Type*} (planes : Fin 8 → (ι → Bool)) :
    bitPlanes (fromBitPlanes planes) = planes := by
  funext k p
  exact congrFun (equivBitVec.symm_apply_apply (fun j ↦ planes j p)) k

/-- Bijection between an 8-bit grayscale image and its 8 binary bit planes
(Section 3.1, `main.tex:139`). -/
def bitPlanesEquiv (ι : Type*) : GrayscaleImage ι ≃ (Fin 8 → (ι → Bool)) where
  toFun := bitPlanes
  invFun := fromBitPlanes
  left_inv := fromBitPlanes_bitPlanes
  right_inv := bitPlanes_fromBitPlanes

/-- Forward map of `bitPlanesEquiv`. -/
@[simp]
theorem bitPlanesEquiv_apply {ι : Type*} (img : GrayscaleImage ι) :
    bitPlanesEquiv ι img = bitPlanes img := by
  unfold bitPlanesEquiv
  rfl

/-- Inverse map of `bitPlanesEquiv`. -/
@[simp]
theorem bitPlanesEquiv_symm_apply {ι : Type*} (planes : Fin 8 → (ι → Bool)) :
    (bitPlanesEquiv ι).symm planes = fromBitPlanes planes := by
  unfold bitPlanesEquiv
  rfl

/-- Applies a bit-plane permutation `σ : Equiv.Perm (Fin 8)` to a single 8-bit pixel
(Section 3.1, `main.tex:139`; Step 4, `main.tex:352`). -/
def scramblePixel (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) : BitVec 8 :=
  equivBitVec (fun k ↦ equivBitVec.symm x (σ k))

/-- Scrambles the 8 bit planes of a grayscale image according to `σ`
(Section 3.1, `main.tex:139`; Step 4, `main.tex:352`). -/
def scrambleBitPlanes {ι : Type*} (σ : Equiv.Perm (Fin 8))
    (img : GrayscaleImage ι) : GrayscaleImage ι :=
  fun p ↦ scramblePixel σ (img p)

/-- Pointwise evaluation of `scrambleBitPlanes` at pixel `p`. -/
@[simp]
theorem scrambleBitPlanes_apply {ι : Type*} (σ : Equiv.Perm (Fin 8))
    (img : GrayscaleImage ι) (p : ι) :
    scrambleBitPlanes σ img p = scramblePixel σ (img p) := by
  unfold scrambleBitPlanes
  rfl

/-- Bit `k` of a scrambled pixel equals bit `σ k` of the original pixel (via `GetElem`). -/
@[simp]
theorem scramblePixel_getElem (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) (k : Fin 8) :
    (scramblePixel σ x)[k.val] = x[(σ k).val] := by
  unfold scramblePixel
  rw [getElem_equivBitVec _ k.val k.isLt, equivBitVec_symm_apply]

/-- Bit `k` of a scrambled pixel equals bit `σ k` of the original pixel (via `getLsbD`). -/
theorem scramblePixel_getLsbD (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) (k : Fin 8) :
    (scramblePixel σ x).getLsbD k.val = x.getLsbD (σ k).val := by
  rw [BitVec.getLsbD_eq_getElem k.isLt, BitVec.getLsbD_eq_getElem (σ k).isLt,
    scramblePixel_getElem]

/-- Bit-plane scrambling by the identity permutation leaves every pixel unchanged. -/
@[simp]
theorem scramblePixel_one (x : BitVec 8) : scramblePixel 1 x = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  exact scramblePixel_getElem 1 x ⟨i, hi⟩

/-- Composition law for bit-plane scrambling on pixels. -/
theorem scramblePixel_mul (σ τ : Equiv.Perm (Fin 8)) (x : BitVec 8) :
    scramblePixel (σ * τ) x = scramblePixel τ (scramblePixel σ x) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [scramblePixel_getElem (σ * τ) x ⟨i, hi⟩, scramblePixel_getElem τ (scramblePixel σ x) ⟨i, hi⟩,
    scramblePixel_getElem σ x (τ ⟨i, hi⟩)]
  rfl

/-- Applying the inverse bit-plane permutation recovers the original pixel. -/
@[simp]
theorem scramblePixel_inv_left (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) :
    scramblePixel σ⁻¹ (scramblePixel σ x) = x := by
  rw [← scramblePixel_mul, mul_inv_cancel, scramblePixel_one]

/-- Applying `σ` after `σ⁻¹` recovers the original pixel. -/
@[simp]
theorem scramblePixel_inv_right (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) :
    scramblePixel σ (scramblePixel σ⁻¹ x) = x := by
  rw [← scramblePixel_mul, inv_mul_cancel, scramblePixel_one]

/-- Bit-plane scrambling as a bijection on 8-bit pixels. -/
def scramblePixelEquiv (σ : Equiv.Perm (Fin 8)) : BitVec 8 ≃ BitVec 8 where
  toFun := scramblePixel σ
  invFun := scramblePixel σ⁻¹
  left_inv := scramblePixel_inv_left σ
  right_inv := scramblePixel_inv_right σ

/-- Forward map of `scramblePixelEquiv`. -/
@[simp]
theorem scramblePixelEquiv_apply (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) :
    scramblePixelEquiv σ x = scramblePixel σ x := by
  unfold scramblePixelEquiv
  rfl

/-- Inverse map of `scramblePixelEquiv`. -/
@[simp]
theorem scramblePixelEquiv_symm_apply (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) :
    (scramblePixelEquiv σ).symm x = scramblePixel σ⁻¹ x := by
  unfold scramblePixelEquiv
  rfl

/-- Bit-plane scrambling fixes pure black pixels (`0#8`). -/
@[simp]
theorem scramblePixel_zero (σ : Equiv.Perm (Fin 8)) : scramblePixel σ 0#8 = 0#8 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [scramblePixel_getElem σ 0#8 ⟨i, hi⟩]
  simp

/-- Bit-plane scrambling fixes pure white pixels (`255`, i.e. `BitVec.allOnes 8`). -/
@[simp]
theorem scramblePixel_allOnes (σ : Equiv.Perm (Fin 8)) :
    scramblePixel σ (BitVec.allOnes 8) = BitVec.allOnes 8 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [scramblePixel_getElem σ (BitVec.allOnes 8) ⟨i, hi⟩,
    BitVec.getElem_allOnes, BitVec.getElem_allOnes]

/-- Bit-plane scrambling is $\mathbb{F}_2$-linear with respect to bitwise XOR. -/
theorem scramblePixel_xor (σ : Equiv.Perm (Fin 8)) (x y : BitVec 8) :
    scramblePixel σ (x ^^^ y) = scramblePixel σ x ^^^ scramblePixel σ y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_xor, scramblePixel_getElem σ (x ^^^ y) ⟨i, hi⟩,
    scramblePixel_getElem σ x ⟨i, hi⟩, scramblePixel_getElem σ y ⟨i, hi⟩, BitVec.getElem_xor]

/-- Bit-plane scrambling preserves the Hamming distance from `0` (i.e. pixel popcount). -/
theorem scramblePixel_hammingDist_zero (σ : Equiv.Perm (Fin 8)) (x : BitVec 8) :
    hammingDist (equivBitVec.symm (scramblePixel σ x)) (fun _ : Fin 8 ↦ false) =
      hammingDist (equivBitVec.symm x) (fun _ : Fin 8 ↦ false) := by
  unfold hammingDist
  refine Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ⁻¹ j, ?_, σ.apply_symm_apply j⟩)
  · rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [equivBitVec_symm_apply, scramblePixel_getElem] using hk.2
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [equivBitVec_symm_apply, scramblePixel_getElem, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] using hj.2

/-- Bit-plane scrambling on images is inverted by the inverse permutation. -/
@[simp]
theorem scrambleBitPlanes_inv_left {ι : Type*} (σ : Equiv.Perm (Fin 8))
    (img : GrayscaleImage ι) :
    scrambleBitPlanes σ⁻¹ (scrambleBitPlanes σ img) = img := by
  funext p
  exact scramblePixel_inv_left σ (img p)

/-- Applying `σ` after `σ⁻¹` on images recovers the original image. -/
@[simp]
theorem scrambleBitPlanes_inv_right {ι : Type*} (σ : Equiv.Perm (Fin 8))
    (img : GrayscaleImage ι) :
    scrambleBitPlanes σ (scrambleBitPlanes σ⁻¹ img) = img := by
  funext p
  exact scramblePixel_inv_right σ (img p)

/-- Bit-plane scrambling is a bijection on grayscale images (preserving image fidelity,
Section 3.1, `main.tex:139`). -/
theorem scrambleBitPlanes_bijective {ι : Type*} (σ : Equiv.Perm (Fin 8)) :
    Function.Bijective (scrambleBitPlanes (ι := ι) σ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨scrambleBitPlanes σ⁻¹, scrambleBitPlanes_inv_left σ, scrambleBitPlanes_inv_right σ⟩

/-- Bit-plane scrambling distributes over pixelwise XOR. -/
theorem scrambleBitPlanes_xor {ι : Type*} (σ : Equiv.Perm (Fin 8))
    (img₁ img₂ : GrayscaleImage ι) (p : ι) :
    scrambleBitPlanes σ (fun q ↦ img₁ q ^^^ img₂ q) p =
      scrambleBitPlanes σ img₁ p ^^^ scrambleBitPlanes σ img₂ p :=
  scramblePixel_xor σ (img₁ p) (img₂ p)

/-- Bit-plane scrambling by itself fixes the solid black image (every pixel `0#8`). -/
theorem scrambleBitPlanes_const_zero {ι : Type*} (σ : Equiv.Perm (Fin 8)) :
    scrambleBitPlanes σ (fun _ : ι ↦ 0#8) = fun _ ↦ 0#8 := by
  funext _
  exact scramblePixel_zero σ

/-- Bit-plane scrambling by itself fixes the solid white image (every pixel `255`). -/
theorem scrambleBitPlanes_const_allOnes {ι : Type*} (σ : Equiv.Perm (Fin 8)) :
    scrambleBitPlanes σ (fun _ : ι ↦ BitVec.allOnes 8) = fun _ ↦ BitVec.allOnes 8 := by
  funext _
  exact scramblePixel_allOnes σ

/-! ### Decomposition of an 8-Bit Pixel into Four 2-Bit DNA Planes -/

/-- Splits an 8-bit pixel into four 2-bit blocks (DNA planes `k = 0, 1, 2, 3`,
Steps 7, 9, and 11, `main.tex:355-359`). -/
def pixelToQuads (x : BitVec 8) : Fin 4 → BitVec 2 :=
  fun j ↦ equivBitVec (fun b : Fin 2 ↦ x[2 * j.val + b.val]'(by omega))

/-- Reassembles four 2-bit blocks into an 8-bit pixel. -/
def quadsToPixel (q : Fin 4 → BitVec 2) : BitVec 8 :=
  equivBitVec (fun k : Fin 8 ↦ (q ⟨k.val / 2, by omega⟩)[k.val % 2]'(by omega))

/-- Bit `b` of quad `j` equals bit `2 * j + b` of the 8-bit pixel. -/
@[simp]
theorem pixelToQuads_getElem (x : BitVec 8) (j : Fin 4) (b : Fin 2) :
    (pixelToQuads x j)[b.val] = x[2 * j.val + b.val]'(by omega) := by
  unfold pixelToQuads
  exact getElem_equivBitVec _ b.val b.isLt

/-- Bit `k` of `quadsToPixel q` equals bit `k % 2` of quad `k / 2`. -/
@[simp]
theorem quadsToPixel_getElem (q : Fin 4 → BitVec 2) (k : Fin 8) :
    (quadsToPixel q)[k.val] = (q ⟨k.val / 2, by omega⟩)[k.val % 2]'(by omega) := by
  unfold quadsToPixel
  exact getElem_equivBitVec _ k.val k.isLt

/-- Reassembling the 2-bit quads of a pixel recovers the original pixel. -/
@[simp]
theorem quadsToPixel_pixelToQuads (x : BitVec 8) :
    quadsToPixel (pixelToQuads x) = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1 := quadsToPixel_getElem (pixelToQuads x) ⟨i, hi⟩
  have h2 := pixelToQuads_getElem x ⟨i / 2, by omega⟩ ⟨i % 2, by omega⟩
  rw [h1, h2]
  congr 1
  dsimp only
  omega

/-- Splitting a reassembled pixel recovers the four 2-bit quads. -/
@[simp]
theorem pixelToQuads_quadsToPixel (q : Fin 4 → BitVec 2) :
    pixelToQuads (quadsToPixel q) = q := by
  funext j
  apply BitVec.eq_of_getElem_eq
  intro b hb
  have h1 := pixelToQuads_getElem (quadsToPixel q) j ⟨b, hb⟩
  have h2 := quadsToPixel_getElem q ⟨2 * j.val + b, by omega⟩
  have hfin : (⟨(2 * j.val + b) / 2, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
  have hmod : (2 * j.val + b) % 2 = b := by omega
  rw [h1, h2]
  simp only [hfin, hmod]

/-- Bijection between an 8-bit pixel and its four 2-bit DNA planes. -/
def pixelToQuadsEquiv : BitVec 8 ≃ (Fin 4 → BitVec 2) where
  toFun := pixelToQuads
  invFun := quadsToPixel
  left_inv := quadsToPixel_pixelToQuads
  right_inv := pixelToQuads_quadsToPixel

/-- Forward map of `pixelToQuadsEquiv`. -/
@[simp]
theorem pixelToQuadsEquiv_apply (x : BitVec 8) : pixelToQuadsEquiv x = pixelToQuads x := by
  unfold pixelToQuadsEquiv
  rfl

/-- Inverse map of `pixelToQuadsEquiv`. -/
@[simp]
theorem pixelToQuadsEquiv_symm_apply (q : Fin 4 → BitVec 2) :
    pixelToQuadsEquiv.symm q = quadsToPixel q := by
  unfold pixelToQuadsEquiv
  rfl

/-- Splitting into four 2-bit planes is $\mathbb{F}_2$-linear (commutes with XOR). -/
theorem pixelToQuads_xor (x y : BitVec 8) (j : Fin 4) :
    pixelToQuads (x ^^^ y) j = pixelToQuads x j ^^^ pixelToQuads y j := by
  apply BitVec.eq_of_getElem_eq
  intro b hb
  rw [BitVec.getElem_xor, pixelToQuads_getElem x j ⟨b, hb⟩, pixelToQuads_getElem y j ⟨b, hb⟩,
    pixelToQuads_getElem (x ^^^ y) j ⟨b, hb⟩, BitVec.getElem_xor]

/-- Reassembling four 2-bit planes is $\mathbb{F}_2$-linear (commutes with XOR). -/
theorem quadsToPixel_xor (q₁ q₂ : Fin 4 → BitVec 2) :
    quadsToPixel (fun j ↦ q₁ j ^^^ q₂ j) = quadsToPixel q₁ ^^^ quadsToPixel q₂ := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_xor, quadsToPixel_getElem _ ⟨i, hi⟩, quadsToPixel_getElem q₁ ⟨i, hi⟩,
    quadsToPixel_getElem q₂ ⟨i, hi⟩, BitVec.getElem_xor]

/-! ### Section 3.4: DNA Nucleotide Alphabet, Table 2 Rules, and Table 3 DNA XOR -/

/-- The four DNA nucleotide bases adenine (`A`), guanine (`G`), cytosine (`C`), and thymine (`T`)
(Section 3.4, `main.tex:305`). -/
inductive DNABase : Type
  | A : DNABase
  | G : DNABase
  | C : DNABase
  | T : DNABase
  deriving DecidableEq, Repr

/-- Watson–Crick base complement (`A ↔ T`, `G ↔ C`). -/
def dnaComplement : DNABase → DNABase
  | .A => .T
  | .T => .A
  | .G => .C
  | .C => .G

/-- Watson–Crick complementation is an involution. -/
@[simp]
theorem dnaComplement_involutive (x : DNABase) : dnaComplement (dnaComplement x) = x := by
  cases x <;> rfl

/-- Verbatim Table 2 DNA encoding rules `i`–`viii` (indexed `0`–`7`, `main.tex:290-303`).
Note: rules `iii` (`r = 2`) and `vii` (`r = 6`) are identical in Table 2. -/
def table2Encode (r : Fin 8) (b : BitVec 2) : DNABase :=
  match r.val, b.toNat with
  | 0, 0 => .A | 0, 1 => .G | 0, 2 => .C | 0, _ => .T
  | 1, 0 => .C | 1, 1 => .A | 1, 2 => .T | 1, _ => .G
  | 2, 0 => .T | 2, 1 => .G | 2, 2 => .C | 2, _ => .A
  | 3, 0 => .A | 3, 1 => .C | 3, 2 => .G | 3, _ => .T
  | 4, 0 => .G | 4, 1 => .T | 4, 2 => .A | 4, _ => .C
  | 5, 0 => .C | 5, 1 => .T | 5, 2 => .A | 5, _ => .G
  | 6, 0 => .T | 6, 1 => .G | 6, 2 => .C | 6, _ => .A
  | _, 0 => .G | _, 1 => .A | _, 2 => .T | _, _ => .C

/-- Explicit inverse decoder for Table 2 DNA encoding rules `i`–`viii`. -/
def table2Decode (r : Fin 8) (x : DNABase) : BitVec 2 :=
  match r.val, x with
  | 0, .A => 0#2 | 0, .G => 1#2 | 0, .C => 2#2 | 0, .T => 3#2
  | 1, .C => 0#2 | 1, .A => 1#2 | 1, .T => 2#2 | 1, .G => 3#2
  | 2, .T => 0#2 | 2, .G => 1#2 | 2, .C => 2#2 | 2, .A => 3#2
  | 3, .A => 0#2 | 3, .C => 1#2 | 3, .G => 2#2 | 3, .T => 3#2
  | 4, .G => 0#2 | 4, .T => 1#2 | 4, .A => 2#2 | 4, .C => 3#2
  | 5, .C => 0#2 | 5, .T => 1#2 | 5, .A => 2#2 | 5, .G => 3#2
  | 6, .T => 0#2 | 6, .G => 1#2 | 6, .C => 2#2 | 6, .A => 3#2
  | _, .G => 0#2 | _, .A => 1#2 | _, .T => 2#2 | _, .C => 3#2

private theorem bitVec2_eq (b : BitVec 2) :
    b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  have hlt := b.isLt
  have hcases : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 := by omega
  rcases hcases with h | h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; exact BitVec.eq_of_toNat_eq h

/-- Decoding a Table 2 encoded 2-bit block recovers the original block. -/
@[simp]
theorem table2Decode_table2Encode (r : Fin 8) (b : BitVec 2) :
    table2Decode r (table2Encode r b) = b := by
  rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;> fin_cases r <;> rfl

/-- Encoding a Table 2 decoded DNA base recovers the original base. -/
@[simp]
theorem table2Encode_table2Decode (r : Fin 8) (x : DNABase) :
    table2Encode r (table2Decode r x) = x := by
  cases x <;> fin_cases r <;> rfl

/-- Each Table 2 DNA encoding rule is a bijection `BitVec 2 ≃ DNABase`. -/
def table2RuleEquiv (r : Fin 8) : BitVec 2 ≃ DNABase where
  toFun := table2Encode r
  invFun := table2Decode r
  left_inv := table2Decode_table2Encode r
  right_inv := table2Encode_table2Decode r

/-- Forward map of `table2RuleEquiv`. -/
@[simp]
theorem table2RuleEquiv_apply (r : Fin 8) (b : BitVec 2) :
    table2RuleEquiv r b = table2Encode r b := by
  unfold table2RuleEquiv
  rfl

/-- Inverse map of `table2RuleEquiv`. -/
@[simp]
theorem table2RuleEquiv_symm_apply (r : Fin 8) (x : DNABase) :
    (table2RuleEquiv r).symm x = table2Decode r x := by
  unfold table2RuleEquiv
  rfl

/-- Every Table 2 DNA encoding rule respects Watson–Crick complementarity
(`00 ↔ 11` and `01 ↔ 10` map to complementary base pairs). -/
theorem table2Encode_complement (r : Fin 8) (b : BitVec 2) :
    table2Encode r (~~~b) = dnaComplement (table2Encode r b) := by
  rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;> fin_cases r <;> rfl

/-- Formalization note on Table 2 (`main.tex:295-300`): column `iii` (`r = 2`) and column `vii`
(`r = 6`) define the exact same encoding `(00 ↦ T, 01 ↦ G, 10 ↦ C, 11 ↦ A)`. -/
theorem table2_rule_iii_eq_vii :
    table2Encode ⟨2, by omega⟩ = table2Encode ⟨6, by omega⟩ := by
  funext b
  rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;> rfl

/-- The complete family of 8 distinct Watson–Crick complementary DNA encoding rules, repairing
the duplicate column `vii` (`r = 6`) in Table 2 with the unique omitted rule
`(00 ↦ T, 01 ↦ C, 10 ↦ G, 11 ↦ A)`. -/
def canonicalDNAEncode (r : Fin 8) (b : BitVec 2) : DNABase :=
  if r.val = 6 then
    match b.toNat with
    | 0 => .T | 1 => .C | 2 => .G | _ => .A
  else
    table2Encode r b

/-- All 8 rules in `canonicalDNAEncode` are pairwise distinct. -/
theorem canonicalDNAEncode_injective : Function.Injective canonicalDNAEncode := by
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂
  all_goals first
    | rfl
    | (exfalso; have h0 := congrFun h 0#2; have h1 := congrFun h 1#2
       simp [canonicalDNAEncode, table2Encode] at h0 h1)

/-- Every rule in `canonicalDNAEncode` satisfies Watson–Crick complementarity. -/
theorem canonicalDNAEncode_complement (r : Fin 8) (b : BitVec 2) :
    canonicalDNAEncode r (~~~b) = dnaComplement (canonicalDNAEncode r b) := by
  rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;> fin_cases r <;> rfl

/-- Every Watson–Crick complementary bijection `BitVec 2 ≃ DNABase` is one of the 8 rules in
`canonicalDNAEncode` (showing that there are exactly 8 such rules). -/
theorem isWatsonCrickRule_iff_exists_canonical (f : BitVec 2 ≃ DNABase) :
    (∀ b : BitVec 2, f (~~~b) = dnaComplement (f b)) ↔
      ∃ r : Fin 8, ∀ b : BitVec 2, f b = canonicalDNAEncode r b := by
  constructor
  · intro hwc
    have h3 : f 3#2 = dnaComplement (f 0#2) := hwc 0#2
    have h2 : f 2#2 = dnaComplement (f 1#2) := hwc 1#2
    have h01 : f 0#2 ≠ f 1#2 := fun heq ↦ by
      have := f.injective heq
      contradiction
    have h02 : f 0#2 ≠ f 2#2 := fun heq ↦ by
      have := f.injective heq
      contradiction
    cases h0 : f 0#2 <;> cases h1 : f 1#2
    all_goals rw [h0] at h3 h01 h02; rw [h1] at h2 h01
    all_goals rw [h2] at h02
    all_goals first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | (refine ⟨0, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
      | (refine ⟨1, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
      | (refine ⟨2, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
      | (refine ⟨3, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
      | (refine ⟨4, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
      | (refine ⟨5, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
      | (refine ⟨6, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
      | (refine ⟨7, fun b ↦ ?_⟩; rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
          (simp only [h0, h1, h2, h3]; rfl))
  · rintro ⟨r, hr⟩ b
    rw [hr (~~~b), hr b]
    exact canonicalDNAEncode_complement r b

/-- Exact Table 3 DNA XOR operation (`main.tex:307-321`). -/
def dnaXor : DNABase → DNABase → DNABase
  | .A, y => y
  | x, .A => x
  | .G, .G => .A
  | .G, .T => .C
  | .G, .C => .T
  | .T, .G => .C
  | .T, .T => .A
  | .T, .C => .G
  | .C, .G => .T
  | .C, .T => .G
  | .C, .C => .A

/-- DNA XOR is commutative (Table 3, `main.tex:307-321`). -/
theorem dnaXor_comm (x y : DNABase) : dnaXor x y = dnaXor y x := by
  cases x <;> cases y <;> rfl

/-- DNA XOR is associative (Table 3, `main.tex:307-321`). -/
theorem dnaXor_assoc (x y z : DNABase) : dnaXor (dnaXor x y) z = dnaXor x (dnaXor y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- `DNABase.A` is the left identity of DNA XOR. -/
@[simp]
theorem dnaXor_A_left (x : DNABase) : dnaXor .A x = x := by
  cases x <;> rfl

/-- `DNABase.A` is the right identity of DNA XOR. -/
@[simp]
theorem dnaXor_A_right (x : DNABase) : dnaXor x .A = x := by
  cases x <;> rfl

/-- Every DNA base is its own inverse under DNA XOR. -/
@[simp]
theorem dnaXor_self (x : DNABase) : dnaXor x x = .A := by
  cases x <;> rfl

/-- Right-cancellation (involution) for DNA XOR, used to invert Step 10 during decryption. -/
@[simp]
theorem dnaXor_cancel_right (x y : DNABase) : dnaXor (dnaXor x y) y = x := by
  rw [dnaXor_assoc, dnaXor_self, dnaXor_A_right]

/-- Left-cancellation for DNA XOR. -/
@[simp]
theorem dnaXor_cancel_left (x y : DNABase) : dnaXor x (dnaXor x y) = y := by
  rw [← dnaXor_assoc, dnaXor_self, dnaXor_A_left]

/-- Table 2 Rule `i` (`r = 0`) is a group isomorphism from `(BitVec 2, ^^^)` to
`(DNABase, dnaXor)`. -/
theorem table2Encode_zero_xor (x y : BitVec 2) :
    table2Encode 0 (x ^^^ y) = dnaXor (table2Encode 0 x) (table2Encode 0 y) := by
  rcases bitVec2_eq x with rfl | rfl | rfl | rfl <;>
    rcases bitVec2_eq y with rfl | rfl | rfl | rfl <;> rfl

/-- Inverse form: Table 2 Rule `i` decoder maps `dnaXor` to bitwise XOR on `BitVec 2`. -/
theorem table2Decode_zero_dnaXor (x y : DNABase) :
    table2Decode 0 (dnaXor x y) = table2Decode 0 x ^^^ table2Decode 0 y := by
  cases x <;> cases y <;> rfl

/-! ### Universal $\mathbb{F}_2$-Affinity of 2-Bit Bijections and DNA Confusion -/

private theorem bitVec2_distinct_xor_sum {a b c d : BitVec 2}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a ^^^ b ^^^ c ^^^ d = 0#2 := by
  rcases bitVec2_eq a with rfl | rfl | rfl | rfl <;>
    rcases bitVec2_eq b with rfl | rfl | rfl | rfl <;>
    rcases bitVec2_eq c with rfl | rfl | rfl | rfl <;>
    rcases bitVec2_eq d with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl had
      | exact absurd rfl hbc
      | exact absurd rfl hbd
      | exact absurd rfl hcd

private theorem bitVec2_xor_sum_pair {a b c d : BitVec 2} (h : a ^^^ b ^^^ c ^^^ d = 0#2) :
    d ^^^ a = (b ^^^ a) ^^^ (c ^^^ a) := by
  have h1 : a ^^^ b ^^^ c = d := by
    have := congrArg (· ^^^ d) h
    simpa [BitVec.xor_assoc] using this
  rw [← h1, BitVec.xor_comm a b, BitVec.xor_assoc b a c, BitVec.xor_assoc b (a ^^^ c) a,
    BitVec.xor_assoc b a (c ^^^ a), BitVec.xor_assoc a c a]

/-- Every bijection `f : BitVec 2 ≃ BitVec 2` is $\mathbb{F}_2$-affine: the shifted map
`fun x ↦ f x ^^^ f 0#2` is $\mathbb{F}_2$-linear. (Combinatorially,
`|GL₂(𝔽₂)| · |𝔽₂²| = 6 · 4 = 24 = 4!` exhausts all permutations of `BitVec 2`.) -/
theorem bitVec2_equiv_affine (f : BitVec 2 ≃ BitVec 2) (x y : BitVec 2) :
    f (x ^^^ y) ^^^ f 0#2 = (f x ^^^ f 0#2) ^^^ (f y ^^^ f 0#2) := by
  have hne : ∀ u v : BitVec 2, u ≠ v → f u ≠ f v := fun _ _ huv h ↦ huv (f.injective h)
  have h0123 : f 0#2 ^^^ f 1#2 ^^^ f 2#2 ^^^ f 3#2 = 0#2 :=
    bitVec2_distinct_xor_sum (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  have h0132 : f 0#2 ^^^ f 1#2 ^^^ f 3#2 ^^^ f 2#2 = 0#2 :=
    bitVec2_distinct_xor_sum (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  have h0213 : f 0#2 ^^^ f 2#2 ^^^ f 1#2 ^^^ f 3#2 = 0#2 :=
    bitVec2_distinct_xor_sum (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  have h0231 : f 0#2 ^^^ f 2#2 ^^^ f 3#2 ^^^ f 1#2 = 0#2 :=
    bitVec2_distinct_xor_sum (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  have h0312 : f 0#2 ^^^ f 3#2 ^^^ f 1#2 ^^^ f 2#2 = 0#2 :=
    bitVec2_distinct_xor_sum (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  have h0321 : f 0#2 ^^^ f 3#2 ^^^ f 2#2 ^^^ f 1#2 = 0#2 :=
    bitVec2_distinct_xor_sum (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
  rcases bitVec2_eq x with rfl | rfl | rfl | rfl <;>
    rcases bitVec2_eq y with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact bitVec2_xor_sum_pair h0123
  · exact bitVec2_xor_sum_pair h0132
  · simp
  · exact bitVec2_xor_sum_pair h0213
  · simp
  · exact bitVec2_xor_sum_pair h0231
  · simp
  · exact bitVec2_xor_sum_pair h0312
  · exact bitVec2_xor_sum_pair h0321
  · simp

/-- Single 2-bit DNA confusion step: encode with rule `e`, XOR with DNA key `k`, and decode
with rule `d` (Steps 7, 10, and 11, `main.tex:355-359`). -/
def dnaConfuseQuad (e d : Fin 8) (k : DNABase) (x : BitVec 2) : BitVec 2 :=
  table2Decode d (dnaXor (table2Encode e x) k)

/-- Inverse of `dnaConfuseQuad`: encode with `d`, XOR with `k`, and decode with `e`. -/
def dnaUnconfuseQuad (e d : Fin 8) (k : DNABase) (y : BitVec 2) : BitVec 2 :=
  table2Decode e (dnaXor (table2Encode d y) k)

/-- Exact left-inverse of the 2-bit DNA confusion step. -/
@[simp]
theorem dnaUnconfuseQuad_dnaConfuseQuad (e d : Fin 8) (k : DNABase) (x : BitVec 2) :
    dnaUnconfuseQuad e d k (dnaConfuseQuad e d k x) = x := by
  simp only [dnaUnconfuseQuad, dnaConfuseQuad, table2Encode_table2Decode, dnaXor_cancel_right,
    table2Decode_table2Encode]

/-- Exact right-inverse of the 2-bit DNA confusion step. -/
@[simp]
theorem dnaConfuseQuad_dnaUnconfuseQuad (e d : Fin 8) (k : DNABase) (y : BitVec 2) :
    dnaConfuseQuad e d k (dnaUnconfuseQuad e d k y) = y := by
  simp only [dnaConfuseQuad, dnaUnconfuseQuad, table2Encode_table2Decode, dnaXor_cancel_right,
    table2Decode_table2Encode]

/-- The key-independent $\mathbb{F}_2$-linear part of `dnaConfuseQuad e d k`. -/
def dnaConfuseQuadLinear (e d : Fin 8) (z : BitVec 2) : BitVec 2 :=
  dnaConfuseQuad e d .A z ^^^ dnaConfuseQuad e d .A 0#2

/-- `dnaConfuseQuadLinear e d` is $\mathbb{F}_2$-linear. -/
theorem dnaConfuseQuadLinear_xor (e d : Fin 8) (x y : BitVec 2) :
    dnaConfuseQuadLinear e d (x ^^^ y) =
      dnaConfuseQuadLinear e d x ^^^ dnaConfuseQuadLinear e d y := by
  let f : BitVec 2 ≃ BitVec 2 := (table2RuleEquiv e).trans (table2RuleEquiv d).symm
  have hf : ∀ u, f u = dnaConfuseQuad e d .A u := fun u ↦ by
    simp only [f, Equiv.trans_apply, table2RuleEquiv_apply, table2RuleEquiv_symm_apply,
      dnaConfuseQuad, dnaXor_A_right]
  simpa only [dnaConfuseQuadLinear, ← hf] using bitVec2_equiv_affine f x y

private theorem bitVec2_equiv_xor_diff (g : BitVec 2 ≃ BitVec 2) (u v : BitVec 2) :
    g u ^^^ g v = g (u ^^^ v) ^^^ g 0#2 := by
  have h := bitVec2_equiv_affine g u v
  rw [BitVec.xor_assoc (g u) (g 0#2), BitVec.xor_comm (g 0#2) (g v ^^^ g 0#2),
    BitVec.xor_assoc (g v), BitVec.xor_self, BitVec.xor_zero] at h
  exact h.symm

/-- The XOR difference of two DNA-confused 2-bit blocks depends ONLY on their plaintext XOR
difference and `(e, d)` — it is completely independent of the DNA key `k`. -/
theorem dnaConfuseQuad_xor_diff (e d : Fin 8) (k : DNABase) (x y : BitVec 2) :
    dnaConfuseQuad e d k x ^^^ dnaConfuseQuad e d k y =
      dnaConfuseQuadLinear e d (x ^^^ y) := by
  let ge : BitVec 2 ≃ BitVec 2 := (table2RuleEquiv e).trans (table2RuleEquiv 0).symm
  let gd : BitVec 2 ≃ BitVec 2 := (table2RuleEquiv 0).trans (table2RuleEquiv d).symm
  let k0 : BitVec 2 := table2Decode 0 k
  have hstep : ∀ u, dnaConfuseQuad e d k u = gd (ge u ^^^ k0) := fun u ↦ by
    simp only [dnaConfuseQuad, gd, ge, k0, Equiv.trans_apply, table2RuleEquiv_apply,
      table2RuleEquiv_symm_apply, table2Encode_zero_xor, table2Encode_table2Decode]
  have hstepA : ∀ u, dnaConfuseQuad e d .A u = gd (ge u) := fun u ↦ by
    simp only [dnaConfuseQuad, gd, ge, Equiv.trans_apply, table2RuleEquiv_apply,
      table2RuleEquiv_symm_apply, dnaXor_A_right, table2Encode_table2Decode]
  have hcancel : (ge x ^^^ k0) ^^^ (ge y ^^^ k0) = ge x ^^^ ge y := by
    rw [BitVec.xor_assoc (ge x) k0, BitVec.xor_comm k0 (ge y ^^^ k0),
      BitVec.xor_assoc (ge y), BitVec.xor_self, BitVec.xor_zero]
  rw [hstep x, hstep y, bitVec2_equiv_xor_diff gd, hcancel, bitVec2_equiv_xor_diff ge,
    ← bitVec2_equiv_xor_diff gd, dnaConfuseQuadLinear, hstepA (x ^^^ y), hstepA 0#2]

/-- When the DNA encoding rule and decoding rule coincide (`e = d`), `dnaConfuseQuadLinear` is
the identity map. -/
@[simp]
theorem dnaConfuseQuadLinear_same_rule (e : Fin 8) (z : BitVec 2) :
    dnaConfuseQuadLinear e e z = z := by
  simp only [dnaConfuseQuadLinear, dnaConfuseQuad, dnaXor_A_right, table2Decode_table2Encode,
    BitVec.xor_zero]

/-- When encoding and decoding use the same DNA rule `e`, the DNA confusion step preserves
2-bit XOR differences identically for every DNA key `k`. -/
theorem dnaConfuseQuad_xor_diff_same_rule (e : Fin 8) (k : DNABase) (x y : BitVec 2) :
    dnaConfuseQuad e e k x ^^^ dnaConfuseQuad e e k y = x ^^^ y := by
  rw [dnaConfuseQuad_xor_diff, dnaConfuseQuadLinear_same_rule]

/-- `dnaConfuseQuadLinear e d` is bijective with inverse `dnaConfuseQuadLinear d e`. -/
@[simp]
theorem dnaConfuseQuadLinear_inv_left (e d : Fin 8) (z : BitVec 2) :
    dnaConfuseQuadLinear d e (dnaConfuseQuadLinear e d z) = z := by
  have h1 := dnaConfuseQuad_xor_diff d e .A (dnaConfuseQuad e d .A z) (dnaConfuseQuad e d .A 0#2)
  have h2 : dnaConfuseQuad d e .A (dnaConfuseQuad e d .A z) = z :=
    dnaUnconfuseQuad_dnaConfuseQuad e d .A z
  have h3 : dnaConfuseQuad d e .A (dnaConfuseQuad e d .A 0#2) = 0#2 :=
    dnaUnconfuseQuad_dnaConfuseQuad e d .A 0#2
  rw [← dnaConfuseQuadLinear, h2, h3, BitVec.xor_zero] at h1
  exact h1.symm

/-- Pixel-level DNA confusion (Steps 7, 9, 10, 11 of QMedShield, `main.tex:355-359`):
splits pixel `x` and key byte `kByte` into 4 two-bit planes, encodes with `encRules` and
`keyEncRules`, applies `dnaXor` plane-by-plane, and decodes with `decRules`. -/
def dnaConfusePixel (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (kByte x : BitVec 8) : BitVec 8 :=
  quadsToPixel (fun j ↦
    dnaConfuseQuad (encRules j) (decRules j)
      (table2Encode (keyEncRules j) (pixelToQuads kByte j))
      (pixelToQuads x j))

/-- Inverse of pixel-level DNA confusion. -/
def dnaUnconfusePixel (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (kByte y : BitVec 8) : BitVec 8 :=
  quadsToPixel (fun j ↦
    dnaUnconfuseQuad (encRules j) (decRules j)
      (table2Encode (keyEncRules j) (pixelToQuads kByte j))
      (pixelToQuads y j))

/-- Exact left-inverse of pixel-level DNA confusion. -/
@[simp]
theorem dnaUnconfusePixel_dnaConfusePixel (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (kByte x : BitVec 8) :
    dnaUnconfusePixel encRules keyEncRules decRules kByte
      (dnaConfusePixel encRules keyEncRules decRules kByte x) = x := by
  unfold dnaUnconfusePixel dnaConfusePixel
  rw [pixelToQuads_quadsToPixel]
  simp only [dnaUnconfuseQuad_dnaConfuseQuad, quadsToPixel_pixelToQuads]

/-- Exact right-inverse of pixel-level DNA confusion. -/
@[simp]
theorem dnaConfusePixel_dnaUnconfusePixel (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (kByte y : BitVec 8) :
    dnaConfusePixel encRules keyEncRules decRules kByte
      (dnaUnconfusePixel encRules keyEncRules decRules kByte y) = y := by
  unfold dnaConfusePixel dnaUnconfusePixel
  rw [pixelToQuads_quadsToPixel]
  simp only [dnaConfuseQuad_dnaUnconfuseQuad, quadsToPixel_pixelToQuads]

/-- Key-independent $\mathbb{F}_2$-linear part of pixel-level DNA confusion. -/
def dnaConfusePixelLinear (encRules decRules : Fin 4 → Fin 8) (z : BitVec 8) : BitVec 8 :=
  quadsToPixel (fun j ↦ dnaConfuseQuadLinear (encRules j) (decRules j) (pixelToQuads z j))

/-- `dnaConfusePixelLinear` is $\mathbb{F}_2$-linear. -/
theorem dnaConfusePixelLinear_xor (encRules decRules : Fin 4 → Fin 8) (x y : BitVec 8) :
    dnaConfusePixelLinear encRules decRules (x ^^^ y) =
      dnaConfusePixelLinear encRules decRules x ^^^
        dnaConfusePixelLinear encRules decRules y := by
  unfold dnaConfusePixelLinear
  rw [← quadsToPixel_xor]
  congr 1
  funext j
  rw [pixelToQuads_xor, dnaConfuseQuadLinear_xor]

/-- Pixel-level DNA confusion is $\mathbb{F}_2$-affine with linear part independent of
`kByte` and `keyEncRules`. -/
theorem dnaConfusePixel_xor_diff (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (kByte x y : BitVec 8) :
    dnaConfusePixel encRules keyEncRules decRules kByte x ^^^
        dnaConfusePixel encRules keyEncRules decRules kByte y =
      dnaConfusePixelLinear encRules decRules (x ^^^ y) := by
  unfold dnaConfusePixel dnaConfusePixelLinear
  rw [← quadsToPixel_xor]
  congr 1
  funext j
  rw [dnaConfuseQuad_xor_diff, pixelToQuads_xor]

/-- When `encRules = decRules`, `dnaConfusePixelLinear` is the identity map. -/
@[simp]
theorem dnaConfusePixelLinear_same_rules (encRules : Fin 4 → Fin 8) (z : BitVec 8) :
    dnaConfusePixelLinear encRules encRules z = z := by
  unfold dnaConfusePixelLinear
  simp only [dnaConfuseQuadLinear_same_rule, quadsToPixel_pixelToQuads]

/-- `dnaConfusePixelLinear` is invertible with inverse swapping `encRules` and `decRules`. -/
@[simp]
theorem dnaConfusePixelLinear_inv_left (encRules decRules : Fin 4 → Fin 8) (z : BitVec 8) :
    dnaConfusePixelLinear decRules encRules (dnaConfusePixelLinear encRules decRules z) = z := by
  unfold dnaConfusePixelLinear
  rw [pixelToQuads_quadsToPixel]
  simp only [dnaConfuseQuadLinear_inv_left, quadsToPixel_pixelToQuads]

end Papers.arxiv_2405_09191
