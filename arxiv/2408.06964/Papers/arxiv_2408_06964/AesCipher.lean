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
public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2408_06964.AesGF256
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Advanced Encryption Standard (AES-128 / AES-192 / AES-256)

Formalizes the complete mathematical specification of the AES substitution-permutation network
described in Sykot et al. (`arXiv:2408.06964`, `main.tex` Sections 3.4 and 7.5): `SubBytes` (via
`GF(2^8)` inversion and the `GF(2)` affine map), `ShiftRows`, `MixColumns` (both polynomial
multiplication mod `x^4 + 1` and matrix multiplication over `AesGF256`), `AddRoundKey`, the
FIPS 197 AES-256 key schedule taking a 32-byte key (`Cslib.Crypto.FixedBytes 32`), and CBC-mode
multi-block encryption via `Cslib.Crypto.cbcEncryptBlocks`.

## Main definitions

* `Papers.arxiv_2408_06964.AesState`: `4 × 4` byte matrix representing a 128-bit AES state.
* `Papers.arxiv_2408_06964.aesSBox`, `aesInvSBox`, `subBytes`, `invSubBytes`: invertible AES
  S-box constructed from `AesGF256` inversion and the `0x63` affine map (`main.tex:708-716`).
* `Papers.arxiv_2408_06964.shiftRows`, `invShiftRows`: cyclic row shifts (`main.tex:725-734`).
* `Papers.arxiv_2408_06964.mixColumnsMatrix`, `mixColumnsPoly`, `mixColumns`, `invMixColumns`:
  column mixing over `AesGF256` (`main.tex:743-771`).
* `Papers.arxiv_2408_06964.addRoundKey`: bitwise XOR key addition (`main.tex:780-795`).
* `Papers.arxiv_2408_06964.aes256KeySchedule`, `aes256Encrypt`, `aes256Decrypt`, `aes256Equiv`:
  full 14-round AES-256 block cipher (`main.tex:275-291, 687-707`).

## Main results

* `Papers.arxiv_2408_06964.invSubBytes_subBytes`, `subBytes_invSubBytes`: `SubBytes` is
  bijective (`main.tex:708`).
* `Papers.arxiv_2408_06964.invShiftRows_shiftRows`, `shiftRows_invShiftRows`: `ShiftRows` is
  bijective and has order `4`.
* `Papers.arxiv_2408_06964.mixColumnsPoly_mod_eq_matrix`: polynomial multiplication by
  `a(x) = {03}x^3 + {01}x^2 + {01}x + {02} mod (x^4 + 1)` agrees identically with multiplication
  by the `4 × 4` circulant matrix (`main.tex:748-770`).
* `Papers.arxiv_2408_06964.invMixColumns_mixColumns`, `mixColumns_invMixColumns`: `MixColumns`
  is bijective.
* `Papers.arxiv_2408_06964.aes256Decrypt_aes256Encrypt`, `aes256Encrypt_aes256Decrypt`: exact
  roundtrip `AES_decrypt(AES_encrypt(I, H), H) = I` (`main.tex:283, 289`).
* `Papers.arxiv_2408_06964.aes256CbcDecrypt_aes256CbcEncrypt`: multi-block CBC-mode decryption
  inverts encryption via `Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks`.
-/

public section

namespace Papers.arxiv_2408_06964

open Cslib Cslib.Crypto Matrix Polynomial

/-- A 128-bit AES state array (`4 × 4` matrix of bytes, `Nb = 4`; `main.tex:708-795`). -/
abbrev AesState := Matrix (Fin 4) (Fin 4) Byte

/-- Column-major equivalence between `AesState` and 16-byte blocks `FixedBytes 16`. -/
def aesStateEquivFixedBytes : AesState ≃ FixedBytes 16 where
  toFun s k := s ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨k.val / 4, by omega⟩
  invFun b := Matrix.of fun r c => b ⟨4 * c.val + r.val, by omega⟩
  left_inv s := by
    funext r c
    have hmod : (4 * c.val + r.val) % 4 = r.val := by omega
    have hdiv : (4 * c.val + r.val) / 4 = c.val := by omega
    simp only [Matrix.of_apply]
    exact congrArg₂ s (Fin.ext hmod) (Fin.ext hdiv)
  right_inv b := by
    funext k
    simp only [Matrix.of_apply]
    exact congrArg b (Fin.ext (by dsimp only; omega))

/-- Bit-level equivalence between `AesState` and 128-bit strings `BitString 128`. -/
def aesStateEquivBitString : AesState ≃ BitString 128 where
  toFun s k :=
    (BitString.equivFin 8).symm (aesStateEquivFixedBytes s ⟨k.val / 8, by omega⟩)
      ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩
  invFun bits :=
    aesStateEquivFixedBytes.symm fun j =>
      BitString.equivFin 8 fun i => bits ⟨8 * j.val + i.val, by omega⟩
  left_inv s := by
    apply aesStateEquivFixedBytes.injective
    rw [Equiv.apply_symm_apply]
    funext j
    have hfun : (fun i : Fin 8 =>
        (BitString.equivFin 8).symm
          (aesStateEquivFixedBytes s ⟨(8 * j.val + i.val) / 8, by omega⟩)
          ⟨(8 * j.val + i.val) % 8, Nat.mod_lt _ (by decide)⟩) =
        (BitString.equivFin 8).symm (aesStateEquivFixedBytes s j) := by
      funext i
      have hdiv : (8 * j.val + i.val) / 8 = j.val := by omega
      have hmod : (8 * j.val + i.val) % 8 = i.val := by omega
      have hfin1 : (⟨(8 * j.val + i.val) / 8, by omega⟩ : Fin 16) = j := Fin.ext hdiv
      have hfin2 : (⟨(8 * j.val + i.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = i :=
        Fin.ext hmod
      rw [hfin1, hfin2]
    change BitString.equivFin 8 _ = _
    rw [hfun, Equiv.apply_symm_apply]
  right_inv bits := by
    funext k
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact congrArg bits (Fin.ext (by dsimp only; omega))

/-! ### Section 7.5.1: `SubBytes` transformation (`main.tex:708-716`) -/

/-- Step 1 of AES `SubBytes`: multiplicative inverse in `GF(2^8)` with `{00} ↦ {00}`
(`main.tex:710`). -/
noncomputable def aesInvByte (b : Byte) : Byte :=
  byteEquivGF256.symm (byteEquivGF256 b)⁻¹

/-- Field inversion with `0 ↦ 0` is an involution on `Byte`. -/
@[simp] theorem aesInvByte_involution (b : Byte) : aesInvByte (aesInvByte b) = b := by
  simp [aesInvByte]

/-- `aesInvByte 0 = 0` (`main.tex:710`). -/
@[simp] theorem aesInvByte_zero : aesInvByte 0 = 0 := by
  rw [aesInvByte, byteEquivGF256_zero, _root_.inv_zero, ← byteEquivGF256_zero,
    Equiv.symm_apply_apply]

/-- Linear part of the AES `GF(2)` affine map (`main.tex:713`). -/
def aesAffineLin (v : Fin 8 → ZMod 2) (i : Fin 8) : ZMod 2 :=
  v i + v ⟨(i.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ +
    v ⟨(i.val + 5) % 8, Nat.mod_lt _ (by decide)⟩ +
    v ⟨(i.val + 6) % 8, Nat.mod_lt _ (by decide)⟩ +
    v ⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩

/-- Inverse linear part of the AES `GF(2)` affine map (FIPS 197). -/
def aesInvAffineLin (v : Fin 8 → ZMod 2) (i : Fin 8) : ZMod 2 :=
  v ⟨(i.val + 2) % 8, Nat.mod_lt _ (by decide)⟩ +
    v ⟨(i.val + 5) % 8, Nat.mod_lt _ (by decide)⟩ +
    v ⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩

private theorem aesInvAffineLin_aesAffineLin (v : Fin 8 → ZMod 2) (i : Fin 8) :
    aesInvAffineLin (aesAffineLin v) i = v i := by
  have h2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  fin_cases i <;>
    simp only [aesInvAffineLin, aesAffineLin] <;>
    ring_nf <;> simp [h2]

private theorem aesAffineLin_aesInvAffineLin (v : Fin 8 → ZMod 2) (i : Fin 8) :
    aesAffineLin (aesInvAffineLin v) i = v i := by
  have h2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  fin_cases i <;>
    simp only [aesInvAffineLin, aesAffineLin] <;>
    ring_nf <;> simp [h2]

/-- Step 2 of AES `SubBytes`: the `GF(2)` affine map with constant `c = {63}` (`main.tex:713`). -/
def aesAffineByte (b : Byte) : Byte :=
  byteOfBits fun i => aesAffineLin (byteBit b) i + byteBit ⟨0x63, by decide⟩ i

/-- Inverse of `aesAffineByte` with FIPS 197 constant `d = {05}`. -/
def aesInvAffineByte (b : Byte) : Byte :=
  byteOfBits fun i => aesInvAffineLin (byteBit b) i + byteBit ⟨0x05, by decide⟩ i

@[simp] theorem aesInvAffineByte_aesAffineByte (b : Byte) :
    aesInvAffineByte (aesAffineByte b) = b := by
  refine Eq.trans ?_ (byteOfBits_byteBit b)
  simp only [aesInvAffineByte, aesAffineByte]
  congr 1
  funext i
  have hbb : byteBit (byteOfBits fun j =>
      aesAffineLin (byteBit b) j + byteBit ⟨0x63, by decide⟩ j) =
      fun j => aesAffineLin (byteBit b) j + byteBit ⟨0x63, by decide⟩ j :=
    funext (byteBit_byteOfBits _)
  have hlin : ∀ u w : Fin 8 → ZMod 2,
      aesInvAffineLin (fun j => u j + w j) i = aesInvAffineLin u i + aesInvAffineLin w i := by
    intro u w; simp only [aesInvAffineLin]; ring
  rw [hbb, hlin, aesInvAffineLin_aesAffineLin]
  have hc : aesInvAffineLin (byteBit ⟨0x63, by decide⟩) i + byteBit ⟨0x05, by decide⟩ i = 0 := by
    fin_cases i <;> decide
  rw [add_assoc, hc, add_zero]

@[simp] theorem aesAffineByte_aesInvAffineByte (b : Byte) :
    aesAffineByte (aesInvAffineByte b) = b := by
  refine Eq.trans ?_ (byteOfBits_byteBit b)
  simp only [aesAffineByte, aesInvAffineByte]
  congr 1
  funext i
  have hbb : byteBit (byteOfBits fun j =>
      aesInvAffineLin (byteBit b) j + byteBit ⟨0x05, by decide⟩ j) =
      fun j => aesInvAffineLin (byteBit b) j + byteBit ⟨0x05, by decide⟩ j :=
    funext (byteBit_byteOfBits _)
  have hlin : ∀ u w : Fin 8 → ZMod 2,
      aesAffineLin (fun j => u j + w j) i = aesAffineLin u i + aesAffineLin w i := by
    intro u w; simp only [aesAffineLin]; ring
  rw [hbb, hlin, aesAffineLin_aesInvAffineLin]
  have hc : aesAffineLin (byteBit ⟨0x05, by decide⟩) i + byteBit ⟨0x63, by decide⟩ i = 0 := by
    fin_cases i <;> decide
  rw [add_assoc, hc, add_zero]

/-- The AES S-box `S(b) = aesAffineByte (aesInvByte b)` (`main.tex:708-716`). -/
noncomputable def aesSBox (b : Byte) : Byte :=
  aesAffineByte (aesInvByte b)

/-- The inverse AES S-box `S⁻¹(b) = aesInvByte (aesInvAffineByte b)`. -/
noncomputable def aesInvSBox (b : Byte) : Byte :=
  aesInvByte (aesInvAffineByte b)

@[simp] theorem aesInvSBox_aesSBox (b : Byte) : aesInvSBox (aesSBox b) = b := by
  simp [aesSBox, aesInvSBox]

@[simp] theorem aesSBox_aesInvSBox (b : Byte) : aesSBox (aesInvSBox b) = b := by
  simp [aesSBox, aesInvSBox]

/-- Standard FIPS 197 sanity check: `S(0x00) = 0x63`. -/
theorem aesSBox_zero : aesSBox 0 = ⟨0x63, by decide⟩ := by
  rw [aesSBox, aesInvByte_zero, aesAffineByte]
  have h0 : ∀ i : Fin 8, aesAffineLin (byteBit 0) i = 0 := fun i => by
    simp [aesAffineLin, byteBit_zero]
  simp [h0]

/-- The AES `SubBytes` transformation applying `aesSBox` entrywise (`main.tex:708`). -/
noncomputable def subBytes (s : AesState) : AesState :=
  Matrix.of fun r c => aesSBox (s r c)

/-- The inverse `InvSubBytes` transformation applying `aesInvSBox` entrywise. -/
noncomputable def invSubBytes (s : AesState) : AesState :=
  Matrix.of fun r c => aesInvSBox (s r c)

@[simp] theorem invSubBytes_subBytes (s : AesState) : invSubBytes (subBytes s) = s := by
  funext r c
  simp [subBytes, invSubBytes]

@[simp] theorem subBytes_invSubBytes (s : AesState) : subBytes (invSubBytes s) = s := by
  funext r c
  simp [subBytes, invSubBytes]

/-! ### Section 7.5.2: `ShiftRows` transformation (`main.tex:725-734`) -/

/-- The AES `ShiftRows` cyclic row shift with `shift(r, 4) = r` (`main.tex:728-734`). -/
def shiftRows (s : AesState) : AesState :=
  Matrix.of fun r c => s r ⟨(c.val + r.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- The inverse `InvShiftRows` cyclic row shift. -/
def invShiftRows (s : AesState) : AesState :=
  Matrix.of fun r c => s r ⟨(c.val + (4 - r.val)) % 4, Nat.mod_lt _ (by decide)⟩

@[simp] theorem invShiftRows_shiftRows (s : AesState) : invShiftRows (shiftRows s) = s := by
  funext r c
  simp only [invShiftRows, shiftRows, Matrix.of_apply]
  exact congrArg (s r) (Fin.ext (by dsimp only; omega))

@[simp] theorem shiftRows_invShiftRows (s : AesState) : shiftRows (invShiftRows s) = s := by
  funext r c
  simp only [invShiftRows, shiftRows, Matrix.of_apply]
  exact congrArg (s r) (Fin.ext (by dsimp only; omega))

/-- `ShiftRows` has order `4` on `4 × 4` AES states. -/
theorem shiftRows_iterate_four (s : AesState) : shiftRows^[4] s = s := by
  funext r c
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    shiftRows, Matrix.of_apply]
  exact congrArg (s r) (Fin.ext (by dsimp only; omega))

/-! ### Section 7.5.3: `MixColumns` transformation (`main.tex:743-771`) -/

/-- The `4 × 4` AES `MixColumns` circulant matrix over `AesGF256` (`main.tex:758-763`). -/
noncomputable def mixColumnsMatrix : Matrix (Fin 4) (Fin 4) AesGF256 :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => gf02
    | 0, 1 | 1, 2 | 2, 3 | 3, 0 => gf03
    | _, _ => gf01

/-- The `4 × 4` AES `InvMixColumns` circulant matrix over `AesGF256`. -/
noncomputable def invMixColumnsMatrix : Matrix (Fin 4) (Fin 4) AesGF256 :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => gf0e
    | 0, 1 | 1, 2 | 2, 3 | 3, 0 => gf0b
    | 0, 2 | 1, 3 | 2, 0 | 3, 1 => gf0d
    | _, _ => gf09

/-- `invMixColumnsMatrix * mixColumnsMatrix = 1` over `AesGF256`. -/
theorem invMixColumnsMatrix_mul : invMixColumnsMatrix * mixColumnsMatrix = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := mixColumns_inv_identities
  funext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, invMixColumnsMatrix, mixColumnsMatrix,
      Matrix.of_apply, Matrix.one_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte] <;>
    first
    | exact (by linear_combination h0)
    | exact (by linear_combination h1)
    | exact (by linear_combination h2)
    | exact (by linear_combination h3)

/-- `mixColumnsMatrix * invMixColumnsMatrix = 1` over `AesGF256`. -/
theorem mixColumnsMatrix_mul_inv : mixColumnsMatrix * invMixColumnsMatrix = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := mixColumns_inv_identities
  funext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, invMixColumnsMatrix, mixColumnsMatrix,
      Matrix.of_apply, Matrix.one_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte] <;>
    first
    | exact (by linear_combination h0)
    | exact (by linear_combination h1)
    | exact (by linear_combination h2)
    | exact (by linear_combination h3)

/-- The fixed AES `MixColumns` polynomial `a(x) = {03}x^3 + {01}x^2 + {01}x + {02}` over `GF(2^8)`
(`main.tex:745`). -/
noncomputable def mixColumnsPoly : Polynomial AesGF256 :=
  C gf03 * X ^ 3 + C gf01 * X ^ 2 + C gf01 * X + C gf02

/-- Encode a 4-element `AesGF256` column as a degree-`< 4` polynomial `s(x)`. -/
noncomputable def colPoly (col : Fin 4 → AesGF256) : Polynomial AesGF256 :=
  C (col 0) + C (col 1) * X + C (col 2) * X ^ 2 + C (col 3) * X ^ 3

/-- Exact polynomial-vs-matrix equivalence for AES `MixColumns` (`main.tex:743-770`):
multiplying `s(x)` by `a(x) = {03}x^3 + {01}x^2 + {01}x + {02}` modulo `x^4 + 1` produces the
exact column vector `mixColumnsMatrix *ᵥ s`. -/
theorem mixColumnsPoly_mod_eq_matrix (col : Fin 4 → AesGF256) :
    (mixColumnsPoly * colPoly col) %ₘ (X ^ 4 + 1 : Polynomial AesGF256) =
      colPoly (mixColumnsMatrix *ᵥ col) := by
  let q : Polynomial AesGF256 :=
    C (gf03 * col 3) * X ^ 2 + C (gf03 * col 2 + gf01 * col 3) * X +
      C (gf03 * col 1 + gf01 * col 2 + gf01 * col 3)
  have hmod_monic : (X ^ 4 + 1 : Polynomial AesGF256).Monic := by
    have h4 : (X ^ 4 : Polynomial AesGF256).Monic := Polynomial.monic_X_pow 4
    have hlt : (1 : Polynomial AesGF256).degree < (X ^ 4 : Polynomial AesGF256).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      decide
    exact h4.add_of_left hlt
  have hmod_deg : (X ^ 4 + 1 : Polynomial AesGF256).degree = (4 : WithBot ℕ) := by
    have hlt : (1 : Polynomial AesGF256).degree < (X ^ 4 : Polynomial AesGF256).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      decide
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    rfl
  have hdegCmul : ∀ (a : AesGF256) (p : Polynomial AesGF256), (C a * p).degree ≤ p.degree := by
    intro a p
    refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa using add_le_add (Polynomial.degree_C_le (a := a)) (le_refl p.degree)
  have hrem_deg : (colPoly (mixColumnsMatrix *ᵥ col)).degree <
      (X ^ 4 + 1 : Polynomial AesGF256).degree := by
    rw [hmod_deg]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact Polynomial.degree_C_le.trans_lt (by decide)
        · exact ((hdegCmul _ _).trans Polynomial.degree_X_le).trans_lt (by decide)
      · exact ((hdegCmul _ _).trans (Polynomial.degree_X_pow_le 2)).trans_lt (by decide)
    · exact ((hdegCmul _ _).trans (Polynomial.degree_X_pow_le 3)).trans_lt (by decide)
  have hmv0 : (mixColumnsMatrix *ᵥ col) 0 =
      gf02 * col 0 + gf03 * col 1 + gf01 * col 2 + gf01 * col 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mixColumnsMatrix]
  have hmv1 : (mixColumnsMatrix *ᵥ col) 1 =
      gf01 * col 0 + gf02 * col 1 + gf03 * col 2 + gf01 * col 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mixColumnsMatrix]
  have hmv2 : (mixColumnsMatrix *ᵥ col) 2 =
      gf01 * col 0 + gf01 * col 1 + gf02 * col 2 + gf03 * col 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mixColumnsMatrix]
  have hmv3 : (mixColumnsMatrix *ᵥ col) 3 =
      gf03 * col 0 + gf01 * col 1 + gf01 * col 2 + gf02 * col 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mixColumnsMatrix]
  have hmul_eq : mixColumnsPoly * colPoly col - colPoly (mixColumnsMatrix *ᵥ col) =
      (X ^ 4 + 1) * q := by
    simp only [mixColumnsPoly, colPoly, q, hmv0, hmv1, hmv2, hmv3, map_add, map_mul,
      sub_eq_add_neg, CharTwo.neg_eq]
    ring_nf
    simp [CharTwo.two_eq_zero]
  have hmod_eq : (mixColumnsPoly * colPoly col) %ₘ (X ^ 4 + 1) =
      colPoly (mixColumnsMatrix *ᵥ col) %ₘ (X ^ 4 + 1) :=
    Polynomial.modByMonic_eq_of_dvd_sub hmod_monic ⟨q, hmul_eq⟩
  rw [hmod_eq, (Polynomial.modByMonic_eq_self_iff hmod_monic).mpr hrem_deg]

/-- Convert an `AesState` of bytes to a `4 × 4` matrix over `AesGF256`. -/
noncomputable def stateToGF256 (s : AesState) : Matrix (Fin 4) (Fin 4) AesGF256 :=
  Matrix.of fun r c => byteEquivGF256 (s r c)

/-- Convert a `4 × 4` matrix over `AesGF256` back to an `AesState` of bytes. -/
noncomputable def stateOfGF256 (m : Matrix (Fin 4) (Fin 4) AesGF256) : AesState :=
  Matrix.of fun r c => byteEquivGF256.symm (m r c)

@[simp] theorem stateToGF256_stateOfGF256 (m : Matrix (Fin 4) (Fin 4) AesGF256) :
    stateToGF256 (stateOfGF256 m) = m := by
  ext r c; simp [stateToGF256, stateOfGF256]

@[simp] theorem stateOfGF256_stateToGF256 (s : AesState) :
    stateOfGF256 (stateToGF256 s) = s := by
  ext r c; simp [stateToGF256, stateOfGF256]

/-- The AES `MixColumns` transformation on a `4 × 4` state (`main.tex:750-770`). -/
noncomputable def mixColumns (s : AesState) : AesState :=
  stateOfGF256 (mixColumnsMatrix * stateToGF256 s)

/-- The inverse `InvMixColumns` transformation on a `4 × 4` state. -/
noncomputable def invMixColumns (s : AesState) : AesState :=
  stateOfGF256 (invMixColumnsMatrix * stateToGF256 s)

@[simp] theorem invMixColumns_mixColumns (s : AesState) : invMixColumns (mixColumns s) = s := by
  rw [invMixColumns, mixColumns, stateToGF256_stateOfGF256, ← Matrix.mul_assoc,
    invMixColumnsMatrix_mul, Matrix.one_mul, stateOfGF256_stateToGF256]

@[simp] theorem mixColumns_invMixColumns (s : AesState) : mixColumns (invMixColumns s) = s := by
  rw [mixColumns, invMixColumns, stateToGF256_stateOfGF256, ← Matrix.mul_assoc,
    mixColumnsMatrix_mul_inv, Matrix.one_mul, stateOfGF256_stateToGF256]

/-! ### Section 7.5.4: `AddRoundKey` transformation (`main.tex:780-795`) -/

/-- The AES `AddRoundKey` transformation XORing each byte of the state with the round key
(`main.tex:780-795`). -/
def addRoundKey (s rk : AesState) : AesState :=
  Matrix.of fun r c => byteXor (s r c) (rk r c)

/-- `AddRoundKey` is self-inverse (`main.tex:780`). -/
@[simp] theorem addRoundKey_self_cancel (s rk : AesState) :
    addRoundKey (addRoundKey s rk) rk = s := by
  ext r c
  simp [addRoundKey]

/-- `AddRoundKey` corresponds to matrix addition over `AesGF256`. -/
theorem stateToGF256_addRoundKey (s rk : AesState) :
    stateToGF256 (addRoundKey s rk) = stateToGF256 s + stateToGF256 rk := by
  ext r c
  simp [stateToGF256, addRoundKey, byteEquivGF256_xor]

/-! ### Full AES-128 / AES-192 / AES-256 rounds, AES-256 key schedule, and CBC mode -/

/-- One standard AES encryption round (`SubBytes → ShiftRows → MixColumns → AddRoundKey`;
`main.tex:694-700`). -/
noncomputable def aesEncryptRound (s rk : AesState) : AesState :=
  addRoundKey (mixColumns (shiftRows (subBytes s))) rk

/-- Inverse of one standard AES round. -/
noncomputable def aesDecryptRound (s rk : AesState) : AesState :=
  invSubBytes (invShiftRows (invMixColumns (addRoundKey s rk)))

@[simp] theorem aesDecryptRound_aesEncryptRound (s rk : AesState) :
    aesDecryptRound (aesEncryptRound s rk) rk = s := by
  simp [aesEncryptRound, aesDecryptRound]

@[simp] theorem aesEncryptRound_aesDecryptRound (s rk : AesState) :
    aesEncryptRound (aesDecryptRound s rk) rk = s := by
  simp [aesEncryptRound, aesDecryptRound]

/-- Final AES encryption round without `MixColumns` (`SubBytes → ShiftRows → AddRoundKey`;
`main.tex:701-706`). -/
noncomputable def aesFinalEncryptRound (s rk : AesState) : AesState :=
  addRoundKey (shiftRows (subBytes s)) rk

/-- Inverse of the final AES round. -/
noncomputable def aesFinalDecryptRound (s rk : AesState) : AesState :=
  invSubBytes (invShiftRows (addRoundKey s rk))

@[simp] theorem aesFinalDecryptRound_aesFinalEncryptRound (s rk : AesState) :
    aesFinalDecryptRound (aesFinalEncryptRound s rk) rk = s := by
  simp [aesFinalEncryptRound, aesFinalDecryptRound]

@[simp] theorem aesFinalEncryptRound_aesFinalDecryptRound (s rk : AesState) :
    aesFinalEncryptRound (aesFinalDecryptRound s rk) rk = s := by
  simp [aesFinalEncryptRound, aesFinalDecryptRound]

private noncomputable def aesEncryptMidRounds :
    (k : ℕ) → (Fin k → AesState) → AesState → AesState
  | 0, _, s => s
  | k + 1, rks, s =>
      aesEncryptRound (aesEncryptMidRounds k (fun i => rks i.castSucc) s) (rks (Fin.last k))

private noncomputable def aesDecryptMidRounds :
    (k : ℕ) → (Fin k → AesState) → AesState → AesState
  | 0, _, s => s
  | k + 1, rks, s =>
      aesDecryptMidRounds k (fun i => rks i.castSucc) (aesDecryptRound s (rks (Fin.last k)))

private theorem aesDecryptMidRounds_aesEncryptMidRounds :
    ∀ (k : ℕ) (rks : Fin k → AesState) (s : AesState),
      aesDecryptMidRounds k rks (aesEncryptMidRounds k rks s) = s
  | 0, _, _ => rfl
  | k + 1, rks, s => by
      simp only [aesDecryptMidRounds, aesEncryptMidRounds, aesDecryptRound_aesEncryptRound]
      exact aesDecryptMidRounds_aesEncryptMidRounds k _ s

private theorem aesEncryptMidRounds_aesDecryptMidRounds :
    ∀ (k : ℕ) (rks : Fin k → AesState) (s : AesState),
      aesEncryptMidRounds k rks (aesDecryptMidRounds k rks s) = s
  | 0, _, _ => rfl
  | k + 1, rks, s => by
      simp only [aesEncryptMidRounds, aesDecryptMidRounds,
        aesEncryptMidRounds_aesDecryptMidRounds k, aesEncryptRound_aesDecryptRound]

/-- Full `nr`-round AES encryption (`nr = 10` for AES-128, `12` for AES-192, `14` for AES-256)
given `nr + 1` round keys (`main.tex:687-707`). -/
noncomputable def aesEncryptWithSchedule {nr : ℕ} (hnr : 1 ≤ nr)
    (rks : Fin (nr + 1) → AesState) (plain : AesState) : AesState :=
  let s0 := addRoundKey plain (rks ⟨0, by omega⟩)
  let mid := aesEncryptMidRounds (nr - 1) (fun i => rks ⟨i.val + 1, by omega⟩) s0
  aesFinalEncryptRound mid (rks ⟨nr, by omega⟩)

/-- Full `nr`-round AES decryption given `nr + 1` round keys. -/
noncomputable def aesDecryptWithSchedule {nr : ℕ} (hnr : 1 ≤ nr)
    (rks : Fin (nr + 1) → AesState) (cipher : AesState) : AesState :=
  let s1 := aesFinalDecryptRound cipher (rks ⟨nr, by omega⟩)
  let mid := aesDecryptMidRounds (nr - 1) (fun i => rks ⟨i.val + 1, by omega⟩) s1
  addRoundKey mid (rks ⟨0, by omega⟩)

/-- Exact decryption-after-encryption roundtrip for any `nr ≥ 1` and any round-key schedule. -/
theorem aesDecryptWithSchedule_aesEncryptWithSchedule {nr : ℕ} (hnr : 1 ≤ nr)
    (rks : Fin (nr + 1) → AesState) (plain : AesState) :
    aesDecryptWithSchedule hnr rks (aesEncryptWithSchedule hnr rks plain) = plain := by
  simp only [aesDecryptWithSchedule, aesEncryptWithSchedule,
    aesFinalDecryptRound_aesFinalEncryptRound, aesDecryptMidRounds_aesEncryptMidRounds,
    addRoundKey_self_cancel]

/-- Exact encryption-after-decryption roundtrip for any `nr ≥ 1` and any round-key schedule. -/
theorem aesEncryptWithSchedule_aesDecryptWithSchedule {nr : ℕ} (hnr : 1 ≤ nr)
    (rks : Fin (nr + 1) → AesState) (cipher : AesState) :
    aesEncryptWithSchedule hnr rks (aesDecryptWithSchedule hnr rks cipher) = cipher := by
  simp only [aesDecryptWithSchedule, aesEncryptWithSchedule, addRoundKey_self_cancel,
    aesEncryptMidRounds_aesDecryptMidRounds, aesFinalEncryptRound_aesFinalDecryptRound]

/-- A 4-byte AES key-schedule word. -/
abbrev AesWord := Fin 4 → Byte

private def rotWord (w : AesWord) : AesWord :=
  fun i => w ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

private noncomputable def subWord (w : AesWord) : AesWord :=
  fun i => aesSBox (w i)

private def xorWord (w₁ w₂ : AesWord) : AesWord :=
  fun i => byteXor (w₁ i) (w₂ i)

/-- FIPS 197 AES-256 round constants `Rcon[1..7]`. -/
private def rconByte : ℕ → Byte
  | 1 => ⟨0x01, by decide⟩
  | 2 => ⟨0x02, by decide⟩
  | 3 => ⟨0x04, by decide⟩
  | 4 => ⟨0x08, by decide⟩
  | 5 => ⟨0x10, by decide⟩
  | 6 => ⟨0x20, by decide⟩
  | 7 => ⟨0x40, by decide⟩
  | _ => 0

private def rconWord (k : ℕ) : AesWord
  | 0 => rconByte k
  | _ => 0

/-- FIPS 197 AES-256 word expansion producing `w[i]` for `0 ≤ i < 60` from a 32-byte key. -/
private noncomputable def aes256Word (key : FixedBytes 32) : ℕ → AesWord
  | i =>
      if h : i < 8 then
        fun r => key ⟨4 * i + r.val, by omega⟩
      else
        have h1 : i - 1 < i := by omega
        have h8 : i - 8 < i := by omega
        let prev := aes256Word key (i - 1)
        let prev8 := aes256Word key (i - 8)
        let temp :=
          if i % 8 = 0 then xorWord (subWord (rotWord prev)) (rconWord (i / 8))
          else if i % 8 = 4 then subWord prev
          else prev
        xorWord prev8 temp

/-- FIPS 197 AES-256 KeyExpansion deriving `15` round keys (`Nr = 14`) from a 256-bit key
(`Cslib.Crypto.FixedBytes 32`, directly matching `Cslib.Crypto.SHA2.sha256`;
`main.tex:272, 689`). -/
noncomputable def aes256KeySchedule (key : FixedBytes 32) : Fin 15 → AesState :=
  fun round => Matrix.of fun r c => aes256Word key (4 * round.val + c.val) r

/-- AES-256 single-block encryption `C = AES_encrypt(I, H)` (`main.tex:283`). -/
noncomputable def aes256Encrypt (plain : AesState) (key : FixedBytes 32) : AesState :=
  aesEncryptWithSchedule (nr := 14) (by decide) (aes256KeySchedule key) plain

/-- AES-256 single-block decryption `I = AES_decrypt(C, H)` (`main.tex:289`). -/
noncomputable def aes256Decrypt (cipher : AesState) (key : FixedBytes 32) : AesState :=
  aesDecryptWithSchedule (nr := 14) (by decide) (aes256KeySchedule key) cipher

/-- AES-256 decryption exactly inverts AES-256 encryption (`main.tex:283, 289`). -/
@[simp] theorem aes256Decrypt_aes256Encrypt (plain : AesState) (key : FixedBytes 32) :
    aes256Decrypt (aes256Encrypt plain key) key = plain :=
  aesDecryptWithSchedule_aesEncryptWithSchedule (by decide) (aes256KeySchedule key) plain

/-- AES-256 encryption exactly inverts AES-256 decryption. -/
@[simp] theorem aes256Encrypt_aes256Decrypt (cipher : AesState) (key : FixedBytes 32) :
    aes256Encrypt (aes256Decrypt cipher key) key = cipher :=
  aesEncryptWithSchedule_aesDecryptWithSchedule (by decide) (aes256KeySchedule key) cipher

/-- AES-256 block permutation `AesState ≃ AesState` for any 256-bit key `key`. -/
noncomputable def aes256Equiv (key : FixedBytes 32) : AesState ≃ AesState where
  toFun s := aes256Encrypt s key
  invFun s := aes256Decrypt s key
  left_inv s := aes256Decrypt_aes256Encrypt s key
  right_inv s := aes256Encrypt_aes256Decrypt s key

/-- AES-256 block encryption on `BitString 128` for CBC-mode integration with `Cslib.Crypto`. -/
noncomputable def aes256BitEncrypt (key : FixedBytes 32) (b : BitString 128) : BitString 128 :=
  aesStateEquivBitString (aes256Encrypt (aesStateEquivBitString.symm b) key)

/-- AES-256 block decryption on `BitString 128`. -/
noncomputable def aes256BitDecrypt (key : FixedBytes 32) (b : BitString 128) : BitString 128 :=
  aesStateEquivBitString (aes256Decrypt (aesStateEquivBitString.symm b) key)

theorem aes256BitDecrypt_leftInverse (key : FixedBytes 32) :
    Function.LeftInverse (aes256BitDecrypt key) (aes256BitEncrypt key) := by
  intro b
  simp [aes256BitDecrypt, aes256BitEncrypt]

/-- Multi-block AES-256 CBC-mode encryption using `Cslib.Crypto.cbcEncryptBlocks`. -/
noncomputable def aes256CbcEncrypt (key : FixedBytes 32) (iv : BitString 128)
    (blocks : List (BitString 128)) : List (BitString 128) :=
  cbcEncryptBlocks (aes256BitEncrypt key) iv blocks

/-- Multi-block AES-256 CBC-mode decryption using `Cslib.Crypto.cbcDecryptBlocks`. -/
noncomputable def aes256CbcDecrypt (key : FixedBytes 32) (iv : BitString 128)
    (blocks : List (BitString 128)) : List (BitString 128) :=
  cbcDecryptBlocks (aes256BitDecrypt key) iv blocks

/-- Multi-block AES-256 CBC decryption exactly recovers any plaintext block sequence (via
`Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks`; `main.tex:283, 289`). -/
theorem aes256CbcDecrypt_aes256CbcEncrypt (key : FixedBytes 32) (iv : BitString 128)
    (blocks : List (BitString 128)) :
    aes256CbcDecrypt key iv (aes256CbcEncrypt key iv blocks) = blocks :=
  cbcDecryptBlocks_cbcEncryptBlocks (aes256BitDecrypt_leftInverse key) iv blocks

end Papers.arxiv_2408_06964
