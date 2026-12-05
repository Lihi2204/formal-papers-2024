module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Arut Prakash, Aditya Ganesh Kumar, Prabhu
   Shankar K. C., Lithicka Anandavel, Aditya Lakshmi Narayanan, "Selective Encryption using
   Segmentation Mask with Chaotic Henon Map for Multidimensional Medical Images",
   arXiv:2403.04781, https://arxiv.org/abs/2403.04781. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Basic
public import Papers.arxiv_2403_04781.HenonMap
public import Papers.arxiv_2403_04781.Metrics
public import Papers.arxiv_2403_04781.Preprocessing
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Selective XOR Image Encryption with Chaotic Hénon Keystreams

This module formalizes the core Selective Image Encryption Algorithm from Section 4, the Hénon-map
parameterization from Section 5, the ideal lossless quality benchmarks from Section 6, the
amortized retrieval speedup model from the Abstract and Sections 1 and 8, and an
information-theoretic and one-time semantic security characterization using `Cslib` and
`CslibFrontier` for Prakash et al., *Selective Encryption using Segmentation Mask with Chaotic
Henon Map for Multidimensional Medical Images* (`arXiv:2403.04781`).

## Main definitions

- `Papers.arxiv_2403_04781.selectiveEncrypt`, `selectiveDecrypt`, `selectiveEncryptEquiv`:
  bitwise XOR selective encryption/decryption over an arbitrary multidimensional voxel grid `ι`
  with `w`-bit intensities `BitVec w` (Section 4).
- `Papers.arxiv_2403_04781.henonTransformMatrix`, `defaultHenonQuant`, `henonSelectiveEncrypt`,
  `henonSelectiveDecrypt`: chaotic Hénon-map transformation matrix generation and end-to-end
  selective encryption/decryption.
- `Papers.arxiv_2403_04781.roiCount`, `bgCount`, `workReductionFraction`, `fullTotalCost`,
  `selectiveTotalCost`: computational work counts and amortized storage+retrieval cost model
  (Abstract, Sections 1 & 8).
- `Papers.arxiv_2403_04781.selectiveROIEncScheme`, `selectiveFullEncScheme`: information-theoretic
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` instantiations for ROI-restricted and
  full-image selective XOR encryption.
- `Papers.arxiv_2403_04781.selectiveCipher`: symmetric `Cslib.Crypto.Cipher` instantiation for
  one-time semantic security (`CslibFrontier`).

## Main results

- `selectiveDecrypt_selectiveEncrypt`, `henonSelectiveDecrypt_encrypt`: exact lossless round-trip
  recovery (Abstract, Sections 1, 4.3, 6 & 8).
- `selectiveDecrypt_ne_of_key_mismatch`, `stateful_selectiveRoundtrip_iff`,
  `stateful_gen_breaks_losslessness`: key-mismatch sensitivity and exact condition for the
  pseudocode's `generateChaoticMap(encVol, key)` step (Section 4 pseudocode).
- `mse_original_decrypted`, `rmse_original_decrypted`, `psnr_original_decrypted`,
  `ssim_original_decrypted`, `uqi_original_decrypted`, `mse_selectiveEncrypt_le`: ideal lossless
  metrics (Section 6) and ROI-weighted encryption distortion bound.
- `roiCount_lt_card_of_exists_bg`, `selectiveTotalCost_lt_fullTotalCost_iff`,
  `exists_retrieval_breakeven`, `tendsto_costRatio_roiFraction`: work reduction, break-even
  threshold, and asymptotic cost ratio converging to `|ROI| / |ι|`.
- `selectiveROIEncScheme_perfectlySecret`, `roi_perfectlySecret_keySpace_ge`,
  `selectiveFullEncScheme_ciphertextDist_eq_iff`, `selectiveFullEncScheme_perfectlySecret_iff`,
  `selectiveCipher_correct`, `advantage_oneTimeExperiment_selectiveCipher`: exact secrecy and
  zero one-time semantic-security advantage on background-agreeing image pairs.
- `end_to_end_3d_medical_volume_witness`: non-degenerate 3D `BitVec 8` medical-volume witness
  jointly inhabiting the full pipeline.
-/

public section

namespace Papers.arxiv_2403_04781

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability
open scoped Topology

/-! ### Section 4: Selective XOR Encryption and Decryption -/

section CoreSelective

variable {ι : Type*} {w : ℕ}

/-- Selective bitwise XOR encryption of a multidimensional `w`-bit image `vol` using binary
segmentation mask `mask` and transformation matrix `trans` (Section 4). -/
def selectiveEncrypt (mask : ι → Bool) (trans vol : ι → BitVec w) : ι → BitVec w :=
  fun p ↦ if mask p then trans p ^^^ vol p else vol p

/-- Selective bitwise XOR decryption: applies the same conditional XOR with `mask` and `trans`
(Section 4). -/
def selectiveDecrypt (mask : ι → Bool) (trans encVol : ι → BitVec w) : ι → BitVec w :=
  selectiveEncrypt mask trans encVol

/-- On ROI voxels (`mask p = true`), selective encryption XORs the voxel with `trans p`. -/
@[simp]
theorem selectiveEncrypt_of_mask_true {mask : ι → Bool} (trans vol : ι → BitVec w) {p : ι}
    (hp : mask p = true) : selectiveEncrypt mask trans vol p = trans p ^^^ vol p := by
  simp [selectiveEncrypt, hp]

/-- On background voxels (`mask p = false`), selective encryption leaves the voxel unchanged. -/
@[simp]
theorem selectiveEncrypt_of_mask_false {mask : ι → Bool} (trans vol : ι → BitVec w) {p : ι}
    (hp : mask p = false) : selectiveEncrypt mask trans vol p = vol p := by
  simp [selectiveEncrypt, hp]

/-- Selective encryption with an all-`true` mask reduces to full-image XOR encryption. -/
theorem selectiveEncrypt_allTrue (trans vol : ι → BitVec w) (p : ι) :
    selectiveEncrypt (fun _ ↦ true) trans vol p = trans p ^^^ vol p :=
  selectiveEncrypt_of_mask_true trans vol rfl

/-- Selective encryption with an all-`false` mask is the identity map. -/
theorem selectiveEncrypt_allFalse (trans vol : ι → BitVec w) :
    selectiveEncrypt (fun _ ↦ false) trans vol = vol := by
  funext p
  exact selectiveEncrypt_of_mask_false trans vol rfl

/-- **Lossless Recovery Theorem** (Abstract, Sections 1, 4.3, 6 & 8): selective decryption with the
same segmentation mask and transformation matrix recovers the original volume exactly. -/
@[simp]
theorem selectiveDecrypt_selectiveEncrypt (mask : ι → Bool) (trans vol : ι → BitVec w) :
    selectiveDecrypt mask trans (selectiveEncrypt mask trans vol) = vol := by
  funext p
  unfold selectiveDecrypt selectiveEncrypt
  by_cases hp : mask p = true
  · simp [hp, ← BitVec.xor_assoc]
  · simp [hp]

/-- Selective encryption with fixed `mask` and `trans` is an involution. -/
theorem selectiveEncrypt_involutive (mask : ι → Bool) (trans : ι → BitVec w) :
    Function.Involutive (selectiveEncrypt mask trans) :=
  selectiveDecrypt_selectiveEncrypt mask trans

/-- Selective encryption packaged as an explicit bijection `(ι → BitVec w) ≃ (ι → BitVec w)`. -/
def selectiveEncryptEquiv (mask : ι → Bool) (trans : ι → BitVec w) :
    (ι → BitVec w) ≃ (ι → BitVec w) where
  toFun := selectiveEncrypt mask trans
  invFun := selectiveDecrypt mask trans
  left_inv := selectiveDecrypt_selectiveEncrypt mask trans
  right_inv := selectiveDecrypt_selectiveEncrypt mask trans

/-- Forward application of `selectiveEncryptEquiv` equals `selectiveEncrypt`. -/
@[simp]
theorem selectiveEncryptEquiv_apply (mask : ι → Bool) (trans vol : ι → BitVec w) :
    selectiveEncryptEquiv mask trans vol = selectiveEncrypt mask trans vol := by
  rfl

/-- Inverse application of `selectiveEncryptEquiv` equals `selectiveDecrypt`. -/
@[simp]
theorem selectiveEncryptEquiv_symm_apply (mask : ι → Bool) (trans encVol : ι → BitVec w) :
    (selectiveEncryptEquiv mask trans).symm encVol = selectiveDecrypt mask trans encVol := by
  rfl

/-- Exact decryption error under key mismatch: decrypting with `trans₂` after encrypting with
`trans₁` XORs every ROI voxel with `trans₁ p ^^^ trans₂ p`. -/
theorem selectiveDecrypt_mismatch_apply {mask : ι → Bool} (trans₁ trans₂ vol : ι → BitVec w)
    {p : ι} (hp : mask p = true) :
    selectiveDecrypt mask trans₂ (selectiveEncrypt mask trans₁ vol) p =
      (trans₁ p ^^^ trans₂ p) ^^^ vol p := by
  unfold selectiveDecrypt
  rw [selectiveEncrypt_of_mask_true _ _ hp, selectiveEncrypt_of_mask_true _ _ hp,
    BitVec.xor_comm (trans₂ p), BitVec.xor_assoc, BitVec.xor_comm (vol p), ← BitVec.xor_assoc]

/-- Key-mismatch failure: if two transformation matrices differ at any ROI voxel `p`, decrypting
with `trans₂` fails to recover `vol`. -/
theorem selectiveDecrypt_ne_of_key_mismatch {mask : ι → Bool} {trans₁ trans₂ vol : ι → BitVec w}
    {p : ι} (hp : mask p = true) (hne : trans₁ p ≠ trans₂ p) :
    selectiveDecrypt mask trans₂ (selectiveEncrypt mask trans₁ vol) ≠ vol := by
  intro heq
  have hp_eq := congrFun heq p
  rw [selectiveDecrypt_mismatch_apply trans₁ trans₂ vol hp] at hp_eq
  have hzero : trans₁ p ^^^ trans₂ p = 0 := by
    have h1 := congrArg (· ^^^ vol p) hp_eq
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h1
    exact h1
  apply hne
  have h2 := congrArg (· ^^^ trans₂ p) hzero
  simpa [BitVec.xor_assoc] using h2

/-- Formalization note (Section 4 pseudocode vs. Sections 4.2–4.3): when the transformation-matrix
generator `gen` receives the image array as an argument, selective decryption recovers `vol` if and
only if `gen` produces the same mask values on the ROI for `encVol` as for `inputVol`. -/
theorem stateful_selectiveRoundtrip_iff (mask : ι → Bool)
    (gen : (ι → BitVec w) → (ι → BitVec w)) (vol : ι → BitVec w) :
    selectiveDecrypt mask (gen (selectiveEncrypt mask (gen vol) vol))
        (selectiveEncrypt mask (gen vol) vol) = vol ↔
      ∀ p : ι, mask p = true →
        gen (selectiveEncrypt mask (gen vol) vol) p = gen vol p := by
  constructor
  · intro heq p hp
    have h1 := congrFun heq p
    rw [selectiveDecrypt_mismatch_apply _ _ _ hp] at h1
    have hzero : gen vol p ^^^ gen (selectiveEncrypt mask (gen vol) vol) p = 0 := by
      have h2 := congrArg (· ^^^ vol p) h1
      simpa [BitVec.xor_assoc] using h2
    have h3 := congrArg (· ^^^ gen (selectiveEncrypt mask (gen vol) vol) p) hzero
    simpa [BitVec.xor_assoc] using h3.symm
  · intro hsame
    funext p
    by_cases hp : mask p = true
    · rw [selectiveDecrypt_mismatch_apply _ _ _ hp, hsame p hp, BitVec.xor_self, BitVec.zero_xor]
    · have hfalse : mask p = false := by cases h : mask p <;> simp_all
      unfold selectiveDecrypt
      rw [selectiveEncrypt_of_mask_false _ _ hfalse, selectiveEncrypt_of_mask_false _ _ hfalse]

/-- Concrete witness showing that if `generateChaoticMap` depended nontrivially on ROI pixel values
(rather than only on array shape and encryption key), the Section 4 pseudocode would fail to
recover the original image. -/
theorem stateful_gen_breaks_losslessness :
    let mask : Bool → Bool := fun b ↦ b
    let gen : (Bool → BitVec 8) → (Bool → BitVec 8) := fun v p ↦ v p ^^^ 1
    let vol : Bool → BitVec 8 := fun _ ↦ 42
    selectiveDecrypt mask (gen (selectiveEncrypt mask (gen vol) vol))
      (selectiveEncrypt mask (gen vol) vol) ≠ vol := by
  intro mask gen vol h
  have hsame := (stateful_selectiveRoundtrip_iff mask gen vol).mp h true rfl
  have hne : gen (selectiveEncrypt mask (gen vol) vol) true ≠ gen vol true := by
    dsimp only [gen, selectiveEncrypt, mask, vol]
    decide
  exact hne hsame

/-! ### Chaotic Hénon Transformation Matrix Pipeline (Sections 4 & 5) -/

/-- Chaotic transformation matrix generated from Hénon parameters `(a, b)`, initial key `key`,
coordinate enumeration `enum : ι → ℕ`, and quantization map `quant : ℝ × ℝ → BitVec w`. -/
noncomputable def henonTransformMatrix (a b : ℝ) (key : ℝ × ℝ) (enum : ι → ℕ)
    (quant : ℝ × ℝ → BitVec w) : ι → BitVec w :=
  fun p ↦ quant ((henonMap a b)^[enum p] key)

/-- Canonical `w`-bit quantization of a Hénon iterate `(x, y)` via `⌊|x| * 2^w⌋ mod 2^w`. -/
noncomputable def defaultHenonQuant (w : ℕ) (p : ℝ × ℝ) : BitVec w :=
  BitVec.ofNat w (Nat.floor (|p.1| * (2 ^ w : ℝ)))

/-- End-to-end Hénon-map selective encryption of a multidimensional volume. -/
noncomputable def henonSelectiveEncrypt (a b : ℝ) (key : ℝ × ℝ) (enum : ι → ℕ)
    (quant : ℝ × ℝ → BitVec w) (mask : ι → Bool) (vol : ι → BitVec w) : ι → BitVec w :=
  selectiveEncrypt mask (henonTransformMatrix a b key enum quant) vol

/-- End-to-end Hénon-map selective decryption of a multidimensional volume. -/
noncomputable def henonSelectiveDecrypt (a b : ℝ) (key : ℝ × ℝ) (enum : ι → ℕ)
    (quant : ℝ × ℝ → BitVec w) (mask : ι → Bool) (encVol : ι → BitVec w) : ι → BitVec w :=
  selectiveDecrypt mask (henonTransformMatrix a b key enum quant) encVol

/-- **Lossless Recovery for the Hénon Selective Encryption Pipeline** (Sections 1, 4.3 & 6):
for any Hénon parameters, key, voxel enumeration, quantization, segmentation mask, and volume,
decryption recovers the original volume without loss. -/
@[simp]
theorem henonSelectiveDecrypt_encrypt (a b : ℝ) (key : ℝ × ℝ) (enum : ι → ℕ)
    (quant : ℝ × ℝ → BitVec w) (mask : ι → Bool) (vol : ι → BitVec w) :
    henonSelectiveDecrypt a b key enum quant mask
      (henonSelectiveEncrypt a b key enum quant mask vol) = vol :=
  selectiveDecrypt_selectiveEncrypt mask (henonTransformMatrix a b key enum quant) vol

end CoreSelective

/-! ### Section 6: Ideal Lossless Metrics and Selective Distortion Bounds -/

section QualityBounds

variable {ι : Type*} [Fintype ι] {w : ℕ}

/-- Real-valued voxel intensity view of a `BitVec w` image. -/
noncomputable def imageToReal (vol : ι → BitVec w) : ι → ℝ :=
  fun p ↦ ((vol p).toNat : ℝ)

/-- Number of Region-of-Interest voxels (`mask p = true`). -/
def roiCount (mask : ι → Bool) : ℕ :=
  (Finset.univ.filter (fun p ↦ mask p = true)).card

/-- Number of background voxels (`mask p = false`). -/
def bgCount (mask : ι → Bool) : ℕ :=
  (Finset.univ.filter (fun p ↦ mask p = false)).card

/-- All-`true` mask selects every voxel as ROI. -/
@[simp]
theorem roiCount_allTrue : roiCount (fun _ : ι ↦ true) = Fintype.card ι := by
  simp [roiCount]

/-- All-`true` mask has zero background voxels. -/
@[simp]
theorem bgCount_allTrue : bgCount (fun _ : ι ↦ true) = 0 := by
  simp [bgCount]

/-- All-`false` mask has zero ROI voxels. -/
@[simp]
theorem roiCount_allFalse : roiCount (fun _ : ι ↦ false) = 0 := by
  simp [roiCount]

/-- All-`false` mask classifies every voxel as background. -/
@[simp]
theorem bgCount_allFalse : bgCount (fun _ : ι ↦ false) = Fintype.card ι := by
  simp [bgCount]

/-- ROI and background voxel counts partition the entire volume. -/
theorem roiCount_add_bgCount (mask : ι → Bool) :
    roiCount mask + bgCount mask = Fintype.card ι := by
  classical
  unfold roiCount bgCount
  have hdisj : Disjoint (Finset.univ.filter (fun p ↦ mask p = true))
      (Finset.univ.filter (fun p ↦ mask p = false)) := by
    rw [Finset.disjoint_filter]
    intro p _ ht hf
    rw [ht] at hf
    exact absurd hf (by decide)
  have hunion : Finset.univ.filter (fun p ↦ mask p = true) ∪
      Finset.univ.filter (fun p ↦ mask p = false) = Finset.univ := by
    ext p
    cases h : mask p <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- ROI count never exceeds the total number of voxels. -/
theorem roiCount_le_card (mask : ι → Bool) : roiCount mask ≤ Fintype.card ι := by
  have := roiCount_add_bgCount mask
  omega

/-- Whenever at least one background voxel exists, selective encryption operates on strictly fewer
voxels than full encryption (Section 1). -/
theorem roiCount_lt_card_of_exists_bg {mask : ι → Bool} (hbg : ∃ p : ι, mask p = false) :
    roiCount mask < Fintype.card ι := by
  have hpos : 0 < bgCount mask := by
    rcases hbg with ⟨p, hp⟩
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have := roiCount_add_bgCount mask
  omega

/-- MSE between original and selectively decrypted image is `0` (Section 6). -/
theorem mse_original_decrypted (mask : ι → Bool) (trans vol : ι → BitVec w) :
    mse (imageToReal vol) (imageToReal (selectiveDecrypt mask trans
      (selectiveEncrypt mask trans vol))) = 0 := by
  rw [selectiveDecrypt_selectiveEncrypt, mse_self]

/-- RMSE between original and selectively decrypted image is `0` (Section 6). -/
theorem rmse_original_decrypted (mask : ι → Bool) (trans vol : ι → BitVec w) :
    rmse (imageToReal vol) (imageToReal (selectiveDecrypt mask trans
      (selectiveEncrypt mask trans vol))) = 0 := by
  rw [selectiveDecrypt_selectiveEncrypt, rmse_self]

/-- 8-bit PSNR between original and selectively decrypted image is `+∞` (`⊤`; Section 6). -/
theorem psnr_original_decrypted (mask : ι → Bool) (trans vol : ι → BitVec w) :
    psnr8Bit (imageToReal vol) (imageToReal (selectiveDecrypt mask trans
      (selectiveEncrypt mask trans vol))) = ⊤ := by
  rw [selectiveDecrypt_selectiveEncrypt, psnr8Bit_self]

/-- SSIM between original and selectively decrypted image is `1` (Section 6). -/
theorem ssim_original_decrypted {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (mask : ι → Bool) (trans vol : ι → BitVec w) :
    ssim c₁ c₂ (imageToReal vol) (imageToReal (selectiveDecrypt mask trans
      (selectiveEncrypt mask trans vol))) = 1 := by
  rw [selectiveDecrypt_selectiveEncrypt]
  exact ssim_self hc₁ hc₂ _

/-- UQI between original and selectively decrypted image is `1` whenever the original image has
nonzero mean and nonzero variance (Section 6). -/
theorem uqi_original_decrypted (mask : ι → Bool) (trans vol : ι → BitVec w)
    (hmean : sampleMean (imageToReal vol) ≠ 0)
    (hvar : sampleVariance (imageToReal vol) ≠ 0) :
    uqi (imageToReal vol) (imageToReal (selectiveDecrypt mask trans
      (selectiveEncrypt mask trans vol))) = 1 := by
  rw [selectiveDecrypt_selectiveEncrypt]
  exact uqi_self hmean hvar

/-- Upper bound on the MSE introduced by selective XOR encryption: bounded by the ROI fraction
times `(2^w - 1)^2`. -/
theorem mse_selectiveEncrypt_le (mask : ι → Bool) (trans vol : ι → BitVec w) :
    mse (imageToReal vol) (imageToReal (selectiveEncrypt mask trans vol)) ≤
      (roiCount mask : ℝ) / (Fintype.card ι : ℝ) * (((2 ^ w - 1 : ℕ) : ℝ) ^ 2) := by
  have hM : (0 : ℝ) ≤ ((2 ^ w - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine mse_le_of_eq_off_of_bound mask _ _ hM ?_ ?_
  · intro p hp
    simp [imageToReal, selectiveEncrypt_of_mask_false _ _ hp]
  · intro p _
    have h1 : (vol p).toNat ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (vol p).isLt
    have h2 : (selectiveEncrypt mask trans vol p).toNat ≤ 2 ^ w - 1 :=
      Nat.le_sub_one_of_lt (selectiveEncrypt mask trans vol p).isLt
    have h1r : ((vol p).toNat : ℝ) ≤ ((2 ^ w - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h2r : ((selectiveEncrypt mask trans vol p).toNat : ℝ) ≤ ((2 ^ w - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h2
    have h1nn : (0 : ℝ) ≤ ((vol p).toNat : ℝ) := Nat.cast_nonneg _
    have h2nn : (0 : ℝ) ≤ ((selectiveEncrypt mask trans vol p).toNat : ℝ) := Nat.cast_nonneg _
    rw [imageToReal, imageToReal, abs_le]
    constructor <;> linarith

/-- Upper bound on the RMSE introduced by selective XOR encryption: bounded by
`√(|ROI| / |ι|) * (2^w - 1)`. -/
theorem rmse_selectiveEncrypt_le (mask : ι → Bool) (trans vol : ι → BitVec w) :
    rmse (imageToReal vol) (imageToReal (selectiveEncrypt mask trans vol)) ≤
      Real.sqrt ((roiCount mask : ℝ) / (Fintype.card ι : ℝ)) * ((2 ^ w - 1 : ℕ) : ℝ) := by
  have h1 := mse_selectiveEncrypt_le mask trans vol
  have hnn : (0 : ℝ) ≤ ((2 ^ w - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfrac : (0 : ℝ) ≤ (roiCount mask : ℝ) / (Fintype.card ι : ℝ) := by positivity
  calc rmse (imageToReal vol) (imageToReal (selectiveEncrypt mask trans vol))
      = Real.sqrt (mse (imageToReal vol) (imageToReal (selectiveEncrypt mask trans vol))) :=
      rmse_eq_sqrt_mse _ _
    _ ≤ Real.sqrt ((roiCount mask : ℝ) / (Fintype.card ι : ℝ) * (((2 ^ w - 1 : ℕ) : ℝ) ^ 2)) :=
      Real.sqrt_le_sqrt h1
    _ = Real.sqrt ((roiCount mask : ℝ) / (Fintype.card ι : ℝ)) * ((2 ^ w - 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_mul hfrac, Real.sqrt_sq hnn]

end QualityBounds

/-! ### Abstract & Sections 1, 8: Work Reduction and Amortized Retrieval Cost -/

section CostModel

/-- Fraction of XOR operations saved by selective encryption relative to full encryption:
`|Background| / |ι| = 1 - |ROI| / |ι|`. -/
noncomputable def workReductionFraction {ι : Type*} [Fintype ι] (mask : ι → Bool) : ℝ :=
  (bgCount mask : ℝ) / (Fintype.card ι : ℝ)

/-- Work reduction equals `1 - |ROI| / |ι|` on any nonempty volume. -/
theorem workReductionFraction_eq_one_sub {ι : Type*} [Fintype ι] [Nonempty ι] (mask : ι → Bool) :
    workReductionFraction mask = 1 - (roiCount mask : ℝ) / (Fintype.card ι : ℝ) := by
  unfold workReductionFraction
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (roiCount mask : ℝ) + (bgCount mask : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast roiCount_add_bgCount mask
  field_simp
  linarith

/-- Total encryption+retrieval work under full encryption for 1 storage and `retrievals`
retrievals at per-voxel cost `c`. -/
noncomputable def fullTotalCost (c : ℝ) (totalVoxels retrievals : ℕ) : ℝ :=
  ((retrievals + 1 : ℕ) : ℝ) * c * (totalVoxels : ℝ)

/-- Total segmentation+encryption+retrieval work under selective encryption for 1 storage and
`retrievals` retrievals with one-time segmentation cost `cSeg` and per-voxel XOR cost `c`
(Abstract). -/
noncomputable def selectiveTotalCost (cSeg c : ℝ) (roiVoxels retrievals : ℕ) : ℝ :=
  cSeg + ((retrievals + 1 : ℕ) : ℝ) * c * (roiVoxels : ℝ)

/-- Exact break-even condition for selective encryption to outperform full encryption over `R`
retrievals (Abstract): `cSeg < (R + 1) * c * |Background|`. -/
theorem selectiveTotalCost_lt_fullTotalCost_iff {ι : Type*} [Fintype ι] (mask : ι → Bool)
    (cSeg c : ℝ) (retrievals : ℕ) :
    selectiveTotalCost cSeg c (roiCount mask) retrievals <
        fullTotalCost c (Fintype.card ι) retrievals ↔
      cSeg < ((retrievals + 1 : ℕ) : ℝ) * c * (bgCount mask : ℝ) := by
  unfold selectiveTotalCost fullTotalCost
  have hsum : (roiCount mask : ℝ) + (bgCount mask : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast roiCount_add_bgCount mask
  rw [← hsum]
  constructor <;> intro h <;> linarith

/-- **Retrieval Amortization Theorem** (Abstract): whenever the background is nonempty and
per-voxel XOR cost `c > 0`, selective encryption becomes strictly cheaper than full encryption
for all sufficiently large retrieval counts `R ≥ R₀`. -/
theorem exists_retrieval_breakeven {ι : Type*} [Fintype ι] {mask : ι → Bool}
    (hbg : ∃ p : ι, mask p = false) (cSeg : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      selectiveTotalCost cSeg c (roiCount mask) R < fullTotalCost c (Fintype.card ι) R := by
  have hbgPos : (0 : ℝ) < (bgCount mask : ℝ) := by
    rcases hbg with ⟨p, hp⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
  have hstep : 0 < c * (bgCount mask : ℝ) := mul_pos hc hbgPos
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (cSeg / (c * (bgCount mask : ℝ)))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  rw [selectiveTotalCost_lt_fullTotalCost_iff]
  have hR_real : (R₀ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
  have hlt : cSeg / (c * (bgCount mask : ℝ)) < ((R + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have := (div_lt_iff₀ hstep).mp hlt
  linarith

/-- **Asymptotic Speedup Ratio Theorem** (Abstract, Sections 1 & 8): as the number of retrievals
`R → ∞`, the ratio `selectiveTotalCost / fullTotalCost` converges to the ROI fraction
`|ROI| / |ι|` (so the relative cost reduction converges to `|Background| / |ι|`). -/
theorem tendsto_costRatio_roiFraction {ι : Type*} [Fintype ι] [Nonempty ι] (mask : ι → Bool)
    (cSeg : ℝ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun R : ℕ ↦
        selectiveTotalCost cSeg c (roiCount mask) R / fullTotalCost c (Fintype.card ι) R)
      Filter.atTop (𝓝 ((roiCount mask : ℝ) / (Fintype.card ι : ℝ))) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden : c * (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt (mul_pos hc hcard)
  have hrew : ∀ R : ℕ,
      selectiveTotalCost cSeg c (roiCount mask) R / fullTotalCost c (Fintype.card ι) R =
        (cSeg / (c * (Fintype.card ι : ℝ))) / ((R + 1 : ℕ) : ℝ) +
          (roiCount mask : ℝ) / (Fintype.card ι : ℝ) := by
    intro R
    unfold selectiveTotalCost fullTotalCost
    have hR1 : ((R + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero R)
    field_simp
  simp_rw [hrew]
  have hzero :
      Filter.Tendsto
        (fun R : ℕ ↦ (cSeg / (c * (Fintype.card ι : ℝ))) / ((R + 1 : ℕ) : ℝ))
        Filter.atTop (𝓝 0) := by
    have hbase := tendsto_const_div_atTop_nhds_zero_nat (cSeg / (c * (Fintype.card ι : ℝ)))
    exact hbase.comp (Filter.tendsto_add_atTop_nat 1)
  simpa using hzero.add tendsto_const_nhds

end CostModel

/-! ### Cryptographic Security via `Cslib` and `CslibFrontier` -/

section CryptoSecurity

/-- ROI-only voxel index subtype `{p : ι // mask p = true}`. -/
abbrev ROIIndex {ι : Type*} (mask : ι → Bool) := {p : ι // mask p = true}

/-- Selective encryption driven by an ROI-indexed key `k : ROIIndex mask → BitVec w`. -/
def selectiveEncryptROI {ι : Type*} {w : ℕ} (mask : ι → Bool)
    (k : ROIIndex mask → BitVec w) (vol : ι → BitVec w) : ι → BitVec w :=
  fun p ↦ if h : mask p = true then k ⟨p, h⟩ ^^^ vol p else vol p

/-- `selectiveEncryptROI` agrees with `selectiveEncrypt` when `k` is the restriction of `trans`
to ROI coordinates. -/
theorem selectiveEncryptROI_eq_selectiveEncrypt {ι : Type*} {w : ℕ} (mask : ι → Bool)
    (trans vol : ι → BitVec w) :
    selectiveEncryptROI mask (fun p ↦ trans p.1) vol = selectiveEncrypt mask trans vol := by
  funext p
  unfold selectiveEncryptROI selectiveEncrypt
  by_cases hp : mask p = true <;> simp [hp]

/-- `selectiveEncryptROI` is an involution for every ROI key `k`. -/
@[simp]
theorem selectiveEncryptROI_involutive {ι : Type*} {w : ℕ} (mask : ι → Bool)
    (k : ROIIndex mask → BitVec w) (vol : ι → BitVec w) :
    selectiveEncryptROI mask k (selectiveEncryptROI mask k vol) = vol := by
  funext p
  unfold selectiveEncryptROI
  by_cases hp : mask p = true
  · simp [hp, ← BitVec.xor_assoc]
  · simp [hp]

/-- ROI-restricted selective XOR encryption as a `Cslib` information-theoretic `EncScheme`
with uniform ROI transformation matrix. -/
noncomputable def selectiveROIEncScheme.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (mask : ι → Bool) (w : ℕ) :
    EncScheme (ROIIndex mask → BitVec w) (ROIIndex mask → BitVec w) (ROIIndex mask → BitVec w) :=
  EncScheme.ofPure (PMF.uniformOfFintype (ROIIndex mask → BitVec w))
    (fun k m p ↦ k p ^^^ m p) (fun k c p ↦ k p ^^^ c p)
    (fun k m ↦ by funext p; simp [← BitVec.xor_assoc])

/-- **ROI Ciphertext Indistinguishability**: restricted to ROI voxels, selective XOR encryption
with a uniformly random ROI key is ciphertext-indistinguishable (via `CslibFrontier`). -/
theorem selectiveROIEncScheme_ciphertextIndist.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (mask : ι → Bool) (w : ℕ) :
    (selectiveROIEncScheme mask w).CiphertextIndist := by
  unfold selectiveROIEncScheme
  refine EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique _ _ _ fun m c ↦ ?_
  refine ⟨fun p ↦ c p ^^^ m p, ?_, ?_⟩
  · funext p
    simp [BitVec.xor_assoc]
  · intro k hk
    funext p
    have hp := congrFun hk p
    have h1 := congrArg (· ^^^ m p) hp
    simpa [BitVec.xor_assoc] using h1

/-- **ROI Perfect Secrecy**: restricted to ROI voxels, selective XOR encryption with a uniformly
random ROI transformation matrix is perfectly secret (`Cslib.Crypto.Protocols.PerfectSecrecy`). -/
theorem selectiveROIEncScheme_perfectlySecret.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (mask : ι → Bool) (w : ℕ) :
    (selectiveROIEncScheme mask w).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr
    (selectiveROIEncScheme_ciphertextIndist mask w)

/-- Exact cardinality of the ROI image space:
`|ROIIndex mask → BitVec w| = 2 ^ (w * roiCount mask)`. -/
theorem card_roiImage.{u} {ι : Type u} [Fintype ι] (mask : ι → Bool) (w : ℕ) :
    Nat.card (ROIIndex mask → BitVec w) = 2 ^ (w * roiCount mask) := by
  classical
  have hbv : Fintype.card (BitVec w) = 2 ^ w := by
    rw [Fintype.card_congr (BitVec.equivFin : BitVec w ≃+* Fin (2 ^ w)).toEquiv, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, hbv, ← pow_mul]
  congr 1
  unfold roiCount
  have hcard :
      Fintype.card (ROIIndex mask) = (Finset.univ.filter (fun p ↦ mask p = true)).card := by
    rw [Fintype.card_subtype]
  exact congrArg (w * ·) hcard

/-- **Shannon Key-Space Lower Bound for ROI Encryption** (`Cslib`): any perfectly secret encryption
scheme over the ROI image space `ROIIndex mask → BitVec w` with finite key space `K` must have
`|K| ≥ 2 ^ (w * roiCount mask)`. -/
theorem roi_perfectlySecret_keySpace_ge.{u} {ι K C : Type u} [Fintype ι] [Finite K]
    (mask : ι → Bool) (w : ℕ) (S : EncScheme (ROIIndex mask → BitVec w) K C)
    (hS : S.PerfectlySecret) :
    2 ^ (w * roiCount mask) ≤ Nat.card K := by
  rw [← card_roiImage mask w]
  exact EncScheme.perfectlySecret_keySpace_ge S hS

/-- Full-image selective XOR encryption as a `Cslib` `EncScheme` with uniform ROI key
`ROIIndex mask → BitVec w`. -/
noncomputable def selectiveFullEncScheme.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (mask : ι → Bool) (w : ℕ) :
    EncScheme (ι → BitVec w) (ROIIndex mask → BitVec w) (ι → BitVec w) :=
  EncScheme.ofPure (PMF.uniformOfFintype (ROIIndex mask → BitVec w))
    (selectiveEncryptROI mask) (selectiveEncryptROI mask)
    (selectiveEncryptROI_involutive mask)

/-- Counting helper: for fixed plaintext `v` and ciphertext `c`, the number of ROI keys sending
`v` to `c` is `1` if `v` and `c` agree on every background pixel and `0` otherwise. -/
private lemma card_roiKeys_eq {ι : Type*} [Fintype ι] (mask : ι → Bool) (w : ℕ)
    (v c : ι → BitVec w) :
    Nat.card {k : ROIIndex mask → BitVec w // selectiveEncryptROI mask k v = c} =
      if ∀ p : ι, mask p = false → v p = c p then 1 else 0 := by
  classical
  split_ifs with hbg
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fintype.existsUnique_iff_card_one]
    refine ⟨fun p ↦ c p.1 ^^^ v p.1, ?_, ?_⟩
    · funext p
      unfold selectiveEncryptROI
      by_cases hp : mask p = true
      · simp [hp, BitVec.xor_assoc]
      · have hf : mask p = false := by cases h : mask p <;> simp_all
        simp [hp, hbg p hf]
    · intro k hk
      funext ⟨p, hp⟩
      have h1 := congrFun hk p
      simp only [selectiveEncryptROI, hp, ↓reduceDIte] at h1
      have h2 := congrArg (· ^^^ v p) h1
      simpa [BitVec.xor_assoc] using h2
  · rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ hbg fun p hf ↦ ?_⟩
    have h1 := congrFun hk p
    simpa [selectiveEncryptROI, hf] using h1

/-- **Exact Leakage Characterization of Full-Image Selective Encryption**: under a uniform ROI key,
two full images `v₀` and `v₁` induce identical ciphertext distributions if and only if they agree
on all background voxels (`mask p = false`). Thus selective encryption leaks the background and
reveals zero information about the ROI. -/
theorem selectiveFullEncScheme_ciphertextDist_eq_iff.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (mask : ι → Bool) (w : ℕ) (v₀ v₁ : ι → BitVec w) :
    (selectiveFullEncScheme mask w).ciphertextDist v₀ =
        (selectiveFullEncScheme mask w).ciphertextDist v₁ ↔
      ∀ p : ι, mask p = false → v₀ p = v₁ p := by
  constructor
  · intro heq p hf
    have happly := DFunLike.congr_fun heq v₀
    unfold selectiveFullEncScheme at happly
    rw [EncScheme.ciphertextDist_ofPure_uniformOfFintype_apply,
      EncScheme.ciphertextDist_ofPure_uniformOfFintype_apply,
      card_roiKeys_eq, card_roiKeys_eq] at happly
    have hcard_ne : (Fintype.card (ROIIndex mask → BitVec w) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcard_top : (Fintype.card (ROIIndex mask → BitVec w) : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hnum : (1 : ENNReal) =
        (if ∀ q : ι, mask q = false → v₁ q = v₀ q then (1 : ENNReal) else 0) := by
      have hmul := congrArg (· * (Fintype.card (ROIIndex mask → BitVec w) : ENNReal)) happly
      rw [ENNReal.div_mul_cancel hcard_ne hcard_top,
        ENNReal.div_mul_cancel hcard_ne hcard_top] at hmul
      simpa using hmul
    have htrue : ∀ q : ι, mask q = false → v₁ q = v₀ q := by
      by_contra hfalse
      simp [hfalse] at hnum
    exact (htrue p hf).symm
  · intro hbg
    ext c
    unfold selectiveFullEncScheme
    rw [EncScheme.ciphertextDist_ofPure_uniformOfFintype_apply,
      EncScheme.ciphertextDist_ofPure_uniformOfFintype_apply,
      card_roiKeys_eq, card_roiKeys_eq]
    have hiff : (∀ p : ι, mask p = false → v₀ p = c p) ↔
        (∀ p : ι, mask p = false → v₁ p = c p) :=
      ⟨fun h p hf ↦ (hbg p hf).symm.trans (h p hf),
        fun h p hf ↦ (hbg p hf).trans (h p hf)⟩
    simp [hiff]

/-- **Full-Image Perfect Secrecy Characterization**: for positive bit-width `0 < w`, the full-image
selective encryption scheme is perfectly secret if and only if the ROI covers the entire image
(`∀ p, mask p = true`). -/
theorem selectiveFullEncScheme_perfectlySecret_iff.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (mask : ι → Bool) {w : ℕ} (hw : 0 < w) :
    (selectiveFullEncScheme mask w).PerfectlySecret ↔ ∀ p : ι, mask p = true := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  constructor
  · intro hci p
    by_contra hp
    have hf : mask p = false := by cases h : mask p <;> simp_all
    have hne : (0 : BitVec w) ≠ (1 : BitVec w) := by
      intro h01
      have hv := congrArg BitVec.toNat h01
      have hpow : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
      have h0 : (0 : BitVec w).toNat = 0 := BitVec.toNat_zero
      have h1 : (1 : BitVec w).toNat = 1 := by
        change (BitVec.ofNat w 1).toNat = 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow]
      omega
    have hbg := (selectiveFullEncScheme_ciphertextDist_eq_iff mask w
      (fun _ ↦ 0) (fun _ ↦ 1)).mp (hci _ _) p hf
    exact hne hbg
  · intro hall v₀ v₁
    rw [selectiveFullEncScheme_ciphertextDist_eq_iff]
    intro p hf
    rw [hall p] at hf
    exact absurd hf (by decide)

/-- Symmetric `Cslib.Crypto.Cipher` packaging of selective XOR encryption with ROI key
`ROIIndex mask → BitVec w`. -/
def selectiveCipher {ι : Type} (mask : ι → Bool) (w : ℕ) :
    Cipher (ROIIndex mask → BitVec w) (ι → BitVec w) (ι → BitVec w) :=
  Cipher.ofPure (selectiveEncryptROI mask) (selectiveEncryptROI mask)

/-- **Cipher Correctness**: `selectiveCipher mask w` satisfies `Cslib.Crypto.Cipher.Correct`. -/
theorem selectiveCipher_correct {ι : Type} (mask : ι → Bool) (w : ℕ) :
    (selectiveCipher mask w).Correct :=
  Cipher.ofPure_correct _ _ (selectiveEncryptROI_involutive mask)

/-- Admissibility predicate for pairs of images sharing identical background voxels. -/
def sameBackground {ι : Type} [Fintype ι] (mask : ι → Bool) {w : ℕ}
    (v₀ v₁ : ι → BitVec w) : Bool :=
  decide (∀ p : ι, mask p = false → v₀ p = v₁ p)

/-- **Zero One-Time Semantic-Security Advantage on Background-Agreeing Images** (`CslibFrontier`):
for any two-stage adversary `A` choosing pairs of images that agree on background voxels,
`selectiveCipher mask w` under a uniformly random ROI key achieves semantic-security advantage
identically equal to `0`. -/
theorem advantage_oneTimeExperiment_selectiveCipher {ι σ : Type} [Fintype ι] [DecidableEq ι]
    (mask : ι → Bool) (w : ℕ)
    (A : TwoStage Unit (MessagePair (ι → BitVec w)) (ι → BitVec w) Bool σ) :
    Experiment.advantage
      ((selectiveCipher mask w).oneTimeExperiment
        (Cslib.ProbComp.uniform (ROIIndex mask → BitVec w)) (sameBackground mask) A false)
      ((selectiveCipher mask w).oneTimeExperiment
        (Cslib.ProbComp.uniform (ROIIndex mask → BitVec w)) (sameBackground mask) A true) = 0 := by
  refine Cipher.advantage_oneTimeExperiment_eq_zero_of_ciphertextDist_eq _ _ _ (fun v₀ v₁ hv ↦ ?_) A
  have hbridge : ∀ m : ι → BitVec w,
      (selectiveCipher mask w).ciphertextDist
          (Cslib.ProbComp.uniform (ROIIndex mask → BitVec w)) m =
        (selectiveFullEncScheme mask w).ciphertextDist m := fun m ↦
    Cipher.ciphertextDist_eq_encScheme (selectiveCipher mask w)
      (Cslib.ProbComp.uniform (ROIIndex mask → BitVec w)) (selectiveFullEncScheme mask w)
      (Cslib.ProbComp.eval_uniform (ROIIndex mask → BitVec w)).symm
      (fun _ _ ↦ Cslib.ProbComp.eval_pure _) m
  rw [hbridge v₀, hbridge v₁, selectiveFullEncScheme_ciphertextDist_eq_iff]
  exact decide_eq_true_eq.mp hv

end CryptoSecurity

/-! ### Concrete Non-Degenerate 3D Intended-Domain Witness -/

/-- Non-degenerate 3D medical volume (`2 × 2 × 2` voxels, 8-bit intensities, MRBrainS18 labels
mixing background `0` with brain structures `1, 2, 3, 6`, classical Hénon parameters `(1.4, 0.3)`
and paper key `(0.1, 0.1)`) jointly satisfying every core property of the selective encryption
pipeline. -/
theorem end_to_end_3d_medical_volume_witness :
    let ι := Fin 2 × Fin 2 × Fin 2
    let labels : ι → MRBrainS18Label := fun p ↦
      if p.1 = 0 then 0 else
        match p.2.1.val, p.2.2.val with
        | 0, 0 => 1
        | 0, 1 => 2
        | 1, 0 => 3
        | _, _ => 6
    let mask : ι → Bool := mergeBrainROIVolume labels
    let vol : ι → BitVec 8 := fun p ↦
      BitVec.ofNat 8 (20 + 30 * p.1.val + 15 * p.2.1.val + 7 * p.2.2.val)
    let enum : ι → ℕ := fun p ↦ 4 * p.1.val + 2 * p.2.1.val + p.2.2.val
    let enc := henonSelectiveEncrypt classicalA classicalB paperKey enum
      (defaultHenonQuant 8) mask vol
    let dec := henonSelectiveDecrypt classicalA classicalB paperKey enum
      (defaultHenonQuant 8) mask enc
    roiCount mask = 4 ∧
    bgCount mask = 4 ∧
    workReductionFraction mask = 1 / 2 ∧
    (∀ n : ℕ, (henonMap classicalA classicalB)^[n] paperKey ∈ henonTrappingRegion) ∧
    dec = vol ∧
    rmse (imageToReal vol) (imageToReal dec) = 0 ∧
    psnr8Bit (imageToReal vol) (imageToReal dec) = ⊤ ∧
    ssim (1 / 100) (9 / 100) (imageToReal vol) (imageToReal dec) = 1 ∧
    uqi (imageToReal vol) (imageToReal dec) = 1 := by
  intro ι labels mask vol enum enc dec
  have hmask : mask = fun p : ι ↦ decide (p.1 ≠ 0) := by
    funext ⟨i, j, k⟩
    change mergeBrainROIVolume labels (i, j, k) = decide (i ≠ 0)
    rw [mergeBrainROIVolume_apply]
    by_cases hi : i = 0
    · simp only [labels, hi, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
      rw [← mrBrainBackground_eq_zero]
      exact mergeBrainROI_background
    · simp only [labels, hi, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      rw [mergeBrainROI_eq_true_iff, mrBrainBackground_eq_zero]
      rcases j with ⟨j, hj⟩
      rcases k with ⟨k, hk⟩
      match j, k with
      | 0, 0 => dsimp only; decide
      | 0, 1 => dsimp only; decide
      | 1, 0 => dsimp only; decide
      | 1, 1 => dsimp only; decide
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  have hroi : roiCount mask = 4 := by
    rw [hmask]
    unfold roiCount
    decide
  have hbg : bgCount mask = 4 := by
    rw [hmask]
    unfold bgCount
    decide
  have hred : workReductionFraction mask = 1 / 2 := by
    unfold workReductionFraction
    rw [hbg]
    have hcard : Fintype.card ι = 8 := by decide
    rw [hcard]
    norm_num
  have hdec : dec = vol :=
    henonSelectiveDecrypt_encrypt classicalA classicalB paperKey enum
      (defaultHenonQuant 8) mask vol
  have hmean : sampleMean (imageToReal vol) ≠ 0 := by
    have hgt : ∀ p : ι, (1 : ℝ) ≤ imageToReal vol p := by
      intro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
      unfold imageToReal vol
      have hlt : 20 + 30 * i + 15 * j + 7 * k < 256 := by omega
      have hval : (BitVec.ofNat 8 (20 + 30 * i + 15 * j + 7 * k)).toNat =
          20 + 30 * i + 15 * j + 7 * k := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [hval]
      have : 1 ≤ 20 + 30 * i + 15 * j + 7 * k := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < sampleMean (imageToReal vol) := by
      calc (0 : ℝ) < 1 := by norm_num
        _ = sampleMean (fun _ : ι ↦ (1 : ℝ)) := (sampleMean_const 1).symm
        _ ≤ sampleMean (imageToReal vol) := sampleMean_mono hgt
    exact ne_of_gt hpos
  have hvar : sampleVariance (imageToReal vol) ≠ 0 := by
    have hpos : 0 < sampleVariance (imageToReal vol) := by
      rw [sampleVariance_pos_iff]
      refine ⟨(0, 0, 0), (1, 0, 0), ?_⟩
      unfold imageToReal vol
      norm_num
    exact ne_of_gt hpos
  refine ⟨hroi, hbg, hred, paperKey_orbit_mem_trappingRegion, hdec, ?_, ?_, ?_, ?_⟩
  · rw [hdec, rmse_self]
  · rw [hdec, psnr8Bit_self]
  · rw [hdec]
    exact ssim_self (by norm_num) (by norm_num) _
  · rw [hdec]
    exact uqi_self hmean hvar

end Papers.arxiv_2403_04781
