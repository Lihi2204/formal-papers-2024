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

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Papers.arxiv_2405_09191.BitPlaneDNA
public import Papers.arxiv_2405_09191.ChaoticMaps

import Mathlib.Tactic.FinCases

/-!
# The QMedShield Encryption Scheme, Decryption Correctness, and Cryptanalysis

Formalizes Section 4 (Proposed Encryption Model: Steps 1–11 and Equation 12,
`main.tex:323-372`) and Section 5.11 (Chosen Plaintext Attack Analysis, Equation 26,
`main.tex:824-848`) from `arXiv:2405.09191`.

## Main definitions

- `QMedShieldKey`: complete per-image key schedule of Steps 2–11 (bit-plane permutation,
  selected diffusion key image, hybrid key image, and DNA encoding/decoding rule tuples).
- `QMedShieldChaoticSeed`, `deriveQMedShieldKey`: end-to-end key derivation from the continuous
  chaotic maps of Section 3.2 (Equations 1–6) via Equations (9)–(11).
- `qmedEncrypt`, `qmedDecrypt`, `qmedEncScheme`: the full QMedShield encryption and decryption
  algorithms and their canonical `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` packaging.
- `qmedLinearPart`: the key-independent-of-XOR-masks $\mathbb{F}_2$-linear pixel map induced
  by `bpPerm`, `encRules`, and `decRules`.

## Main results

- `qmedDecrypt_qmedEncrypt`, `qmedEncrypt_qmedDecrypt`, `qmedEncrypt_bijective`: exact
  lossless decryption (Equation 12, `main.tex:364`) for every key and every grayscale image.
- `qmedEncScheme_perfectlySecret_of_uniform_diffusion`: under an idealized uniform diffusion
  key distribution, QMedShield achieves `Cslib` information-theoretic `PerfectlySecret`.
- `qmedEncrypt_xor_affine`: for every fixed key `K`, `qmedEncrypt K` is pixelwise
  $\mathbb{F}_2$-affine: `CMed₁(p) ⊕ CMed₂(p) = qmedLinearPart K (Med₁(p) ⊕ Med₂(p))`.
- `qmedEncrypt_satisfies_eq26_of_id` and `qmedEncrypt_breaks_eq26_of_ne_id`: characterizes
  Equation (26) (`main.tex:828`), showing it holds identically when `bpPerm = 1` and
  `encRules = decRules` and fails whenever `qmedLinearPart K ≠ id`.
- `qmedEncrypt_chosen_plaintext_recovery`: even when Equation (26) fails, querying just 9
  chosen plaintexts (the all-zero image and 8 single-bit basis images) recovers
  `qmedEncrypt K med` identically for every plaintext `med` without knowing `K`.
- `nonvacuity_qmedShield_roundtrip`: unconditional non-degenerate witness on a `2 × 2` image
  with chaotic key derivation, nontrivial bit-plane permutation, and distinct DNA rules.
-/

public section

namespace Papers.arxiv_2405_09191

open Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability

/-! ### Section 4: Key Schedule and Chaotic Key Derivation -/

/-- The expanded QMedShield secret key schedule for images over pixel coordinates `ι`
(Section 4.1, Steps 2–11, `main.tex:336-359`). -/
@[ext]
structure QMedShieldKey (ι : Type*) where
  /-- Bit-plane scrambling permutation `bp_k` derived in Step 2 (`main.tex:340, 352`). -/
  bpPerm : Equiv.Perm (Fin 8)
  /-- Selected diffusion key image `K_S ∈ {K_X, K_Y, K_Z}` from Steps 3–4 (`main.tex:341-352`). -/
  diffusionKey : GrayscaleImage ι
  /-- Four DNA encoding rules `k₆..k₉` for the diffused image `C_i` (Step 7, `main.tex:355`). -/
  encRules : Fin 4 → Fin 8
  /-- Hybrid logistic-sine key image `K_H` from Step 8 (`main.tex:356`). -/
  hybridKey : GrayscaleImage ι
  /-- Four DNA encoding rules `k₁₁..k₁₄` for `K_H` (Step 9, `main.tex:357`). -/
  keyEncRules : Fin 4 → Fin 8
  /-- Four DNA decoding rules `k₁₅..k₁₈` producing `CMed_i` (Step 11, `main.tex:359`). -/
  decRules : Fin 4 → Fin 8

/-- Continuous chaotic initial conditions and discrete control parameters for QMedShield
key generation (Sections 3.2, 4.1, and 5.2, `main.tex:336-359, 470`). -/
@[ext]
structure QMedShieldChaoticSeed (ι : Type*) where
  /-- Pixel coordinate enumeration mapping each pixel to an iteration step `n`. -/
  pixelIndex : ι → ℕ
  /-- Bit-plane permutation `bp_k` derived from the Hénon sequence (`main.tex:340`). -/
  bpPerm : Equiv.Perm (Fin 8)
  /-- Key-selection index `ks_k ∈ {0, 1, 2}` choosing among `K_X, K_Y, K_Z` (`main.tex:352`). -/
  keySelect : Fin 3
  /-- Control parameter `η` of the 3D quantum logistic map (Equations 4–6, `main.tex:203`). -/
  qlogEta : ℝ
  /-- Dissipation parameter `γ` of the 3D quantum logistic map (Equations 4–6, `main.tex:203`). -/
  qlogGamma : ℝ
  /-- Initial state `(x₀, y₀, z₀) = (k₃, k₄, k₅)` for the 3D quantum logistic map (Step 3). -/
  qlogInit : ℂ × ℂ × ℂ
  /-- Control parameter `r` of the hybrid logistic-sine map (Equation 3, `main.tex:180`). -/
  hybridR : ℝ
  /-- Initial condition `x₀ = k₁₀` of the hybrid logistic-sine map (Step 8, `main.tex:356`). -/
  hybridInit : ℝ
  /-- Large prime multiplier `ε₁` in Equations (9)–(11) (`main.tex:341-351`). -/
  eps1 : ℕ
  /-- Large prime offset `ε₂` in Equations (9)–(11) (`main.tex:341-351`). -/
  eps2 : ℕ
  /-- DNA encoding rules `k₆..k₉` (Step 7). -/
  encRules : Fin 4 → Fin 8
  /-- DNA encoding rules `k₁₁..k₁₄` (Step 9). -/
  keyEncRules : Fin 4 → Fin 8
  /-- DNA decoding rules `k₁₅..k₁₈` (Step 11). -/
  decRules : Fin 4 → Fin 8

/-- Derives an expanded `QMedShieldKey` from a `QMedShieldChaoticSeed` using the 3D quantum
logistic map (Equations 4–6), the hybrid logistic-sine map (Equation 3), and the byte
extraction formula (Equations 9–11, `main.tex:341-357`). -/
noncomputable def deriveQMedShieldKey {ι : Type*}
    (seed : QMedShieldChaoticSeed ι) : QMedShieldKey ι where
  bpPerm := seed.bpPerm
  diffusionKey p :=
    let st := quantumLogisticOrbit seed.qlogEta seed.qlogGamma seed.qlogInit (seed.pixelIndex p)
    let coord : ℝ := match seed.keySelect.val with
      | 0 => st.1.re
      | 1 => st.2.1.re
      | _ => st.2.2.re
    diffusionByte seed.eps1 seed.eps2 coord
  encRules := seed.encRules
  hybridKey p :=
    let w := hybridLogisticSineOrbit seed.hybridR seed.hybridInit (seed.pixelIndex p)
    diffusionByte seed.eps1 seed.eps2 w
  keyEncRules := seed.keyEncRules
  decRules := seed.decRules

/-! ### Section 4.1: QMedShield Encryption and Decryption (Steps 1–11 and Equation 12) -/

/-- QMedShield encryption algorithm (Section 4.1, Steps 1–11, `main.tex:339-359`):
bit-plane scrambling (`Step 4`), CNOT/XOR diffusion with `K_S` (`Steps 5–6`), and
4-plane DNA encode–XOR–decode confusion with `K_H` (`Steps 7–11`). -/
def qmedEncrypt {ι : Type*} (K : QMedShieldKey ι)
    (med : GrayscaleImage ι) : GrayscaleImage ι :=
  let si := scrambleBitPlanes K.bpPerm med
  let diffused : GrayscaleImage ι := fun p ↦ si p ^^^ K.diffusionKey p
  fun p ↦ dnaConfusePixel K.encRules K.keyEncRules K.decRules (K.hybridKey p) (diffused p)

/-- QMedShield decryption algorithm reversing Steps 11 down to 4 (Equation 12,
`main.tex:362-365`). -/
def qmedDecrypt {ι : Type*} (K : QMedShieldKey ι)
    (cmed : GrayscaleImage ι) : GrayscaleImage ι :=
  let diffused : GrayscaleImage ι :=
    fun p ↦ dnaUnconfusePixel K.encRules K.keyEncRules K.decRules (K.hybridKey p) (cmed p)
  let si : GrayscaleImage ι := fun p ↦ diffused p ^^^ K.diffusionKey p
  scrambleBitPlanes K.bpPerm⁻¹ si

/-- Equation (12) (`main.tex:364`): exact lossless decryption of every QMedShield ciphertext
(`Decryption(Encryption(Med, K), K) = Med`). -/
@[simp]
theorem qmedDecrypt_qmedEncrypt {ι : Type*} (K : QMedShieldKey ι) (med : GrayscaleImage ι) :
    qmedDecrypt K (qmedEncrypt K med) = med := by
  funext p
  simp only [qmedDecrypt, qmedEncrypt, scrambleBitPlanes_apply,
    dnaUnconfusePixel_dnaConfusePixel, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
    scramblePixel_inv_left]

/-- Exact right-inverse property: re-encrypting a decrypted image recovers the ciphertext. -/
@[simp]
theorem qmedEncrypt_qmedDecrypt {ι : Type*} (K : QMedShieldKey ι) (cmed : GrayscaleImage ι) :
    qmedEncrypt K (qmedDecrypt K cmed) = cmed := by
  funext p
  simp only [qmedEncrypt, qmedDecrypt, scrambleBitPlanes_apply, scramblePixel_inv_right,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, dnaConfusePixel_dnaUnconfusePixel]

/-- For every secret key `K`, `qmedEncrypt K` is a bijection on `GrayscaleImage ι`. -/
theorem qmedEncrypt_bijective {ι : Type*} (K : QMedShieldKey ι) :
    Function.Bijective (qmedEncrypt K) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨qmedDecrypt K, qmedDecrypt_qmedEncrypt K, qmedEncrypt_qmedDecrypt K⟩

/-- Packaged bijection `GrayscaleImage ι ≃ GrayscaleImage ι` for fixed key `K`. -/
def qmedEncryptEquiv {ι : Type*} (K : QMedShieldKey ι) :
    GrayscaleImage ι ≃ GrayscaleImage ι where
  toFun := qmedEncrypt K
  invFun := qmedDecrypt K
  left_inv := qmedDecrypt_qmedEncrypt K
  right_inv := qmedEncrypt_qmedDecrypt K

/-- Forward map of `qmedEncryptEquiv`. -/
@[simp]
theorem qmedEncryptEquiv_apply {ι : Type*} (K : QMedShieldKey ι) (med : GrayscaleImage ι) :
    qmedEncryptEquiv K med = qmedEncrypt K med := by
  unfold qmedEncryptEquiv
  rfl

/-- Inverse map of `qmedEncryptEquiv`. -/
@[simp]
theorem qmedEncryptEquiv_symm_apply {ι : Type*} (K : QMedShieldKey ι) (cmed : GrayscaleImage ι) :
    (qmedEncryptEquiv K).symm cmed = qmedDecrypt K cmed := by
  unfold qmedEncryptEquiv
  rfl

/-! ### Canonical `Cslib` Encryption Scheme Packaging and Ideal-Key Perfect Secrecy -/

/-- Packages QMedShield with an arbitrary key-generation distribution `gen : PMF (QMedShieldKey ι)`
as a canonical `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`. -/
noncomputable def qmedEncScheme {ι : Type*} (gen : PMF (QMedShieldKey ι)) :
    EncScheme (GrayscaleImage ι) (QMedShieldKey ι) (GrayscaleImage ι) :=
  EncScheme.ofPure gen qmedEncrypt qmedDecrypt qmedDecrypt_qmedEncrypt

/-- Key-generation distribution with fixed auxiliary components `(bpPerm, encRules, hybridKey,
keyEncRules, decRules)` and an idealized uniformly random diffusion key `K_S`. -/
noncomputable def uniformDiffusionKeyGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bpPerm : Equiv.Perm (Fin 8)) (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (hybridKey : GrayscaleImage ι) : PMF (QMedShieldKey ι) :=
  (PMF.uniformOfFintype (GrayscaleImage ι)).map fun diffKey ↦
    { bpPerm := bpPerm
      diffusionKey := diffKey
      encRules := encRules
      hybridKey := hybridKey
      keyEncRules := keyEncRules
      decRules := decRules }

private theorem qmedEncrypt_diffusionKey_bijective {ι : Type*}
    (bpPerm : Equiv.Perm (Fin 8)) (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (hybridKey med : GrayscaleImage ι) :
    Function.Bijective (fun diffKey : GrayscaleImage ι ↦
      qmedEncrypt ⟨bpPerm, diffKey, encRules, hybridKey, keyEncRules, decRules⟩ med) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun cmed p ↦
    dnaUnconfusePixel encRules keyEncRules decRules (hybridKey p) (cmed p) ^^^
      scramblePixel bpPerm (med p), ?_, ?_⟩
  · intro diffKey
    funext p
    simp only [qmedEncrypt, scrambleBitPlanes_apply, dnaUnconfusePixel_dnaConfusePixel]
    rw [BitVec.xor_comm (scramblePixel bpPerm (med p)) (diffKey p), BitVec.xor_assoc,
      BitVec.xor_self, BitVec.xor_zero]
  · intro cmed
    funext p
    simp only [qmedEncrypt, scrambleBitPlanes_apply]
    rw [BitVec.xor_comm (dnaUnconfusePixel encRules keyEncRules decRules (hybridKey p) (cmed p)),
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, dnaConfusePixel_dnaUnconfusePixel]

/-- Under an idealized uniformly random diffusion key `K_S`, the ciphertext distribution of
QMedShield is uniform over `GrayscaleImage ι` for every plaintext `med`. -/
theorem qmedEncScheme_ciphertextDist_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bpPerm : Equiv.Perm (Fin 8)) (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (hybridKey med : GrayscaleImage ι) :
    (qmedEncScheme (uniformDiffusionKeyGen bpPerm encRules keyEncRules decRules
      hybridKey)).ciphertextDist med = PMF.uniformOfFintype (GrayscaleImage ι) := by
  let f : GrayscaleImage ι → GrayscaleImage ι := fun diffKey ↦
    qmedEncrypt ⟨bpPerm, diffKey, encRules, hybridKey, keyEncRules, decRules⟩ med
  have hbij : Function.Bijective f :=
    qmedEncrypt_diffusionKey_bijective bpPerm encRules keyEncRules decRules hybridKey med
  have hdist :
      (qmedEncScheme (uniformDiffusionKeyGen bpPerm encRules keyEncRules decRules
        hybridKey)).ciphertextDist med =
      (PMF.uniformOfFintype (GrayscaleImage ι)).map f := by
    change ((PMF.uniformOfFintype (GrayscaleImage ι)).map _).bind
      (PMF.pure ∘ fun k ↦ qmedEncrypt k med) = _
    rw [PMF.bind_pure_comp, PMF.map_comp]
    rfl
  rw [hdist]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective f hbij)

/-- Under an idealized uniformly random diffusion key `K_S`, QMedShield satisfies Shannon's
information-theoretic perfect secrecy (`Cslib.Crypto.Protocols.PerfectSecrecy`). -/
theorem qmedEncScheme_perfectlySecret_of_uniform_diffusion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bpPerm : Equiv.Perm (Fin 8)) (encRules keyEncRules decRules : Fin 4 → Fin 8)
    (hybridKey : GrayscaleImage ι) :
    (qmedEncScheme (uniformDiffusionKeyGen bpPerm encRules keyEncRules decRules
      hybridKey)).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro m₁ m₂
  rw [qmedEncScheme_ciphertextDist_uniform, qmedEncScheme_ciphertextDist_uniform]

/-! ### Section 5.11: Exact $\mathbb{F}_2$-Affinity, Equation (26), and Chosen-Plaintext Recovery -/

/-- The invertible pixel-level $\mathbb{F}_2$-linear transformation induced by a QMedShield key:
depends ONLY on `K.bpPerm`, `K.encRules`, and `K.decRules` (independent of `K.diffusionKey`,
`K.hybridKey`, `K.keyEncRules`, and pixel coordinates). -/
def qmedLinearPart {ι : Type*} (K : QMedShieldKey ι) (z : BitVec 8) : BitVec 8 :=
  dnaConfusePixelLinear K.encRules K.decRules (scramblePixel K.bpPerm z)

/-- `qmedLinearPart K` is $\mathbb{F}_2$-linear with respect to bitwise XOR. -/
theorem qmedLinearPart_xor {ι : Type*} (K : QMedShieldKey ι) (x y : BitVec 8) :
    qmedLinearPart K (x ^^^ y) = qmedLinearPart K x ^^^ qmedLinearPart K y := by
  simp only [qmedLinearPart, scramblePixel_xor, dnaConfusePixelLinear_xor]

/-- `qmedLinearPart K` preserves `0#8`. -/
@[simp]
theorem qmedLinearPart_zero {ι : Type*} (K : QMedShieldKey ι) :
    qmedLinearPart K 0#8 = 0#8 := by
  have h := qmedLinearPart_xor K 0#8 0#8
  rw [BitVec.xor_self, BitVec.xor_self] at h
  exact h

/-- `qmedLinearPart K` is bijective on `BitVec 8`. -/
theorem qmedLinearPart_bijective {ι : Type*} (K : QMedShieldKey ι) :
    Function.Bijective (qmedLinearPart K) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ scramblePixel K.bpPerm⁻¹ (dnaConfusePixelLinear K.decRules K.encRules y), ?_, ?_⟩
  · intro x
    simp only [qmedLinearPart, dnaConfusePixelLinear_inv_left, scramblePixel_inv_left]
  · intro y
    simp only [qmedLinearPart, scramblePixel_inv_right, dnaConfusePixelLinear_inv_left]

/-- Pixelwise $\mathbb{F}_2$-affinity of QMedShield (analyzing Equation 26, `main.tex:828`):
for any key `K` and any two plaintext images `med₁, med₂`, the ciphertext XOR difference
equals `qmedLinearPart K` applied to the plaintext XOR difference. -/
theorem qmedEncrypt_xor_affine {ι : Type*} (K : QMedShieldKey ι)
    (med₁ med₂ : GrayscaleImage ι) (p : ι) :
    qmedEncrypt K med₁ p ^^^ qmedEncrypt K med₂ p =
      qmedLinearPart K (med₁ p ^^^ med₂ p) := by
  simp only [qmedEncrypt, scrambleBitPlanes_apply, dnaConfusePixel_xor_diff, qmedLinearPart]
  have hcancel : (scramblePixel K.bpPerm (med₁ p) ^^^ K.diffusionKey p) ^^^
      (scramblePixel K.bpPerm (med₂ p) ^^^ K.diffusionKey p) =
      scramblePixel K.bpPerm (med₁ p ^^^ med₂ p) := by
    rw [BitVec.xor_assoc (scramblePixel K.bpPerm (med₁ p)) (K.diffusionKey p),
      BitVec.xor_comm (K.diffusionKey p), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      ← scramblePixel_xor]
  rw [hcancel]

/-- Exact condition under which Equation (26) (`main.tex:828`) holds identically:
whenever `K.bpPerm = 1` and `K.encRules = K.decRules`,
`CMed₁(p) ⊕ CMed₂(p) = Med₁(p) ⊕ Med₂(p)` for all plaintexts. -/
theorem qmedEncrypt_satisfies_eq26_of_id {ι : Type*} (K : QMedShieldKey ι)
    (hbp : K.bpPerm = 1) (hrules : K.encRules = K.decRules)
    (med₁ med₂ : GrayscaleImage ι) (p : ι) :
    qmedEncrypt K med₁ p ^^^ qmedEncrypt K med₂ p = med₁ p ^^^ med₂ p := by
  rw [qmedEncrypt_xor_affine, qmedLinearPart, hbp, hrules, scramblePixel_one,
    dnaConfusePixelLinear_same_rules]

/-- Conversely, whenever `qmedLinearPart K ≠ id` (e.g. nontrivial `K.bpPerm` with
`K.encRules = K.decRules`), there exist plaintext images violating Equation (26)
(explaining Figure 16, `main.tex:847`). -/
theorem qmedEncrypt_breaks_eq26_of_ne_id {ι : Type*} [Nonempty ι] (K : QMedShieldKey ι)
    (hne : ∃ z : BitVec 8, qmedLinearPart K z ≠ z) :
    ∃ (med₁ med₂ : GrayscaleImage ι) (p : ι),
      qmedEncrypt K med₁ p ^^^ qmedEncrypt K med₂ p ≠ med₁ p ^^^ med₂ p := by
  rcases hne with ⟨z, hz⟩
  obtain ⟨p⟩ := ‹Nonempty ι›
  refine ⟨fun _ ↦ z, fun _ ↦ 0#8, p, ?_⟩
  rw [qmedEncrypt_xor_affine, BitVec.xor_zero]
  exact hz

/-- Single-bit basis pixel `2^b` (`1#8 <<< b.val`). -/
def basisPixel (b : Fin 8) : BitVec 8 :=
  1#8 <<< b.val

/-- Constant single-bit basis image where every pixel equals `basisPixel b`. -/
def basisImage (ι : Type*) (b : Fin 8) : GrayscaleImage ι :=
  fun _ ↦ basisPixel b

private theorem xorFold_rec (f : Fin 8 → BitVec 8) :
    ∀ k : ℕ, k ≤ 8 → ∀ (i : ℕ) (hi : i < 8),
      (((List.finRange 8).take k).foldl (fun acc b ↦ acc ^^^ f b) 0#8)[i] =
        ((List.finRange 8).take k).foldl (fun acc b ↦ xor acc (f b)[i]) false := by
  intro k hk i hi
  induction k with
  | zero => simp
  | succ k ih =>
    have hlen : (List.finRange 8).length = 8 := List.length_finRange
    rw [List.take_succ_eq_append_getElem (by omega)]
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, BitVec.getElem_xor, ih (by omega)]

private theorem bitVec8_eq_xor_basis (x : BitVec 8) :
    x = (List.finRange 8).foldl
      (fun acc b ↦ acc ^^^ (if x[b.val] then basisPixel b else 0#8)) 0#8 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have htake : List.finRange 8 = (List.finRange 8).take 8 := by
    rw [List.take_of_length_le (by simp)]
  rw [htake, xorFold_rec _ 8 (le_refl 8) i hi, ← htake]
  have hstep : ∀ (l : List (Fin 8)) (acc : Bool),
      l.foldl (fun a b ↦ xor a (if x[b.val] then basisPixel b else 0#8)[i]) acc =
        l.foldl (fun a b ↦ xor a (if b.val = i then x[i] else false)) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      have hbit : (if x[hd.val] then basisPixel hd else 0#8)[i] =
          if hd.val = i then x[i] else false := by
        by_cases hbi : hd.val = i
        · subst hbi
          cases hx : x[hd.val]
          · simp
          · simp [basisPixel]
        · cases hx : x[hd.val]
          · simp [hbi]
          · simp only [↓reduceIte, hbi, basisPixel, BitVec.getElem_shiftLeft]
            by_cases hlt : i < hd.val
            · simp [hlt]
            · have hsub : i - hd.val ≠ 0 := by omega
              have hne : (1#8)[i - hd.val]'(by omega) = false := by
                have hgt : 0 < i - hd.val := by omega
                have hpos : i - hd.val = (i - hd.val - 1) + 1 := by omega
                simp [BitVec.getElem_one, hsub]
              simp [hlt, hne]
      rw [hbit, ih]
  rw [hstep]
  have hfold_bool : ∀ (k : ℕ) (hk : k ≤ 8),
      ((List.finRange 8).take k).foldl
        (fun a b ↦ xor a (if b.val = i then x[i] else false)) false =
        if i < k then x[i] else false := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hget : ((List.finRange 8)[k]'(by simp; omega)).val = k := by simp
      rw [hget]
      by_cases hki : k = i
      · subst hki
        simp
      · have hiff : (i < k + 1) ↔ (i < k) := by omega
        simp [hki, hiff]
  rw [htake, hfold_bool 8 (le_refl 8), ite_eq_left hi]

private theorem map_xor_foldl {f : BitVec 8 → BitVec 8}
    (hxor : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (g : Fin 8 → BitVec 8) (l : List (Fin 8)) (acc : BitVec 8) :
    f (l.foldl (fun a b ↦ a ^^^ g b) acc) = l.foldl (fun a b ↦ a ^^^ f (g b)) (f acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, hxor]

/-- Formal cryptanalysis of Section 5.11 (`main.tex:824-848`): even when Equation (26) fails,
because `qmedEncrypt K` is pixelwise $\mathbb{F}_2$-affine, knowing the ciphertexts of just
9 chosen plaintexts — `cZero := qmedEncrypt K (fun _ ↦ 0#8)` and the 8 basis ciphertexts
`cBasis b := qmedEncrypt K (basisImage ι b)` — completely recovers `qmedEncrypt K med` for
EVERY plaintext image `med` without knowing the secret key `K`. -/
theorem qmedEncrypt_chosen_plaintext_recovery {ι : Type*} (K : QMedShieldKey ι)
    (med : GrayscaleImage ι) (p : ι) :
    let cZero := qmedEncrypt K (fun _ ↦ 0#8)
    let cBasis := fun b : Fin 8 ↦ qmedEncrypt K (basisImage ι b)
    qmedEncrypt K med p =
      cZero p ^^^
        (List.finRange 8).foldl
          (fun acc b ↦ acc ^^^ if (med p)[b.val] then cBasis b p ^^^ cZero p else 0#8) 0#8 := by
  dsimp only
  have hdiff := qmedEncrypt_xor_affine K med (fun _ ↦ 0#8) p
  rw [BitVec.xor_zero] at hdiff
  have hbasis : ∀ b : Fin 8,
      qmedEncrypt K (basisImage ι b) p ^^^ qmedEncrypt K (fun _ ↦ 0#8) p =
        qmedLinearPart K (basisPixel b) := fun b ↦ by
    simpa [basisImage, BitVec.xor_zero] using
      qmedEncrypt_xor_affine K (basisImage ι b) (fun _ ↦ 0#8) p
  have hdecomp : qmedLinearPart K (med p) =
      (List.finRange 8).foldl
        (fun acc b ↦ acc ^^^ if (med p)[b.val] then
          qmedEncrypt K (basisImage ι b) p ^^^ qmedEncrypt K (fun _ ↦ 0#8) p else 0#8) 0#8 := by
    conv_lhs => rw [bitVec8_eq_xor_basis (med p)]
    rw [map_xor_foldl (qmedLinearPart_xor K), qmedLinearPart_zero]
    congr 1
    funext acc b
    split_ifs
    · rw [hbasis b]
    · rw [qmedLinearPart_zero]
  rw [← hdecomp, ← hdiff, BitVec.xor_comm (qmedEncrypt K (fun _ ↦ 0#8) p),
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ### Unconditional Non-Degenerate Joint Witness -/

/-- Non-degenerate witness on a `2 × 2` grayscale image using chaotic key derivation
(`deriveQMedShieldKey`), a nontrivial bit-plane swap `Equiv.swap 0 7`, and distinct DNA
encoding/decoding rules: confirms exact decryption (Equation 12), nontrivial encryption,
and concrete failure of Equation (26) (Figure 16). -/
theorem nonvacuity_qmedShield_roundtrip :
    ∃ (K : QMedShieldKey (Fin 2 × Fin 2)) (med₁ med₂ : GrayscaleImage (Fin 2 × Fin 2)),
      qmedDecrypt K (qmedEncrypt K med₁) = med₁ ∧
      qmedEncrypt K med₁ ≠ med₁ ∧
      ∃ p, qmedEncrypt K med₁ p ^^^ qmedEncrypt K med₂ p ≠ med₁ p ^^^ med₂ p := by
  let seed : QMedShieldChaoticSeed (Fin 2 × Fin 2) :=
    { pixelIndex := fun p ↦ 2 * p.1.val + p.2.val
      bpPerm := Equiv.swap 0 7
      keySelect := 0
      qlogEta := 4
      qlogGamma := 6
      qlogInit := ((1 / 2 : ℝ), (1 / 20 : ℝ), (1 / 50 : ℝ))
      hybridR := 1
      hybridInit := 1 / 2
      eps1 := 1009
      eps2 := 1013
      encRules := fun _ ↦ 0
      keyEncRules := fun _ ↦ 1
      decRules := fun _ ↦ 0 }
  let K := deriveQMedShieldKey seed
  have hlin : qmedLinearPart K 1#8 ≠ 1#8 := by
    intro h
    have hbit := congrArg (fun v : BitVec 8 ↦ v[0]) h
    have hKbp : K.bpPerm = Equiv.swap 0 7 := rfl
    have hKenc : K.encRules = fun _ ↦ 0 := rfl
    have hKdec : K.decRules = fun _ ↦ 0 := rfl
    have hget := scramblePixel_getElem (Equiv.swap 0 7) 1#8 0
    dsimp only [Fin.val_zero] at hget
    rw [qmedLinearPart, hKbp, hKenc, hKdec, dnaConfusePixelLinear_same_rules, hget] at hbit
    simp only [Equiv.swap_apply_left] at hbit
    exact absurd hbit (by decide)
  let med₀ : GrayscaleImage (Fin 2 × Fin 2) := fun _ ↦ 0#8
  let med₁ : GrayscaleImage (Fin 2 × Fin 2) := fun _ ↦ 1#8
  by_cases henc : qmedEncrypt K med₁ = med₁
  · refine ⟨K, med₀, med₁, qmedDecrypt_qmedEncrypt K med₀, ?_, (0, 0), ?_⟩
    · intro h0
      have hd := qmedEncrypt_xor_affine K med₁ med₀ (0, 0)
      rw [henc, h0] at hd
      simp only [med₁, med₀, BitVec.xor_zero] at hd
      exact hlin hd.symm
    · rw [qmedEncrypt_xor_affine]
      simpa [med₀, med₁, BitVec.zero_xor] using hlin
  · refine ⟨K, med₁, med₀, qmedDecrypt_qmedEncrypt K med₁, henc, (0, 0), ?_⟩
    rw [qmedEncrypt_xor_affine]
    simpa [med₁, med₀, BitVec.xor_zero] using hlin

end Papers.arxiv_2405_09191
