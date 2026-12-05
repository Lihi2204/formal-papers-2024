module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie J. Pont, Joseph J. Kearney, Jack
   Moyler, Carlos A. Perez-Delgado, "Downtime Required for Bitcoin Quantum-Safety",
   arXiv:2410.16965, https://arxiv.org/abs/2410.16965. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16965.BlockWeight
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bandwidth Throttling Comparison, Latency Slowdown, and Post-Quantum Signature Sizes

Formalizes Section 5 (`\label{sec:disc}`, Footnote 2, `main.tex:215-263`, and Table 4
`\label{table:signatures}`) alongside Section 1 (`main.tex:61`) and Section 3 (`main.tex:115`)
of Pont, Kearney, Moyler, and Perez-Delgado, *"Downtime Required for Bitcoin Quantum-Safety"*
(`arXiv:2410.16965`).

## Main definitions

* `regularTimeMultiplier` and `regularTimeFractionalIncrease`: regular-transaction processing
  time multiplier `1 / (1 - β)` and fractional latency increase `β / (1 - β)` when bandwidth
  fraction `β ∈ (0, 1)` is dedicated to upgrade transactions.
* `SignatureSizeSpec`: byte/bit size specification of a digital signature scheme with
  `sigBits = 8 * sigBytes`, instantiated for ECDSA-256 (`512` bits), FALCON (`5,328` bits),
  CRYSTALS-Dilithium (`19,360` bits), and SPHINCS+ (`62,848` bits) from Table 4.
* `postUpgradeSingleTx`: single-input single-output SegWit transaction obtained by replacing
  the `64`-byte ECDSA signature in `singleInOutTx` with a post-quantum signature of arbitrary
  byte size.

## Main results

* `interleaved_ge_fractional_capacity`: in the paper's fixed-overhead block-weight model,
  dedicating 1 full block out of every `k` blocks yields at least as many upgraded UTXOs per
  `k` blocks as devoting a `1/k` fraction of every block (Footnote 2, `main.tex:224`), with
  strict-advantage witnesses at `25%` bandwidth (`k = 4`).
* `regularTimeMultiplier_half`: at `50%` upgrade bandwidth, regular transaction time doubles
  (Section 1, `main.tex:61`; Section 3, `main.tex:115`).
* `regularTimeFractionalIncrease_inv`, `inv_k_lt_exact_fractional_increase`, and
  `throttling_half_counterexample_to_exact_inv_k`: formalizes Formalization Note 2 on Section 5
  (`main.tex:228`), showing that allocating a `1/k` bandwidth fraction (`k > 1`) yields an exact
  fractional latency increase of `1 / (k - 1)` — strictly greater than `1 / k` for every `k > 1`
  (e.g., at `k = 2`, `+100%` doubling rather than `+50%`).
* `falcon_is_smallest_nist_pqc`, `falcon_gt_ten_times_ecdsa`, `dilithium_ratio_to_ecdsa`,
  `sphincsPlus_ratio_to_ecdsa`, and `postUpgrade_singleTx_capacities`: exact verification of
  Table 4 (`main.tex:237-260`) and post-upgrade SegWit block-capacity reductions.
-/

public section

namespace Papers.arxiv_2410_16965

/-! ### Interleaved Blocks vs. Fractional-Block Throttling (Footnote 2, `main.tex:224`) -/

/-- **Footnote 2 model comparison (`main.tex:224`)**: in a fixed-overhead block-weight model
(block capacity `B`, fixed per-block output/metadata overhead `C₀`, per-input marginal weight
`w ≥ 1`), dedicating 1 full block out of every `k ≥ 1` blocks upgrades at least as many UTXOs
per `k` blocks as taking a `1/k` weight slice of every block. -/
theorem interleaved_ge_fractional_capacity (B C₀ w k : ℕ) (hk : 1 ≤ k) (hw : 1 ≤ w) :
    k * ((B / k - C₀) / w) ≤ (B - C₀) / w := by
  by_cases hlt : B / k < C₀
  · have hzero : B / k - C₀ = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    rw [hzero, Nat.zero_div, Nat.mul_zero]
    exact Nat.zero_le _
  · push Not at hlt
    have hkB : k * (B / k) ≤ B := Nat.mul_div_le B k
    have hmul : k * ((B / k - C₀) / w) * w ≤ B - C₀ := by
      have h1 : w * ((B / k - C₀) / w) ≤ B / k - C₀ := Nat.mul_div_le (B / k - C₀) w
      have h2 : k * (w * ((B / k - C₀) / w)) ≤ k * (B / k - C₀) := Nat.mul_le_mul_left k h1
      have h3 : k * (B / k - C₀) = k * (B / k) - k * C₀ := Nat.mul_sub_left_distrib k (B / k) C₀
      have h4 : C₀ ≤ k * C₀ := Nat.le_mul_of_pos_left C₀ hk
      have h5 : k * (B / k) - k * C₀ ≤ B - C₀ := by omega
      have hcomm : k * ((B / k - C₀) / w) * w = k * (w * ((B / k - C₀) / w)) := by
        rw [Nat.mul_assoc, Nat.mul_comm ((B / k - C₀) / w) w]
      rw [hcomm]
      exact h2.trans (h3 ▸ h5)
    exact (Nat.le_div_iff_mul_le hw).mpr hmul

/-- Concrete strict advantage of interleaved full blocks over per-block `25%` (`k = 4`) slices
for ECDSA (`17,016 < 17,020` UTXOs per 4 blocks). -/
theorem interleaved_strictly_beats_fractional_ecdsa_25pct :
    4 * ((maxBlockWU / 4 - outputWU) / ecdsaInputWU) = 17_016 ∧
      (maxBlockWU - outputWU) / ecdsaInputWU = ecdsaMaxPerBlock ∧
      4 * ((maxBlockWU / 4 - outputWU) / ecdsaInputWU) <
        (maxBlockWU - outputWU) / ecdsaInputWU := by
  decide

/-- Concrete strict advantage of interleaved full blocks over per-block `25%` (`k = 4`) slices
for Taproot Schnorr with `34`-WU metadata and `67`-WU aggregated witness (`23,800 < 23,807` UTXOs
per 4 blocks). -/
theorem interleaved_strictly_beats_fractional_schnorr_25pct :
    let overhead := singleTxMetadataWU + outputWU + witnessWU
    4 * ((maxBlockWU / 4 - overhead) / schnorrInputWU) = 23_800 ∧
      (maxBlockWU - overhead) / schnorrInputWU = schnorrMaxPerBlockWithMeta ∧
      4 * ((maxBlockWU / 4 - overhead) / schnorrInputWU) <
        (maxBlockWU - overhead) / schnorrInputWU := by
  decide

/-! ### Regular-Transaction Throttling Slowdown (Section 1, Section 3, Section 5 `main.tex:228`) -/

/-- Processing-time multiplier `1 / (1 - β)` for regular transactions when a fraction `β < 1` of
block bandwidth is diverted to UTXO upgrades. -/
def regularTimeMultiplier (β : ℚ) : ℚ :=
  1 / (1 - β)

/-- Fractional increase `β / (1 - β)` in regular-transaction processing time when a fraction
`β < 1` of block bandwidth is diverted to UTXO upgrades. -/
def regularTimeFractionalIncrease (β : ℚ) : ℚ :=
  β / (1 - β)

theorem regularTimeMultiplier_eq (β : ℚ) : regularTimeMultiplier β = 1 / (1 - β) := by
  simp [regularTimeMultiplier]

theorem regularTimeFractionalIncrease_eq (β : ℚ) :
    regularTimeFractionalIncrease β = β / (1 - β) := by
  simp [regularTimeFractionalIncrease]

/-- Decomposition `1 / (1 - β) = 1 + β / (1 - β)` for all `β < 1`. -/
theorem regularTimeMultiplier_eq_one_add {β : ℚ} (hβ : β < 1) :
    regularTimeMultiplier β = 1 + regularTimeFractionalIncrease β := by
  rw [regularTimeMultiplier_eq, regularTimeFractionalIncrease_eq]
  have hne : 1 - β ≠ 0 := by linarith
  field_simp
  ring

/-- Section 1 (`main.tex:61`) & Section 3 (`main.tex:115`): diverting `50%` (`β = 1/2`) of
bandwidth to upgrades leaves half of each block for regular transactions, doubling regular
transaction time. -/
theorem regularTimeMultiplier_half :
    regularTimeMultiplier (1 / 2) = 2 ∧ regularTimeFractionalIncrease (1 / 2) = 1 := by
  rw [regularTimeMultiplier_eq, regularTimeFractionalIncrease_eq]
  norm_num

/-- Exact fractional latency increase when allocating a `1/k` (`k > 1`) portion of bandwidth to
upgrades: `regularTimeFractionalIncrease (1 / k) = 1 / (k - 1)`. -/
theorem regularTimeFractionalIncrease_inv {k : ℚ} (hk : 1 < k) :
    regularTimeFractionalIncrease (1 / k) = 1 / (k - 1) ∧
      regularTimeMultiplier (1 / k) = k / (k - 1) := by
  rw [regularTimeFractionalIncrease_eq, regularTimeMultiplier_eq]
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  constructor <;> field_simp

/-- **Formalization Note 2 (Section 5, `main.tex:228`)**: allocating a `1/k` bandwidth fraction
(`k > 1`) causes an unavoidable fractional latency increase of `1 / (k - 1)`, which is strictly
greater than `1 / k` for every `k > 1`. -/
theorem inv_k_lt_exact_fractional_increase {k : ℚ} (hk : 1 < k) :
    1 / k < regularTimeFractionalIncrease (1 / k) ∧
      1 + 1 / k < regularTimeMultiplier (1 / k) := by
  obtain ⟨hinc, hmul⟩ := regularTimeFractionalIncrease_inv hk
  rw [hinc, hmul]
  have hk0 : (0 : ℚ) < k := by linarith
  have hk1 : (0 : ℚ) < k - 1 := by linarith
  constructor
  · rw [div_lt_div_iff₀ hk0 hk1]
    linarith
  · have h1 : 1 + 1 / k = (k + 1) / k := by
      have hk0' : k ≠ 0 := ne_of_gt hk0
      field_simp
    rw [h1, div_lt_div_iff₀ hk0 hk1]
    nlinarith

/-- Concrete counterexample to reading Section 5 (`main.tex:228`) as an exact `1/k` increase: at
`k = 2` (`50%` bandwidth), the exact latency increase is `1` (`+100%`, multiplier `2`, matching
Section 1 `main.tex:61`) rather than `1/2` (`+50%`, multiplier `3/2`). -/
theorem throttling_half_counterexample_to_exact_inv_k :
    regularTimeFractionalIncrease (1 / 2) ≠ 1 / 2 ∧
      regularTimeMultiplier (1 / 2) = 2 ∧
      (1 : ℚ) + 1 / 2 < regularTimeMultiplier (1 / 2) := by
  obtain ⟨hm, hi⟩ := regularTimeMultiplier_half
  rw [hm, hi]
  norm_num

/-! ### Post-Quantum Digital Signature Sizes (Table 4 `table:signatures`, `main.tex:237-260`) -/

/-- Exact byte and bit size specification of a digital signature scheme. -/
@[ext]
structure SignatureSizeSpec where
  /-- Encoded signature size in bytes. -/
  sigBytes : ℕ
  /-- Encoded signature size in bits. -/
  sigBits : ℕ
  /-- Consistency between bit and byte lengths (`sigBits = 8 * sigBytes`). -/
  bits_eq : sigBits = 8 * sigBytes
  /-- Positive signature length. -/
  sigBytes_pos : 0 < sigBytes
  deriving DecidableEq, Repr

/-- ECDSA-256 signature size from Table 4 (`512` bits = `64` bytes; `main.tex:251`). -/
def ecdsa256Sig : SignatureSizeSpec where
  sigBytes := 64
  sigBits := 512
  bits_eq := by decide
  sigBytes_pos := by decide

/-- FALCON signature size from Table 4 (`5,328` bits = `666` bytes; `main.tex:247`). -/
def falconSig : SignatureSizeSpec where
  sigBytes := 666
  sigBits := 5_328
  bits_eq := by decide
  sigBytes_pos := by decide

/-- CRYSTALS-Dilithium (ML-DSA-44) signature size from Table 4 (`19,360` bits = `2,420` bytes;
`main.tex:245`). -/
def crystalsDilithiumSig : SignatureSizeSpec where
  sigBytes := 2_420
  sigBits := 19_360
  bits_eq := by decide
  sigBytes_pos := by decide

/-- SPHINCS+ signature size from Table 4 (`62,848` bits = `7,856` bytes; `main.tex:249`). -/
def sphincsPlusSig : SignatureSizeSpec where
  sigBytes := 7_856
  sigBits := 62_848
  bits_eq := by decide
  sigBytes_pos := by decide

/-- Ratio of a signature scheme's bit length to ECDSA-256 (`512` bits). -/
def SignatureSizeSpec.ratioToECDSA (s : SignatureSizeSpec) : ℚ :=
  (s.sigBits : ℚ) / (ecdsa256Sig.sigBits : ℚ)

theorem SignatureSizeSpec.ratioToECDSA_eq (s : SignatureSizeSpec) :
    s.ratioToECDSA = (s.sigBits : ℚ) / 512 := by
  simp [ratioToECDSA, ecdsa256Sig]

/-- Single-input single-output SegWit transaction obtained from Table 3 (`singleInOutTx`) by
replacing the `64`-byte ECDSA signature inside the `67`-byte witness (`3` overhead bytes +
signature bytes) with a signature of scheme `s` (`main.tex:260`). -/
def postUpgradeSingleTx (s : SignatureSizeSpec) : SegWitTxBytes where
  version := 4
  markerFlag := 2
  inputs := 42
  outputs := 44
  witness := 3 + s.sigBytes
  lockTime := 4

/-- Substituting ECDSA-256 recovers the exact Table 3 transaction (`445` WU). -/
theorem postUpgradeSingleTx_ecdsa : postUpgradeSingleTx ecdsa256Sig = singleInOutTx := by
  rw [singleInOutTx_eq]
  ext <;> simp [postUpgradeSingleTx, ecdsa256Sig]

/-- Exact SegWit weight formula for a post-upgrade single-input single-output transaction:
`381 + sigBytes` WU (witness carries scale factor `1`). -/
theorem postUpgradeSingleTx_weightUnits (s : SignatureSizeSpec) :
    (postUpgradeSingleTx s).weightUnits = 381 + s.sigBytes := by
  simp only [postUpgradeSingleTx, SegWitTxBytes.weightUnits_mk]
  omega

/-- Larger post-quantum signatures strictly increase SegWit transaction weight and weakly decrease
the maximum number of single-input single-output transactions per `4,000,000`-WU block
(`main.tex:260`). -/
theorem postUpgradeSingleTx_mono {s₁ s₂ : SignatureSizeSpec} (h : s₁.sigBytes < s₂.sigBytes) :
    (postUpgradeSingleTx s₁).weightUnits < (postUpgradeSingleTx s₂).weightUnits ∧
      maxBlockWU / (postUpgradeSingleTx s₂).weightUnits ≤
        maxBlockWU / (postUpgradeSingleTx s₁).weightUnits := by
  rw [postUpgradeSingleTx_weightUnits, postUpgradeSingleTx_weightUnits]
  refine ⟨by omega, Nat.div_le_div_left (by omega) (by omega)⟩

/-- Table 4 (`main.tex:237, 245-251`): FALCON is strictly the most size-efficient of the three
NIST standardized post-quantum signature schemes (`5,328 < 19,360 < 62,848` bits). -/
theorem falcon_is_smallest_nist_pqc :
    ecdsa256Sig.sigBits < falconSig.sigBits ∧
      falconSig.sigBits < crystalsDilithiumSig.sigBits ∧
      crystalsDilithiumSig.sigBits < sphincsPlusSig.sigBits := by
  decide

/-- Section 5 (`main.tex:237`, Table 4): even the most size-efficient NIST post-quantum signature
scheme (FALCON, `5,328` bits) is strictly more than ten times longer than ECDSA-256 (`512` bits),
with exact ratio `333 / 32 = 10.40625`. -/
theorem falcon_gt_ten_times_ecdsa :
    falconSig.ratioToECDSA = 333 / 32 ∧ 10 < falconSig.ratioToECDSA := by
  rw [SignatureSizeSpec.ratioToECDSA_eq]
  simp only [falconSig]
  norm_num

/-- Exact Table 4 size ratios for CRYSTALS-Dilithium (`605 / 16 = 37.8125`) and SPHINCS+
(`491 / 4 = 122.75`) relative to ECDSA-256. -/
theorem dilithium_and_sphincsPlus_ratios :
    crystalsDilithiumSig.ratioToECDSA = 605 / 16 ∧
      sphincsPlusSig.ratioToECDSA = 491 / 4 := by
  rw [SignatureSizeSpec.ratioToECDSA_eq, SignatureSizeSpec.ratioToECDSA_eq]
  simp only [crystalsDilithiumSig, sphincsPlusSig]
  norm_num

/-- Post-upgrade single-input single-output SegWit transaction weights and `4,000,000`-WU block
capacities across ECDSA (`445` WU, `8,988`/block), FALCON (`1,047` WU, `3,820`/block),
CRYSTALS-Dilithium (`2,801` WU, `1,428`/block), and SPHINCS+ (`8,237` WU, `485`/block)
(`main.tex:260`). -/
theorem postUpgrade_singleTx_capacities :
    ((postUpgradeSingleTx ecdsa256Sig).weightUnits = 445 ∧
      maxBlockWU / (postUpgradeSingleTx ecdsa256Sig).weightUnits = 8_988) ∧
    ((postUpgradeSingleTx falconSig).weightUnits = 1_047 ∧
      maxBlockWU / (postUpgradeSingleTx falconSig).weightUnits = 3_820) ∧
    ((postUpgradeSingleTx crystalsDilithiumSig).weightUnits = 2_801 ∧
      maxBlockWU / (postUpgradeSingleTx crystalsDilithiumSig).weightUnits = 1_428) ∧
    ((postUpgradeSingleTx sphincsPlusSig).weightUnits = 8_237 ∧
      maxBlockWU / (postUpgradeSingleTx sphincsPlusSig).weightUnits = 485) := by
  simp only [postUpgradeSingleTx_weightUnits, ecdsa256Sig, falconSig, crystalsDilithiumSig,
    sphincsPlusSig]
  decide

end Papers.arxiv_2410_16965
