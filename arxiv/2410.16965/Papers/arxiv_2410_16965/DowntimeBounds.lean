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
# Cumulative, Throttled, and Mixed-UTXO Downtime Lower Bounds

Formalizes Sections 3 and 4.2 (`\label{subsec:lb}`, Table 1 `\label{tab:bandwidths}`, and
Footnote 2) of Pont, Kearney, Moyler, and Perez-Delgado, *"Downtime Required for Bitcoin
Quantum-Safety"* (`arXiv:2410.16965`).

## Main definitions

* `InterleavedSchedule`: an upgrade schedule dedicating up to a rational bandwidth fraction
  `β ∈ (0, 1]` of elapsed blocks to upgrade blocks (Model A of Footnote 2).
* `FractionalBlockSchedule`: an upgrade schedule dedicating up to `β * W` weight units of every
  elapsed block to upgrade transactions (Model B of Footnote 2).
* `blocksToHours` and `blocksToDays`: exact rational conversions at the 10-minute Bitcoin
  blocktime (`1/6` hour and `1/144` day per block).
* `ecdsaContinuousHours`, `schnorrContinuousHours`, `ecdsaContinuousDays`,
  `schnorrContinuousDays`: the continuous-capacity relaxation formulas underlying Table 1.

## Main results

* `interleaved_mixed_hours_ge` and `fractional_mixed_hours_ge`: for any valid schedule (under
  either throttling model) upgrading `uE` ECDSA and `uS` Schnorr UTXOs (`U = uE + uS > 0`,
  Schnorr proportion `p = uS / U`), elapsed time is at least the convex combination
  `(1 - p) * ecdsaContinuousHours U W β + p * schnorrContinuousHours U W β` (`main.tex:210`).
* `interleaved_ecdsa_2024_table1` and `fractional_ecdsa_2024_table1`: complete strict
  verification of all 8 ECDSA entries in Table 1 (`25%, 50%, 75%, 100%` in hours and days)
  against arbitrary valid schedules upgrading `186,676,874` UTXOs.
* `interleaved_schnorr_2024_table1` and `fractional_schnorr_2024_table1`: complete strict
  verification of all 8 Taproot Schnorr entries in Table 1 under both metadata conventions.
* `table1_continuous_rounding_exact`: proves that every single entry of Table 1 is the exact
  two-decimal rounding (within `1/200 = 0.005`) of the continuous-capacity relaxation formula.
* `schnorr_7841_blocks_insufficient_at_23807`, `schnorr_2024_min_blocks_with_meta`, and
  `schnorr_2024_min_blocks_no_meta`: formalizes the Subsection 4.2 (`main.tex:210`) arithmetic
  note showing `7,841 * 23,807 = 186,670,687 < 186,676,874` (requiring `7,842` blocks at
  `23,807`/block, or `7,841` blocks under metadata-omitted capacity `23,808`/block), while
  confirming that the `1306.80`-hour / `54.45`-day lower bound holds strictly in both models.
* `partial_taproot_under_one_percent_hours`: quantifies why `< 1%` Taproot adoption preserves
  `> 1822.74` hours (`> 75.94` days) of downtime (`main.tex:90, 206`).
* `interleaved_ecdsa_2024_witness`, `interleaved_schnorr_2024_witness_with_meta`, and
  `fractional_ecdsa_2024_quarter_witness`: unconditional Bitcoin-scale non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2410_16965

open Cslib.Algorithms.Lean.BinPacking

private theorem sum_map_le_mul_length {α : Type*} (l : List α) (f : α → ℕ) (K : ℕ)
    (h : ∀ x ∈ l, f x ≤ K) : (l.map f).sum ≤ K * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    have ha := h a (List.mem_cons_self ..)
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem le_of_mul_ge_of_pred_lt {u c m k : ℕ}
    (hcov : u ≤ c * k) (hpred : c * (m - 1) < u) : m ≤ k := by
  by_contra hlt
  have hle : k ≤ m - 1 := by omega
  have h1 : c * k ≤ c * (m - 1) := Nat.mul_le_mul_left c hle
  omega

/-! ### Exact Time Conversions and Continuous Relaxation Formulas -/

/-- Exact elapsed time in hours for `n` Bitcoin blocks at 10 minutes (`1/6` hour) per block. -/
def blocksToHours (n : ℕ) : ℚ :=
  (n : ℚ) / 6

/-- Exact elapsed time in days for `n` Bitcoin blocks at 144 blocks per 24-hour day. -/
def blocksToDays (n : ℕ) : ℚ :=
  (n : ℚ) / 144

@[simp]
theorem blocksToHours_eq_div (n : ℕ) : blocksToHours n = (n : ℚ) / 6 := by
  simp [blocksToHours]

@[simp]
theorem blocksToDays_eq_div (n : ℕ) : blocksToDays n = (n : ℚ) / 144 := by
  simp [blocksToDays]

/-- Days equal hours divided by `24`. -/
theorem blocksToDays_eq_hours_div_24 (n : ℕ) :
    blocksToDays n = blocksToHours n / 24 := by
  simp only [blocksToDays_eq_div, blocksToHours_eq_div]
  ring

/-- Continuous-capacity ECDSA downtime lower bound in hours (`main.tex:94-112`):
`235 * U / (6 * β * (W - 176))`. -/
def ecdsaContinuousHours (U W : ℕ) (β : ℚ) : ℚ :=
  (ecdsaInputWU * U : ℚ) / (6 * β * ((W : ℚ) - outputWU))

/-- Continuous-capacity Taproot Schnorr downtime lower bound in hours (`main.tex:94-112`):
`168 * U / (6 * β * (W - 176))`. -/
def schnorrContinuousHours (U W : ℕ) (β : ℚ) : ℚ :=
  (schnorrInputWU * U : ℚ) / (6 * β * ((W : ℚ) - outputWU))

/-- Continuous-capacity ECDSA downtime lower bound in days. -/
def ecdsaContinuousDays (U W : ℕ) (β : ℚ) : ℚ :=
  ecdsaContinuousHours U W β / 24

/-- Continuous-capacity Taproot Schnorr downtime lower bound in days. -/
def schnorrContinuousDays (U W : ℕ) (β : ℚ) : ℚ :=
  schnorrContinuousHours U W β / 24

theorem ecdsaContinuousHours_eq (U W : ℕ) (β : ℚ) :
    ecdsaContinuousHours U W β =
      (ecdsaInputWU * U : ℚ) / (6 * β * ((W : ℚ) - outputWU)) := by
  simp [ecdsaContinuousHours]

theorem schnorrContinuousHours_eq (U W : ℕ) (β : ℚ) :
    schnorrContinuousHours U W β =
      (schnorrInputWU * U : ℚ) / (6 * β * ((W : ℚ) - outputWU)) := by
  simp [schnorrContinuousHours]

theorem ecdsaContinuousDays_eq (U W : ℕ) (β : ℚ) :
    ecdsaContinuousDays U W β = ecdsaContinuousHours U W β / 24 := by
  simp [ecdsaContinuousDays]

theorem schnorrContinuousDays_eq (U W : ℕ) (β : ℚ) :
    schnorrContinuousDays U W β = schnorrContinuousHours U W β / 24 := by
  simp [schnorrContinuousDays]

/-! ### Upgrade Schedule Carriers (Both Throttling Models of Footnote 2) -/

/-- Interleaved-block upgrade schedule (Model A of Footnote 2, `main.tex:224`): over `totalBlocks`
elapsed blocks, a subset `upgradeBlocks` (at most fraction `bandwidth` of `totalBlocks`) carries
upgrade transactions. -/
@[ext]
structure InterleavedSchedule where
  /-- Total elapsed blocks during the upgrade window. -/
  totalBlocks : ℕ
  /-- Blocks dedicated to UTXO upgrade transactions. -/
  upgradeBlocks : List UpgradeBlock
  /-- Fraction `β ∈ (0, 1]` of blocks permitted for upgrade transactions. -/
  bandwidth : ℚ
  deriving DecidableEq

namespace InterleavedSchedule

/-- Validity of an interleaved-block upgrade schedule upgrading at least `targetECDSA` ECDSA
UTXOs and `targetSchnorr` Schnorr UTXOs under per-block weight cap `W` and transaction overhead
parameters `(metaWU, aggWitnessWU)`. -/
def Valid (W metaWU aggWitnessWU targetECDSA targetSchnorr : ℕ)
    (s : InterleavedSchedule) : Prop :=
  0 < s.bandwidth ∧ s.bandwidth ≤ 1 ∧
    (s.upgradeBlocks.length : ℚ) ≤ s.bandwidth * (s.totalBlocks : ℚ) ∧
    (∀ blk ∈ s.upgradeBlocks, blk.Valid W metaWU aggWitnessWU) ∧
    targetECDSA ≤ (s.upgradeBlocks.map UpgradeBlock.totalECDSA).sum ∧
    targetSchnorr ≤ (s.upgradeBlocks.map UpgradeBlock.totalSchnorr).sum

theorem valid_iff (W metaWU aggWitnessWU targetECDSA targetSchnorr : ℕ)
    (s : InterleavedSchedule) :
    s.Valid W metaWU aggWitnessWU targetECDSA targetSchnorr ↔
      0 < s.bandwidth ∧ s.bandwidth ≤ 1 ∧
        (s.upgradeBlocks.length : ℚ) ≤ s.bandwidth * (s.totalBlocks : ℚ) ∧
        (∀ blk ∈ s.upgradeBlocks, blk.Valid W metaWU aggWitnessWU) ∧
        targetECDSA ≤ (s.upgradeBlocks.map UpgradeBlock.totalECDSA).sum ∧
        targetSchnorr ≤ (s.upgradeBlocks.map UpgradeBlock.totalSchnorr).sum := by
  simp [Valid]

/-- **Universal mixed-UTXO convex-combination lower bound (Interleaved Model A)**
(Section 4.2, `main.tex:210`): for any valid interleaved schedule upgrading `uE` ECDSA and `uS`
Schnorr UTXOs (`uE + uS > 0`, `176 < W`), elapsed hours are at least the Schnorr-proportion
convex combination of the ECDSA and Schnorr continuous lower bounds. -/
theorem mixed_hours_ge {W metaWU aggWitnessWU uE uS : ℕ} {s : InterleavedSchedule}
    (hW : outputWU < W) (hU : 0 < uE + uS)
    (h : s.Valid W metaWU aggWitnessWU uE uS) :
    let p : ℚ := (uS : ℚ) / ((uE + uS : ℕ) : ℚ)
    (1 - p) * ecdsaContinuousHours (uE + uS) W s.bandwidth +
        p * schnorrContinuousHours (uE + uS) W s.bandwidth ≤
      blocksToHours s.totalBlocks := by
  rw [valid_iff] at h
  obtain ⟨hβpos, _, hlen, hblks, hE, hS⟩ := h
  have hvol := UpgradeBlock.linear_capacity_of_valid_blocks (Nat.le_of_lt hW) hblks
  have hcov : ecdsaInputWU * uE + schnorrInputWU * uS ≤ (W - outputWU) * s.upgradeBlocks.length :=
    (Nat.add_le_add (Nat.mul_le_mul_left _ hE) (Nat.mul_le_mul_left _ hS)).trans hvol
  have hcovQ : (ecdsaInputWU : ℚ) * uE + (schnorrInputWU : ℚ) * uS ≤
      ((W : ℚ) - outputWU) * (s.upgradeBlocks.length : ℚ) := by
    have hcast : ((ecdsaInputWU * uE + schnorrInputWU * uS : ℕ) : ℚ) ≤
        (((W - outputWU) * s.upgradeBlocks.length : ℕ) : ℚ) := Nat.cast_le.mpr hcov
    have hsub : ((W - outputWU : ℕ) : ℚ) = (W : ℚ) - outputWU :=
      Nat.cast_sub (Nat.le_of_lt hW)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsub] at hcast
    exact hcast
  have hWpos : (0 : ℚ) < (W : ℚ) - outputWU := by
    have : (outputWU : ℚ) < (W : ℚ) := Nat.cast_lt.mpr hW
    linarith
  have htot : (ecdsaInputWU : ℚ) * uE + (schnorrInputWU : ℚ) * uS ≤
      ((W : ℚ) - outputWU) * (s.bandwidth * (s.totalBlocks : ℚ)) :=
    hcovQ.trans (mul_le_mul_of_nonneg_left hlen (le_of_lt hWpos))
  have hUpos : (0 : ℚ) < ((uE + uS : ℕ) : ℚ) := Nat.cast_pos.mpr hU
  have hdenPos : (0 : ℚ) < 6 * s.bandwidth * ((W : ℚ) - outputWU) := by
    have h1 : (0 : ℚ) < 6 * s.bandwidth := by linarith
    exact mul_pos h1 hWpos
  simp only [ecdsaContinuousHours_eq, schnorrContinuousHours_eq, blocksToHours_eq_div]
  have hlhs :
      (1 - (uS : ℚ) / ((uE + uS : ℕ) : ℚ)) *
          ((ecdsaInputWU * ((uE + uS : ℕ) : ℚ)) / (6 * s.bandwidth * ((W : ℚ) - outputWU))) +
        ((uS : ℚ) / ((uE + uS : ℕ) : ℚ)) *
          ((schnorrInputWU * ((uE + uS : ℕ) : ℚ)) / (6 * s.bandwidth * ((W : ℚ) - outputWU))) =
      ((ecdsaInputWU : ℚ) * uE + (schnorrInputWU : ℚ) * uS) /
        (6 * s.bandwidth * ((W : ℚ) - outputWU)) := by
    have hUcast : ((uE + uS : ℕ) : ℚ) = (uE : ℚ) + (uS : ℚ) := by push_cast; rfl
    have hUne : ((uE + uS : ℕ) : ℚ) ≠ 0 := ne_of_gt hUpos
    have hDne : (6 * s.bandwidth * ((W : ℚ) - outputWU)) ≠ 0 := ne_of_gt hdenPos
    field_simp
    rw [hUcast]
    ring
  rw [hlhs, div_le_div_iff₀ hdenPos (by norm_num : (0 : ℚ) < 6)]
  linarith

/-- Convex-combination lower bound in days (Interleaved Model A). -/
theorem mixed_days_ge {W metaWU aggWitnessWU uE uS : ℕ} {s : InterleavedSchedule}
    (hW : outputWU < W) (hU : 0 < uE + uS)
    (h : s.Valid W metaWU aggWitnessWU uE uS) :
    let p : ℚ := (uS : ℚ) / ((uE + uS : ℕ) : ℚ)
    (1 - p) * ecdsaContinuousDays (uE + uS) W s.bandwidth +
        p * schnorrContinuousDays (uE + uS) W s.bandwidth ≤
      blocksToDays s.totalBlocks := by
  have hhr := mixed_hours_ge hW hU h
  simp only [ecdsaContinuousDays_eq, schnorrContinuousDays_eq, blocksToDays_eq_hours_div_24]
  linarith

/-- Discrete upgrade-block count bound for ECDSA UTXOs (`17,020` UTXOs/block). -/
theorem ecdsa_upgradeBlocks_ge {metaWU aggWitnessWU uE uS : ℕ} {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU uE uS) :
    uE ≤ ecdsaMaxPerBlock * s.upgradeBlocks.length := by
  rw [valid_iff] at h
  obtain ⟨_, _, _, hblks, hE, _⟩ := h
  exact hE.trans (sum_map_le_mul_length s.upgradeBlocks UpgradeBlock.totalECDSA ecdsaMaxPerBlock
    fun b hb => UpgradeBlock.ecdsa_block_capacity_le (hblks b hb))

/-- Discrete upgrade-block count bound for Taproot Schnorr UTXOs retaining `34`-WU tx metadata
and `67`-WU aggregated witness (`23,807` UTXOs/block; `main.tex:210`). -/
theorem schnorr_upgradeBlocks_ge_with_meta {uE uS : ℕ} {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU singleTxMetadataWU witnessWU uE uS) :
    uS ≤ schnorrMaxPerBlockWithMeta * s.upgradeBlocks.length := by
  rw [valid_iff] at h
  obtain ⟨_, _, _, hblks, _, hS⟩ := h
  exact hS.trans (sum_map_le_mul_length s.upgradeBlocks UpgradeBlock.totalSchnorr
    schnorrMaxPerBlockWithMeta fun b hb =>
      UpgradeBlock.schnorr_block_capacity_le_with_meta (hblks b hb))

/-- Discrete upgrade-block count bound for Taproot Schnorr UTXOs under arbitrary metadata/witness
overheads (`23,808` UTXOs/block). -/
theorem schnorr_upgradeBlocks_ge_no_meta {metaWU aggWitnessWU uE uS : ℕ}
    {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU uE uS) :
    uS ≤ schnorrMaxPerBlockNoMeta * s.upgradeBlocks.length := by
  rw [valid_iff] at h
  obtain ⟨_, _, _, hblks, _, hS⟩ := h
  exact hS.trans (sum_map_le_mul_length s.upgradeBlocks UpgradeBlock.totalSchnorr
    schnorrMaxPerBlockNoMeta fun b hb =>
      UpgradeBlock.schnorr_block_capacity_le_no_meta (hblks b hb))

/-- Elapsed hours lower bound from an integer lower bound on required upgrade blocks. -/
theorem hours_ge_of_upgradeBlocks_ge {W metaWU aggWitnessWU uE uS m : ℕ}
    {s : InterleavedSchedule} (h : s.Valid W metaWU aggWitnessWU uE uS)
    (hm : m ≤ s.upgradeBlocks.length) :
    (m : ℚ) / (6 * s.bandwidth) ≤ blocksToHours s.totalBlocks := by
  rw [valid_iff] at h
  obtain ⟨hβpos, _, hlen, _, _, _⟩ := h
  have hmQ : (m : ℚ) ≤ s.bandwidth * (s.totalBlocks : ℚ) :=
    (Nat.cast_le.mpr hm).trans hlen
  rw [blocksToHours_eq_div, div_le_div_iff₀ (by linarith : (0 : ℚ) < 6 * s.bandwidth)
    (by norm_num : (0 : ℚ) < 6)]
  linarith

end InterleavedSchedule

/-- Per-block fractional-bandwidth upgrade schedule (Model B of Footnote 2, `main.tex:224`):
every elapsed block allocates at most a rational fraction `bandwidth ∈ (0, 1]` of the block
weight limit `W` to upgrade transactions. -/
@[ext]
structure FractionalBlockSchedule where
  /-- Sequence of elapsed blocks during the upgrade window. -/
  blocks : List UpgradeBlock
  /-- Fraction `β ∈ (0, 1]` of each block's weight cap dedicated to upgrade transactions. -/
  bandwidth : ℚ
  deriving DecidableEq

namespace FractionalBlockSchedule

/-- Validity of a per-block fractional-bandwidth schedule upgrading at least `targetECDSA` ECDSA
UTXOs and `targetSchnorr` Schnorr UTXOs within `β * W` weight units per block. -/
def Valid (W metaWU aggWitnessWU targetECDSA targetSchnorr : ℕ)
    (s : FractionalBlockSchedule) : Prop :=
  0 < s.bandwidth ∧ s.bandwidth ≤ 1 ∧
    (∀ blk ∈ s.blocks,
      (∀ tx ∈ blk.txs, tx.Valid) ∧
        (blk.weight metaWU aggWitnessWU : ℚ) ≤ s.bandwidth * (W : ℚ)) ∧
    targetECDSA ≤ (s.blocks.map UpgradeBlock.totalECDSA).sum ∧
    targetSchnorr ≤ (s.blocks.map UpgradeBlock.totalSchnorr).sum

theorem valid_iff (W metaWU aggWitnessWU targetECDSA targetSchnorr : ℕ)
    (s : FractionalBlockSchedule) :
    s.Valid W metaWU aggWitnessWU targetECDSA targetSchnorr ↔
      0 < s.bandwidth ∧ s.bandwidth ≤ 1 ∧
        (∀ blk ∈ s.blocks,
          (∀ tx ∈ blk.txs, tx.Valid) ∧
            (blk.weight metaWU aggWitnessWU : ℚ) ≤ s.bandwidth * (W : ℚ)) ∧
        targetECDSA ≤ (s.blocks.map UpgradeBlock.totalECDSA).sum ∧
        targetSchnorr ≤ (s.blocks.map UpgradeBlock.totalSchnorr).sum := by
  simp [Valid]

/-- Per-block linear bound under fractional bandwidth `β ∈ (0, 1]`: since `β * 176 ≤ 176`, every
block (empty or nonempty) satisfies `235 * e + 168 * s ≤ β * (W - 176)`. -/
theorem block_linear_le {W metaWU aggWitnessWU : ℕ} {β : ℚ} {blk : UpgradeBlock}
    (hW : outputWU ≤ W) (hβpos : 0 < β) (hβle : β ≤ 1)
    (htxs : ∀ tx ∈ blk.txs, tx.Valid)
    (hwt : (blk.weight metaWU aggWitnessWU : ℚ) ≤ β * (W : ℚ)) :
    (ecdsaInputWU : ℚ) * blk.totalECDSA + (schnorrInputWU : ℚ) * blk.totalSchnorr ≤
      β * ((W : ℚ) - outputWU) := by
  by_cases hne : 0 < blk.totalInputs
  · have hblkV : blk.Valid (blk.weight metaWU aggWitnessWU) metaWU aggWitnessWU :=
      (UpgradeBlock.valid_iff _ _ _ _).mpr ⟨htxs, le_rfl⟩
    have hlb := UpgradeBlock.mixed_weight_lower_bound hblkV hne
    have hlbQ : (ecdsaInputWU : ℚ) * blk.totalECDSA + (schnorrInputWU : ℚ) * blk.totalSchnorr +
        (outputWU : ℚ) ≤ (blk.weight metaWU aggWitnessWU : ℚ) := by
      have hc : ((ecdsaInputWU * blk.totalECDSA + schnorrInputWU * blk.totalSchnorr +
          outputWU : ℕ) : ℚ) ≤ (blk.weight metaWU aggWitnessWU : ℚ) := Nat.cast_le.mpr hlb
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hc
      exact hc
    have h176 : β * (outputWU : ℚ) ≤ (outputWU : ℚ) := by
      have ho : (0 : ℚ) ≤ (outputWU : ℚ) := by positivity
      nlinarith
    linarith
  · have h0 : blk.totalECDSA = 0 ∧ blk.totalSchnorr = 0 := by
      simp only [UpgradeBlock.totalInputs_eq] at hne
      omega
    rw [h0.1, h0.2]
    have hWnonneg : (0 : ℚ) ≤ (W : ℚ) - outputWU := by
      have : (outputWU : ℚ) ≤ (W : ℚ) := Nat.cast_le.mpr hW
      linarith
    have : (0 : ℚ) ≤ β * ((W : ℚ) - outputWU) := mul_nonneg (le_of_lt hβpos) hWnonneg
    simpa using this

/-- **Universal mixed-UTXO convex-combination lower bound (Fractional-Block Model B)**
(Footnote 2 & Section 4.2, `main.tex:210, 224`): the exact same convex-combination lower bound
holds when every block devotes fraction `β` of its weight to upgrades. -/
theorem mixed_hours_ge {W metaWU aggWitnessWU uE uS : ℕ} {s : FractionalBlockSchedule}
    (hW : outputWU < W) (hU : 0 < uE + uS)
    (h : s.Valid W metaWU aggWitnessWU uE uS) :
    let p : ℚ := (uS : ℚ) / ((uE + uS : ℕ) : ℚ)
    (1 - p) * ecdsaContinuousHours (uE + uS) W s.bandwidth +
        p * schnorrContinuousHours (uE + uS) W s.bandwidth ≤
      blocksToHours s.blocks.length := by
  rw [valid_iff] at h
  obtain ⟨hβpos, hβle, hblks, hE, hS⟩ := h
  have hsum : ∀ l : List UpgradeBlock,
      (∀ blk ∈ l, (∀ tx ∈ blk.txs, tx.Valid) ∧
        (blk.weight metaWU aggWitnessWU : ℚ) ≤ s.bandwidth * (W : ℚ)) →
      (ecdsaInputWU : ℚ) * ((l.map UpgradeBlock.totalECDSA).sum : ℕ) +
        (schnorrInputWU : ℚ) * ((l.map UpgradeBlock.totalSchnorr).sum : ℕ) ≤
      (l.length : ℚ) * (s.bandwidth * ((W : ℚ) - outputWU)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b rest ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hbmem := hl b (List.mem_cons_self ..)
      have hb := block_linear_le (Nat.le_of_lt hW) hβpos hβle hbmem.1 hbmem.2
      have hr := ih (fun x hx => hl x (List.mem_cons_of_mem b hx))
      rw [Nat.cast_add (b.totalECDSA), Nat.cast_add (b.totalSchnorr),
        Nat.cast_add rest.length 1, Nat.cast_one]
      linarith
  have hsum' := hsum s.blocks hblks
  have hcov : (ecdsaInputWU : ℚ) * uE + (schnorrInputWU : ℚ) * uS ≤
      (s.blocks.length : ℚ) * (s.bandwidth * ((W : ℚ) - outputWU)) := by
    have hEQ : (uE : ℚ) ≤ ((s.blocks.map UpgradeBlock.totalECDSA).sum : ℕ) := Nat.cast_le.mpr hE
    have hSQ : (uS : ℚ) ≤ ((s.blocks.map UpgradeBlock.totalSchnorr).sum : ℕ) := Nat.cast_le.mpr hS
    have h1 : (0 : ℚ) ≤ (ecdsaInputWU : ℚ) := by positivity
    have h2 : (0 : ℚ) ≤ (schnorrInputWU : ℚ) := by positivity
    nlinarith
  have hWpos : (0 : ℚ) < (W : ℚ) - outputWU := by
    have : (outputWU : ℚ) < (W : ℚ) := Nat.cast_lt.mpr hW
    linarith
  have hUpos : (0 : ℚ) < ((uE + uS : ℕ) : ℚ) := Nat.cast_pos.mpr hU
  have hdenPos : (0 : ℚ) < 6 * s.bandwidth * ((W : ℚ) - outputWU) := by
    have h1 : (0 : ℚ) < 6 * s.bandwidth := by linarith
    exact mul_pos h1 hWpos
  simp only [ecdsaContinuousHours_eq, schnorrContinuousHours_eq, blocksToHours_eq_div]
  have hlhs :
      (1 - (uS : ℚ) / ((uE + uS : ℕ) : ℚ)) *
          ((ecdsaInputWU * ((uE + uS : ℕ) : ℚ)) / (6 * s.bandwidth * ((W : ℚ) - outputWU))) +
        ((uS : ℚ) / ((uE + uS : ℕ) : ℚ)) *
          ((schnorrInputWU * ((uE + uS : ℕ) : ℚ)) / (6 * s.bandwidth * ((W : ℚ) - outputWU))) =
      ((ecdsaInputWU : ℚ) * uE + (schnorrInputWU : ℚ) * uS) /
        (6 * s.bandwidth * ((W : ℚ) - outputWU)) := by
    have hUcast : ((uE + uS : ℕ) : ℚ) = (uE : ℚ) + (uS : ℚ) := by push_cast; rfl
    have hUne : ((uE + uS : ℕ) : ℚ) ≠ 0 := ne_of_gt hUpos
    have hDne : (6 * s.bandwidth * ((W : ℚ) - outputWU)) ≠ 0 := ne_of_gt hdenPos
    field_simp
    rw [hUcast]
    ring
  rw [hlhs, div_le_div_iff₀ hdenPos (by norm_num : (0 : ℚ) < 6)]
  linarith

/-- Convex-combination lower bound in days (Fractional-Block Model B). -/
theorem mixed_days_ge {W metaWU aggWitnessWU uE uS : ℕ} {s : FractionalBlockSchedule}
    (hW : outputWU < W) (hU : 0 < uE + uS)
    (h : s.Valid W metaWU aggWitnessWU uE uS) :
    let p : ℚ := (uS : ℚ) / ((uE + uS : ℕ) : ℚ)
    (1 - p) * ecdsaContinuousDays (uE + uS) W s.bandwidth +
        p * schnorrContinuousDays (uE + uS) W s.bandwidth ≤
      blocksToDays s.blocks.length := by
  have hhr := mixed_hours_ge hW hU h
  simp only [ecdsaContinuousDays_eq, schnorrContinuousDays_eq, blocksToDays_eq_hours_div_24]
  linarith

/-- Per-block discrete ECDSA cap when each block has weight budget `β * 4,000,000`: if every
block satisfies `weight ≤ capWU` (a natural number), then `totalECDSA ≤ (capWU - 176) / 235`. -/
theorem ecdsa_blocks_ge_of_cap {metaWU aggWitnessWU uE uS capWU perBlk : ℕ}
    {s : FractionalBlockSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU uE uS)
    (hcap : s.bandwidth * (maxBlockWU : ℚ) ≤ (capWU : ℚ))
    (hper : (capWU - outputWU) / ecdsaInputWU ≤ perBlk)
    (hcapOut : outputWU ≤ capWU) :
    uE ≤ perBlk * s.blocks.length := by
  rw [valid_iff] at h
  obtain ⟨_, _, hblks, hE, _⟩ := h
  refine hE.trans (sum_map_le_mul_length s.blocks UpgradeBlock.totalECDSA perBlk fun b hb => ?_)
  have hbmem := hblks b hb
  have hbwt : b.weight metaWU aggWitnessWU ≤ capWU := Nat.cast_le.mp (hbmem.2.trans hcap)
  have hbV : b.Valid capWU metaWU aggWitnessWU :=
    (UpgradeBlock.valid_iff _ _ _ _).mpr ⟨hbmem.1, hbwt⟩
  have hlin := UpgradeBlock.mixed_inputs_le_residual hcapOut hbV
  have hdiv : b.totalECDSA ≤ (capWU - outputWU) / ecdsaInputWU := by
    have h1 : ecdsaInputWU * b.totalECDSA ≤ capWU - outputWU := by omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < ecdsaInputWU)).mpr
      (by simpa [Nat.mul_comm] using h1)
  exact hdiv.trans hper

/-- Per-block discrete Schnorr cap when each block has weight budget `β * 4,000,000`: if every
block satisfies `weight ≤ capWU`, then `totalSchnorr ≤ (capWU - 176) / 168`. -/
theorem schnorr_blocks_ge_of_cap {metaWU aggWitnessWU uE uS capWU perBlk : ℕ}
    {s : FractionalBlockSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU uE uS)
    (hcap : s.bandwidth * (maxBlockWU : ℚ) ≤ (capWU : ℚ))
    (hper : (capWU - outputWU) / schnorrInputWU ≤ perBlk)
    (hcapOut : outputWU ≤ capWU) :
    uS ≤ perBlk * s.blocks.length := by
  rw [valid_iff] at h
  obtain ⟨_, _, hblks, _, hS⟩ := h
  refine hS.trans (sum_map_le_mul_length s.blocks UpgradeBlock.totalSchnorr perBlk fun b hb => ?_)
  have hbmem := hblks b hb
  have hbwt : b.weight metaWU aggWitnessWU ≤ capWU := Nat.cast_le.mp (hbmem.2.trans hcap)
  have hbV : b.Valid capWU metaWU aggWitnessWU :=
    (UpgradeBlock.valid_iff _ _ _ _).mpr ⟨hbmem.1, hbwt⟩
  have hlin := UpgradeBlock.mixed_inputs_le_residual hcapOut hbV
  have hdiv : b.totalSchnorr ≤ (capWU - outputWU) / schnorrInputWU := by
    have h1 : schnorrInputWU * b.totalSchnorr ≤ capWU - outputWU := by omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < schnorrInputWU)).mpr
      (by simpa [Nat.mul_comm] using h1)
  exact hdiv.trans hper

end FractionalBlockSchedule

/-! ### Exact June 2024 Bitcoin Results and Complete Table 1 (`tab:bandwidths`) -/

/-- Exact discrete minimum block count for June 2024 ECDSA UTXOs (`186,676,874` at `17,020`
per block): `10,968` blocks fall short by `1,514` UTXOs, while `10,969` blocks suffice. -/
theorem ecdsa_2024_min_blocks :
    10_968 * ecdsaMaxPerBlock < utxosJune2024 ∧
      utxosJune2024 ≤ 10_969 * ecdsaMaxPerBlock ∧
      (utxosJune2024 + ecdsaMaxPerBlock - 1) / ecdsaMaxPerBlock = 10_969 := by
  decide

/-- Every valid interleaved ECDSA schedule upgrading all `186,676,874` June 2024 UTXOs uses at
least `10,969` upgrade blocks. -/
theorem interleaved_ecdsa_2024_upgradeBlocks_ge {metaWU aggWitnessWU : ℕ}
    {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU utxosJune2024 0) :
    10_969 ≤ s.upgradeBlocks.length :=
  le_of_mul_ge_of_pred_lt (InterleavedSchedule.ecdsa_upgradeBlocks_ge h) (by decide)

/-- **Main Result — ECDSA Table 1 (`tab:bandwidths`, `main.tex:90-112, 194`) under Interleaved
Throttling (Model A)**: for any valid schedule upgrading all `186,676,874` June 2024 ECDSA UTXOs,
elapsed downtime strictly exceeds every ECDSA lower bound in Table 1 (`25%, 50%, 75%, 100%` in
both hours and days). -/
theorem interleaved_ecdsa_2024_table1 {metaWU aggWitnessWU : ℕ} {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU utxosJune2024 0) :
    (s.bandwidth = 1 / 4 →
      (731183 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (30466 : ℚ) / 100 < blocksToDays s.totalBlocks) ∧
    (s.bandwidth = 1 / 2 →
      (365592 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (15233 : ℚ) / 100 < blocksToDays s.totalBlocks) ∧
    (s.bandwidth = 3 / 4 →
      (243728 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (10155 : ℚ) / 100 < blocksToDays s.totalBlocks) ∧
    (s.bandwidth = 1 →
      (182796 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (7616 : ℚ) / 100 < blocksToDays s.totalBlocks) := by
  have hm := interleaved_ecdsa_2024_upgradeBlocks_ge h
  have hhr := InterleavedSchedule.hours_ge_of_upgradeBlocks_ge h hm
  have hday := blocksToDays_eq_hours_div_24 s.totalBlocks
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hβ <;> rw [hβ] at hhr <;> rw [hday] <;>
    constructor <;> linarith

/-- **Main Result — ECDSA Table 1 (`tab:bandwidths`) under Per-Block Fractional Throttling
(Model B)**: every valid fractional-block schedule upgrading all `186,676,874` June 2024 ECDSA
UTXOs strictly exceeds all 8 ECDSA lower bounds in Table 1. -/
theorem fractional_ecdsa_2024_table1 {metaWU aggWitnessWU : ℕ} {s : FractionalBlockSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU utxosJune2024 0) :
    (s.bandwidth = 1 / 4 →
      (731183 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (30466 : ℚ) / 100 < blocksToDays s.blocks.length) ∧
    (s.bandwidth = 1 / 2 →
      (365592 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (15233 : ℚ) / 100 < blocksToDays s.blocks.length) ∧
    (s.bandwidth = 3 / 4 →
      (243728 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (10155 : ℚ) / 100 < blocksToDays s.blocks.length) ∧
    (s.bandwidth = 1 →
      (182796 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (7616 : ℚ) / 100 < blocksToDays s.blocks.length) := by
  have hday := blocksToDays_eq_hours_div_24 s.blocks.length
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hβ
    have hcov := FractionalBlockSchedule.ecdsa_blocks_ge_of_cap (capWU := 1_000_000)
      (perBlk := 4_254) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 43_883 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (43_883 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith
  · intro hβ
    have hcov := FractionalBlockSchedule.ecdsa_blocks_ge_of_cap (capWU := 2_000_000)
      (perBlk := 8_509) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 21_939 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (21_939 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith
  · intro hβ
    have hcov := FractionalBlockSchedule.ecdsa_blocks_ge_of_cap (capWU := 3_000_000)
      (perBlk := 12_765) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 14_625 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (14_625 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith
  · intro hβ
    have hcov := FractionalBlockSchedule.ecdsa_blocks_ge_of_cap (capWU := 4_000_000)
      (perBlk := 17_020) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 10_969 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (10_969 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith

/-- **Formalization Note 1 (Subsection 4.2, `main.tex:210`) — Counterexample to 7,841 blocks at
23,807 UTXOs/block**: `7,841 * 23,807 = 186,670,687 < 186,676,874` (a shortfall of `6,187` UTXOs),
so no valid schedule at `23,807` UTXOs/block (`metaWU = 34`, `aggWitnessWU = 67`) can upgrade all
June 2024 UTXOs in `≤ 7,841` upgrade blocks. -/
theorem schnorr_7841_blocks_insufficient_at_23807 :
    7_841 * schnorrMaxPerBlockWithMeta < utxosJune2024 ∧
      utxosJune2024 - 7_841 * schnorrMaxPerBlockWithMeta = 6_187 ∧
      ∀ s : InterleavedSchedule,
        s.Valid maxBlockWU singleTxMetadataWU witnessWU 0 utxosJune2024 →
        ¬ s.upgradeBlocks.length ≤ 7_841 := by
  refine ⟨by decide, by decide, ?_⟩
  intro s hs hle
  have hge : 7_842 ≤ s.upgradeBlocks.length :=
    le_of_mul_ge_of_pred_lt (InterleavedSchedule.schnorr_upgradeBlocks_ge_with_meta hs) (by decide)
  omega

/-- Sharp repair for Subsection 4.2 (`main.tex:210`) retaining `34`-WU tx metadata (`23,807`
UTXOs/block): the exact minimum upgrade-block count is `7,842` (`1,307` hours exact). -/
theorem schnorr_2024_min_blocks_with_meta :
    7_841 * schnorrMaxPerBlockWithMeta < utxosJune2024 ∧
      utxosJune2024 ≤ 7_842 * schnorrMaxPerBlockWithMeta ∧
      (utxosJune2024 + schnorrMaxPerBlockWithMeta - 1) / schnorrMaxPerBlockWithMeta = 7_842 ∧
      blocksToHours 7_842 = 1307 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [blocksToHours_eq_div]
  norm_num

/-- Under metadata-omitted Schnorr capacity (`23,808` UTXOs/block, consistent with `main.tex:180`),
the exact minimum upgrade-block count is `7,841` (`7,841 / 6 > 1306.80` hours). -/
theorem schnorr_2024_min_blocks_no_meta :
    7_840 * schnorrMaxPerBlockNoMeta < utxosJune2024 ∧
      utxosJune2024 ≤ 7_841 * schnorrMaxPerBlockNoMeta ∧
      (utxosJune2024 + schnorrMaxPerBlockNoMeta - 1) / schnorrMaxPerBlockNoMeta = 7_841 := by
  decide

/-- Every valid interleaved Schnorr schedule upgrading `utxosJune2024` UTXOs (even at `metaWU = 0`
and `aggWitnessWU = 0`) uses at least `7,841` upgrade blocks. -/
theorem interleaved_schnorr_2024_upgradeBlocks_ge {metaWU aggWitnessWU : ℕ}
    {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU 0 utxosJune2024) :
    7_841 ≤ s.upgradeBlocks.length :=
  le_of_mul_ge_of_pred_lt (InterleavedSchedule.schnorr_upgradeBlocks_ge_no_meta h) (by decide)

/-- **Main Result — Taproot Schnorr Table 1 (`tab:bandwidths`, `main.tex:90-112, 210`) under
Interleaved Throttling (Model A)**: for any valid schedule upgrading all `186,676,874` June 2024
Schnorr UTXOs (under either metadata convention), elapsed downtime strictly exceeds all 8 Schnorr
lower bounds in Table 1. -/
theorem interleaved_schnorr_2024_table1 {metaWU aggWitnessWU : ℕ} {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU 0 utxosJune2024) :
    (s.bandwidth = 1 / 4 →
      (522718 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (21780 : ℚ) / 100 < blocksToDays s.totalBlocks) ∧
    (s.bandwidth = 1 / 2 →
      (261359 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (10890 : ℚ) / 100 < blocksToDays s.totalBlocks) ∧
    (s.bandwidth = 3 / 4 →
      (174239 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (7260 : ℚ) / 100 < blocksToDays s.totalBlocks) ∧
    (s.bandwidth = 1 →
      (130680 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
        (5445 : ℚ) / 100 < blocksToDays s.totalBlocks) := by
  have hm := interleaved_schnorr_2024_upgradeBlocks_ge h
  have hhr := InterleavedSchedule.hours_ge_of_upgradeBlocks_ge h hm
  have hday := blocksToDays_eq_hours_div_24 s.totalBlocks
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hβ <;> rw [hβ] at hhr <;> rw [hday] <;>
    constructor <;> linarith

/-- **Main Result — Taproot Schnorr Table 1 (`tab:bandwidths`) under Per-Block Fractional
Throttling (Model B)**: every valid fractional-block schedule upgrading all `186,676,874`
June 2024 Schnorr UTXOs (under either metadata convention) strictly exceeds all 8 Schnorr lower
bounds in Table 1. -/
theorem fractional_schnorr_2024_table1 {metaWU aggWitnessWU : ℕ} {s : FractionalBlockSchedule}
    (h : s.Valid maxBlockWU metaWU aggWitnessWU 0 utxosJune2024) :
    (s.bandwidth = 1 / 4 →
      (522718 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (21780 : ℚ) / 100 < blocksToDays s.blocks.length) ∧
    (s.bandwidth = 1 / 2 →
      (261359 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (10890 : ℚ) / 100 < blocksToDays s.blocks.length) ∧
    (s.bandwidth = 3 / 4 →
      (174239 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (7260 : ℚ) / 100 < blocksToDays s.blocks.length) ∧
    (s.bandwidth = 1 →
      (130680 : ℚ) / 100 < blocksToHours s.blocks.length ∧
        (5445 : ℚ) / 100 < blocksToDays s.blocks.length) := by
  have hday := blocksToDays_eq_hours_div_24 s.blocks.length
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hβ
    have hcov := FractionalBlockSchedule.schnorr_blocks_ge_of_cap (capWU := 1_000_000)
      (perBlk := 5_951) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 31_369 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (31_369 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith
  · intro hβ
    have hcov := FractionalBlockSchedule.schnorr_blocks_ge_of_cap (capWU := 2_000_000)
      (perBlk := 11_903) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 15_684 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (15_684 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith
  · intro hβ
    have hcov := FractionalBlockSchedule.schnorr_blocks_ge_of_cap (capWU := 3_000_000)
      (perBlk := 17_856) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 10_455 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (10_455 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith
  · intro hβ
    have hcov := FractionalBlockSchedule.schnorr_blocks_ge_of_cap (capWU := 4_000_000)
      (perBlk := 23_808) h (by rw [hβ]; norm_num) (by decide) (by decide)
    have hlen : 7_841 ≤ s.blocks.length := le_of_mul_ge_of_pred_lt hcov (by decide)
    have hlenQ : (7_841 : ℚ) ≤ (s.blocks.length : ℚ) := Nat.cast_le.mpr hlen
    rw [hday, blocksToHours_eq_div]
    constructor <;> linarith

/-- **Exact 2-decimal rounding correspondence for all 16 entries of Table 1 (`tab:bandwidths`)**:
every ECDSA and Schnorr entry in Table 1 lies within `1/200` (`0.005`) of the continuous-capacity
relaxation formula `w * 186,676,874 / (6 * β * (4,000,000 - 176))` (and divided by `24` for
days). -/
theorem table1_continuous_rounding_exact :
    (|ecdsaContinuousHours utxosJune2024 maxBlockWU (1 / 4) - 731183 / 100| ≤ 1 / 200 ∧
      |ecdsaContinuousDays utxosJune2024 maxBlockWU (1 / 4) - 30466 / 100| ≤ 1 / 200) ∧
    (|ecdsaContinuousHours utxosJune2024 maxBlockWU (1 / 2) - 365592 / 100| ≤ 1 / 200 ∧
      |ecdsaContinuousDays utxosJune2024 maxBlockWU (1 / 2) - 15233 / 100| ≤ 1 / 200) ∧
    (|ecdsaContinuousHours utxosJune2024 maxBlockWU (3 / 4) - 243728 / 100| ≤ 1 / 200 ∧
      |ecdsaContinuousDays utxosJune2024 maxBlockWU (3 / 4) - 10155 / 100| ≤ 1 / 200) ∧
    (|ecdsaContinuousHours utxosJune2024 maxBlockWU 1 - 182796 / 100| ≤ 1 / 200 ∧
      |ecdsaContinuousDays utxosJune2024 maxBlockWU 1 - 7616 / 100| ≤ 1 / 200) ∧
    (|schnorrContinuousHours utxosJune2024 maxBlockWU (1 / 4) - 522718 / 100| ≤ 1 / 200 ∧
      |schnorrContinuousDays utxosJune2024 maxBlockWU (1 / 4) - 21780 / 100| ≤ 1 / 200) ∧
    (|schnorrContinuousHours utxosJune2024 maxBlockWU (1 / 2) - 261359 / 100| ≤ 1 / 200 ∧
      |schnorrContinuousDays utxosJune2024 maxBlockWU (1 / 2) - 10890 / 100| ≤ 1 / 200) ∧
    (|schnorrContinuousHours utxosJune2024 maxBlockWU (3 / 4) - 174239 / 100| ≤ 1 / 200 ∧
      |schnorrContinuousDays utxosJune2024 maxBlockWU (3 / 4) - 7260 / 100| ≤ 1 / 200) ∧
    (|schnorrContinuousHours utxosJune2024 maxBlockWU 1 - 130680 / 100| ≤ 1 / 200 ∧
      |schnorrContinuousDays utxosJune2024 maxBlockWU 1 - 5445 / 100| ≤ 1 / 200) := by
  simp only [ecdsaContinuousDays_eq, schnorrContinuousDays_eq, ecdsaContinuousHours_eq,
    schnorrContinuousHours_eq]
  norm_num

/-! ### Partial Taproot Adoption (< 1%) and Non-Tightness Comparisons -/

/-- Section 3 (`main.tex:90`) & Subsection 4.2 (`main.tex:206, 210`): when at most `1%` of the
`186,676,874` UTXOs are Taproot Schnorr-enabled, any full-bandwidth (`β = 1`) interleaved upgrade
schedule still requires strictly more than `1,822.74` hours (`> 75.94` days). -/
theorem partial_taproot_under_one_percent_hours {metaWU aggWitnessWU uE uS : ℕ}
    {s : InterleavedSchedule}
    (htot : uE + uS = utxosJune2024)
    (hp : 100 * uS ≤ utxosJune2024)
    (hβ : s.bandwidth = 1)
    (h : s.Valid maxBlockWU metaWU aggWitnessWU uE uS) :
    (182274 : ℚ) / 100 < blocksToHours s.totalBlocks ∧
      (7594 : ℚ) / 100 < blocksToDays s.totalBlocks := by
  have hU : 0 < uE + uS := by rw [htot]; decide
  have hmix := InterleavedSchedule.mixed_hours_ge (by decide : outputWU < maxBlockWU) hU h
  rw [htot, hβ] at hmix
  simp only [ecdsaContinuousHours_eq, schnorrContinuousHours_eq] at hmix
  have hpQ : (uS : ℚ) / (utxosJune2024 : ℚ) ≤ 1 / 100 := by
    have h1 : (100 : ℚ) * (uS : ℚ) ≤ (utxosJune2024 : ℚ) := by exact_mod_cast hp
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < utxosJune2024) (by norm_num : (0 : ℚ) < 100)]
    linarith
  have hday := blocksToDays_eq_hours_div_24 s.totalBlocks
  have hEgtS :
      (schnorrInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU)) ≤
      (ecdsaInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU)) := by
    norm_num
  have hstep :
      (1 - (1 : ℚ) / 100) *
          ((ecdsaInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU))) +
        ((1 : ℚ) / 100) *
          ((schnorrInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU))) ≤
      (1 - (uS : ℚ) / (utxosJune2024 : ℚ)) *
          ((ecdsaInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU))) +
        ((uS : ℚ) / (utxosJune2024 : ℚ)) *
          ((schnorrInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU))) := by
    nlinarith
  have hnum : (182274 : ℚ) / 100 <
      (1 - (1 : ℚ) / 100) *
          ((ecdsaInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU))) +
        ((1 : ℚ) / 100) *
          ((schnorrInputWU * (utxosJune2024 : ℚ)) / (6 * 1 * ((maxBlockWU : ℚ) - outputWU))) := by
    norm_num
  have hfinal : (182274 : ℚ) / 100 < blocksToHours s.totalBlocks := by linarith
  exact ⟨hfinal, by rw [hday]; linarith⟩

/-- Non-tightness witness 1 (`main.tex:117, 185`): packing `186,676,874` single-input
single-output transactions (`445` WU each, at most `8,988` per block) requires at least `20,770`
blocks (`> 3,461.66` hours, `> 144.23` days), strictly more than the `10,969`-block batched lower
bound. -/
theorem oneInOneOut_2024_min_blocks {bins : List (List ℕ)}
    (h : IsPacking maxBlockWU (List.replicate utxosJune2024 singleInOutTxWU) bins) :
    20_770 ≤ bins.length ∧
      (346166 : ℚ) / 100 < blocksToHours bins.length ∧
      (14423 : ℚ) / 100 < blocksToDays bins.length := by
  have hlen : 20_770 ≤ bins.length :=
    le_of_mul_ge_of_pred_lt (UpgradeBlock.oneInOneOut_isPacking_count_le h) (by decide)
  have hlenQ : (20_770 : ℚ) ≤ (bins.length : ℚ) := Nat.cast_le.mpr hlen
  refine ⟨hlen, ?_, ?_⟩
  · rw [blocksToHours_eq_div]; linarith
  · rw [blocksToDays_eq_div]; linarith

/-- Non-tightness witness 2 (`main.tex:176, 182`): restoring the `320`-WU block header, `12`-WU
transaction counter, and `34`-WU transaction metadata increases the minimum June 2024 ECDSA block
count strictly from `10,969` to at least `10,970`. -/
theorem realistic_header_ecdsa_2024_min_blocks {s : InterleavedSchedule}
    (h : s.Valid maxBlockWU singleTxMetadataWU witnessWU utxosJune2024 0)
    (hhdr : ∀ blk ∈ s.upgradeBlocks, blockHeaderWU + txCounterMaxWU ≤ blk.headerWU) :
    10_970 ≤ s.upgradeBlocks.length := by
  rw [InterleavedSchedule.valid_iff] at h
  obtain ⟨_, _, _, hblks, hE, _⟩ := h
  have hsum := sum_map_le_mul_length s.upgradeBlocks UpgradeBlock.totalECDSA 17_018 fun b hb =>
    UpgradeBlock.ecdsa_block_capacity_le_with_header (hblks b hb) (hhdr b hb)
  exact le_of_mul_ge_of_pred_lt (hE.trans hsum) (by decide)

/-! ### Unconditional Non-Degenerate Bitcoin-Scale Joint-Hypothesis Witnesses -/

/-- Unconditional witness showing `InterleavedSchedule.Valid` for June 2024 ECDSA UTXOs at `100%`
bandwidth is inhabited by a concrete `10,969`-block schedule retaining `34`-WU tx metadata. -/
theorem interleaved_ecdsa_2024_witness :
    ∃ s : InterleavedSchedule,
      s.Valid maxBlockWU singleTxMetadataWU witnessWU utxosJune2024 0 ∧
        s.bandwidth = 1 ∧ s.totalBlocks = 10_969 ∧ s.upgradeBlocks.length = 10_969 := by
  obtain ⟨blk, hblkV, hblkE, _, _⟩ := UpgradeBlock.ecdsa_block_capacity_achievable_with_meta
  refine ⟨{ totalBlocks := 10_969
            upgradeBlocks := List.replicate 10_969 blk
            bandwidth := 1 }, ?_, rfl, rfl, List.length_replicate⟩
  rw [InterleavedSchedule.valid_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by omega⟩
  · simp only [List.length_replicate, one_mul, le_refl]
  · intro b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]
    exact hblkV
  · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, hblkE]
    decide

/-- Unconditional witness showing `InterleavedSchedule.Valid` for June 2024 Taproot Schnorr UTXOs
retaining `34`-WU tx metadata and `67`-WU aggregated witness is inhabited by a concrete
`7,842`-block schedule. -/
theorem interleaved_schnorr_2024_witness_with_meta :
    ∃ s : InterleavedSchedule,
      s.Valid maxBlockWU singleTxMetadataWU witnessWU 0 utxosJune2024 ∧
        s.bandwidth = 1 ∧ s.totalBlocks = 7_842 ∧ s.upgradeBlocks.length = 7_842 := by
  obtain ⟨blk, hblkV, _, hblkS, _⟩ := UpgradeBlock.schnorr_block_capacity_achievable_with_meta
  refine ⟨{ totalBlocks := 7_842
            upgradeBlocks := List.replicate 7_842 blk
            bandwidth := 1 }, ?_, rfl, rfl, List.length_replicate⟩
  rw [InterleavedSchedule.valid_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_, by omega, ?_⟩
  · simp only [List.length_replicate, one_mul, le_refl]
  · intro b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]
    exact hblkV
  · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, hblkS]
    decide

/-- Unconditional witness showing `FractionalBlockSchedule.Valid` for June 2024 ECDSA UTXOs at
`25%` per-block bandwidth is inhabited by a concrete `43,883`-block schedule. -/
theorem fractional_ecdsa_2024_quarter_witness :
    ∃ s : FractionalBlockSchedule,
      s.Valid maxBlockWU 0 witnessWU utxosJune2024 0 ∧
        s.bandwidth = 1 / 4 ∧ s.blocks.length = 43_883 := by
  let blk : UpgradeBlock :=
    { headerWU := 0, txs := [{ ecdsaInputs := 4_254, schnorrInputs := 0, outputs := 1 }] }
  refine ⟨{ blocks := List.replicate 43_883 blk, bandwidth := 1 / 4 }, ?_, rfl,
    List.length_replicate⟩
  rw [FractionalBlockSchedule.valid_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_, by omega⟩
  · intro b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]
    refine ⟨fun tx htx => ?_, ?_⟩
    · simp only [blk, List.mem_singleton] at htx
      subst htx
      simp [UpgradeTx.valid_iff]
    · have hw : blk.weight 0 witnessWU = 999_866 := by
        simp only [blk, UpgradeBlock.weight_mk, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, UpgradeTx.weight_mk]
        decide
      rw [hw]
      norm_num
  · have he : blk.totalECDSA = 4_254 := by simp [blk]
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, he]
    decide

end Papers.arxiv_2410_16965
