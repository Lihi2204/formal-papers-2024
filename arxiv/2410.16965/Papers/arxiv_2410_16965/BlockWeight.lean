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

public import CslibFrontier.Algorithms.Lean.BinPacking.Basic

import Mathlib.Tactic.Linarith

/-!
# SegWit Weight Accounting and Optimal Upgrade Block Packing

Formalizes Section 4 (`\label{sec:txtime}`, Tables 2 and 3, Subsection 4.1, and Subsection 4.2) of
Pont, Kearney, Moyler, and Perez-Delgado, *"Downtime Required for Bitcoin Quantum-Safety"*
(`arXiv:2410.16965`).

## Main definitions

* `SegWitTxBytes`: field-level byte breakdown of a SegWit Bitcoin transaction (Tables 2 and 3),
  together with `rawBytes`, `weightUnits`, and `metadataWU`.
* `singleInOutTx`: the 163-byte, 445-WU single-input single-output SegWit transaction of Table 3.
* `UpgradeTx` and `UpgradeBlock`: multi-transaction, multi-input upgrade blocks containing
  arbitrary mixtures of ECDSA inputs (`168 + 67 = 235` WU each) and Taproot Schnorr inputs
  (`168` WU each, sharing an aggregated witness per transaction), parameterized over transaction
  metadata and witness overhead.
* `UpgradeBlock.batchAll`: collapses all transactions in a block into a single 1-output
  transaction with zero header overhead.

## Main results

* `singleInOutTx_rawBytes`, `singleInOutTx_weightUnits`, `singleInOutTx_table3_cumulative`:
  exact verification of Table 2 and Table 3 (`163` bytes, `445` WU, cumulative `16, 18, 186,
  362, 429, 445`).
* `oneInOneOut_tx_count_le` and `oneInOneOut_tx_count_achievable`: at most `8,988` single-input
  single-output transactions fit in a `4,000,000`-WU block (Subsection 4.1).
* `UpgradeBlock.batchAll_weight_le`: batching all upgrade inputs into a single 1-output
  transaction minimizes block weight without changing upgraded UTXO counts.
* `ecdsa_block_capacity_le` and `ecdsa_block_capacity_achievable_with_meta`: every valid
  pure-ECDSA upgrade block upgrades at most `17,020` UTXOs, achieved both with and without the
  `34`-WU transaction metadata (Subsection 4.1); with realistic block-header overhead (`332` WU)
  and metadata (`34` WU), capacity drops to `17,018` (`ecdsa_block_capacity_le_with_header`).
* `schnorr_block_capacity_le_with_meta` and `schnorr_block_capacity_le_no_meta`: every valid
  pure-Schnorr block upgrades at most `23,807` UTXOs when `34`-WU transaction metadata and the
  `67`-WU aggregated witness are retained (Subsection 4.2), or at most `23,808` UTXOs when
  transaction metadata is omitted as in Section 4, both sharply achieved.
* `isPacking_marginalItems_of_valid_blocks` and `linear_capacity_of_valid_blocks`: bridges valid
  Bitcoin upgrade blocks to `Cslib.Algorithms.Lean.BinPacking.IsPacking`, proving the mixed
  linear capacity bound `235 * totalE + 168 * totalS ≤ (W - 176) * blks.length`.
-/

public section

namespace Papers.arxiv_2410_16965

open Cslib.Algorithms.Lean.BinPacking

/-! ### Protocol Constants (Section 4, Tables 2–3, Subsection 4.2) -/

/-- SegWit scale factor for the Version field (Table 2, `main.tex:136`). -/
abbrev versionScaleFactor : ℕ := 4

/-- SegWit scale factor for the Marker and Flag field (Table 2, `main.tex:137`). -/
abbrev markerFlagScaleFactor : ℕ := 1

/-- SegWit scale factor for the Input field (Table 2, `main.tex:138`). -/
abbrev inputScaleFactor : ℕ := 4

/-- SegWit scale factor for the Output field (Table 2, `main.tex:139`). -/
abbrev outputScaleFactor : ℕ := 4

/-- SegWit scale factor for the Witness Data field (Table 2, `main.tex:140`). -/
abbrev witnessScaleFactor : ℕ := 1

/-- SegWit scale factor for the Lock time field (Table 2, `main.tex:141`). -/
abbrev lockTimeScaleFactor : ℕ := 4

/-- Maximum Bitcoin block size in weight units (`4,000,000` WU; `main.tex:174`). -/
abbrev maxBlockWU : ℕ := 4_000_000

/-- Weight units reserved for the block header (`320` WU; `main.tex:176`). -/
abbrev blockHeaderWU : ℕ := 320

/-- Maximum weight units for the block transaction counter (`12` WU; `main.tex:176`). -/
abbrev txCounterMaxWU : ℕ := 12

/-- Weight units for a single transaction input (`42` bytes × `4` = `168` WU; Table 3). -/
abbrev inputWU : ℕ := 168

/-- Weight units for a single transaction output (`44` bytes × `4` = `176` WU; Table 3). -/
abbrev outputWU : ℕ := 176

/-- Weight units for a single witness structure (`67` bytes × `1` = `67` WU; Table 3). -/
abbrev witnessWU : ℕ := 67

/-- Weight units for single-transaction metadata: Version (`16`) + Marker/Flag (`2`) +
Lock time (`16`) = `34` WU (Table 3). -/
abbrev singleTxMetadataWU : ℕ := 34

/-- Marginal weight units per ECDSA UTXO input: input (`168`) + witness (`67`) = `235` WU. -/
abbrev ecdsaInputWU : ℕ := inputWU + witnessWU

/-- Marginal weight units per Taproot Schnorr UTXO input (`168` WU, with shared witness). -/
abbrev schnorrInputWU : ℕ := inputWU

/-- Total weight units of a single-input single-output SegWit transaction (`445` WU; Table 3). -/
abbrev singleInOutTxWU : ℕ := 445

/-- Number of UTXOs in circulation as of June 2024 (`186,676,874`; `main.tex:192`). -/
abbrev utxosJune2024 : ℕ := 186_676_874

/-- Bitcoin target blocktime in minutes (`10` minutes; `main.tex:57, 194`). -/
abbrev blockTimeMinutes : ℕ := 10

/-- Optimal per-block ECDSA UTXO upgrade capacity (`17,020`; `main.tex:187`). -/
abbrev ecdsaMaxPerBlock : ℕ := 17_020

/-- Per-block Taproot Schnorr capacity retaining `34`-WU tx metadata (`23,807`; `main.tex:210`). -/
abbrev schnorrMaxPerBlockWithMeta : ℕ := 23_807

/-- Per-block Taproot Schnorr capacity omitting `34`-WU tx metadata (`23,808`). -/
abbrev schnorrMaxPerBlockNoMeta : ℕ := 23_808

/-- Maximum number of 1-in-1-out (`445`-WU) transactions in a `4,000,000`-WU block
(`8,988`; `main.tex:185`). -/
abbrev oneInOneOutMaxPerBlock : ℕ := 8_988

/-! ### SegWit Field-Level Byte and Weight-Unit Accounting (Tables 2 and 3) -/

/-- Byte sizes of the six condensed fields of a SegWit Bitcoin transaction (Tables 2 and 3,
`main.tex:130-164`). -/
@[ext]
structure SegWitTxBytes where
  /-- Size in bytes of the transaction Version field. -/
  version : ℕ
  /-- Size in bytes of the SegWit Marker and Flag field. -/
  markerFlag : ℕ
  /-- Total size in bytes of the transaction Input field(s). -/
  inputs : ℕ
  /-- Total size in bytes of the transaction Output field(s). -/
  outputs : ℕ
  /-- Total size in bytes of the Witness Structure field(s). -/
  witness : ℕ
  /-- Size in bytes of the Lock time field. -/
  lockTime : ℕ
  deriving DecidableEq, Repr

namespace SegWitTxBytes

/-- Raw serialized transaction size in bytes. -/
def rawBytes (tx : SegWitTxBytes) : ℕ :=
  tx.version + tx.markerFlag + tx.inputs + tx.outputs + tx.witness + tx.lockTime

/-- Transaction weight in weight units (WU) using the SegWit scale factors of Table 2
(`main.tex:130-146`). -/
def weightUnits (tx : SegWitTxBytes) : ℕ :=
  versionScaleFactor * tx.version + markerFlagScaleFactor * tx.markerFlag +
    inputScaleFactor * tx.inputs + outputScaleFactor * tx.outputs +
    witnessScaleFactor * tx.witness + lockTimeScaleFactor * tx.lockTime

/-- Transaction metadata weight in WU (Version, Marker and Flag, and Lock time). -/
def metadataWU (tx : SegWitTxBytes) : ℕ :=
  versionScaleFactor * tx.version + markerFlagScaleFactor * tx.markerFlag +
    lockTimeScaleFactor * tx.lockTime

@[simp]
theorem rawBytes_mk (v mf i o w lt : ℕ) :
    rawBytes ⟨v, mf, i, o, w, lt⟩ = v + mf + i + o + w + lt := by
  simp [rawBytes]

@[simp]
theorem weightUnits_mk (v mf i o w lt : ℕ) :
    weightUnits ⟨v, mf, i, o, w, lt⟩ =
      4 * v + mf + 4 * i + 4 * o + w + 4 * lt := by
  simp [weightUnits]

@[simp]
theorem metadataWU_mk (v mf i o w lt : ℕ) :
    metadataWU ⟨v, mf, i, o, w, lt⟩ = 4 * v + mf + 4 * lt := by
  simp [metadataWU]

/-- Every SegWit transaction's weight in WU is at least its raw byte length. -/
theorem rawBytes_le_weightUnits (tx : SegWitTxBytes) : tx.rawBytes ≤ tx.weightUnits := by
  cases tx; simp only [rawBytes_mk, weightUnits_mk]; omega

/-- Every SegWit transaction's weight in WU is at most four times its raw byte length. -/
theorem weightUnits_le_four_mul_rawBytes (tx : SegWitTxBytes) :
    tx.weightUnits ≤ 4 * tx.rawBytes := by
  cases tx; simp only [rawBytes_mk, weightUnits_mk]; omega

/-- Decomposition of transaction weight into metadata, input/output, and witness weights. -/
theorem weightUnits_eq_decomp (tx : SegWitTxBytes) :
    tx.weightUnits = tx.metadataWU + 4 * tx.inputs + 4 * tx.outputs + tx.witness := by
  cases tx; simp only [weightUnits_mk, metadataWU_mk]; omega

end SegWitTxBytes

/-- Single-input single-output SegWit transaction from Table 3 (`main.tex:148-164`). -/
def singleInOutTx : SegWitTxBytes where
  version := 4
  markerFlag := 2
  inputs := 42
  outputs := 44
  witness := 67
  lockTime := 4

/-- Exact field byte lengths of the Table 3 transaction (`main.tex:154-159`). -/
theorem singleInOutTx_eq : singleInOutTx = ⟨4, 2, 42, 44, 67, 4⟩ := by
  simp [singleInOutTx]

/-- Table 3 / Subsection 4.1 (`main.tex:185`): the single-input single-output transaction has
total raw size `163` bytes. -/
theorem singleInOutTx_rawBytes : singleInOutTx.rawBytes = 163 := by
  simp [singleInOutTx]

/-- Table 3 / Subsection 4.1 (`main.tex:159, 185`): the single-input single-output transaction
has total weight `445` WU. -/
theorem singleInOutTx_weightUnits : singleInOutTx.weightUnits = singleInOutTxWU := by
  simp [singleInOutTx]

/-- Table 3 (`main.tex:154-159`): single-transaction metadata (Version `16` + Marker/Flag `2` +
Lock time `16`) equals `34` WU. -/
theorem singleInOutTx_metadataWU : singleInOutTx.metadataWU = singleTxMetadataWU := by
  simp [singleInOutTx]

/-- Table 3 (`main.tex:154-159`): exact per-field weight units and cumulative weight-unit totals
(`16, 18, 186, 362, 429, 445`). -/
theorem singleInOutTx_table3_cumulative :
    let wV := versionScaleFactor * singleInOutTx.version
    let wMF := markerFlagScaleFactor * singleInOutTx.markerFlag
    let wI := inputScaleFactor * singleInOutTx.inputs
    let wO := outputScaleFactor * singleInOutTx.outputs
    let wW := witnessScaleFactor * singleInOutTx.witness
    let wL := lockTimeScaleFactor * singleInOutTx.lockTime
    (wV = 16 ∧ wMF = 2 ∧ wI = 168 ∧ wO = 176 ∧ wW = 67 ∧ wL = 16) ∧
      (wV = 16 ∧ wV + wMF = 18 ∧ wV + wMF + wI = 186 ∧
        wV + wMF + wI + wO = 362 ∧ wV + wMF + wI + wO + wW = 429 ∧
        wV + wMF + wI + wO + wW + wL = 445) := by
  simp only [singleInOutTx]
  decide

/-! ### General Multi-Transaction Upgrade Block Model (Sections 4.1 and 4.2) -/

/-- A Bitcoin UTXO upgrade transaction spending `ecdsaInputs` ECDSA UTXOs and `schnorrInputs`
Taproot Schnorr UTXOs into `outputs` quantum-safe UTXO outputs. -/
@[ext]
structure UpgradeTx where
  /-- Number of ECDSA UTXO inputs upgraded in this transaction (`235` WU each). -/
  ecdsaInputs : ℕ
  /-- Number of Taproot Schnorr UTXO inputs upgraded in this transaction (`168` WU each). -/
  schnorrInputs : ℕ
  /-- Number of quantum-safe outputs created (`176` WU each). -/
  outputs : ℕ
  deriving DecidableEq, Repr

namespace UpgradeTx

/-- Total number of UTXOs upgraded by this transaction. -/
def totalInputs (tx : UpgradeTx) : ℕ :=
  tx.ecdsaInputs + tx.schnorrInputs

/-- A valid upgrade transaction creates at least one quantum-safe output (`main.tex:180, 185`). -/
def Valid (tx : UpgradeTx) : Prop :=
  1 ≤ tx.outputs

/-- Weight in WU of an upgrade transaction parameterized by per-transaction metadata weight
`metaWU` (either `0` when omitted per `main.tex:180` or `34` per Table 3) and aggregated Schnorr
witness weight `aggWitnessWU` (`67` per `main.tex:210` or `0` in the Table 1 relaxation). -/
def weight (metaWU aggWitnessWU : ℕ) (tx : UpgradeTx) : ℕ :=
  metaWU + ecdsaInputWU * tx.ecdsaInputs + schnorrInputWU * tx.schnorrInputs +
    (if 0 < tx.schnorrInputs then aggWitnessWU else 0) + outputWU * tx.outputs

@[simp]
theorem totalInputs_mk (e s o : ℕ) : totalInputs ⟨e, s, o⟩ = e + s := by
  simp [totalInputs]

theorem valid_iff (tx : UpgradeTx) : tx.Valid ↔ 1 ≤ tx.outputs := by
  simp [Valid]

@[simp]
theorem weight_mk (metaWU aggWitnessWU e s o : ℕ) :
    weight metaWU aggWitnessWU ⟨e, s, o⟩ =
      metaWU + ecdsaInputWU * e + schnorrInputWU * s +
        (if 0 < s then aggWitnessWU else 0) + outputWU * o := by
  simp [weight]

/-- Monotonicity of transaction weight in metadata and aggregated-witness overheads. -/
@[gcongr]
theorem weight_mono_overhead {m₁ m₂ a₁ a₂ : ℕ} (hm : m₁ ≤ m₂) (ha : a₁ ≤ a₂) (tx : UpgradeTx) :
    tx.weight m₁ a₁ ≤ tx.weight m₂ a₂ := by
  cases tx with
  | mk e s o =>
    simp only [weight_mk]
    split_ifs <;> omega

/-- A single-input single-output ECDSA upgrade transaction with `34`-WU metadata matches Table 3
(`445` WU). -/
theorem weight_singleInOut :
    ({ ecdsaInputs := 1, schnorrInputs := 0, outputs := 1 } : UpgradeTx).weight
      singleTxMetadataWU witnessWU = singleInOutTx.weightUnits := by
  rw [singleInOutTx_weightUnits, weight_mk]
  decide

/-- Every valid upgrade transaction has weight at least `235 * e + 168 * s + 176`. -/
theorem linear_plus_output_le_weight (metaWU aggWitnessWU : ℕ) {tx : UpgradeTx}
    (h : tx.Valid) :
    ecdsaInputWU * tx.ecdsaInputs + schnorrInputWU * tx.schnorrInputs + outputWU ≤
      tx.weight metaWU aggWitnessWU := by
  rw [valid_iff] at h
  cases tx with
  | mk e s o =>
    simp only [weight_mk] at *
    have hO : outputWU ≤ outputWU * o := Nat.le_mul_of_pos_right outputWU h
    split_ifs <;> omega

/-- Every valid upgrade transaction with at least one Schnorr input pays metadata, aggregated
witness, and at least one output in addition to its marginal input weights. -/
theorem linear_plus_full_overhead_le_weight (metaWU aggWitnessWU : ℕ) {tx : UpgradeTx}
    (h : tx.Valid) (hs : 0 < tx.schnorrInputs) :
    metaWU + ecdsaInputWU * tx.ecdsaInputs + schnorrInputWU * tx.schnorrInputs +
      aggWitnessWU + outputWU ≤ tx.weight metaWU aggWitnessWU := by
  rw [valid_iff] at h
  cases tx with
  | mk e s o =>
    simp only [weight_mk] at *
    have hO : outputWU ≤ outputWU * o := Nat.le_mul_of_pos_right outputWU h
    simp only [hs, ↓reduceIte]
    omega

end UpgradeTx

/-- A Bitcoin block carrying a list of upgrade transactions and a header/counter overhead. -/
@[ext]
structure UpgradeBlock where
  /-- Weight units consumed by block header and transaction counter (`0` in relaxed model,
  up to `320 + 12 = 332` WU in the real protocol; `main.tex:176`). -/
  headerWU : ℕ
  /-- Upgrade transactions included in the block. -/
  txs : List UpgradeTx
  deriving DecidableEq, Repr

namespace UpgradeBlock

/-- Total weight in WU of a block under overhead parameters `(metaWU, aggWitnessWU)`. -/
def weight (metaWU aggWitnessWU : ℕ) (blk : UpgradeBlock) : ℕ :=
  blk.headerWU + (blk.txs.map (UpgradeTx.weight metaWU aggWitnessWU)).sum

/-- Total ECDSA UTXO inputs upgraded in a block. -/
def totalECDSA (blk : UpgradeBlock) : ℕ :=
  (blk.txs.map UpgradeTx.ecdsaInputs).sum

/-- Total Taproot Schnorr UTXO inputs upgraded in a block. -/
def totalSchnorr (blk : UpgradeBlock) : ℕ :=
  (blk.txs.map UpgradeTx.schnorrInputs).sum

/-- Total UTXO inputs (ECDSA + Schnorr) upgraded in a block. -/
def totalInputs (blk : UpgradeBlock) : ℕ :=
  blk.totalECDSA + blk.totalSchnorr

/-- Validity of an upgrade block within weight capacity `W` and overhead parameters
`(metaWU, aggWitnessWU)`. -/
def Valid (W metaWU aggWitnessWU : ℕ) (blk : UpgradeBlock) : Prop :=
  (∀ tx ∈ blk.txs, tx.Valid) ∧ blk.weight metaWU aggWitnessWU ≤ W

/-- Collapse all transactions in a block into a single 1-output transaction with zero header
overhead (leaving an empty block empty), formalizing the optimal block construction of
Section 4 (`main.tex:178-187`). -/
def batchAll (blk : UpgradeBlock) : UpgradeBlock :=
  match blk.txs with
  | [] => { headerWU := 0, txs := [] }
  | _ :: _ =>
    { headerWU := 0
      txs := [{ ecdsaInputs := blk.totalECDSA, schnorrInputs := blk.totalSchnorr, outputs := 1 }] }

@[simp]
theorem weight_mk (metaWU aggWitnessWU h : ℕ) (ts : List UpgradeTx) :
    weight metaWU aggWitnessWU ⟨h, ts⟩ =
      h + (ts.map (UpgradeTx.weight metaWU aggWitnessWU)).sum := by
  simp [weight]

@[simp]
theorem totalECDSA_mk (h : ℕ) (ts : List UpgradeTx) :
    totalECDSA ⟨h, ts⟩ = (ts.map UpgradeTx.ecdsaInputs).sum := by
  simp [totalECDSA]

@[simp]
theorem totalSchnorr_mk (h : ℕ) (ts : List UpgradeTx) :
    totalSchnorr ⟨h, ts⟩ = (ts.map UpgradeTx.schnorrInputs).sum := by
  simp [totalSchnorr]

@[simp]
theorem totalInputs_eq (blk : UpgradeBlock) :
    blk.totalInputs = blk.totalECDSA + blk.totalSchnorr := by
  simp [totalInputs]

theorem valid_iff (W metaWU aggWitnessWU : ℕ) (blk : UpgradeBlock) :
    blk.Valid W metaWU aggWitnessWU ↔
      (∀ tx ∈ blk.txs, tx.Valid) ∧ blk.weight metaWU aggWitnessWU ≤ W := by
  simp [Valid]

/-- Monotonicity of block weight in metadata and aggregated-witness overheads. -/
@[gcongr]
theorem weight_mono_overhead {m₁ m₂ a₁ a₂ : ℕ} (hm : m₁ ≤ m₂) (ha : a₁ ≤ a₂)
    (blk : UpgradeBlock) : blk.weight m₁ a₁ ≤ blk.weight m₂ a₂ := by
  cases blk with
  | mk h ts =>
    simp only [weight_mk]
    have hsum :
        (ts.map (UpgradeTx.weight m₁ a₁)).sum ≤ (ts.map (UpgradeTx.weight m₂ a₂)).sum := by
      induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (UpgradeTx.weight_mono_overhead hm ha t) ih
    omega

/-- Omitting or reducing transaction overheads only relaxes block validity (Section 3,
`main.tex:117`; Section 4, `main.tex:182`). -/
theorem Valid.mono_overhead {W₁ W₂ m₁ m₂ a₁ a₂ : ℕ} {blk : UpgradeBlock}
    (hW : W₁ ≤ W₂) (hm : m₂ ≤ m₁) (ha : a₂ ≤ a₁) (h : blk.Valid W₁ m₁ a₁) :
    blk.Valid W₂ m₂ a₂ := by
  rw [valid_iff] at h ⊢
  exact ⟨h.1, (weight_mono_overhead hm ha blk).trans (h.2.trans hW)⟩

/-- Batching preserves the exact count of upgraded ECDSA inputs. -/
theorem batchAll_totalECDSA (blk : UpgradeBlock) :
    blk.batchAll.totalECDSA = blk.totalECDSA := by
  cases blk with
  | mk h ts =>
    cases ts with
    | nil => simp [batchAll]
    | cons t rest => simp [batchAll]

/-- Batching preserves the exact count of upgraded Schnorr inputs. -/
theorem batchAll_totalSchnorr (blk : UpgradeBlock) :
    blk.batchAll.totalSchnorr = blk.totalSchnorr := by
  cases blk with
  | mk h ts =>
    cases ts with
    | nil => simp [batchAll]
    | cons t rest => simp [batchAll]

/-- Helper bound for nonempty transaction lists: the sum of transaction weights is at least the
weight of a single batched 1-output transaction. -/
private theorem sum_weight_ge_batched (metaWU aggWitnessWU : ℕ) :
    ∀ (ts : List UpgradeTx), ts ≠ [] → (∀ tx ∈ ts, tx.Valid) →
      ({ ecdsaInputs := (ts.map UpgradeTx.ecdsaInputs).sum
         schnorrInputs := (ts.map UpgradeTx.schnorrInputs).sum
         outputs := 1 } : UpgradeTx).weight metaWU aggWitnessWU ≤
        (ts.map (UpgradeTx.weight metaWU aggWitnessWU)).sum
  | [], hne, _ => absurd rfl hne
  | [t], _, hval => by
    have ht : 1 ≤ t.outputs := (UpgradeTx.valid_iff t).mp (hval t (by simp))
    cases t with
    | mk e s o =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        UpgradeTx.weight_mk]
      have hO : outputWU * 1 ≤ outputWU * o := Nat.mul_le_mul_left outputWU ht
      omega
  | t :: u :: rest, _, hval => by
    have ih := sum_weight_ge_batched metaWU aggWitnessWU (u :: rest) (List.cons_ne_nil u rest)
      (fun x hx => hval x (List.mem_cons_of_mem t hx))
    have ht : 1 ≤ t.outputs := (UpgradeTx.valid_iff t).mp (hval t (List.mem_cons_self ..))
    have hO : outputWU ≤ outputWU * t.outputs := Nat.le_mul_of_pos_right outputWU ht
    simp only [List.map_cons, List.sum_cons, UpgradeTx.weight_mk] at ih ⊢
    cases t with
    | mk e s o =>
      simp only [UpgradeTx.weight_mk] at hO ⊢
      rw [Nat.mul_add ecdsaInputWU e, Nat.mul_add schnorrInputWU s]
      split_ifs at ih ⊢ <;> omega

/-- **Batching optimality** (`main.tex:178-187`): merging all transactions in any valid block into
a single 1-output transaction with zero header overhead cannot increase total block weight. -/
theorem batchAll_weight_le {W metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid W metaWU aggWitnessWU) :
    blk.batchAll.weight metaWU aggWitnessWU ≤ blk.weight metaWU aggWitnessWU := by
  rw [valid_iff] at h
  cases blk with
  | mk hdr ts =>
    cases ts with
    | nil => simp [batchAll]
    | cons t rest =>
      simp only [batchAll, weight_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.zero_add, totalECDSA_mk, totalSchnorr_mk]
      have hbat := sum_weight_ge_batched metaWU aggWitnessWU (t :: rest)
        (List.cons_ne_nil t rest) h.1
      simp only [List.map_cons, List.sum_cons] at hbat
      omega

/-- Batching preserves block validity. -/
theorem Valid.batchAll {W metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid W metaWU aggWitnessWU) :
    blk.batchAll.Valid W metaWU aggWitnessWU := by
  have hw := batchAll_weight_le h
  rw [valid_iff] at h ⊢
  refine ⟨?_, hw.trans h.2⟩
  cases blk with
  | mk hdr ts =>
    cases ts with
    | nil => simp [UpgradeBlock.batchAll]
    | cons t rest =>
      intro tx htx
      simp only [UpgradeBlock.batchAll, List.mem_singleton] at htx
      subst htx
      simp [UpgradeTx.valid_iff]

/-- Any valid block containing at least one UTXO upgrade satisfies the linear weight bound
`235 * totalECDSA + 168 * totalSchnorr + 176 ≤ weight`. -/
theorem mixed_weight_lower_bound {W metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid W metaWU aggWitnessWU) (hne : 0 < blk.totalInputs) :
    ecdsaInputWU * blk.totalECDSA + schnorrInputWU * blk.totalSchnorr + outputWU ≤
      blk.weight metaWU aggWitnessWU := by
  have htxs : blk.txs ≠ [] := by
    intro hemp
    cases blk with
    | mk hdr ts =>
      subst hemp
      simp [totalInputs, totalECDSA, totalSchnorr] at hne
  have hbat := batchAll_weight_le h
  cases blk with
  | mk hdr ts =>
    cases ts with
    | nil => exact absurd rfl htxs
    | cons t rest =>
      simp only [batchAll, weight_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.zero_add, UpgradeTx.weight_mk, totalECDSA_mk, totalSchnorr_mk,
        Nat.mul_one] at hbat ⊢
      split_ifs at hbat <;> omega

/-- Any valid block containing at least one Schnorr UTXO upgrade pays at least
`headerWU + metaWU + 235 * totalECDSA + 168 * totalSchnorr + aggWitnessWU + 176`. -/
theorem mixed_weight_lower_bound_with_schnorr {W metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid W metaWU aggWitnessWU) (hs : 0 < blk.totalSchnorr) :
    blk.headerWU + metaWU + ecdsaInputWU * blk.totalECDSA + schnorrInputWU * blk.totalSchnorr +
      aggWitnessWU + outputWU ≤ blk.weight metaWU aggWitnessWU := by
  have htxs : blk.txs ≠ [] := by
    intro hemp
    cases blk with
    | mk hdr ts =>
      subst hemp
      simp [totalSchnorr] at hs
  rw [valid_iff] at h
  cases blk with
  | mk hdr ts =>
    have hbat := sum_weight_ge_batched metaWU aggWitnessWU ts htxs h.1
    simp only [totalSchnorr_mk] at hs
    simp only [weight_mk, totalECDSA_mk, totalSchnorr_mk, UpgradeTx.weight_mk, hs,
      ↓reduceIte, Nat.mul_one] at hbat ⊢
    omega

/-- Any valid block containing at least one UTXO upgrade pays at least
`headerWU + metaWU + 235 * totalECDSA + 168 * totalSchnorr + 176`. -/
theorem mixed_weight_lower_bound_with_header {W metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid W metaWU aggWitnessWU) (hne : 0 < blk.totalInputs) :
    blk.headerWU + metaWU + ecdsaInputWU * blk.totalECDSA + schnorrInputWU * blk.totalSchnorr +
      outputWU ≤ blk.weight metaWU aggWitnessWU := by
  have htxs : blk.txs ≠ [] := by
    intro hemp
    cases blk with
    | mk hdr ts =>
      subst hemp
      simp [totalInputs, totalECDSA, totalSchnorr] at hne
  rw [valid_iff] at h
  cases blk with
  | mk hdr ts =>
    have hbat := sum_weight_ge_batched metaWU aggWitnessWU ts htxs h.1
    simp only [weight_mk, totalECDSA_mk, totalSchnorr_mk, UpgradeTx.weight_mk,
      Nat.mul_one] at hbat ⊢
    split_ifs at hbat <;> omega

/-- Relaxed per-block mixed-input linear bound (`main.tex:180, 210`): for any valid block within
capacity `W` (with `outputWU ≤ W`), `235 * totalECDSA + 168 * totalSchnorr ≤ W - 176`. -/
theorem mixed_inputs_le_residual {W metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (hW : outputWU ≤ W) (h : blk.Valid W metaWU aggWitnessWU) :
    ecdsaInputWU * blk.totalECDSA + schnorrInputWU * blk.totalSchnorr ≤ W - outputWU := by
  by_cases hne : 0 < blk.totalInputs
  · have hlb := mixed_weight_lower_bound h hne
    have hle := (valid_iff W metaWU aggWitnessWU blk).mp h |>.2
    omega
  · have h0 : blk.totalECDSA = 0 ∧ blk.totalSchnorr = 0 := by
      simp only [totalInputs_eq] at hne
      omega
    rw [h0.1, h0.2]
    omega

/-! ### Exact Per-Block Capacities and Sharpness (Subsections 4.1 and 4.2) -/

/-- Subsection 4.1 (`main.tex:185`): any block filled with single-input single-output transactions
(`445` WU each) within `4,000,000` WU holds at most `8,988` transactions. -/
theorem oneInOneOut_tx_count_le {blk : UpgradeBlock}
    (hvalid : blk.Valid maxBlockWU singleTxMetadataWU witnessWU)
    (h11 : ∀ tx ∈ blk.txs, tx.ecdsaInputs = 1 ∧ tx.schnorrInputs = 0 ∧ tx.outputs = 1) :
    blk.txs.length ≤ oneInOneOutMaxPerBlock := by
  have hle := (valid_iff maxBlockWU singleTxMetadataWU witnessWU blk).mp hvalid |>.2
  cases blk with
  | mk hdr ts =>
    have hsum : ∀ l : List UpgradeTx,
        (∀ tx ∈ l, tx.ecdsaInputs = 1 ∧ tx.schnorrInputs = 0 ∧ tx.outputs = 1) →
        singleInOutTxWU * l.length ≤
          (l.map (UpgradeTx.weight singleTxMetadataWU witnessWU)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons t rest ih =>
        intro hl
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
        have ht := hl t (List.mem_cons_self ..)
        have hw : t.weight singleTxMetadataWU witnessWU = singleInOutTxWU := by
          cases t with
          | mk e s o =>
            obtain ⟨rfl, rfl, rfl⟩ := ht
            rw [UpgradeTx.weight_mk]
            decide
        have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem t hx))
        omega
    have hts := hsum ts h11
    simp only [weight_mk] at hle
    dsimp only [maxBlockWU, singleInOutTxWU, oneInOneOutMaxPerBlock] at hle hts ⊢
    omega

/-- Sharpness of `oneInOneOut_tx_count_le` (`main.tex:185`): `8,988` single-input single-output
transactions fit in `3,999,660 ≤ 4,000,000` WU, while `8,989` would require `4,000,105` WU. -/
theorem oneInOneOut_tx_count_achievable :
    ∃ blk : UpgradeBlock,
      blk.Valid maxBlockWU singleTxMetadataWU witnessWU ∧
        blk.txs.length = oneInOneOutMaxPerBlock ∧
        blk.weight singleTxMetadataWU witnessWU = 3_999_660 ∧
        (∀ tx ∈ blk.txs, tx.ecdsaInputs = 1 ∧ tx.schnorrInputs = 0 ∧ tx.outputs = 1) := by
  let tx1 : UpgradeTx := { ecdsaInputs := 1, schnorrInputs := 0, outputs := 1 }
  have hw : tx1.weight singleTxMetadataWU witnessWU = singleInOutTxWU := by
    simp only [tx1, UpgradeTx.weight_mk]
    decide
  refine ⟨{ headerWU := 0, txs := List.replicate oneInOneOutMaxPerBlock tx1 }, ?_, ?_, ?_, ?_⟩
  · rw [valid_iff]
    refine ⟨?_, ?_⟩
    · intro tx htx
      rw [List.mem_replicate] at htx
      rw [htx.2]
      simp [UpgradeTx.valid_iff, tx1]
    · simp only [weight_mk, List.map_replicate, List.sum_replicate, nsmul_eq_mul, hw]
      decide
  · simp
  · simp only [weight_mk, List.map_replicate, List.sum_replicate, nsmul_eq_mul, hw]
    decide
  · intro tx htx
    rw [List.mem_replicate] at htx
    rw [htx.2]
    simp [tx1]

/-- Subsection 4.1 (`main.tex:187`): **ECDSA block capacity upper bound**. Every valid upgrade
block within `4,000,000` WU (under arbitrary header, metadata, and witness overheads and any
number of transactions) upgrades at most `17,020` ECDSA UTXOs. -/
theorem ecdsa_block_capacity_le {metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid maxBlockWU metaWU aggWitnessWU) :
    blk.totalECDSA ≤ ecdsaMaxPerBlock := by
  have hlin := mixed_inputs_le_residual (by decide : outputWU ≤ maxBlockWU) h
  dsimp only [ecdsaInputWU, inputWU, witnessWU, schnorrInputWU, maxBlockWU, outputWU,
    ecdsaMaxPerBlock] at hlin ⊢
  omega

/-- Helper constructing a valid single-transaction, single-output block achieving a given weight. -/
private theorem singleTx_block_achievable {metaWU aggWitnessWU e s w : ℕ}
    (hw :
      ({ headerWU := 0
         txs := [{ ecdsaInputs := e, schnorrInputs := s, outputs := 1 }] } : UpgradeBlock).weight
        metaWU aggWitnessWU = w)
    (hle : w ≤ maxBlockWU) :
    ∃ blk : UpgradeBlock,
      blk.Valid maxBlockWU metaWU aggWitnessWU ∧
        blk.totalECDSA = e ∧ blk.totalSchnorr = s ∧
        blk.weight metaWU aggWitnessWU = w := by
  refine ⟨{ headerWU := 0
            txs := [{ ecdsaInputs := e, schnorrInputs := s, outputs := 1 }] },
    ?_, by simp, by simp, hw⟩
  rw [valid_iff]
  refine ⟨fun tx htx => ?_, hw ▸ hle⟩
  simp only [List.mem_singleton] at htx
  subst htx
  simp [UpgradeTx.valid_iff]

/-- Sharpness of `ecdsa_block_capacity_le` omitting tx metadata (`main.tex:180, 187`): a single
1-output transaction upgrades `17,020` ECDSA UTXOs in `3,999,876 ≤ 4,000,000` WU. -/
theorem ecdsa_block_capacity_achievable_no_meta :
    ∃ blk : UpgradeBlock,
      blk.Valid maxBlockWU 0 witnessWU ∧
        blk.totalECDSA = ecdsaMaxPerBlock ∧
        blk.totalSchnorr = 0 ∧
        blk.weight 0 witnessWU = 3_999_876 :=
  singleTx_block_achievable (by
    simp only [weight_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      UpgradeTx.weight_mk]
    decide) (by decide)

/-- Sharpness of `ecdsa_block_capacity_le` retaining `34`-WU tx metadata: `17,020` ECDSA UTXOs
still fit in a single 1-output transaction (`3,999,910 ≤ 4,000,000` WU). -/
theorem ecdsa_block_capacity_achievable_with_meta :
    ∃ blk : UpgradeBlock,
      blk.Valid maxBlockWU singleTxMetadataWU witnessWU ∧
        blk.totalECDSA = ecdsaMaxPerBlock ∧
        blk.totalSchnorr = 0 ∧
        blk.weight singleTxMetadataWU witnessWU = 3_999_910 :=
  singleTx_block_achievable (by
    simp only [weight_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      UpgradeTx.weight_mk]
    decide) (by decide)

/-- Non-tightness under real protocol header overhead (`main.tex:176, 182`): restoring the
`320`-WU block header, `12`-WU transaction counter, and `34`-WU transaction metadata strictly
reduces per-block ECDSA capacity from `17,020` to at most `17,018`. -/
theorem ecdsa_block_capacity_le_with_header {aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid maxBlockWU singleTxMetadataWU aggWitnessWU)
    (hhdr : blockHeaderWU + txCounterMaxWU ≤ blk.headerWU) :
    blk.totalECDSA ≤ 17_018 := by
  by_cases hne : 0 < blk.totalInputs
  · have hlb := mixed_weight_lower_bound_with_header h hne
    have hle := (valid_iff maxBlockWU singleTxMetadataWU aggWitnessWU blk).mp h |>.2
    dsimp only [blockHeaderWU, txCounterMaxWU, singleTxMetadataWU, ecdsaInputWU, inputWU,
      witnessWU, schnorrInputWU, outputWU, maxBlockWU] at hhdr hlb hle
    omega
  · simp only [totalInputs_eq] at hne
    omega

/-- Subsection 4.2 (`main.tex:210`): **Taproot Schnorr block capacity upper bound (with `34`-WU
transaction metadata and `67`-WU aggregated witness)**. Every valid upgrade block within
`4,000,000` WU upgrades at most `23,807` Schnorr UTXOs. -/
theorem schnorr_block_capacity_le_with_meta {blk : UpgradeBlock}
    (h : blk.Valid maxBlockWU singleTxMetadataWU witnessWU) :
    blk.totalSchnorr ≤ schnorrMaxPerBlockWithMeta := by
  by_cases hs : 0 < blk.totalSchnorr
  · have hlb := mixed_weight_lower_bound_with_schnorr h hs
    have hle := (valid_iff maxBlockWU singleTxMetadataWU witnessWU blk).mp h |>.2
    dsimp only [singleTxMetadataWU, ecdsaInputWU, inputWU, witnessWU, schnorrInputWU, outputWU,
      maxBlockWU, schnorrMaxPerBlockWithMeta] at hlb hle ⊢
    omega
  · omega

/-- Sharpness of `schnorr_block_capacity_le_with_meta` (`main.tex:210`): `23,807` Schnorr UTXOs
fit in a single 1-output transaction with `34`-WU metadata and `67`-WU aggregated witness
(`3,999,853 ≤ 4,000,000` WU), whereas `23,808` requires `4,000,021 > 4,000,000` WU. -/
theorem schnorr_block_capacity_achievable_with_meta :
    ∃ blk : UpgradeBlock,
      blk.Valid maxBlockWU singleTxMetadataWU witnessWU ∧
        blk.totalECDSA = 0 ∧
        blk.totalSchnorr = schnorrMaxPerBlockWithMeta ∧
        blk.weight singleTxMetadataWU witnessWU = 3_999_853 :=
  singleTx_block_achievable (by
    simp only [weight_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      UpgradeTx.weight_mk]
    decide) (by decide)

/-- **Taproot Schnorr block capacity upper bound (omitting `34`-WU tx metadata, consistent with
`main.tex:180`)**: every valid upgrade block within `4,000,000` WU (even at `metaWU = 0` and
`aggWitnessWU = 0`) upgrades at most `23,808` Schnorr UTXOs. -/
theorem schnorr_block_capacity_le_no_meta {metaWU aggWitnessWU : ℕ} {blk : UpgradeBlock}
    (h : blk.Valid maxBlockWU metaWU aggWitnessWU) :
    blk.totalSchnorr ≤ schnorrMaxPerBlockNoMeta := by
  have hlin := mixed_inputs_le_residual (by decide : outputWU ≤ maxBlockWU) h
  dsimp only [ecdsaInputWU, inputWU, witnessWU, schnorrInputWU, maxBlockWU, outputWU,
    schnorrMaxPerBlockNoMeta] at hlin ⊢
  omega

/-- Sharpness of `schnorr_block_capacity_le_no_meta` with `67`-WU aggregated witness and omitted
tx metadata: `23,808` Schnorr UTXOs fit in `3,999,987 ≤ 4,000,000` WU. -/
theorem schnorr_block_capacity_achievable_no_meta :
    ∃ blk : UpgradeBlock,
      blk.Valid maxBlockWU 0 witnessWU ∧
        blk.totalECDSA = 0 ∧
        blk.totalSchnorr = schnorrMaxPerBlockNoMeta ∧
        blk.weight 0 witnessWU = 3_999_987 :=
  singleTx_block_achievable (by
    simp only [weight_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      UpgradeTx.weight_mk]
    decide) (by decide)

/-! ### Canonical Bin-Packing Bridge (`Cslib.Algorithms.Lean.BinPacking.IsPacking`) -/

/-- Marginal UTXO weight multiset for a single upgrade block: one copy of `235` per ECDSA input
and one copy of `168` per Schnorr input. -/
def marginalItems (blk : UpgradeBlock) : List ℕ :=
  List.replicate blk.totalECDSA ecdsaInputWU ++ List.replicate blk.totalSchnorr schnorrInputWU

@[simp]
theorem sum_marginalItems (blk : UpgradeBlock) :
    blk.marginalItems.sum =
      ecdsaInputWU * blk.totalECDSA + schnorrInputWU * blk.totalSchnorr := by
  simp [marginalItems, Nat.mul_comm]

private theorem flatten_marginalItems_perm (blks : List UpgradeBlock) :
    (blks.map marginalItems).flatten.Perm
      (List.replicate (blks.map totalECDSA).sum ecdsaInputWU ++
        List.replicate (blks.map totalSchnorr).sum schnorrInputWU) := by
  induction blks with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, marginalItems]
    have hstep :
        ((List.replicate b.totalECDSA ecdsaInputWU ++
            List.replicate b.totalSchnorr schnorrInputWU) ++
          (rest.map marginalItems).flatten).Perm
        ((List.replicate b.totalECDSA ecdsaInputWU ++
            List.replicate b.totalSchnorr schnorrInputWU) ++
          (List.replicate (rest.map totalECDSA).sum ecdsaInputWU ++
            List.replicate (rest.map totalSchnorr).sum schnorrInputWU)) :=
      List.Perm.append_left _ ih
    refine hstep.trans ?_
    rw [List.replicate_add, List.replicate_add]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc (List.replicate b.totalSchnorr schnorrInputWU),
      ← List.append_assoc (List.replicate (rest.map totalECDSA).sum ecdsaInputWU)]
    exact List.Perm.append_right _ List.perm_append_comm

/-- **Bin-packing bridge**: any list of valid upgrade blocks of capacity `W` (`outputWU ≤ W`)
induces a canonical `Cslib.Algorithms.Lean.BinPacking.IsPacking` of the marginal UTXO weights
into residual block capacity `W - outputWU`. -/
theorem isPacking_marginalItems_of_valid_blocks {W metaWU aggWitnessWU : ℕ}
    {blks : List UpgradeBlock} (hW : outputWU ≤ W)
    (hvalid : ∀ blk ∈ blks, blk.Valid W metaWU aggWitnessWU) :
    IsPacking (W - outputWU)
      (List.replicate (blks.map totalECDSA).sum ecdsaInputWU ++
        List.replicate (blks.map totalSchnorr).sum schnorrInputWU)
      (blks.map marginalItems) where
  perm := flatten_marginalItems_perm blks
  sum_le := by
    intro bin hbin
    rw [List.mem_map] at hbin
    obtain ⟨blk, hmem, rfl⟩ := hbin
    rw [sum_marginalItems]
    exact mixed_inputs_le_residual hW (hvalid blk hmem)

/-- **Universal mixed-UTXO volume bound** derived via `IsPacking.sum_le_mul_length`: across any
list of valid upgrade blocks of weight capacity `W` (`176 ≤ W`), the weighted UTXO count is
bounded by `(W - 176) * blks.length`. -/
theorem linear_capacity_of_valid_blocks {W metaWU aggWitnessWU : ℕ}
    {blks : List UpgradeBlock} (hW : outputWU ≤ W)
    (hvalid : ∀ blk ∈ blks, blk.Valid W metaWU aggWitnessWU) :
    ecdsaInputWU * (blks.map totalECDSA).sum + schnorrInputWU * (blks.map totalSchnorr).sum ≤
      (W - outputWU) * blks.length := by
  have hpack := isPacking_marginalItems_of_valid_blocks hW hvalid
  have hvol := hpack.sum_le_mul_length
  simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, List.length_map] at hvol
  linarith

/-- Bin-packing counting bound for single-input single-output (`445`-WU) transactions derived
directly from `Cslib.Algorithms.Lean.BinPacking.IsPacking.count_le_mul_length` (`main.tex:185`). -/
theorem oneInOneOut_isPacking_count_le {n : ℕ} {bins : List (List ℕ)}
    (h : IsPacking maxBlockWU (List.replicate n singleInOutTxWU) bins) :
    n ≤ oneInOneOutMaxPerBlock * bins.length := by
  have hmul : ∀ l : List ℕ, l.count singleInOutTxWU * singleInOutTxWU ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.count_cons, List.sum_cons, beq_iff_eq]
      split_ifs with hx
      · rw [hx, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_le_add_left ih _
      · rw [Nat.add_zero]
        exact ih.trans (Nat.le_add_left _ _)
  have hc := h.count_le_mul_length singleInOutTxWU (k := oneInOneOutMaxPerBlock) (by
    intro b hb
    have hmb := hmul b
    dsimp only [maxBlockWU, singleInOutTxWU, oneInOneOutMaxPerBlock] at hb hmb ⊢
    omega)
  rw [List.count_replicate] at hc
  simp only [beq_self_eq_true, ↓reduceIte] at hc
  exact hc

end UpgradeBlock

end Papers.arxiv_2410_16965
