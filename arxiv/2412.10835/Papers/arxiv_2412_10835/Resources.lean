module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Ozgur Cildiroglu, Oguz Yayla, "Qubit
   Optimized Quantum Implementation of SLIM", arXiv:2412.10835,
   https://arxiv.org/abs/2412.10835, DOI: https://doi.org/10.1088/1402-4896/ae1336. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10835.QuantumSLIM
import Mathlib.Tactic.FinCases
import Papers.arxiv_2412_10835.SboxBounds

/-!
# Quantum Resource Analysis for SLIM (Section 4, Tables 2 and 3)

This module formalizes the quantum gate-count, quantum-cost, circuit-depth, ancilla-vs-uncomputation
tradeoff, and Table 3 cipher comparison results from Section 4 (`main.tex:342-396`) of
H. O. Cildiroglu and O. Yayla, *Qubit Optimized Quantum Implementation of SLIM*
(`arXiv:2412.10835`).

## Main definitions

* `GateProfile`: `@[ext]` structure tracking `NOT`, `CNOT`, `CCNOT`, and sequential circuit depth,
  with derived `totalGates` and Shende–Markov `quantumCost` (`NOT = 1`, `CNOT = 1`, `CCNOT = 5`).
* `keySchedProfile`, `kspInitProfile`, `kspInvInitProfile`, `kspSchedProfile`,
  `kspInvSchedProfile`, `slimTotalProfile`: compositional layer-resource algebra parameterized by
  the S-box and `S⁻¹`-box profiles and whether `K_{i>5}` is duplicated in `KSP⁻¹_{i>5}`.
* `ancillaFreeQubits`, `ancillaCopyQubits`, `ancillaCopySlimCost`: general Feistel qubit-vs-ancilla
  formulas (`main.tex:248-250, 372`).
* `CipherBenchmark`, `table3Competitors`: benchmark metrics from Table 3 (`main.tex:377-395`).
* `sBoxInvDepth32Circuit`: re-scheduled `11`-gate cost-`27` `S⁻¹` circuit achieving exact ASAP
  quantum depth `32` (matching `table2SBoxInvProfile.depth`).

## Main results

* `table2_row_sBox`, `table2_row_sBoxInv`, `table2_row_keySched`, `table2_row_kspInit`,
  `table2_row_kspInvInit`, `table2_first5_cost_depth`, `table2_row_kspSched`,
  `table2_row_kspInvSched`, `table2_remaining27_cost_depth`, `table2_slim_totals`:
  exact derivation of every row and total in Table 2 and Section 4 (`1848` NOT, `9452` CNOT,
  `3184` CCNOT, `14484` total gates, `27220` cost, `4066` depth).
* `verifiedSlimProfile_matches_circuit`, `verifiedSlim_strictly_improves_table2`: exact match
  between the single-key-schedule resource profile and the verified 112-qubit circuit
  `slimQuantumCircuit` (`9482` gates, cost `17898 < 27220`, depth `≤ 3153 < 4066`), with exact
  reconciliation `27220 - 17898 = 9450 - 128`.
* `ancillaFree_qubit_savings`, `slim_ancilla_tradeoff`: general `(R - 1) * w` ancilla-qubit
  savings (`496` qubits saved for SLIM: `112` vs `608` qubits) and exact ancilla-based cost
  `13930 + 496 = 14426` (`main.tex:372`).
* `slim_qubits_lt_table3`: `112` qubits is strictly smaller than every competing block cipher
  implementation in Table 3 (`main.tex:377-395`).
* `evalBit_sBoxInvDepth32Circuit`, `ofRevCircuit_sBoxInvDepth32Circuit_eq`: verification of the
  depth-`32`, cost-`27` `S⁻¹` variant (`⟨2, 5, 4, 32⟩`).
* `one_le_notCount_of_evalBit_presentSboxInv`, `four_le_ccnotCount_of_evalBit_presentSboxInv`,
  `four_le_ccnotCount_of_evalBit_presentSbox`,
  `one_le_cnotCount_of_ccnotCount_le_four_presentSboxInv`,
  `twentyTwo_le_quantumCost_of_evalBit_presentSboxInv`,
  `three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv`,
  `three_le_cnotCount_of_ccnotCount_le_four_presentSbox`,
  `not_exists_revCircuit_4_2_4_presentSboxInv`, `not_exists_revCircuit_table2SBoxInvProfile`,
  `twentyFour_le_quantumCost_of_evalBit_presentSboxInv`: unconditional `RevCircuit 4` gate and
  quantum-cost lower bounds (`NOT ≥ 1`, `CCNOT ≥ 4`, `CNOT ≥ 3` at `CCNOT ≤ 4`, `cost ≥ 24`),
  ruling out any `(4, 2, 4)` realization of `presentSboxInv`.
-/

public section

namespace Papers.arxiv_2412_10835

open Cslib
open Cslib.BitString
open Cslib.Quantum

/-! ### Compositional Gate-Resource Algebra (`main.tex:345-372`) -/

/-- Resource profile of a reversible quantum circuit layer over `{NOT, CNOT, CCNOT, SWAP}`:
counts of `NOT`, `CNOT`, and `CCNOT` gates together with a sequential circuit depth bound. -/
@[ext]
structure GateProfile where
  /-- Number of `NOT` (`X`) gates. -/
  notGates : ℕ
  /-- Number of `CNOT` (`CX`) gates. -/
  cnotGates : ℕ
  /-- Number of Toffoli (`CCNOT` / `CCX`) gates. -/
  ccnotGates : ℕ
  /-- Quantum circuit depth (with `NOT`/`CNOT` depth `1`, Toffoli depth `7`, `SWAP` depth `0`). -/
  depth : ℕ
  deriving DecidableEq

namespace GateProfile

/-- Total NCT gate count `NOT + CNOT + CCNOT` (`main.tex:355`). -/
def totalGates (p : GateProfile) : ℕ :=
  p.notGates + p.cnotGates + p.ccnotGates

/-- Shende–Markov quantum cost `NOT + CNOT + 5 * CCNOT` (`main.tex:345`). -/
def quantumCost (p : GateProfile) : ℕ :=
  p.notGates + p.cnotGates + 5 * p.ccnotGates

/-- Sequential composition of two circuit layers (additive gates and sequential depth bound). -/
def seq (p q : GateProfile) : GateProfile where
  notGates := p.notGates + q.notGates
  cnotGates := p.cnotGates + q.cnotGates
  ccnotGates := p.ccnotGates + q.ccnotGates
  depth := p.depth + q.depth

/-- `k` parallel disjoint copies of a layer (gates scale by `k`, depth unchanged for `k > 0`). -/
def par (k : ℕ) (p : GateProfile) : GateProfile where
  notGates := k * p.notGates
  cnotGates := k * p.cnotGates
  ccnotGates := k * p.ccnotGates
  depth := if k = 0 then 0 else p.depth

/-- `k` sequential repetitions of a layer (all gates and depth scale by `k`). -/
def repeatSeq (k : ℕ) (p : GateProfile) : GateProfile where
  notGates := k * p.notGates
  cnotGates := k * p.cnotGates
  ccnotGates := k * p.ccnotGates
  depth := k * p.depth

/-- Resource profile extracted directly from a compiled `RevCircuit n`. -/
def ofRevCircuit {n : ℕ} (C : RevCircuit n) : GateProfile where
  notGates := RevCircuit.notCount C
  cnotGates := RevCircuit.cnotCount C
  ccnotGates := RevCircuit.ccnotCount C
  depth := RevCircuit.quantumDepth C

/-- `ofRevCircuit` preserves total NCT gate count. -/
@[simp]
theorem totalGates_ofRevCircuit {n : ℕ} (C : RevCircuit n) :
    (ofRevCircuit C).totalGates = RevCircuit.nctGateCount C := by
  rw [RevCircuit.nctGateCount_eq_sum]
  rfl

/-- `ofRevCircuit` preserves Shende–Markov quantum cost. -/
@[simp]
theorem quantumCost_ofRevCircuit {n : ℕ} (C : RevCircuit n) :
    (ofRevCircuit C).quantumCost = RevCircuit.quantumCost C := by
  rw [RevCircuit.quantumCost_eq_weighted_sum]
  rfl

/-- `quantumCost` is additive under sequential composition. -/
@[simp]
theorem quantumCost_seq (p q : GateProfile) :
    (seq p q).quantumCost = p.quantumCost + q.quantumCost := by
  simp only [seq, quantumCost]
  omega

/-- `totalGates` is additive under sequential composition. -/
@[simp]
theorem totalGates_seq (p q : GateProfile) :
    (seq p q).totalGates = p.totalGates + q.totalGates := by
  simp only [seq, totalGates]
  omega

/-- `quantumCost` scales linearly under sequential repetition. -/
@[simp]
theorem quantumCost_repeatSeq (k : ℕ) (p : GateProfile) :
    (repeatSeq k p).quantumCost = k * p.quantumCost := by
  cases p
  simp only [repeatSeq, quantumCost, Nat.mul_add, Nat.mul_left_comm]

/-- `totalGates` scales linearly under sequential repetition. -/
@[simp]
theorem totalGates_repeatSeq (k : ℕ) (p : GateProfile) :
    (repeatSeq k p).totalGates = k * p.totalGates := by
  cases p
  simp only [repeatSeq, totalGates, Nat.mul_add]

/-- A parallel layer of `k` disjoint CNOT gates (`k > 0` has depth `1`). -/
def cnotLayer (k : ℕ) : GateProfile :=
  ⟨0, k, 0, if k = 0 then 0 else 1⟩

end GateProfile

/-! ### Parametric SLIM Layer Resource Model (`main.tex:345-372`) -/

/-- One round of the `i > 5` 80-qubit key schedule `K_{i>5}`: `40` CNOTs + `10` parallel S-boxes
+ `40` CNOTs (`main.tex:263, 359, 371`). -/
def keySchedProfile (sBox : GateProfile) : GateProfile :=
  GateProfile.seq (GateProfile.seq (GateProfile.cnotLayer 40) (GateProfile.par 10 sBox))
    (GateProfile.cnotLayer 40)

/-- One round of `KSP_{i≤5}` including the `16` Feistel CNOTs (`main.tex:347, 360`):
`16` key-addition CNOTs + `4` parallel S-boxes + `0`-cost P-box + `16` Feistel CNOTs. -/
def kspInitProfile (sBox : GateProfile) : GateProfile :=
  GateProfile.seq (GateProfile.seq (GateProfile.cnotLayer 16) (GateProfile.par 4 sBox))
    (GateProfile.cnotLayer 16)

/-- One round of `KSP⁻¹_{i≤5}` (`main.tex:361`):
`0`-cost `P⁻¹`-box + `4` parallel `S⁻¹`-boxes + `16` un-key-addition CNOTs. -/
def kspInvInitProfile (sBoxInv : GateProfile) : GateProfile :=
  GateProfile.seq (GateProfile.par 4 sBoxInv) (GateProfile.cnotLayer 16)

/-- One round of `KSP_{i>5}` (`main.tex:362`): `K_{i>5}` followed by `KSP_{i≤5}`. -/
def kspSchedProfile (sBox : GateProfile) : GateProfile :=
  GateProfile.seq (keySchedProfile sBox) (kspInitProfile sBox)

/-- One round of `KSP⁻¹_{i>5}`: if `dupKey = true` (Table 2, `main.tex:363`), includes a second
`K_{i>5}` block; if `dupKey = false` (repaired `slimQuantumCircuit`), uses only `KSP⁻¹_{i≤5}`
because the 80-qubit key register already holds the current round subkey `K_i`. -/
def kspInvSchedProfile (sBox sBoxInv : GateProfile) (dupKey : Bool) : GateProfile :=
  if dupKey then GateProfile.seq (keySchedProfile sBox) (kspInvInitProfile sBoxInv)
  else kspInvInitProfile sBoxInv

/-- Total 32-round SLIM resource profile (`5` initial rounds + `27` key-scheduled rounds). -/
def slimTotalProfile (sBox sBoxInv : GateProfile) (dupKey : Bool) : GateProfile :=
  GateProfile.seq
    (GateProfile.repeatSeq 5 (GateProfile.seq (kspInitProfile sBox) (kspInvInitProfile sBoxInv)))
    (GateProfile.repeatSeq 27
      (GateProfile.seq (kspSchedProfile sBox) (kspInvSchedProfile sBox sBoxInv dupKey)))

/-! ### Exact Verification of Table 2 and Section 4 Numbers (`main.tex:347-372`) -/

/-- S-box profile in Table 2 and Section 4 (`2` NOT, `5` CNOT, `4` CCNOT, depth `33`;
`main.tex:357, 371`), matching `sBoxCircuit` identically. -/
def table2SBoxProfile : GateProfile := ⟨2, 5, 4, 33⟩

/-- `S⁻¹`-box resource specification tabulated in Table 2 and Section 4 (`4` NOT, `2` CNOT, `4`
CCNOT, `10` gates, cost `26`, depth `32`; `main.tex:358, 371`). Note that `FIGURE11b.png` is
absent from `.source/`; this `GateProfile` records the paper's tabulated parameters, while
`sBoxInvDepth32Circuit` realizes `presentSboxInv` at depth `32` with `11` gates (cost `27`), and
`not_exists_revCircuit_table2SBoxInvProfile`,
`three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv`, and
`twentyFour_le_quantumCost_of_evalBit_presentSboxInv` establish tight `RevCircuit 4` lower bounds
(`NOT ≥ 1`, `CCNOT ≥ 4`, `CNOT ≥ 3` at `CCNOT ≤ 4`, `quantumCost ≥ 24`). -/
def table2SBoxInvProfile : GateProfile := ⟨4, 2, 4, 32⟩

/-- `sBoxCircuit` matches `table2SBoxProfile` in every gate count and exact ASAP depth `33`. -/
theorem ofRevCircuit_sBoxCircuit_eq_table2 :
    GateProfile.ofRevCircuit sBoxCircuit = table2SBoxProfile := by
  ext <;> simp [GateProfile.ofRevCircuit, table2SBoxProfile]

/-- Table 2 Row 1 (`S`, `main.tex:357, 371`): `2` NOT, `5` CNOT, `4` CCNOT, `11` total, cost `27`,
depth `33`. -/
theorem table2_row_sBox :
    table2SBoxProfile.totalGates = 11 ∧
    table2SBoxProfile.quantumCost = 27 ∧
    table2SBoxProfile.depth = 33 := by
  decide

/-- Table 2 Row 2 (`S⁻¹`, `main.tex:358, 371`): arithmetic verification of the tabulated `10`-gate
profile (`4` NOT, `2` CNOT, `4` CCNOT, cost `26`, depth `32`). -/
theorem table2_row_sBoxInv :
    table2SBoxInvProfile.totalGates = 10 ∧
    table2SBoxInvProfile.quantumCost = 26 ∧
    table2SBoxInvProfile.depth = 32 := by
  decide

/-- Table 2 Row 3 (`K_{i>5}`, `main.tex:347, 359, 371`): per-round `(20, 130, 40)`, depth `35`,
and over `27` rounds total `5130` gates and cost `9450`. -/
theorem table2_row_keySched :
    let k1 := keySchedProfile table2SBoxProfile
    let k27 := GateProfile.repeatSeq 27 k1
    k1.notGates = 20 ∧ k1.cnotGates = 130 ∧ k1.ccnotGates = 40 ∧ k1.depth = 35 ∧
    k27.totalGates = 5130 ∧ k27.quantumCost = 9450 := by
  decide

/-- Table 2 Row 4 (`KSP_{i≤5}`, `main.tex:360`): per-round `(8, 52, 16)`, and over `5` rounds
total `380` gates and cost `700`. -/
theorem table2_row_kspInit :
    let p1 := kspInitProfile table2SBoxProfile
    let p5 := GateProfile.repeatSeq 5 p1
    p1.notGates = 8 ∧ p1.cnotGates = 52 ∧ p1.ccnotGates = 16 ∧
    p5.totalGates = 380 ∧ p5.quantumCost = 700 := by
  decide

/-- Table 2 Row 5 (`KSP⁻¹_{i≤5}`, `main.tex:361`): per-round `(16, 24, 16)`, and over `5` rounds
total `280` gates and cost `600`. -/
theorem table2_row_kspInvInit :
    let p1 := kspInvInitProfile table2SBoxInvProfile
    let p5 := GateProfile.repeatSeq 5 p1
    p1.notGates = 16 ∧ p1.cnotGates = 24 ∧ p1.ccnotGates = 16 ∧
    p5.totalGates = 280 ∧ p5.quantumCost = 600 := by
  decide

/-- Section 4 (`main.tex:347, 372`): combined cost (`1300`) and depth (`340`) of the first `5`
rounds (`i ≤ 5`). -/
theorem table2_first5_cost_depth :
    let r5 := GateProfile.repeatSeq 5
      (GateProfile.seq (kspInitProfile table2SBoxProfile) (kspInvInitProfile table2SBoxInvProfile))
    r5.quantumCost = 1300 ∧ r5.depth = 340 := by
  decide

/-- Table 2 Row 6 (`KSP_{i>5}`, `main.tex:362`): per-round `(28, 182, 56)`, and over `27` rounds
total `7182` gates and cost `13230`. -/
theorem table2_row_kspSched :
    let p1 := kspSchedProfile table2SBoxProfile
    let p27 := GateProfile.repeatSeq 27 p1
    p1.notGates = 28 ∧ p1.cnotGates = 182 ∧ p1.ccnotGates = 56 ∧
    p27.totalGates = 7182 ∧ p27.quantumCost = 13230 := by
  decide

/-- Table 2 Row 7 (`KSP⁻¹_{i>5}`, `main.tex:363`, with `dupKey = true`): per-round
`(36, 154, 56)`, and over `27` rounds total `6642` gates and cost `12690`. -/
theorem table2_row_kspInvSched :
    let p1 := kspInvSchedProfile table2SBoxProfile table2SBoxInvProfile true
    let p27 := GateProfile.repeatSeq 27 p1
    p1.notGates = 36 ∧ p1.cnotGates = 154 ∧ p1.ccnotGates = 56 ∧
    p27.totalGates = 6642 ∧ p27.quantumCost = 12690 := by
  decide

/-- Section 4 (`main.tex:347, 372`): combined cost (`25920`) and depth (`3726`) of the remaining
`27` rounds (`i > 5`) in Table 2's doubled-key-schedule accounting. -/
theorem table2_remaining27_cost_depth :
    let r27 := GateProfile.repeatSeq 27
      (GateProfile.seq (kspSchedProfile table2SBoxProfile)
        (kspInvSchedProfile table2SBoxProfile table2SBoxInvProfile true))
    r27.quantumCost = 25920 ∧ r27.depth = 3726 := by
  decide

/-- Table 2 Row 8 and Section 4 totals (`main.tex:155, 364, 372`):
`1848` NOT, `9452` CNOT, `3184` CCNOT, `14484` total gates, cost `27220`, depth `4066`. -/
theorem table2_slim_totals :
    let tot := slimTotalProfile table2SBoxProfile table2SBoxInvProfile true
    tot.notGates = 1848 ∧ tot.cnotGates = 9452 ∧ tot.ccnotGates = 3184 ∧
    tot.totalGates = 14484 ∧ tot.quantumCost = 27220 ∧ tot.depth = 4066 := by
  decide

/-! ### Reconciliation with the Verified 112-Qubit Circuit `slimQuantumCircuit` -/

/-- Exact profile predicted by the compositional algebra for our verified 112-qubit circuit
(`sBoxCircuit`, `sBoxInvCircuit`, and `dupKey = false`). -/
def verifiedSlimProfile : GateProfile :=
  slimTotalProfile (GateProfile.ofRevCircuit sBoxCircuit)
    (GateProfile.ofRevCircuit sBoxInvCircuit) false

/-- Every gate count, total, quantum cost, and depth bound of `slimQuantumCircuit` matches
`verifiedSlimProfile` identically. -/
theorem verifiedSlimProfile_matches_circuit :
    verifiedSlimProfile.notGates = RevCircuit.notCount slimQuantumCircuit ∧
    verifiedSlimProfile.cnotGates = RevCircuit.cnotCount slimQuantumCircuit ∧
    verifiedSlimProfile.ccnotGates = RevCircuit.ccnotCount slimQuantumCircuit ∧
    verifiedSlimProfile.totalGates = RevCircuit.nctGateCount slimQuantumCircuit ∧
    verifiedSlimProfile.quantumCost = RevCircuit.quantumCost slimQuantumCircuit ∧
    RevCircuit.quantumDepth slimQuantumCircuit ≤ verifiedSlimProfile.depth := by
  have hvals :
      verifiedSlimProfile.notGates = 1052 ∧
      verifiedSlimProfile.cnotGates = 6326 ∧
      verifiedSlimProfile.ccnotGates = 2104 ∧
      verifiedSlimProfile.totalGates = 9482 ∧
      verifiedSlimProfile.quantumCost = 17898 ∧
      verifiedSlimProfile.depth = 3153 := by
    simp only [verifiedSlimProfile, GateProfile.ofRevCircuit, notCount_sBoxCircuit,
      cnotCount_sBoxCircuit, ccnotCount_sBoxCircuit, quantumDepth_sBoxCircuit,
      notCount_sBoxInvCircuit, cnotCount_sBoxInvCircuit, ccnotCount_sBoxInvCircuit,
      quantumDepth_sBoxInvCircuit]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvals.1, notCount_slimQuantumCircuit]
  · rw [hvals.2.1, cnotCount_slimQuantumCircuit]
  · rw [hvals.2.2.1, ccnotCount_slimQuantumCircuit]
  · rw [hvals.2.2.2.1, nctGateCount_slimQuantumCircuit]
  · rw [hvals.2.2.2.2.1, quantumCost_slimQuantumCircuit]
  · rw [hvals.2.2.2.2.2]
    exact quantumDepth_slimQuantumCircuit_le

/-- Executing `K_{i>5}` once per round `i > 5` (instead of duplicating it inside `KSP⁻¹_{i>5}`)
strictly improves both quantum cost (`17898 < 27220`, net savings `9322 = 9450 - 128`) and
quantum depth (`≤ 3153 < 4066`) while keeping qubit count fixed at `112`. -/
theorem verifiedSlim_strictly_improves_table2 :
    let tab := slimTotalProfile table2SBoxProfile table2SBoxInvProfile true
    RevCircuit.quantumCost slimQuantumCircuit < tab.quantumCost ∧
    tab.quantumCost - RevCircuit.quantumCost slimQuantumCircuit = 27 * 350 - 32 * 4 ∧
    RevCircuit.quantumDepth slimQuantumCircuit < tab.depth := by
  have htab := table2_slim_totals
  have hcost := quantumCost_slimQuantumCircuit
  have hdepth := quantumDepth_slimQuantumCircuit_le
  dsimp only
  omega

/-! ### Ancilla-Free vs. Ancilla-Copy Feistel Qubit & Cost Tradeoff (`main.tex:248-250, 372`) -/

/-- Total qubits for an ancilla-free Feistel quantum circuit with half-block width `w` (`2w`-bit
block) and `k`-bit key (`main.tex:155, 250`). -/
def ancillaFreeQubits (w k : ℕ) : ℕ := 2 * w + k

/-- Total qubits for a naive copy-per-round ancilla-based Feistel quantum circuit over `R` rounds
allocating `w` fresh ancilla qubits before each of the `R - 1` round transitions
(`main.tex:248, 372`). -/
def ancillaCopyQubits (w k R : ℕ) : ℕ := 2 * w + k + (R - 1) * w

/-- Eliminating per-round ancilla copies via `KSP⁻¹` uncomputation saves `(R - 1) * w` qubits. -/
theorem ancillaFree_qubit_savings (w k R : ℕ) :
    ancillaCopyQubits w k R - ancillaFreeQubits w k = (R - 1) * w := by
  simp [ancillaCopyQubits, ancillaFreeQubits]

/-- Quantum cost of the ancilla-based SLIM implementation (`main.tex:372`): forward `KSP` layers
across all 32 rounds plus `31 × 16 = 496` ancilla-copy CNOTs (omitting `KSP⁻¹`). -/
def ancillaCopySlimCost (sBox : GateProfile) : ℕ :=
  (GateProfile.repeatSeq 5 (kspInitProfile sBox)).quantumCost +
  (GateProfile.repeatSeq 27 (kspSchedProfile sBox)).quantumCost +
  (32 - 1) * 16

/-- Exact Section 4 ancilla-vs-ancilla-free comparison for SLIM (`main.tex:155, 248-250, 372`):
1. Ancilla-free SLIM uses `112` qubits (`32` block + `80` key, `0` ancillas).
2. The ancilla-copy alternative requires `608` qubits (saving `496` qubits via `KSP⁻¹`).
3. Forward `KSP` cost is `700 + 13230 = 13930`, ancilla-copy CNOT overhead is `496`, and total
   ancilla-based cost is `14426`. -/
theorem slim_ancilla_tradeoff :
    ancillaFreeQubits 16 80 = 112 ∧
    ancillaCopyQubits 16 80 32 = 608 ∧
    ancillaCopyQubits 16 80 32 - ancillaFreeQubits 16 80 = 496 ∧
    (GateProfile.repeatSeq 5 (kspInitProfile table2SBoxProfile)).quantumCost +
      (GateProfile.repeatSeq 27 (kspSchedProfile table2SBoxProfile)).quantumCost = 13930 ∧
    ancillaCopySlimCost table2SBoxProfile = 14426 := by
  decide

/-! ### Table 3 Benchmark Comparison (`main.tex:377-395`) -/

/-- Quantum implementation resource record from Table 3 (`main.tex:377-395`). -/
@[ext]
structure CipherBenchmark where
  /-- Total qubits required by the quantum implementation. -/
  qubits : ℕ
  /-- Plaintext / ciphertext block size in bits. -/
  blockBits : ℕ
  /-- Key length in bits. -/
  keyBits : ℕ
  /-- Total `NOT` gates. -/
  notGates : ℕ
  /-- Total `CNOT` gates. -/
  cnotGates : ℕ
  /-- Total `CCNOT` (Toffoli) gates. -/
  ccnotGates : ℕ
  /-- Reported quantum circuit depth. -/
  depth : ℕ
  /-- Reported quantum cost. -/
  cost : ℕ
  deriving DecidableEq

/-- Competing lightweight block-cipher quantum implementations listed in Table 3
(`main.tex:384-391`): SIMON (64/128), SIMON (128/128), RECTANGLE (64/80), LBLOCK (64/80),
LiCi (64/128), PUFFIN (64/128), PRINT (48/80), and SM4 (32/128). -/
def table3Competitors : List CipherBenchmark :=
  [ ⟨192, 64, 128, 1216, 7396, 1408, 2643, 15652⟩,
    ⟨256, 128, 128, 4224, 17152, 4352, 8427, 43136⟩,
    ⟨144, 64, 80, 567, 4964, 2000, 226, 15531⟩,
    ⟨144, 64, 80, 877, 16747, 14280, 1740, 89024⟩,
    ⟨192, 64, 128, 379, 12900, 8624, 1210, 56399⟩,
    ⟨192, 64, 128, 620, 3136, 3584, 353, 21676⟩,
    ⟨128, 48, 80, 154, 3840, 2304, 336, 15514⟩,
    ⟨260, 32, 128, 8750, 134912, 26624, 20480, 276782⟩ ]

/-- Headline comparison (`main.tex:155, 377-395, 399`): SLIM's ancilla-free quantum implementation
uses `112` qubits, which is strictly fewer than every competing block cipher implementation in
Table 3 (the next smallest being PRINT at `128` qubits). -/
theorem slim_qubits_lt_table3 :
    ∀ b ∈ table3Competitors, ancillaFreeQubits 16 80 < b.qubits := by
  decide

/-- Every competing cipher in Table 3 uses at least `blockBits + keyBits` qubits (matching the
ancilla-free lower bound, with SM4 using `100` ancilla qubits). -/
theorem table3_qubits_ge_block_add_key :
    ∀ b ∈ table3Competitors, b.blockBits + b.keyBits ≤ b.qubits := by
  decide

/-! ### Depth-32 `S⁻¹` Circuit and Lower Bounds for Table 2 Row 2 (`main.tex:358, 371`) -/

private theorem forall_bitString4_res {P : BitString 4 → Prop}
    (h : ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3]) (x : BitString 4) : P x := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact h (x 0) (x 1) (x 2) (x 3)

/-- Re-scheduled variant of `sBoxInvCircuit` commuting `.x 2` earlier and ordering `.cx 1 3` before
`.cx 0 3`: computes `presentSboxInv` with `2` NOT, `5` CNOT, `4` CCNOT (`11` gates, cost `27`)
and exact ASAP quantum depth `32`, matching `table2SBoxInvProfile.depth = 32` (`main.tex:371`). -/
def sBoxInvDepth32Circuit : RevCircuit 4 :=
  [ .ccx 1 3 2 (by decide) (by decide) (by decide), .cx 2 0 (by decide),
    .cx 1 3 (by decide), .cx 0 3 (by decide),
    .ccx 0 3 1 (by decide) (by decide) (by decide), .x 2,
    .ccx 1 2 3 (by decide) (by decide) (by decide), .cx 3 2 (by decide),
    .cx 3 1 (by decide), .ccx 1 2 3 (by decide) (by decide) (by decide), .x 0 ]

/-- `sBoxInvDepth32Circuit` computes the exact inverse 4-bit PRESENT / SLIM S-box on every basis
string. -/
theorem evalBit_sBoxInvDepth32Circuit (x : BitString 4) :
    RevCircuit.evalBit sBoxInvDepth32Circuit x = presentSboxInv x := by
  have h : presentSbox (RevCircuit.evalBit sBoxInvDepth32Circuit x) = x := by
    refine forall_bitString4_res
      (P := fun y ↦ presentSbox (RevCircuit.evalBit sBoxInvDepth32Circuit y) = y) ?_ x
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> funext i <;> fin_cases i <;> decide
  calc
    RevCircuit.evalBit sBoxInvDepth32Circuit x
        = presentSboxInv (presentSbox (RevCircuit.evalBit sBoxInvDepth32Circuit x)) :=
          (presentSboxInv_presentSbox _).symm
    _ = presentSboxInv x := by rw [h]

/-- `sBoxInvDepth32Circuit` realizes `presentSboxInv` on `Cslib.Quantum.Qubits 4`. -/
theorem toQuantumCircuit_sBoxInvDepth32Circuit_eval_ket (x : BitString 4) :
    (RevCircuit.toQuantumCircuit sBoxInvDepth32Circuit).eval (ket x) =
      ket (presentSboxInv x) := by
  rw [RevCircuit.toQuantumCircuit_eval_ket, evalBit_sBoxInvDepth32Circuit]

/-- `sBoxInvDepth32Circuit` has resource profile `⟨2, 5, 4, 32⟩` (`11` gates, cost `27`, exact ASAP
depth `32` matching `table2SBoxInvProfile.depth`). -/
theorem ofRevCircuit_sBoxInvDepth32Circuit_eq :
    GateProfile.ofRevCircuit sBoxInvDepth32Circuit = ⟨2, 5, 4, 32⟩ ∧
    (GateProfile.ofRevCircuit sBoxInvDepth32Circuit).depth = table2SBoxInvProfile.depth := by
  refine ⟨?_, ?_⟩
  · ext
    · simp [GateProfile.ofRevCircuit, sBoxInvDepth32Circuit]
    · simp [GateProfile.ofRevCircuit, sBoxInvDepth32Circuit]
    · simp [GateProfile.ofRevCircuit, sBoxInvDepth32Circuit]
    · change RevCircuit.quantumDepth sBoxInvDepth32Circuit = 32
      decide
  · change RevCircuit.quantumDepth sBoxInvDepth32Circuit = 32
    decide

private def zeroBS4 : BitString 4 := fun _ ↦ false

private theorem nct_evalBit_x {n : ℕ} (t : Fin n) (v : Fin n → Bool) :
    (NctSwapGate.x t).evalBit v = Function.update v t (!v t) := rfl

private theorem nct_evalBit_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Fin n → Bool) :
    (NctSwapGate.cx c t h).evalBit v = Function.update v t (v t ^^ v c) := rfl

private theorem nct_evalBit_ccx {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t)
    (h₂ : c₂ ≠ t) (v : Fin n → Bool) :
    (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂).evalBit v =
      Function.update v t (v t ^^ (v c₁ && v c₂)) := rfl

private theorem nct_evalBit_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) (v : Fin n → Bool) :
    (NctSwapGate.swap a b h).evalBit v = v ∘ Equiv.swap a b := rfl

private theorem evalBit_preserves_zero_of_notCount_zero (C : RevCircuit 4)
    (hnot : RevCircuit.notCount C = 0) :
    RevCircuit.evalBit C zeroBS4 = zeroBS4 := by
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C g ih =>
    rw [RevCircuit.notCount_append] at hnot
    have hC : RevCircuit.notCount C = 0 := by omega
    have hg : RevCircuit.notCount [g] = 0 := by omega
    rw [RevCircuit.evalBit_append, ih hC, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
    cases g with
    | x t => simp [RevCircuit.notCount_cons_x] at hg
    | cx c t h =>
      funext i
      by_cases hi : i = t <;> simp [nct_evalBit_cx, zeroBS4, hi]
    | ccx c₁ c₂ t _ _ _ =>
      funext i
      by_cases hi : i = t <;> simp [nct_evalBit_ccx, zeroBS4, hi]
    | swap a b _ =>
      funext i
      simp [nct_evalBit_swap, zeroBS4]

/-- Any `RevCircuit 4` computing `presentSboxInv` requires at least `1` `NOT` gate. -/
theorem one_le_notCount_of_evalBit_presentSboxInv (C : RevCircuit 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    1 ≤ RevCircuit.notCount C := by
  by_contra hlt
  have hz : RevCircuit.notCount C = 0 := by omega
  have hev := evalBit_preserves_zero_of_notCount_zero C hz
  have h0 : RevCircuit.evalBit sBoxInvDepth32Circuit zeroBS4 0 = true := by decide
  rw [evalBit_sBoxInvDepth32Circuit, ← hC zeroBS4, hev] at h0
  exact absurd h0 (by decide)

private def xor4 (f : Fin 4 → Bool) : Bool :=
  f 0 ^^ f 1 ^^ f 2 ^^ f 3

private def deriv2 (f : BitString 4 → Bool) (a b : BitString 4) : Bool :=
  f zeroBS4 ^^ f a ^^ f b ^^ f (fun i ↦ a i ^^ b i)

private theorem deriv2_proj (i : Fin 4) (a b : BitString 4) :
    deriv2 (fun x ↦ x i) a b = false := by
  dsimp only [deriv2, zeroBS4]
  cases a i <;> cases b i <;> rfl

private theorem deriv2_not (f : BitString 4 → Bool) (a b : BitString 4) :
    deriv2 (fun x ↦ !(f x)) a b = deriv2 f a b := by
  dsimp only [deriv2]
  cases f zeroBS4 <;> cases f a <;> cases f b <;> cases f (fun i ↦ a i ^^ b i) <;> rfl

private theorem deriv2_xor (f g : BitString 4 → Bool) (a b : BitString 4) :
    deriv2 (fun x ↦ f x ^^ g x) a b = (deriv2 f a b ^^ deriv2 g a b) := by
  dsimp only [deriv2]
  cases f zeroBS4 <;> cases f a <;> cases f b <;> cases f (fun i ↦ a i ^^ b i) <;>
    cases g zeroBS4 <;> cases g a <;> cases g b <;> cases g (fun i ↦ a i ^^ b i) <;> rfl

private theorem deriv2_and_const (c : Bool) (f : BitString 4 → Bool) (a b : BitString 4) :
    deriv2 (fun x ↦ c && f x) a b = (c && deriv2 f a b) := by
  cases c <;> simp [deriv2]

private theorem deriv2_xor4 (m : BitString 4) (f : Fin 4 → BitString 4 → Bool)
    (a b : BitString 4) :
    deriv2 (fun x ↦ xor4 fun i ↦ m i && f i x) a b =
      xor4 fun i ↦ m i && deriv2 (f i) a b := by
  simp only [xor4, deriv2_xor, deriv2_and_const]

private def listXor : List Bool → List (BitString 4 → BitString 4 → Bool) →
    BitString 4 → BitString 4 → Bool
  | [], _, _, _ => false
  | _, [], _, _ => false
  | true :: cs, d :: ds, a, b => d a b ^^ listXor cs ds a b
  | false :: cs, _ :: ds, a, b => listXor cs ds a b

private def zipXor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x ^^ y) :: zipXor xs ys

private theorem zipXor_length (xs ys : List Bool) :
    (zipXor xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipXor]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipXor]
    | cons y ys => simp [zipXor, ih, Nat.succ_min_succ]

private theorem listXor_zipXor (xs ys : List Bool) (B : List (BitString 4 → BitString 4 → Bool))
    (hx : xs.length = B.length) (hy : ys.length = B.length) (a b : BitString 4) :
    listXor (zipXor xs ys) B a b = (listXor xs B a b ^^ listXor ys B a b) := by
  induction B generalizing xs ys with
  | nil =>
    cases xs <;> cases ys <;> simp_all [zipXor, listXor]
  | cons d ds ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        cases x <;> cases y
        · simp [zipXor, listXor, ih xs ys hx hy]
        · simp [zipXor, listXor, ih xs ys hx hy, Bool.xor_left_comm]
        · simp [zipXor, listXor, ih xs ys hx hy]
        · simp [zipXor, listXor, ih xs ys hx hy]
          cases d a b <;> cases listXor xs ds a b <;> cases listXor ys ds a b <;> rfl

private theorem listXor_append_false (xs : List Bool) (B : List (BitString 4 → BitString 4 → Bool))
    (d : BitString 4 → BitString 4 → Bool) (hx : xs.length = B.length) (a b : BitString 4) :
    listXor (xs ++ [false]) (B ++ [d]) a b = listXor xs B a b := by
  induction B generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hx
  | cons d₀ ds ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      cases x <;> simp [listXor, ih xs hx]

private theorem listXor_append_true (xs : List Bool) (B : List (BitString 4 → BitString 4 → Bool))
    (d : BitString 4 → BitString 4 → Bool) (hx : xs.length = B.length) (a b : BitString 4) :
    listXor (xs ++ [true]) (B ++ [d]) a b = (listXor xs B a b ^^ d a b) := by
  induction B generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [listXor]
    | cons _ _ => simp at hx
  | cons d₀ ds ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      cases x <;> simp [listXor, ih xs hx]

private def countTrue : List Bool → ℕ
  | [] => 0
  | true :: xs => countTrue xs + 1
  | false :: xs => countTrue xs

private theorem countTrue_append (xs ys : List Bool) :
    countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih => cases x <;> simp [countTrue, ih, Nat.add_right_comm]

private theorem countTrue_eq_zero_iff (xs : List Bool) :
    countTrue xs = 0 ↔ ∀ j : ℕ, xs.getD j false = false := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih =>
    cases x
    · simp only [countTrue, ih]
      constructor
      · intro h j
        cases j with
        | zero => rfl
        | succ k => exact h k
      · intro h k
        exact h (k + 1)
    · simp only [countTrue, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff, not_forall]
      exact ⟨0, by simp⟩

private def countTrue4 (m : BitString 4) : ℕ :=
  (if m 0 then 1 else 0) + (if m 1 then 1 else 0) +
    (if m 2 then 1 else 0) + (if m 3 then 1 else 0)

private theorem exists_false_of_countTrue4_le_three (m : BitString 4) (h : countTrue4 m ≤ 3) :
    ∃ v : Fin 4, m v = false := by
  by_cases h0 : m 0
  · by_cases h1 : m 1
    · by_cases h2 : m 2
      · by_cases h3 : m 3
        · simp [countTrue4, h0, h1, h2, h3] at h
        · exact ⟨3, Bool.eq_false_iff.mpr h3⟩
      · exact ⟨2, Bool.eq_false_iff.mpr h2⟩
    · exact ⟨1, Bool.eq_false_iff.mpr h1⟩
  · exact ⟨0, Bool.eq_false_iff.mpr h0⟩

private theorem revCircuit_deriv2_rep (C : RevCircuit 4) :
    ∃ (B : List (BitString 4 → BitString 4 → Bool)) (M : Fin 4 → List Bool),
      B.length = RevCircuit.ccnotCount C ∧
      (∀ i, (M i).length = B.length) ∧
      (∀ i a b, deriv2 (fun x ↦ RevCircuit.evalBit C x i) a b = listXor (M i) B a b) := by
  induction C using List.reverseRecOn with
  | nil =>
    refine ⟨[], fun _ ↦ [], RevCircuit.ccnotCount_nil.symm, fun _ ↦ rfl, fun i a b ↦ ?_⟩
    simpa [listXor] using deriv2_proj i a b
  | append_singleton C g ih =>
    obtain ⟨B, M, hlen, hM, hrep⟩ := ih
    cases g with
    | x t =>
      refine ⟨B, M, ?_, hM, fun i a b ↦ ?_⟩
      · simpa [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_x,
          RevCircuit.ccnotCount_nil] using hlen
      · simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        by_cases hi : i = t
        · subst hi
          simp only [nct_evalBit_x, Function.update_self]
          rw [deriv2_not, hrep i a b]
        · simp only [nct_evalBit_x, Function.update_of_ne hi]
          exact hrep i a b
    | cx c t h =>
      refine ⟨B, fun i ↦ if i = t then zipXor (M t) (M c) else M i, ?_, ?_, fun i a b ↦ ?_⟩
      · simpa [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_cx,
          RevCircuit.ccnotCount_nil] using hlen
      · intro i
        dsimp only
        split_ifs
        · rw [zipXor_length, hM t, hM c, min_self]
        · exact hM i
      · simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        by_cases hi : i = t
        · subst hi
          simp only [nct_evalBit_cx, Function.update_self, ↓reduceIte]
          rw [deriv2_xor, hrep i a b, hrep c a b, listXor_zipXor _ _ _ (hM i) (hM c)]
        · simp only [nct_evalBit_cx, Function.update_of_ne hi, hi, ↓reduceIte]
          exact hrep i a b
    | swap a b hab =>
      refine ⟨B, fun i ↦ M (Equiv.swap a b i), ?_, fun i ↦ hM _, fun i x y ↦ ?_⟩
      · simpa [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_swap,
          RevCircuit.ccnotCount_nil] using hlen
      · simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        exact hrep (Equiv.swap a b i) x y
    | ccx c₁ c₂ t _ _ _ =>
      let d : BitString 4 → BitString 4 → Bool :=
        deriv2 (fun x ↦ RevCircuit.evalBit C x c₁ && RevCircuit.evalBit C x c₂)
      refine ⟨B ++ [d], fun i ↦ M i ++ [decide (i = t)], ?_, fun i ↦ ?_, fun i a b ↦ ?_⟩
      · simp [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_ccx,
          RevCircuit.ccnotCount_nil, hlen]
      · simp [hM i]
      · simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        by_cases hi : i = t
        · subst hi
          simp only [nct_evalBit_ccx, Function.update_self, decide_true]
          rw [deriv2_xor, hrep i a b, listXor_append_true _ _ _ (hM i)]
        · simp only [nct_evalBit_ccx, Function.update_of_ne hi, hi, decide_false]
          rw [listXor_append_false _ _ _ (hM i)]
          exact hrep i a b

private theorem xor4_xor (f g : Fin 4 → Bool) :
    xor4 (fun i ↦ f i ^^ g i) = (xor4 f ^^ xor4 g) := by
  simp only [xor4]
  cases f 0 <;> cases g 0 <;> cases f 1 <;> cases g 1 <;>
    cases f 2 <;> cases g 2 <;> cases f 3 <;> cases g 3 <;> rfl

private theorem xor4_and_right (f : Fin 4 → Bool) (c : Bool) :
    xor4 (fun i ↦ f i && c) = (xor4 f && c) := by
  cases c <;> simp [xor4]

private theorem xor4_listXor_eq_false (B : List (BitString 4 → BitString 4 → Bool))
    (M : Fin 4 → List Bool) (hM : ∀ i, (M i).length = B.length) (m : BitString 4)
    (hm : ∀ j : Fin B.length, xor4 (fun i ↦ m i && (M i).getD j.val false) = false)
    (a b : BitString 4) :
    xor4 (fun i ↦ if m i then listXor (M i) B a b else false) = false := by
  induction B generalizing M with
  | nil =>
    have h0 : M 0 = [] := List.eq_nil_of_length_eq_zero (hM 0)
    have h1 : M 1 = [] := List.eq_nil_of_length_eq_zero (hM 1)
    have h2 : M 2 = [] := List.eq_nil_of_length_eq_zero (hM 2)
    have h3 : M 3 = [] := List.eq_nil_of_length_eq_zero (hM 3)
    simp [xor4, listXor, h0, h1, h2, h3]
  | cons d ds ih =>
    have hcons : ∀ i : Fin 4, ∃ b₀ rest, M i = b₀ :: rest ∧ rest.length = ds.length := by
      intro i
      have hi := hM i
      cases hmi : M i with
      | nil => simp [hmi] at hi
      | cons b₀ rest =>
        simp only [hmi, List.length_cons, Nat.succ.injEq] at hi
        exact ⟨b₀, rest, rfl, hi⟩
    obtain ⟨b0, r0, h0, hr0⟩ := hcons 0
    obtain ⟨b1, r1, h1, hr1⟩ := hcons 1
    obtain ⟨b2, r2, h2, hr2⟩ := hcons 2
    obtain ⟨b3, r3, h3, hr3⟩ := hcons 3
    let M' : Fin 4 → List Bool := ![r0, r1, r2, r3]
    have hM' : ∀ i, (M' i).length = ds.length := by
      intro i
      fin_cases i <;> assumption
    have hm0 := hm ⟨0, by simp⟩
    have hm' : ∀ j : Fin ds.length,
        xor4 (fun i ↦ m i && (M' i).getD j.val false) = false := by
      intro j
      have hj := hm ⟨j.val + 1, by simp [j.isLt]⟩
      simpa [M', h0, h1, h2, h3, xor4] using hj
    have ihval := ih M' hM' hm'
    have hstep : ∀ (mi bi : Bool) (ri : List Bool),
        (if mi then listXor (bi :: ri) (d :: ds) a b else false) =
          (((mi && bi) && d a b) ^^ (if mi then listXor ri ds a b else false)) := by
      intro mi bi ri
      cases mi <;> cases bi <;> simp [listXor]
    have hfn : (fun i ↦ if m i then listXor (M i) (d :: ds) a b else false) =
        (fun i ↦ ((m i && ![b0, b1, b2, b3] i) && d a b) ^^
          (if m i then listXor (M' i) ds a b else false)) := by
      funext i
      fin_cases i
      · simpa [h0, M'] using hstep (m 0) b0 r0
      · simpa [h1, M'] using hstep (m 1) b1 r1
      · simpa [h2, M'] using hstep (m 2) b2 r2
      · simpa [h3, M'] using hstep (m 3) b3 r3
    have hhead : xor4 (fun i ↦ m i && ![b0, b1, b2, b3] i) = false := by
      have hg : ∀ i, (M i).getD 0 false = ![b0, b1, b2, b3] i := by
        intro i
        fin_cases i <;> simp [h0, h1, h2, h3]
      have hg' : (fun i ↦ m i && ![b0, b1, b2, b3] i) =
          (fun i ↦ m i && (M i).getD 0 false) := by
        funext i
        rw [hg i]
      rw [hg']
      exact hm0
    rw [hfn, xor4_xor, xor4_and_right, hhead, Bool.false_and, ihval]
    rfl

private def bs4 (n : ℕ) : BitString 4 :=
  ![decide (n % 2 = 1), decide ((n / 2) % 2 = 1),
    decide ((n / 4) % 2 = 1), decide ((n / 8) % 2 = 1)]

private theorem presentSboxInv_all_linComb_nonaffine :
    ∀ m : BitString 4, m ≠ zeroBS4 →
      ∃ a b : BitString 4,
        deriv2 (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i) a b = true := by
  intro m hm
  have hcheck : ∀ b0 b1 b2 b3 : Bool, (b0 || b1 || b2 || b3) = true →
      ∃ a b : Fin 16,
        deriv2 (fun x ↦ xor4 fun i ↦ ![b0, b1, b2, b3] i &&
          RevCircuit.evalBit sBoxInvDepth32Circuit x i) (bs4 a.val) (bs4 b.val) = true := by
    decide
  refine forall_bitString4_res (P := fun y ↦ y ≠ zeroBS4 →
    ∃ a b : BitString 4, deriv2 (fun x ↦ xor4 fun i ↦ y i && presentSboxInv x i) a b = true)
    ?_ m hm
  intro b0 b1 b2 b3 hne
  have hne' : (b0 || b1 || b2 || b3) = true := by
    by_contra hf
    apply hne
    funext i
    fin_cases i <;> revert hf <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  obtain ⟨a, b, hab⟩ := hcheck b0 b1 b2 b3 hne'
  refine ⟨bs4 a.val, bs4 b.val, ?_⟩
  simpa [evalBit_sBoxInvDepth32Circuit] using hab

private theorem xor4_sum_bool (m₁ m₂ : BitString 4) (f : Fin 4 → Bool) :
    xor4 (fun i ↦ (m₁ i ^^ m₂ i) && f i) =
      (xor4 (fun i ↦ m₁ i && f i) ^^ xor4 (fun i ↦ m₂ i && f i)) := by
  have h : (fun i ↦ (m₁ i ^^ m₂ i) && f i) =
      (fun i ↦ (m₁ i && f i) ^^ (m₂ i && f i)) := by
    funext i
    cases m₁ i <;> cases m₂ i <;> cases f i <;> rfl
  rw [h, xor4_xor]

/-- Any `RevCircuit 4` computing `presentSboxInv` requires at least `4` `CCNOT` gates
(matching `sBoxInvCircuit` and `sBoxInvDepth32Circuit`, which use `4` `CCNOT` gates). -/
theorem four_le_ccnotCount_of_evalBit_presentSboxInv (C : RevCircuit 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    4 ≤ RevCircuit.ccnotCount C := by
  obtain ⟨B, M, hlen, hM, hrep⟩ := revCircuit_deriv2_rep C
  let phi : BitString 4 → Fin B.length → Bool :=
    fun m j ↦ xor4 fun i ↦ m i && (M i).getD j.val false
  have hinj : Function.Injective phi := by
    intro m₁ m₂ hphi
    let m : BitString 4 := fun i ↦ m₁ i ^^ m₂ i
    have hm_zero : m = zeroBS4 := by
      by_contra hne
      obtain ⟨a, b, hab⟩ := presentSboxInv_all_linComb_nonaffine m hne
      have hphi_zero : ∀ j : Fin B.length,
          xor4 (fun i ↦ m i && (M i).getD j.val false) = false := by
        intro j
        have hj := congrFun hphi j
        dsimp only [phi] at hj
        rw [xor4_sum_bool, hj, Bool.xor_self]
      have hfalse := xor4_listXor_eq_false B M hM m hphi_zero a b
      have heq : deriv2 (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i) a b =
          xor4 (fun i ↦ if m i then listXor (M i) B a b else false) := by
        have hcongr : (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i) =
            (fun x ↦ xor4 fun i ↦ m i && RevCircuit.evalBit C x i) := by
          funext x
          congr 1
          funext i
          rw [hC x]
        rw [hcongr, deriv2_xor4]
        congr 1
        funext i
        cases hmi : m i <;> simp [hrep i a b]
      rw [heq, hfalse] at hab
      exact absurd hab (by decide)
    funext i
    have hi := congrFun hm_zero i
    dsimp only [m, zeroBS4] at hi
    cases hm1 : m₁ i <;> cases hm2 : m₂ i <;> simp_all
  have hcard := Fintype.card_le_of_injective phi hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  rw [hlen] at hcard
  by_contra hlt
  have hk : RevCircuit.ccnotCount C ≤ 3 := by omega
  have hpow : 2 ^ RevCircuit.ccnotCount C ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Any `RevCircuit 4` computing `presentSbox` requires at least `4` `CCNOT` gates. -/
theorem four_le_ccnotCount_of_evalBit_presentSbox (C : RevCircuit 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSbox x) :
    4 ≤ RevCircuit.ccnotCount C := by
  have hrev : ∀ x : BitString 4, RevCircuit.evalBit C.reverse x = presentSboxInv x := by
    intro x
    have h := RevCircuit.evalBit_reverse_evalBit C (presentSboxInv x)
    rw [hC, presentSbox_presentSboxInv] at h
    exact h
  simpa using four_le_ccnotCount_of_evalBit_presentSboxInv C.reverse hrev

private theorem revCircuit_cnotZero_rep (C : RevCircuit 4)
    (hcx : RevCircuit.cnotCount C = 0) :
    ∃ (B : List (BitString 4 → BitString 4 → Bool)) (M : Fin 4 → List Bool)
      (deps : Fin 4 → BitString 4),
      B.length = RevCircuit.ccnotCount C ∧
      (∀ i, (M i).length = B.length) ∧
      (∀ i a b, deriv2 (fun x ↦ RevCircuit.evalBit C x i) a b = listXor (M i) B a b) ∧
      countTrue (M 0) + countTrue (M 1) + countTrue (M 2) + countTrue (M 3) = B.length ∧
      (∀ i x y, (∀ v, deps i v = true → x v = y v) →
        RevCircuit.evalBit C x i = RevCircuit.evalBit C y i) ∧
      (B.length = 0 ∧ (∀ i, countTrue4 (deps i) ≤ 1) ∨
        (∃ i₀, countTrue (M i₀) = 1 ∧ countTrue4 (deps i₀) ≤ 3) ∨
        (∃ j, 2 ≤ countTrue (M j))) := by
  induction C using List.reverseRecOn with
  | nil =>
    refine ⟨[], fun _ ↦ [], fun i v ↦ decide (i = v), RevCircuit.ccnotCount_nil.symm,
      fun _ ↦ rfl, ?_, rfl, ?_, ?_⟩
    · intro i a b
      simpa [listXor] using deriv2_proj i a b
    · intro i x y hxy
      exact hxy i (by simp)
    · left
      refine ⟨rfl, fun i ↦ ?_⟩
      fin_cases i <;> decide
  | append_singleton C g ih =>
    rw [RevCircuit.cnotCount_append] at hcx
    have hCcx : RevCircuit.cnotCount C = 0 := by omega
    have hgcx : RevCircuit.cnotCount [g] = 0 := by omega
    obtain ⟨B, M, deps, hlen, hM, hrep, hsum, hdep, hinv⟩ := ih hCcx
    cases g with
    | cx _ _ _ => simp at hgcx
    | x t =>
      refine ⟨B, M, deps, ?_, hM, ?_, hsum, ?_, hinv⟩
      · simpa [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_x,
          RevCircuit.ccnotCount_nil] using hlen
      · intro i a b
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        by_cases hi : i = t
        · subst hi
          simp only [nct_evalBit_x, Function.update_self]
          rw [deriv2_not, hrep i a b]
        · simp only [nct_evalBit_x, Function.update_of_ne hi]
          exact hrep i a b
      · intro i x y hxy
        rw [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        by_cases hi : i = t
        · subst hi
          simp only [nct_evalBit_x, Function.update_self]
          rw [hdep i x y hxy]
        · simp only [nct_evalBit_x, Function.update_of_ne hi]
          exact hdep i x y hxy
    | swap a b hab =>
      refine ⟨B, fun i ↦ M (Equiv.swap a b i), fun i ↦ deps (Equiv.swap a b i),
        ?_, fun i ↦ hM _, ?_, ?_, ?_, ?_⟩
      · simpa [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_swap,
          RevCircuit.ccnotCount_nil] using hlen
      · intro i x y
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        exact hrep (Equiv.swap a b i) x y
      · have hpair : ∀ x y : Fin 4, x ≠ y →
            countTrue (M (Equiv.swap x y 0)) + countTrue (M (Equiv.swap x y 1)) +
            countTrue (M (Equiv.swap x y 2)) + countTrue (M (Equiv.swap x y 3)) =
            countTrue (M 0) + countTrue (M 1) + countTrue (M 2) + countTrue (M 3) := by
          intro x y hxy
          fin_cases x <;> fin_cases y <;> try exact absurd rfl hxy
          all_goals (simp [Equiv.swap_apply_def]; omega)
        rw [hpair a b hab, hsum]
      · intro i x y hxy
        rw [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        exact hdep (Equiv.swap a b i) x y hxy
      · rcases hinv with ⟨hz, h1⟩ | ⟨i₀, hc1, hd1⟩ | ⟨j, hj⟩
        · left
          exact ⟨hz, fun i ↦ h1 (Equiv.swap a b i)⟩
        · right; left
          refine ⟨Equiv.swap a b i₀, ?_⟩
          simpa using And.intro hc1 hd1
        · right; right
          refine ⟨Equiv.swap a b j, ?_⟩
          simpa using hj
    | ccx c₁ c₂ t _ _ _ =>
      let d : BitString 4 → BitString 4 → Bool :=
        deriv2 (fun x ↦ RevCircuit.evalBit C x c₁ && RevCircuit.evalBit C x c₂)
      let deps' : Fin 4 → BitString 4 :=
        fun i v ↦ if i = t then deps t v || deps c₁ v || deps c₂ v else deps i v
      refine ⟨B ++ [d], fun i ↦ M i ++ [decide (i = t)], deps', ?_, fun i ↦ ?_,
        ?_, ?_, ?_, ?_⟩
      · simp [RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_ccx,
          RevCircuit.ccnotCount_nil, hlen]
      · simp [hM i]
      · intro i a b
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        by_cases hi : i = t
        · subst hi
          simp only [nct_evalBit_ccx, Function.update_self, decide_true]
          rw [deriv2_xor, hrep i a b, listXor_append_true _ _ _ (hM i)]
        · simp only [nct_evalBit_ccx, Function.update_of_ne hi, hi, decide_false]
          rw [listXor_append_false _ _ _ (hM i)]
          exact hrep i a b
      · simp only [countTrue_append, List.length_append, List.length_singleton]
        fin_cases t <;> simp [countTrue] <;> omega
      · intro i x y hxy
        rw [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
        by_cases hi : i = t
        · subst hi
          simp only [nct_evalBit_ccx, Function.update_self]
          have ht := hdep i x y (fun v hv ↦ hxy v (by simp [deps', hv]))
          have h1 := hdep c₁ x y (fun v hv ↦ hxy v (by simp [deps', hv]))
          have h2 := hdep c₂ x y (fun v hv ↦ hxy v (by simp [deps', hv]))
          rw [ht, h1, h2]
        · simp only [nct_evalBit_ccx, Function.update_of_ne hi]
          exact hdep i x y (fun v hv ↦ hxy v (by simp [deps', hi, hv]))
      · rcases hinv with ⟨hz, h1⟩ | ⟨i₀, hc1, hd1⟩ | ⟨j, hj⟩
        · right; left
          refine ⟨t, ?_, ?_⟩
          · have hMt : M t = [] := List.eq_nil_of_length_eq_zero (by rw [hM t, hz])
            simp [hMt, countTrue]
          · have ht := h1 t
            have hc₁ := h1 c₁
            have hc₂ := h1 c₂
            have h3 : ∀ a b c : Bool,
                (if a || b || c then 1 else 0) ≤
                  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
              intro a b c
              cases a <;> cases b <;> cases c <;> decide
            have k0 := h3 (deps t 0) (deps c₁ 0) (deps c₂ 0)
            have k1 := h3 (deps t 1) (deps c₁ 1) (deps c₂ 1)
            have k2 := h3 (deps t 2) (deps c₁ 2) (deps c₂ 2)
            have k3 := h3 (deps t 3) (deps c₁ 3) (deps c₂ 3)
            dsimp only [countTrue4, deps'] at ht hc₁ hc₂ ⊢
            simp only [↓reduceIte]
            omega
        · by_cases ht : t = i₀
          · right; right
            refine ⟨i₀, ?_⟩
            subst ht
            simp [countTrue_append, countTrue, hc1]
          · right; left
            refine ⟨i₀, ?_, ?_⟩
            · have ht' : i₀ ≠ t := Ne.symm ht
              simp [countTrue_append, countTrue, ht', hc1]
            · have ht' : i₀ ≠ t := Ne.symm ht
              simpa [deps', ht'] using hd1
        · right; right
          refine ⟨j, ?_⟩
          by_cases hj' : j = t
          · subst hj'
            simp [countTrue_append, countTrue]
            omega
          · simp [countTrue_append, countTrue, hj', hj]

private theorem presentSboxInv_depends_all_inputs :
    ∀ i v : Fin 4, ∃ x : BitString 4,
      presentSboxInv (Function.update x v (!x v)) i ≠ presentSboxInv x i := by
  intro i v
  have hcheck : ∀ i v : Fin 4, ∃ x : Fin 16,
      RevCircuit.evalBit sBoxInvDepth32Circuit
        (Function.update (bs4 x.val) v (!(bs4 x.val v))) i ≠
        RevCircuit.evalBit sBoxInvDepth32Circuit (bs4 x.val) i := by
    decide
  obtain ⟨x, hx⟩ := hcheck i v
  refine ⟨bs4 x.val, ?_⟩
  simpa [evalBit_sBoxInvDepth32Circuit] using hx

/-- Any `RevCircuit 4` computing `presentSboxInv` using at most `4` `CCNOT` gates requires at
least `1` `CNOT` gate. -/
theorem one_le_cnotCount_of_ccnotCount_le_four_presentSboxInv (C : RevCircuit 4)
    (hccx : RevCircuit.ccnotCount C ≤ 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    1 ≤ RevCircuit.cnotCount C := by
  by_contra hlt
  have hcx : RevCircuit.cnotCount C = 0 := by omega
  have h4 := four_le_ccnotCount_of_evalBit_presentSboxInv C hC
  have hccx_eq : RevCircuit.ccnotCount C = 4 := by omega
  obtain ⟨B, M, deps, hlen, hM, hrep, hsum, hdep, hinv⟩ := revCircuit_cnotZero_rep C hcx
  have hB4 : B.length = 4 := by rw [hlen, hccx_eq]
  have hpos : ∀ i : Fin 4, 1 ≤ countTrue (M i) := by
    intro i
    by_contra hzi
    have hzi0 : countTrue (M i) = 0 := by omega
    have hzero := (countTrue_eq_zero_iff (M i)).mp hzi0
    let m : BitString 4 := fun k ↦ decide (k = i)
    have hm_ne : m ≠ zeroBS4 := by
      intro heq
      have := congrFun heq i
      simp [m, zeroBS4] at this
    obtain ⟨a, b, hab⟩ := presentSboxInv_all_linComb_nonaffine m hm_ne
    have hfalse : xor4 (fun k ↦ if m k then listXor (M k) B a b else false) = false := by
      apply xor4_listXor_eq_false B M hM m
      intro j
      have hzero' : ∀ k : Fin 4, (m k && (M k).getD j.val false) = false := by
        intro k
        by_cases hk : k = i
        · subst hk
          rw [hzero j.val, Bool.and_false]
        · have hm0 : m k = false := by simp [m, hk]
          rw [hm0, Bool.false_and]
      simp only [xor4, hzero']
      rfl
    have heq : deriv2 (fun x ↦ xor4 fun k ↦ m k && presentSboxInv x k) a b =
        xor4 (fun k ↦ if m k then listXor (M k) B a b else false) := by
      have hcongr : (fun x ↦ xor4 fun k ↦ m k && presentSboxInv x k) =
          (fun x ↦ xor4 fun k ↦ m k && RevCircuit.evalBit C x k) := by
        funext x
        congr 1
        funext k
        rw [hC x]
      rw [hcongr, deriv2_xor4]
      congr 1
      funext k
      cases hmk : m k <;> simp [hrep k a b]
    rw [heq, hfalse] at hab
    exact absurd hab (by decide)
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  have hsum4 : countTrue (M 0) + countTrue (M 1) + countTrue (M 2) + countTrue (M 3) = 4 :=
    hsum.trans hB4
  have ha0 : countTrue (M 0) = 1 := by omega
  have ha1 : countTrue (M 1) = 1 := by omega
  have ha2 : countTrue (M 2) = 1 := by omega
  have ha3 : countTrue (M 3) = 1 := by omega
  have hall1 : ∀ i : Fin 4, countTrue (M i) = 1 := by
    intro i
    fin_cases i <;> assumption
  rcases hinv with ⟨hz, _⟩ | ⟨i₀, _, hd3⟩ | ⟨j, hj⟩
  · omega
  · obtain ⟨v, hv⟩ := exists_false_of_countTrue4_le_three (deps i₀) hd3
    obtain ⟨x, hx⟩ := presentSboxInv_depends_all_inputs i₀ v
    apply hx
    rw [← hC (Function.update x v (!x v)), ← hC x]
    apply hdep i₀
    intro w hw
    have hne : w ≠ v := by
      intro heq
      subst heq
      rw [hv] at hw
      exact absurd hw (by decide)
    simp [Function.update_of_ne hne]
  · have := hall1 j
    omega

/-- Any `RevCircuit 4` computing `presentSboxInv` has Shende–Markov quantum cost at least `22`
(while `sBoxInvCircuit` and `sBoxInvDepth32Circuit` achieve cost `27`, and Table 2 Row 2
tabulates `(4, 2, 4)` with cost `26` and depth `32`). -/
theorem twentyTwo_le_quantumCost_of_evalBit_presentSboxInv (C : RevCircuit 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    22 ≤ RevCircuit.quantumCost C := by
  have hnot := one_le_notCount_of_evalBit_presentSboxInv C hC
  have hccx := four_le_ccnotCount_of_evalBit_presentSboxInv C hC
  rw [RevCircuit.quantumCost_eq_weighted_sum]
  by_cases h4 : RevCircuit.ccnotCount C ≤ 4
  · have hcnot := one_le_cnotCount_of_ccnotCount_le_four_presentSboxInv C h4 hC
    omega
  · omega

/-- Any `RevCircuit 4` computing `presentSboxInv` using at most `4` `CCNOT` gates requires at
least `3` `CNOT` gates. -/
theorem three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv (C : RevCircuit 4)
    (hccx : RevCircuit.ccnotCount C ≤ 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    3 ≤ RevCircuit.cnotCount C := by
  have h4 := four_le_ccnotCount_of_evalBit_presentSboxInv C hC
  have hccx_eq : RevCircuit.ccnotCount C = 4 := by omega
  by_contra hlt
  have hcx : RevCircuit.cnotCount C ≤ 2 := by omega
  exact not_cnotCount_le_two_of_ccnotCount_eq_four_presentSboxInv C hC hccx_eq hcx

/-- Any `RevCircuit 4` computing `presentSbox` using at most `4` `CCNOT` gates requires at least
`3` `CNOT` gates. -/
theorem three_le_cnotCount_of_ccnotCount_le_four_presentSbox (C : RevCircuit 4)
    (hccx : RevCircuit.ccnotCount C ≤ 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSbox x) :
    3 ≤ RevCircuit.cnotCount C := by
  have hrev : ∀ x : BitString 4, RevCircuit.evalBit C.reverse x = presentSboxInv x := by
    intro x
    have h := RevCircuit.evalBit_reverse_evalBit C (presentSboxInv x)
    rw [hC, presentSbox_presentSboxInv] at h
    exact h
  have hccx_rev : RevCircuit.ccnotCount C.reverse ≤ 4 := by
    simpa [RevCircuit.ccnotCount_reverse] using hccx
  simpa [RevCircuit.cnotCount_reverse] using
    three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv C.reverse hccx_rev hrev

/-- No `RevCircuit 4` over `{NOT, CNOT, CCNOT, SWAP}` computing `presentSboxInv` can have
`(notCount, cnotCount, ccnotCount) = (4, 2, 4)` (the parameters tabulated in Table 2 Row 2). -/
theorem not_exists_revCircuit_4_2_4_presentSboxInv :
    ¬ ∃ C : RevCircuit 4,
      RevCircuit.notCount C = 4 ∧
      RevCircuit.cnotCount C = 2 ∧
      RevCircuit.ccnotCount C = 4 ∧
      (∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) := by
  rintro ⟨C, _, hcx, hccx, hC⟩
  have h3 := three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv C (by omega) hC
  omega

/-- No `RevCircuit 4` computing `presentSboxInv` can realize `table2SBoxInvProfile`. -/
theorem not_exists_revCircuit_table2SBoxInvProfile :
    ¬ ∃ C : RevCircuit 4,
      GateProfile.ofRevCircuit C = table2SBoxInvProfile ∧
      (∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) := by
  rintro ⟨C, hprof, hC⟩
  apply not_exists_revCircuit_4_2_4_presentSboxInv
  refine ⟨C, ?_, ?_, ?_, hC⟩
  · exact congrArg GateProfile.notGates hprof
  · exact congrArg GateProfile.cnotGates hprof
  · exact congrArg GateProfile.ccnotGates hprof

/-- Any `RevCircuit 4` computing `presentSboxInv` has Shende–Markov quantum cost at least `24`
(with `1` NOT, `3` CNOT, and `4` CCNOT at `CCNOT = 4`, or `5` CCNOT giving cost `≥ 26`). -/
theorem twentyFour_le_quantumCost_of_evalBit_presentSboxInv (C : RevCircuit 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    24 ≤ RevCircuit.quantumCost C := by
  have hnot := one_le_notCount_of_evalBit_presentSboxInv C hC
  have hccx := four_le_ccnotCount_of_evalBit_presentSboxInv C hC
  rw [RevCircuit.quantumCost_eq_weighted_sum]
  by_cases h4 : RevCircuit.ccnotCount C ≤ 4
  · have hcnot := three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv C h4 hC
    omega
  · omega

end Papers.arxiv_2412_10835
