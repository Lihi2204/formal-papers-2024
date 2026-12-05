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
-/

public section

namespace Papers.arxiv_2412_10835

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
  simp only [repeatSeq, quantumCost, Nat.mul_add, Nat.mul_left_comm]

/-- `totalGates` scales linearly under sequential repetition. -/
@[simp]
theorem totalGates_repeatSeq (k : ℕ) (p : GateProfile) :
    (repeatSeq k p).totalGates = k * p.totalGates := by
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

/-- `S⁻¹`-box profile listed in Table 2 and Section 4 (`4` NOT, `2` CNOT, `4` CCNOT, depth `32`;
`main.tex:358, 371`). -/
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

/-- Table 2 Row 2 (`S⁻¹`, `main.tex:358, 371`): `4` NOT, `2` CNOT, `4` CCNOT, `10` total,
cost `26`, depth `32`. -/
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

end Papers.arxiv_2412_10835
