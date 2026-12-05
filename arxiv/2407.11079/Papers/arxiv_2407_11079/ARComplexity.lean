module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2407_11079.AmplitudeRetrieval
public import Papers.arxiv_2407_11079.MLComplexity
public import Papers.arxiv_2407_11079.SmoothedPenaltyABB
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# NP-Hardness of One-Bit Amplitude Retrieval MIMO Detection and Smoothed Penalty Bridge

This module formalizes Section IV-A's complexity theorem and the Section IV-B specialization to the
amplitude retrieval (AR) objective of Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and
Wing-Kin Ma, *"One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude
Retrieval Approach"* (`arXiv:2407.11079v1`), under standard Lean axioms:

* Discrete finite-precision AR decision language `oneBitARDecisionLanguage` together with its exact
  equivalences to the reduced AR problem, the latent-amplitude $\ell_1$ formulation, and the MILP
  reformulation.
* Prefix-free binary tape encoding `encodeOneBitARDecisionInst` with full injectivity and a
  polynomial-time Karp reduction from `Computability.partitionLanguage`,
  `Computability.posPartitionLanguage`, and `Computability.threeSATLanguage` to
  `oneBitARDecisionLanguage`, establishing `Computability.IsNPHard` and the $\mathrm{P} =
  \mathrm{NP}$ collapse consequence.
* Exact specialization of the Nesterov smoothing and extreme-point pursuit penalty framework to the
  AR objective via `arObjective_eq_genericMaxObj` and `lipschitzConst_ar_eq`.

## Main declarations

* **One-Bit AR decision language and formulation equivalences**:
  `Papers.arxiv_2407_11079.OneBitARDecisionInst`,
  `Papers.arxiv_2407_11079.oneBitARDecisionLanguage`,
  `Papers.arxiv_2407_11079.mem_oneBitARDecisionLanguage_iff_exists_arObjective_le`,
  `Papers.arxiv_2407_11079.mem_oneBitARDecisionLanguage_iff_exists_arLatentL1Obj_le`,
  `Papers.arxiv_2407_11079.mem_oneBitARDecisionLanguage_iff_exists_arLinear_le`.
* **NP-hardness of One-Bit AR MIMO Detection**:
  `Papers.arxiv_2407_11079.encodeOneBitARDecisionInst` (with `_injective`),
  `Papers.arxiv_2407_11079.partitionToARDecisionInst` (with `_mem_iff`),
  `Papers.arxiv_2407_11079.computableInPolyTime_partitionToARDecisionInst`,
  `Papers.arxiv_2407_11079.polyTimeManyOneReducible_partition_oneBitAR`,
  `Papers.arxiv_2407_11079.polyTimeManyOneReducible_posPartition_oneBitAR`,
  `Papers.arxiv_2407_11079.polyTimeManyOneReducible_threeSAT_oneBitAR`,
  `Papers.arxiv_2407_11079.isNPHard_oneBitARDecisionLanguage`,
  `Papers.arxiv_2407_11079.inP_threeSAT_and_partition_of_inP_oneBitAR`,
  `Papers.arxiv_2407_11079.exists_mem_and_notMem_oneBitARDecisionLanguage`.
* **Specialization of Nesterov smoothing and extreme-point pursuit to AR**:
  `Papers.arxiv_2407_11079.arObjective_eq_genericMaxObj`,
  `Papers.arxiv_2407_11079.lipschitzConst_ar_eq`,
  `Papers.arxiv_2407_11079.arObjective_sub_le_and_smoothedObj_le`,
  `Papers.arxiv_2407_11079.isBinaryVec_of_isARPenaltyBoxOptimal`,
  `Papers.arxiv_2407_11079.isPenaltyBoxOptimal_ar_iff_isSmoothedBinaryOptimal`.

## Source correspondence

`arXiv:2407.11079v1` (`maindraftarxiv.tex`):

* Section IV-A (`\label{eq:l1_min}`, lines 917–1051): finite-precision AR decision problem,
  equivalence across
  AR/latent-$\ell_1$/MILP formulations, polynomial-time reduction from `Partition`, NP-hardness of
  the AR problem, and $\mathrm{P} = \mathrm{NP}$ consequence.
* Section IV-B (`\label{eq:opt}`, lines 1105–1183):
  specialization of `genericMaxObj`, `lipschitzConst`, and exact penalty equivalence to
  $\bm a_{i,1} = -\bm b_i$ and $\bm a_{i,2} = \bm 0$.
-/

public section

namespace Papers.arxiv_2407_11079

open Computability

/-! ### 1. Discrete One-Bit AR decision problem and formulation equivalences -/

/-- Discrete finite-precision instance of the One-Bit Amplitude Retrieval (AR) decision problem:
an integer channel matrix $H \in \mathbb{Z}^{M \times N}$, received sign vector
$r \in \{-1, 1\}^M$, and nonnegative rational objective threshold
$\tau = \mathrm{thrNum} / (\mathrm{thrDenPos} + 1) \ge 0$. -/
structure OneBitARDecisionInst where
  /-- Number of receive antennas $M$. -/
  numRx : ℕ
  /-- Number of transmit users $N$. -/
  numTx : ℕ
  /-- Integer MIMO channel matrix $H \in \mathbb{Z}^{M \times N}$. -/
  channel : Matrix (Fin numRx) (Fin numTx) ℤ
  /-- Received one-bit sign vector (`true` $\mapsto 1$, `false` $\mapsto -1$). -/
  obsSign : Fin numRx → Bool
  /-- Numerator of the nonnegative rational AR objective threshold. -/
  thrNum : ℕ
  /-- Shifted denominator of the nonnegative rational AR objective threshold. -/
  thrDenPos : ℕ

/-- Real-valued channel matrix $H \in \mathbb{R}^{M \times N}$ of a discrete AR instance. -/
def OneBitARDecisionInst.realChannel (inst : OneBitARDecisionInst) :
    Matrix (Fin inst.numRx) (Fin inst.numTx) ℝ :=
  Matrix.of fun i j ↦ (inst.channel i j : ℝ)

@[simp]
theorem OneBitARDecisionInst.realChannel_apply (inst : OneBitARDecisionInst)
    (i : Fin inst.numRx) (j : Fin inst.numTx) :
    inst.realChannel i j = (inst.channel i j : ℝ) := by rfl

/-- Real-valued sign observation vector $r \in \{-1, 1\}^M$ of a discrete AR instance. -/
def OneBitARDecisionInst.realObs (inst : OneBitARDecisionInst) : Fin inst.numRx → ℝ :=
  fun i ↦ if inst.obsSign i then 1 else -1

@[simp]
theorem OneBitARDecisionInst.realObs_apply (inst : OneBitARDecisionInst) (i : Fin inst.numRx) :
    inst.realObs i = if inst.obsSign i then 1 else -1 := by rfl

/-- Every discrete AR instance has a binary observation vector in `{-1, 1}^M`. -/
theorem OneBitARDecisionInst.isBinaryVec_realObs (inst : OneBitARDecisionInst) :
    IsBinaryVec inst.realObs := by
  rw [isBinaryVec_iff]
  intro i
  cases h : inst.obsSign i <;> simp [OneBitARDecisionInst.realObs_apply, h]

/-- Nonnegative rational AR objective threshold cast to $\mathbb{R}$. -/
noncomputable def OneBitARDecisionInst.arThreshold (inst : OneBitARDecisionInst) : ℝ :=
  (inst.thrNum : ℝ) / (inst.thrDenPos + 1 : ℝ)

theorem OneBitARDecisionInst.arThreshold_def (inst : OneBitARDecisionInst) :
    inst.arThreshold = (inst.thrNum : ℝ) / (inst.thrDenPos + 1 : ℝ) := by rfl

/-- Every discrete AR instance has a nonnegative objective threshold. -/
theorem OneBitARDecisionInst.arThreshold_nonneg (inst : OneBitARDecisionInst) :
    0 ≤ inst.arThreshold := by
  rw [OneBitARDecisionInst.arThreshold_def]
  positivity

/-- Decision language for One-Bit Amplitude Retrieval MIMO detection: instances whose minimum
reduced AR objective value over `{-1, 1}^N` is at most `inst.arThreshold`. -/
def oneBitARDecisionLanguage : Set OneBitARDecisionInst :=
  {inst | arMinVal inst.realChannel inst.realObs ≤ inst.arThreshold}

theorem oneBitARDecisionLanguage_def :
    oneBitARDecisionLanguage =
      {inst | arMinVal inst.realChannel inst.realObs ≤ inst.arThreshold} := by rfl

theorem mem_oneBitARDecisionLanguage_iff (inst : OneBitARDecisionInst) :
    inst ∈ oneBitARDecisionLanguage ↔
      arMinVal inst.realChannel inst.realObs ≤ inst.arThreshold := by rfl

/-- Equivalence between `oneBitARDecisionLanguage` and existence of a binary vector attaining
reduced AR objective at most `inst.arThreshold`. -/
theorem mem_oneBitARDecisionLanguage_iff_exists_arObjective_le (inst : OneBitARDecisionInst) :
    inst ∈ oneBitARDecisionLanguage ↔
      ∃ x : Fin inst.numTx → ℝ, IsBinaryVec x ∧
        arObjective inst.realChannel inst.realObs x ≤ inst.arThreshold := by
  rw [mem_oneBitARDecisionLanguage_iff]
  constructor
  · intro hle
    obtain ⟨xStar, hxOpt, hxVal⟩ := exists_isAROptimal inst.realChannel inst.realObs
    exact ⟨xStar, (isAROptimal_iff.mp hxOpt).1, hxVal ▸ hle⟩
  · rintro ⟨x, hxBin, hle⟩
    exact (arMinVal_le_of_isBinaryVec hxBin).trans hle

/-- Equivalence between `oneBitARDecisionLanguage` and the latent-amplitude $\ell_1$ residual
formulation `arLatentL1Obj`. -/
theorem mem_oneBitARDecisionLanguage_iff_exists_arLatentL1Obj_le (inst : OneBitARDecisionInst) :
    inst ∈ oneBitARDecisionLanguage ↔
      ∃ (x : Fin inst.numTx → ℝ) (z : Fin inst.numRx → ℝ),
        IsBinaryVec x ∧ IsNonnegVec z ∧
          arLatentL1Obj inst.realChannel inst.realObs x z ≤ inst.arThreshold := by
  rw [mem_oneBitARDecisionLanguage_iff_exists_arObjective_le]
  constructor
  · rintro ⟨x, hxBin, hle⟩
    refine ⟨x, optAmplitude inst.realChannel inst.realObs x, hxBin,
      isNonnegVec_optAmplitude inst.realChannel inst.realObs x, ?_⟩
    rw [arLatentL1Obj_eq_arCompactL1Obj inst.realChannel inst.isBinaryVec_realObs,
      arCompactL1Obj_optAmplitude]
    exact hle
  · rintro ⟨x, z, hxBin, hz, hle⟩
    refine ⟨x, hxBin, (arObjective_le_arCompactL1Obj inst.realChannel inst.realObs x hz).trans ?_⟩
    rwa [← arLatentL1Obj_eq_arCompactL1Obj inst.realChannel inst.isBinaryVec_realObs]

/-- Equivalence between `oneBitARDecisionLanguage` and the MILP reformulation with feasibility
predicate `IsARLinearFeasible`. -/
theorem mem_oneBitARDecisionLanguage_iff_exists_arLinear_le (inst : OneBitARDecisionInst) :
    inst ∈ oneBitARDecisionLanguage ↔
      ∃ (x : Fin inst.numTx → ℝ) (w : Fin inst.numRx → ℝ),
        IsARLinearFeasible inst.realChannel inst.realObs x w ∧
          (∑ i : Fin inst.numRx, w i) ≤ inst.arThreshold := by
  rw [mem_oneBitARDecisionLanguage_iff_exists_arObjective_le]
  constructor
  · rintro ⟨x, hxBin, hle⟩
    let w : Fin inst.numRx → ℝ :=
      fun i ↦ max (-dotProduct (signedRow inst.realChannel inst.realObs i) x) 0
    refine ⟨x, w, isARLinearFeasible_iff.mpr ⟨hxBin, isNonnegVec_iff.mpr fun _ ↦ le_max_right _ 0,
      fun _ ↦ le_max_left _ 0⟩, ?_⟩
    simpa [w, arObjective_def] using hle
  · rintro ⟨x, w, hfeas, hle⟩
    rcases isARLinearFeasible_iff.mp hfeas with ⟨hxBin, hw0, hwb⟩
    refine ⟨x, hxBin, le_trans ?_ hle⟩
    rw [arObjective_def]
    exact Finset.sum_le_sum fun i _ ↦ max_le (hwb i) (isNonnegVec_iff.mp hw0 i)

/-! ### 2. Prefix-free encoding, Partition reduction, and NP-hardness of One-Bit AR -/

/-- Self-delimiting binary tape encoding of `OneBitARDecisionInst`, encoding dimensions in unary,
signs verbatim, threshold numerator/denominator via `encodeSignedInt`, and row-major matrix entries
in compact binary via `encodeSignedInt`. -/
def encodeOneBitARDecisionInst (inst : OneBitARDecisionInst) : List Bool :=
  List.replicate inst.numRx true ++ [false] ++
    (List.replicate inst.numTx true ++ [false]) ++
    List.ofFn inst.obsSign ++
    encodeSignedInt inst.thrNum ++
    encodeSignedInt inst.thrDenPos ++
    (((List.finRange inst.numRx).flatMap fun i ↦ List.ofFn (inst.channel i)).flatMap
      encodeSignedInt)

theorem encodeOneBitARDecisionInst_def (inst : OneBitARDecisionInst) :
    encodeOneBitARDecisionInst inst =
      List.replicate inst.numRx true ++ [false] ++
        (List.replicate inst.numTx true ++ [false]) ++
        List.ofFn inst.obsSign ++
        encodeSignedInt inst.thrNum ++
        encodeSignedInt inst.thrDenPos ++
        (((List.finRange inst.numRx).flatMap fun i ↦ List.ofFn (inst.channel i)).flatMap
          encodeSignedInt) := by rfl

/-- `encodeOneBitARDecisionInst` is injective on all discrete AR instances. -/
theorem encodeOneBitARDecisionInst_injective :
    Function.Injective encodeOneBitARDecisionInst := by
  rintro ⟨M₁, N₁, H₁, r₁, a₁, b₁⟩ ⟨M₂, N₂, H₂, r₂, a₂, b₂⟩ h
  simp only [encodeOneBitARDecisionInst_def] at h
  obtain ⟨rfl, h⟩ := replicate_true_false_append_inj (by simpa [List.append_assoc] using h)
  obtain ⟨rfl, h⟩ := replicate_true_false_append_inj (by simpa [List.append_assoc] using h)
  obtain ⟨hr_eq, h⟩ := List.append_inj (s₁ := List.ofFn r₁) (s₂ := List.ofFn r₂)
    (by simpa [List.append_assoc] using h) (by simp)
  have hr : r₁ = r₂ := List.ofFn_injective hr_eq
  subst hr
  obtain ⟨ha, h⟩ := encodeSignedInt_append_inj (z₁ := (a₁ : ℤ)) (z₂ := (a₂ : ℤ))
    (by simpa [List.append_assoc] using h)
  obtain ⟨hb, h⟩ := encodeSignedInt_append_inj (z₁ := (b₁ : ℤ)) (z₂ := (b₂ : ℤ))
    (by simpa [List.append_assoc] using h)
  have ha' : a₁ = a₂ := Int.ofNat.inj ha
  have hb' : b₁ = b₂ := Int.ofNat.inj hb
  subst ha'; subst hb'
  have hlen : ((List.finRange M₁).flatMap fun i ↦ List.ofFn (H₁ i)).length =
      ((List.finRange M₁).flatMap fun i ↦ List.ofFn (H₂ i)).length := by
    simp [List.length_flatMap]
  obtain ⟨hmat, _⟩ :=
    encodeSignedInt_list_append_inj (r₁ := []) (r₂ := []) hlen (by simpa using h)
  rw [flattenMatrixInt_inj hmat]

/-- Polynomial-time transformation mapping a `Partition` weight list `ds = [w₁, …, wₙ]` to the
two-antenna One-Bit AR instance with signed rows `b₁ = w`, `b₂ = -w` and threshold `0`. -/
def partitionToARDecisionInst (ds : List ℕ) : OneBitARDecisionInst where
  numRx := 2
  numTx := ds.length
  channel := Matrix.of fun _ j ↦ (ds[j.1] : ℤ)
  obsSign := ![true, false]
  thrNum := 0
  thrDenPos := 0

theorem partitionToARDecisionInst_def (ds : List ℕ) :
    partitionToARDecisionInst ds =
      { numRx := 2, numTx := ds.length, channel := Matrix.of fun _ j ↦ (ds[j.1] : ℤ),
        obsSign := ![true, false], thrNum := 0, thrDenPos := 0 } := by rfl

/-- Correctness of the `Partition` → One-Bit AR reduction: `partitionToARDecisionInst ds` belongs
to `oneBitARDecisionLanguage` iff `ds ∈ partitionLanguage`. -/
theorem partitionToARDecisionInst_mem_iff (ds : List ℕ) :
    partitionToARDecisionInst ds ∈ oneBitARDecisionLanguage ↔ ds ∈ partitionLanguage := by
  rw [partitionToARDecisionInst_def, mem_oneBitARDecisionLanguage_iff]
  let inst0 : OneBitARDecisionInst :=
    { numRx := 2, numTx := ds.length, channel := Matrix.of fun _ j ↦ (ds[j.1] : ℤ),
      obsSign := ![true, false], thrNum := 0, thrDenPos := 0 }
  change arMinVal inst0.realChannel inst0.realObs ≤ inst0.arThreshold ↔ ds ∈ partitionLanguage
  have hthr : inst0.arThreshold = 0 := by simp [inst0, OneBitARDecisionInst.arThreshold_def]
  have hsgn : signedRow inst0.realChannel inst0.realObs =
      signedRow (mlPartitionH fun j : Fin ds.length ↦ (ds[j.1] : ℝ)) mlPartitionR := by
    ext i j
    rw [signedRow_apply, signedRow_apply, OneBitARDecisionInst.realChannel_apply,
      OneBitARDecisionInst.realObs_apply, mlPartitionH_apply, mlPartitionR_apply]
    fin_cases i <;> simp [inst0]
  have hobj : arObjective inst0.realChannel inst0.realObs =
      arObjective (mlPartitionH fun j : Fin ds.length ↦ (ds[j.1] : ℝ)) mlPartitionR := by
    ext x; rw [arObjective_def, arObjective_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsgn]
  have hmin : arMinVal inst0.realChannel inst0.realObs =
      arMinVal (mlPartitionH fun j : Fin ds.length ↦ (ds[j.1] : ℝ)) mlPartitionR := by
    rw [arMinVal_def, arMinVal_def, hobj]
  rw [hthr, hmin, arMinVal_mlPartition_le_zero_iff_hasEqualPartition,
    hasEqualPartition_list_iff_mem_partitionLanguage]

/-- `partitionToARDecisionInst` is computable in polynomial time on multi-tape Turing machines. -/
theorem computableInPolyTime_partitionToARDecisionInst :
    ComputableInPolyTime encodeBinaryNatList encodeOneBitARDecisionInst
      partitionToARDecisionInst := by
  let enc0 := (id : List Bool → List Bool)
  let repN : List Bool → List Bool := fun L ↦
    List.replicate
      (((List.range (L.length / 2)).filter fun p ↦ !L.getD (2 * p) false).length) true
  have hrepN : ComputableInPolyTime enc0 enc0 repN :=
    (computableInPolyTime_delimCount.prodMk (computableInPolyTime_const enc0 encodeBool true)).comp
      computableInPolyTime_list_replicate
  let midConst : List Bool := [false, true, false] ++ encodeSignedInt 0 ++ encodeSignedInt 0
  let g : List Bool → List Bool := fun L ↦ [true, true, false] ++ repN L ++ midConst ++ L ++ L
  have hg : ComputableInPolyTime enc0 enc0 g :=
    computableInPolyTime_append_bool
      (computableInPolyTime_append_bool
        (computableInPolyTime_append_bool
          (computableInPolyTime_append_bool
            (computableInPolyTime_const enc0 enc0 [true, true, false]) hrepN)
          (computableInPolyTime_const enc0 enc0 midConst))
        (computableInPolyTime_id enc0))
      (computableInPolyTime_id enc0)
  refine ComputableInPolyTime.reencode hg fun ds ↦ ?_
  rw [partitionToARDecisionInst_def, encodeOneBitARDecisionInst_def]
  dsimp only
  have hcnt := count_delim_encodeBinaryNatList ds
  have hrow : List.ofFn (fun j : Fin ds.length ↦ (ds[j.1] : ℤ)) = ds.map Nat.cast :=
    List.ext_getElem (by simp) (fun k _ _ ↦ by simp)
  have hmat : (((List.finRange 2).flatMap fun i ↦
      List.ofFn ((Matrix.of fun (_ : Fin 2) (j : Fin ds.length) ↦ (ds[j.1] : ℤ)) i)).flatMap
      encodeSignedInt) = encodeBinaryNatList ds ++ encodeBinaryNatList ds := by
    have hch : ∀ i : Fin 2,
        List.ofFn ((Matrix.of fun (_ : Fin 2) (j : Fin ds.length) ↦ (ds[j.1] : ℤ)) i) =
          ds.map Nat.cast := fun _ ↦ hrow
    rw [show List.finRange 2 = [0, 1] by decide, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hch 0, hch 1, List.flatMap_append,
      encodeSignedInt_natCast_list]
  have hobs : List.ofFn (![true, false] : Fin 2 → Bool) = [true, false] := by decide
  rw [hmat, hobs]
  simp only [g, repN, midConst, hcnt, List.replicate, List.append_assoc, List.cons_append,
    List.nil_append, Nat.cast_zero]

/-- Polynomial-time many-one reduction `partitionLanguage ≤_m^p oneBitARDecisionLanguage`. -/
theorem polyTimeManyOneReducible_partition_oneBitAR :
    PolyTimeManyOneReducible encodeBinaryNatList encodeOneBitARDecisionInst
      partitionLanguage oneBitARDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToARDecisionInst, computableInPolyTime_partitionToARDecisionInst,
      fun ds ↦ (partitionToARDecisionInst_mem_iff ds).symm⟩

/-- Polynomial-time many-one reduction `posPartitionLanguage ≤_m^p oneBitARDecisionLanguage` from
positive integer weights $w_i \in \mathbb{Z}_+$. -/
theorem polyTimeManyOneReducible_posPartition_oneBitAR :
    PolyTimeManyOneReducible encodeBinaryNatList encodeOneBitARDecisionInst
      posPartitionLanguage oneBitARDecisionLanguage :=
  polyTimeManyOneReducible_posPartition_partition.trans
    polyTimeManyOneReducible_partition_oneBitAR

/-- Polynomial-time many-one reduction `threeSATLanguage ≤_m^p oneBitARDecisionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_oneBitAR :
    PolyTimeManyOneReducible encodeThreeSAT encodeOneBitARDecisionInst
      threeSATLanguage oneBitARDecisionLanguage :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_oneBitAR

/-- The One-Bit Amplitude Retrieval MIMO detection problem is unconditionally $\mathrm{NP}$-hard. -/
theorem isNPHard_oneBitARDecisionLanguage :
    IsNPHard encodeOneBitARDecisionInst oneBitARDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_oneBitAR

/-- $\mathrm{P} = \mathrm{NP}$ collapse consequence: if One-Bit AR MIMO detection belongs to `InP`,
then `P` and `NP` coincide on both `ThreeSATInstance` and binary integer lists. -/
theorem inP_threeSAT_and_partition_of_inP_oneBitAR
    (hP : InP encodeOneBitARDecisionInst oneBitARDecisionLanguage) :
    ({S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S}) ∧
      ({S : Set (List ℕ) | InP encodeBinaryNatList S} =
        {S : Set (List ℕ) | InNP encodeBinaryNatList S}) :=
  ⟨inP_threeSATLanguage_iff_eq.mp
      (InP.of_manyOneReducible polyTimeManyOneReducible_threeSAT_oneBitAR hP),
    partitionLanguage_isNPComplete.inP_iff_eq.mp
      (InP.of_manyOneReducible polyTimeManyOneReducible_partition_oneBitAR hP)⟩

/-- Explicit yes/no instance separation proving `oneBitARDecisionLanguage` is nontrivial. -/
theorem exists_mem_and_notMem_oneBitARDecisionLanguage :
    ∃ instYes instNo : OneBitARDecisionInst,
      instYes ∈ oneBitARDecisionLanguage ∧ instNo ∉ oneBitARDecisionLanguage := by
  refine ⟨partitionToARDecisionInst [5, 5, 2, 2], partitionToARDecisionInst [4, 3, 3], ?_, ?_⟩
  · rw [partitionToARDecisionInst_mem_iff]
    exact ((mem_posPartitionLanguage_iff _).mp threeSAT_partition_witness_separation.2.1).2.2
  · rw [partitionToARDecisionInst_mem_iff]
    exact threeSAT_partition_witness_separation.2.2

/-! ### 3. Specialization of Nesterov smoothing and extreme-point pursuit to AR -/

/-- Exact identification of `arObjective H r x` as the generic piecewise-linear objective
`genericMaxObj` with `a₁ i = -signedRow H r i` and `a₂ i = 0`. -/
theorem arObjective_eq_genericMaxObj {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (x : Fin N → ℝ) :
    arObjective H r x = genericMaxObj (fun i ↦ -signedRow H r i) (fun _ ↦ 0) x := by
  rw [arObjective_def, genericMaxObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_dotProduct, zero_dotProduct]

/-- Closed-form Nesterov Lipschitz constant for the AR specialization
`a₁ i = -signedRow H r i`, `a₂ i = 0`. -/
theorem lipschitzConst_ar_eq {M N : ℕ} (ρ : ℝ) (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) :
    lipschitzConst ρ (fun i ↦ -signedRow H r i) (fun _ ↦ 0) =
      (1 / ρ) * ∑ i : Fin M, ‖WithLp.toLp 2 (signedRow H r i)‖ ^ 2 := by
  rw [lipschitzConst_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [singularValue_zero_matrixRowPair_neg_zero]

/-- Uniform Nesterov smoothing approximation bounds specialized to `arObjective H r`. -/
theorem arObjective_sub_le_and_smoothedObj_le {M N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (x : Fin N → ℝ) :
    arObjective H r x - (M : ℝ) * (ρ / 2) ≤
        smoothedObj ρ (fun i ↦ -signedRow H r i) (fun _ ↦ 0) x ∧
      smoothedObj ρ (fun i ↦ -signedRow H r i) (fun _ ↦ 0) x ≤ arObjective H r x := by
  rw [arObjective_eq_genericMaxObj]
  exact ⟨genericMaxObj_sub_le_smoothedObj hρ _ _ x, smoothedObj_le_genericMaxObj hρ.le _ _ x⟩

/-- Exact penalty integrality for the AR specialization: whenever
`((1 / ρ) * ∑ i, ‖WithLp.toLp 2 (signedRow H r i)‖₂²) / 2 < lam`, every optimal penalized box
solution is binary. -/
theorem isBinaryVec_of_isARPenaltyBoxOptimal {M N : ℕ} {ρ lam : ℝ} (hρ : 0 < ρ)
    {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    (hlam : ((1 / ρ) * ∑ i : Fin M, ‖WithLp.toLp 2 (signedRow H r i)‖ ^ 2) / 2 < lam)
    {xStar : Fin N → ℝ}
    (hOpt : IsPenaltyBoxOptimal ρ (fun i ↦ -signedRow H r i) (fun _ ↦ 0) lam xStar) :
    IsBinaryVec xStar :=
  isBinaryVec_of_isPenaltyBoxOptimal hρ (by rwa [lipschitzConst_ar_eq]) hOpt

/-- Extreme-point pursuit exact equivalence specialized to the smoothed AR problem. -/
theorem isPenaltyBoxOptimal_ar_iff_isSmoothedBinaryOptimal {M N : ℕ} {ρ lam : ℝ} (hρ : 0 < ρ)
    {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    (hlam : ((1 / ρ) * ∑ i : Fin M, ‖WithLp.toLp 2 (signedRow H r i)‖ ^ 2) / 2 < lam)
    (xStar : Fin N → ℝ) :
    IsPenaltyBoxOptimal ρ (fun i ↦ -signedRow H r i) (fun _ ↦ 0) lam xStar ↔
      IsSmoothedBinaryOptimal ρ (fun i ↦ -signedRow H r i) (fun _ ↦ 0) xStar :=
  isPenaltyBoxOptimal_iff_isSmoothedBinaryOptimal hρ (by rwa [lipschitzConst_ar_eq]) xStar

end Papers.arxiv_2407_11079
