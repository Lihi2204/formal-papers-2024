module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Srivathsa Acharya, P. Vijay Kumar, and
Viveck R. Cadambe, "On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed
Data Storage Systems", arXiv:2405.06641 (v2), https://arxiv.org/abs/2405.06641v2. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2405_06641.GraphColoring
public import Papers.arxiv_2405_06641.Model
public import Papers.arxiv_2405_06641.OptimalStorage

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# AWS Geo-Distributed Data-Storage System Application

Formalization of the 6-node, 4-file Amazon Web Services (AWS) public cloud geo-distributed
data-storage system application (Section V, Figures 5 and 6, and Table II) from Srivathsa Acharya,
P. Vijay Kumar, and Viveck R. Cadambe, *On Existence of Latency Optimal Uncoded Storage Schemes in
Geo-Distributed Data Storage Systems* (`arXiv:2405.06641v2`), under standard Lean axioms.

The six AWS regions are indexed by `Fin 6` as Seoul (`S = 0`), Mumbai (`M = 1`), Ireland (`I = 2`),
London (`L = 3`), California (`C = 4`), and Oregon (`O = 5`), and the four information files are
indexed by `Fin 4` as $W_1, W_2, W_3, W_4$ (`0, 1, 2, 3`).

## Main declarations

- `Papers.arxiv_2405_06641.awsRTT`, `Papers.arxiv_2405_06641.awsNetwork`: symmetric inter-node
  round-trip times (in ms) and `StorageNetwork 6` instance for the 6-node AWS network.
- `Papers.arxiv_2405_06641.awsNearestNeighbor`,
  `Papers.arxiv_2405_06641.aws_isNearestNeighborGraph`,
  `Papers.arxiv_2405_06641.aws_unique_nearestNeighborGraph`: the unique 3-nearest-neighbor
  directed graph $\mathcal{G}_3$ on `awsNetwork`.
- `Papers.arxiv_2405_06641.aws_isNClique_five`, `Papers.arxiv_2405_06641.aws_not_adj_L_C`,
  `Papers.arxiv_2405_06641.awsColoring`,
  `Papers.arxiv_2405_06641.aws_chromaticNumber_extendedGraph`: the 5-clique `{S, M, I, L, O}`
  and non-edge `{L, C}` in the extended graph $\mathcal{H}$, the explicit 5-coloring merging London
  and California, and $\chi(\mathcal{H}) = 5$.
- `Papers.arxiv_2405_06641.aws_no_admissible_uncoded`,
  `Papers.arxiv_2405_06641.aws_no_optimal_uncoded`: non-existence of an admissible or
  latency-optimal uncoded 4-file storage scheme over any field `F`.
- `Papers.arxiv_2405_06641.aws_receiveNodes_zero`,
  `Papers.arxiv_2405_06641.aws_missingFile_zero_zero`,
  `Papers.arxiv_2405_06641.aws_missingFile_zero_one`,
  `Papers.arxiv_2405_06641.aws_missingFile_zero_four`,
  `Papers.arxiv_2405_06641.aws_missingFile_zero_five`,
  `Papers.arxiv_2405_06641.aws_codedFileIndices_zero`: receive-node set, missing-file indices,
  and coded file index set `{0, 1, 3}` at Seoul.
- `Papers.arxiv_2405_06641.awsBinaryCode`,
  `Papers.arxiv_2405_06641.awsBinaryCode_isAdmissible`,
  `Papers.arxiv_2405_06641.awsBinaryCode_encode_S`,
  `Papers.arxiv_2405_06641.awsBinaryCode_decode_S`,
  `Papers.arxiv_2405_06641.awsBinaryCode_decode_M`,
  `Papers.arxiv_2405_06641.awsBinaryCode_decode_C_O`,
  `Papers.arxiv_2405_06641.awsBinaryCode_canDecodeFile_iff`: the admissible binary
  ($\mathbb{F}_2$) index-coding storage scheme, its XOR encoding and decoding identities, and its
  exact decodability characterization.
- `Papers.arxiv_2405_06641.awsTableIILatency`,
  `Papers.arxiv_2405_06641.awsBinaryCode_fileLatency`,
  `Papers.arxiv_2405_06641.awsBinaryCode_worstCaseLatency`,
  `Papers.arxiv_2405_06641.awsBinaryCode_averageLatency`,
  `Papers.arxiv_2405_06641.awsNetwork_averageLatencyLowerBound`: all 24 file recovery latencies,
  all 6 per-node worst-case latencies, exact average latency $245 / 3$ ms ($81.67$ ms), and exact
  average-latency lower bound $611 / 8$ ms ($76.375$ ms, printed as $76.37$ ms).

## Source correspondence

- **Section V & Figure 5**: `awsRTT`, `awsNetwork`.
- **Section V & Figure 6**: `awsNearestNeighbor`,
  `aws_isNearestNeighborGraph`, `aws_unique_nearestNeighborGraph`, `aws_isNClique_five`,
  `aws_not_adj_L_C`, `awsColoring`, `aws_chromaticNumber_extendedGraph`,
  `aws_no_admissible_uncoded`, `aws_no_optimal_uncoded`.
- **Section V & Table II**: `aws_receiveNodes_zero`,
  `aws_missingFile_zero_zero`, `aws_missingFile_zero_one`, `aws_missingFile_zero_four`,
  `aws_missingFile_zero_five`, `aws_codedFileIndices_zero`, `awsBinaryCode`,
  `awsBinaryCode_isAdmissible`, `awsBinaryCode_encode_S`, `awsBinaryCode_decode_S`,
  `awsBinaryCode_decode_M`, `awsBinaryCode_decode_C_O`, `awsBinaryCode_canDecodeFile_iff`,
  `awsTableIILatency`, `awsBinaryCode_fileLatency`, `awsBinaryCode_worstCaseLatency`,
  `awsBinaryCode_averageLatency`, `awsNetwork_averageLatencyLowerBound`.

## Formalization notes

In Figure 5, the printed California row `[138, 138, 230, 146, 0, 22]` is
asymmetric with the California column `[138, 228, 138, 146, 0, 22]` (the Mumbai and Ireland entries
are swapped/garbled). Here `awsRTT` uses the upper-triangle symmetrization
`[138, 228, 138, 146, 0, 22]`, which matches Figure 6 and Table II; see
`Papers/arxiv_2405_06641/Errata.lean` and `Papers/arxiv_2405_06641/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_06641

/-! ### AWS Storage Network and Inter-Node Round-Trip Times -/

/-- Symmetric inter-node round-trip times (in ms) for the 6-node AWS geo-distributed storage
network with nodes indexed as Seoul (`0`), Mumbai (`1`), Ireland (`2`), London (`3`), California
(`4`), and Oregon (`5`). -/
def awsRTT (i j : Fin 6) : ℝ :=
  (![![0, 120, 230, 240, 138, 126],
     ![120, 0, 121, 113, 228, 220],
     ![230, 121, 0, 13, 138, 126],
     ![240, 113, 13, 0, 146, 137],
     ![138, 228, 138, 146, 0, 22],
     ![126, 220, 126, 137, 22, 0]] : Fin 6 → Fin 6 → ℝ) i j

/-- Definitional expansion of `awsRTT`. -/
theorem awsRTT_def (i j : Fin 6) :
    awsRTT i j =
      (![![0, 120, 230, 240, 138, 126],
         ![120, 0, 121, 113, 228, 220],
         ![230, 121, 0, 13, 138, 126],
         ![240, 113, 13, 0, 146, 137],
         ![138, 228, 138, 146, 0, 22],
         ![126, 220, 126, 137, 22, 0]] : Fin 6 → Fin 6 → ℝ) i j := by
  rfl

/-- The 6-node AWS geo-distributed storage network equipped with round-trip times `awsRTT`. -/
def awsNetwork : StorageNetwork 6 where
  rtt := awsRTT
  rtt_symm i j := by fin_cases i <;> fin_cases j <;> norm_num [awsRTT]
  rtt_self i := by fin_cases i <;> norm_num [awsRTT]
  rtt_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [awsRTT]

/-- Definitional expansion of `awsNetwork.rtt`. -/
@[simp, grind =]
theorem awsNetwork_rtt_def (i j : Fin 6) : awsNetwork.rtt i j = awsRTT i j := by
  rfl

/-! ### Unique 3-Nearest-Neighbor Directed Graph $\mathcal{G}_3$ -/

private def awsInNeighborList : Fin 6 → Finset (Fin 6) :=
  ![{1, 5, 4}, {3, 0, 2}, {3, 1, 5}, {2, 1, 5}, {5, 0, 2}, {4, 0, 2}]

/-- The 3-nearest-neighbor directed graph $\mathcal{G}_3$ on the 6-node AWS network for $k = 4$
files, where each node has incoming edges from its three closest peers. -/
def awsNearestNeighbor : Digraph (Fin 6) where
  Adj t i := t ∈ awsInNeighborList i

private lemma awsNearestNeighbor_adj_iff (t i : Fin 6) :
    awsNearestNeighbor.Adj t i ↔ t ∈ awsInNeighborList i :=
  Iff.rfl

/-- The AWS 3-nearest-neighbor directed graph is loopless. -/
theorem awsNearestNeighbor_isLoopless : awsNearestNeighbor.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro i
  rw [awsNearestNeighbor_adj_iff]
  fin_cases i <;> decide

/-- Explicit incoming neighbor sets of `awsNearestNeighbor`. -/
theorem awsNearestNeighbor_inNeighbors (i : Fin 6) :
    inNeighbors awsNearestNeighbor i =
      (![{1, 5, 4}, {3, 0, 2}, {3, 1, 5}, {2, 1, 5}, {5, 0, 2}, {4, 0, 2}] :
        Fin 6 → Finset (Fin 6)) i := by
  ext t
  rw [mem_inNeighbors, awsNearestNeighbor_adj_iff]
  rfl

/-- Every node in `awsNearestNeighbor` has exactly `3` incoming neighbors. -/
@[simp, grind =]
theorem awsNearestNeighbor_card_inNeighbors (i : Fin 6) :
    (inNeighbors awsNearestNeighbor i).card = 3 := by
  rw [awsNearestNeighbor_inNeighbors]
  fin_cases i <;> decide

private lemma awsRTT_lt_of_mem_closed_of_notMem_closed (i u t : Fin 6)
    (hu : u ∈ insert i (awsInNeighborList i)) (ht : t ∉ insert i (awsInNeighborList i)) :
    awsRTT u i < awsRTT t i := by
  fin_cases i <;> fin_cases u <;> fin_cases t <;>
    first | (exfalso; revert hu ht; decide) | norm_num [awsRTT]

/-- `awsNearestNeighbor` is a 3-nearest-neighbor directed graph of `awsNetwork` for $k = 4$. -/
theorem aws_isNearestNeighborGraph : IsNearestNeighborGraph awsNetwork 4 awsNearestNeighbor := by
  rw [isNearestNeighborGraph_def]
  refine ⟨awsNearestNeighbor_isLoopless, fun i ↦ ⟨awsNearestNeighbor_card_inNeighbors i, ?_⟩⟩
  intro t ht u hu
  rw [awsNetwork_rtt_def, awsNetwork_rtt_def]
  rw [awsNearestNeighbor_inNeighbors] at ht
  rw [closedInNeighborhood_def, awsNearestNeighbor_inNeighbors] at hu
  exact le_of_lt (awsRTT_lt_of_mem_closed_of_notMem_closed i t u (Finset.mem_insert_of_mem ht) hu)

/-- `awsNearestNeighbor` is the unique 3-nearest-neighbor directed graph of `awsNetwork` for
$k = 4$. -/
theorem aws_unique_nearestNeighborGraph {D : Digraph (Fin 6)}
    (hD : IsNearestNeighborGraph awsNetwork 4 D) :
    D = awsNearestNeighbor := by
  have hclosed :
      ∀ i : Fin 6, closedInNeighborhood D i = closedInNeighborhood awsNearestNeighbor i := by
    intro i
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      by_contra ht_not
      have hnot_sub : ¬ closedInNeighborhood awsNearestNeighbor i ⊆ closedInNeighborhood D i := by
        intro hsub
        have hEq := Finset.eq_of_subset_of_card_le hsub (by
          rw [hD.card_closedInNeighborhood (by decide),
            aws_isNearestNeighborGraph.card_closedInNeighborhood (by decide)])
        exact ht_not (hEq ▸ ht)
      obtain ⟨u, hu_aws, hu_notD⟩ := Finset.not_subset.mp hnot_sub
      have hle : awsNetwork.rtt t i ≤ awsNetwork.rtt u i :=
        hD.rtt_le_of_mem_closedInNeighborhood i ht hu_notD
      rw [closedInNeighborhood_def, awsNearestNeighbor_inNeighbors] at hu_aws ht_not
      have hlt : awsRTT u i < awsRTT t i :=
        awsRTT_lt_of_mem_closed_of_notMem_closed i u t hu_aws ht_not
      rw [awsNetwork_rtt_def, awsNetwork_rtt_def] at hle
      exact not_lt_of_ge hle hlt
    · rw [hD.card_closedInNeighborhood (by decide),
        aws_isNearestNeighborGraph.card_closedInNeighborhood (by decide)]
  ext t i
  have hmem := congrArg (fun S : Finset (Fin 6) ↦ t ∈ S) (hclosed i)
  simp only [mem_closedInNeighborhood] at hmem
  by_cases hti : t = i
  · subst hti
    simp [hD.isLoopless.not_adj_self t, awsNearestNeighbor_isLoopless.not_adj_self t]
  · simpa [hti] using hmem

/-! ### Extended Graph $\mathcal{H}$, 5-Clique, Chromatic Number, and Uncoded Impossibility -/

private lemma aws_extendedGraph_adj_iff (u v : Fin 6) :
    (extendedGraph awsNearestNeighbor).Adj u v ↔
      u ≠ v ∧
        ∃ w : Fin 6,
          u ∈ insert w (awsInNeighborList w) ∧ v ∈ insert w (awsInNeighborList w) := by
  rw [extendedGraph_adj_iff_exists_closedInNeighborhood]
  simp only [closedInNeighborhood_def, awsNearestNeighbor_inNeighbors]
  rfl

/-- The five nodes `{S, M, I, L, O}` (`{0, 1, 2, 3, 5}`) form a 5-clique in the extended graph
`extendedGraph awsNearestNeighbor`. -/
theorem aws_isNClique_five :
    (extendedGraph awsNearestNeighbor).IsNClique 5 ({0, 1, 2, 3, 5} : Finset (Fin 6)) := by
  refine ⟨?_, by decide⟩
  intro u hu v hv huv
  rw [aws_extendedGraph_adj_iff]
  fin_cases u <;> fin_cases v <;>
    first | (exfalso; revert hu hv huv; decide) | decide

/-- London (`3`) and California (`4`) are non-adjacent in `extendedGraph awsNearestNeighbor`. -/
theorem aws_not_adj_L_C : ¬(extendedGraph awsNearestNeighbor).Adj 3 4 := by
  rw [aws_extendedGraph_adj_iff]
  decide

/-- An explicit 5-vertex coloring of `extendedGraph awsNearestNeighbor` using colors
`Option (Fin 4)` (where `none` is the coded color assigned to Seoul and `some j` represents uncoded
file `j`, assigning the same color `some 2` to London and California). -/
def awsColoring : (extendedGraph awsNearestNeighbor).Coloring (Option (Fin 4)) :=
  SimpleGraph.Coloring.mk
    (![none, some 0, some 1, some 2, some 2, some 3] : Fin 6 → Option (Fin 4))
    fun {u v} hadj ↦ by
      rw [aws_extendedGraph_adj_iff] at hadj
      fin_cases u <;> fin_cases v <;>
        first | (exfalso; revert hadj; decide) | decide

/-- Evaluation of `awsColoring` at each AWS node. -/
@[simp, grind =]
theorem awsColoring_apply (i : Fin 6) :
    awsColoring i = (![none, some 0, some 1, some 2, some 2, some 3] : Fin 6 → Option (Fin 4)) i :=
  by rfl

/-- The extended graph `extendedGraph awsNearestNeighbor` has chromatic number `5`. -/
theorem aws_chromaticNumber_extendedGraph :
    (extendedGraph awsNearestNeighbor).chromaticNumber = 5 := by
  refine le_antisymm ?_ ?_
  · let e : Option (Fin 4) ≃ Fin 5 := finSuccEquivLast.symm
    let C5 : (extendedGraph awsNearestNeighbor).Coloring (Fin 5) :=
      SimpleGraph.Coloring.mk (fun v ↦ e (awsColoring v)) fun {u v} hadj ↦
        e.injective.ne (awsColoring.valid hadj)
    exact SimpleGraph.Colorable.chromaticNumber_le ⟨C5⟩
  · have hcl := aws_isNClique_five.1.card_le_chromaticNumber
    rw [aws_isNClique_five.2] at hcl
    exact hcl

/-- No admissible uncoded 4-file storage scheme exists on `awsNearestNeighbor`. -/
theorem aws_no_admissible_uncoded :
    ¬∃ σ : Fin 6 → Fin 4, IsAdmissibleUncoded σ awsNearestNeighbor := by
  rw [exists_isAdmissibleUncoded_iff_chromaticNumber_eq awsNearestNeighbor_isLoopless
    awsNearestNeighbor_card_inNeighbors (by decide) (by decide), aws_chromaticNumber_extendedGraph]
  decide

/-- Over any field `F`, no surjective uncoded 4-file storage scheme on `awsNetwork` simultaneously
achieves the per-node worst-case latency lower bound at every node and the average latency lower
bound. -/
theorem aws_no_optimal_uncoded (F : Type*) [Field F] :
    ¬∃ (σ : UncodedScheme 6 4) (hσ : Function.Surjective σ),
      (∀ i : Fin 6,
        awsNetwork.worstCaseLatency (σ.toLinearStorageCode F hσ) i = awsNetwork.sortedRTT i 3) ∧
        awsNetwork.averageLatency (σ.toLinearStorageCode F hσ) =
          awsNetwork.averageLatencyLowerBound 4 (by decide) := by
  intro hex
  obtain ⟨D, hD, hchrom⟩ :=
    (exists_optimal_uncoded_iff_exists_nearestNeighborGraph_chromaticNumber_eq F awsNetwork 4
      (by decide) (by decide)).mp hex
  rw [aws_unique_nearestNeighborGraph hD, aws_chromaticNumber_extendedGraph] at hchrom
  exact absurd hchrom (by decide)

/-! ### Missing Files, Coded Index Set, and Admissible Binary Storage Code -/

/-- The receive-node set of Seoul (`0`) in `awsNearestNeighbor` is `{M, C, O}` (`{1, 4, 5}`). -/
theorem aws_receiveNodes_zero : receiveNodes awsNearestNeighbor 0 = {1, 4, 5} := by
  ext j
  rw [mem_receiveNodes, awsNearestNeighbor_adj_iff]
  fin_cases j <;> decide

private lemma aws_missingFile_eq_of_forall {r : Fin 6} {j : Fin 4}
    (hr : r ∈ insert (0 : Fin 6) (receiveNodes awsNearestNeighbor 0))
    (hmiss : ∀ u ∈ (closedInNeighborhood awsNearestNeighbor r).erase 0, awsColoring u ≠ some j) :
    missingFile awsNearestNeighbor awsColoring 0 r = j := by
  have hmem : j ∈ missingFileSet awsNearestNeighbor awsColoring 0 r :=
    (mem_missingFileSet awsNearestNeighbor awsColoring 0 r j).mpr hmiss
  exact ((mem_missingFileSet_iff_eq_missingFile awsColoring awsNearestNeighbor_isLoopless
    awsNearestNeighbor_card_inNeighbors (by simp [awsColoring_apply]) hr j).mp hmem).symm

/-- The missing file at Seoul (`0`) with respect to coded node Seoul is $W_2$ (`1`). -/
theorem aws_missingFile_zero_zero : missingFile awsNearestNeighbor awsColoring 0 0 = 1 := by
  refine aws_missingFile_eq_of_forall (Finset.mem_insert_self 0 _) fun u hu ↦ ?_
  rw [Finset.mem_erase, closedInNeighborhood_def, awsNearestNeighbor_inNeighbors] at hu
  fin_cases u <;> first | (exfalso; revert hu; decide) | (rw [awsColoring_apply]; decide)

/-- The missing file at Mumbai (`1`) with respect to coded node Seoul is $W_4$ (`3`). -/
theorem aws_missingFile_zero_one : missingFile awsNearestNeighbor awsColoring 0 1 = 3 := by
  refine aws_missingFile_eq_of_forall (by rw [aws_receiveNodes_zero]; decide) fun u hu ↦ ?_
  rw [Finset.mem_erase, closedInNeighborhood_def, awsNearestNeighbor_inNeighbors] at hu
  fin_cases u <;> first | (exfalso; revert hu; decide) | (rw [awsColoring_apply]; decide)

/-- The missing file at California (`4`) with respect to coded node Seoul is $W_1$ (`0`). -/
theorem aws_missingFile_zero_four : missingFile awsNearestNeighbor awsColoring 0 4 = 0 := by
  refine aws_missingFile_eq_of_forall (by rw [aws_receiveNodes_zero]; decide) fun u hu ↦ ?_
  rw [Finset.mem_erase, closedInNeighborhood_def, awsNearestNeighbor_inNeighbors] at hu
  fin_cases u <;> first | (exfalso; revert hu; decide) | (rw [awsColoring_apply]; decide)

/-- The missing file at Oregon (`5`) with respect to coded node Seoul is $W_1$ (`0`). -/
theorem aws_missingFile_zero_five : missingFile awsNearestNeighbor awsColoring 0 5 = 0 := by
  refine aws_missingFile_eq_of_forall (by rw [aws_receiveNodes_zero]; decide) fun u hu ↦ ?_
  rw [Finset.mem_erase, closedInNeighborhood_def, awsNearestNeighbor_inNeighbors] at hu
  fin_cases u <;> first | (exfalso; revert hu; decide) | (rw [awsColoring_apply]; decide)

/-- The coded file index set summed at Seoul (`0`) is `{0, 1, 3}` ($W_1, W_2, W_4$). -/
theorem aws_codedFileIndices_zero :
    codedFileIndices awsNearestNeighbor awsColoring 0 = {0, 1, 3} := by
  rw [codedFileIndices_def, aws_receiveNodes_zero]
  ext j
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, rfl | rfl | rfl | rfl, rfl⟩
    · simp [aws_missingFile_zero_zero]
    · simp [aws_missingFile_zero_one]
    · simp [aws_missingFile_zero_four]
    · simp [aws_missingFile_zero_five]
  · rintro (rfl | rfl | rfl)
    · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), aws_missingFile_zero_four⟩
    · exact ⟨0, Or.inl rfl, aws_missingFile_zero_zero⟩
    · exact ⟨1, Or.inr (Or.inl rfl), aws_missingFile_zero_one⟩

/-- The binary ($\mathbb{F}_2$) index-coding linear storage code for the 6-node, 4-file AWS network
derived from the 5-coloring `awsColoring`. -/
noncomputable def awsBinaryCode : LinearStorageCode 6 4 1 (ZMod 2) :=
  binaryStorageCode awsNearestNeighbor awsColoring awsNearestNeighbor_isLoopless
    awsNearestNeighbor_card_inNeighbors (by decide)

/-- The binary storage code `awsBinaryCode` is admissible on `awsNearestNeighbor`. -/
theorem awsBinaryCode_isAdmissible : IsAdmissible awsBinaryCode awsNearestNeighbor :=
  binaryStorageCode_isAdmissible awsNearestNeighbor awsColoring awsNearestNeighbor_isLoopless
    awsNearestNeighbor_card_inNeighbors (by decide)

/-- Encoding equation at Seoul (`0`): $X_S = W_1 + W_2 + W_4$ over $\mathbb{F}_2$. -/
theorem awsBinaryCode_encode_S (W : Fin 4 × Fin 1 → ZMod 2) :
    awsBinaryCode.encode W (0, 0) = W (0, 0) + W (1, 0) + W (3, 0) := by
  rw [awsBinaryCode, binaryStorageCode_encode_coded_node _ _ _ _ _ W (by simp [awsColoring_apply]),
    aws_codedFileIndices_zero]
  simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
  abel

private lemma awsBinaryCode_encode_apply (W : Fin 4 × Fin 1 → ZMod 2) (t : Fin 6) :
    awsBinaryCode.encode W (t, 0) =
      match t with
      | 0 => W (0, 0) + W (1, 0) + W (3, 0)
      | 1 => W (0, 0)
      | 2 => W (1, 0)
      | 3 => W (2, 0)
      | 4 => W (2, 0)
      | 5 => W (3, 0) := by
  fin_cases t
  · exact awsBinaryCode_encode_S W
  · exact binaryStorageCode_encode_uncoded_node _ _ _ _ _ W (by simp [awsColoring_apply])
  · exact binaryStorageCode_encode_uncoded_node _ _ _ _ _ W (by simp [awsColoring_apply])
  · exact binaryStorageCode_encode_uncoded_node _ _ _ _ _ W (by simp [awsColoring_apply])
  · exact binaryStorageCode_encode_uncoded_node _ _ _ _ _ W (by simp [awsColoring_apply])
  · exact binaryStorageCode_encode_uncoded_node _ _ _ _ _ W (by simp [awsColoring_apply])

private lemma zmod2_add_cancel (a b c : ZMod 2) : c = a + b + c + a + b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Decoding equation at Seoul (`0`): $W_2 = X_S + X_M + X_O$ over $\mathbb{F}_2$. -/
theorem awsBinaryCode_decode_S (W : Fin 4 × Fin 1 → ZMod 2) :
    W (1, 0) =
      awsBinaryCode.encode W (0, 0) + awsBinaryCode.encode W (1, 0) +
        awsBinaryCode.encode W (5, 0) := by
  simp only [awsBinaryCode_encode_apply]
  exact (zmod2_add_cancel (W (0, 0)) (W (3, 0)) (W (1, 0))).trans (by abel)

/-- Decoding equation at Mumbai (`1`): $W_4 = X_S + X_M + X_I$ over $\mathbb{F}_2$. -/
theorem awsBinaryCode_decode_M (W : Fin 4 × Fin 1 → ZMod 2) :
    W (3, 0) =
      awsBinaryCode.encode W (0, 0) + awsBinaryCode.encode W (1, 0) +
        awsBinaryCode.encode W (2, 0) := by
  simp only [awsBinaryCode_encode_apply]
  exact zmod2_add_cancel (W (0, 0)) (W (1, 0)) (W (3, 0))

/-- Decoding equation at California (`4`) and Oregon (`5`): $W_1 = X_S + X_I + X_O$ over
$\mathbb{F}_2$. -/
theorem awsBinaryCode_decode_C_O (W : Fin 4 × Fin 1 → ZMod 2) :
    W (0, 0) =
      awsBinaryCode.encode W (0, 0) + awsBinaryCode.encode W (2, 0) +
        awsBinaryCode.encode W (5, 0) := by
  simp only [awsBinaryCode_encode_apply]
  exact (zmod2_add_cancel (W (1, 0)) (W (3, 0)) (W (0, 0))).trans (by abel)

/-! ### Exact Decodability Characterization and Table II Latencies -/

private lemma awsBinaryCode_eval_zero_of_canDecodeFile {S : Finset (Fin 6)} {j : Fin 4}
    (h : awsBinaryCode.CanDecodeFile S j) (W : Fin 4 × Fin 1 → ZMod 2)
    (hW : ∀ t ∈ S, awsBinaryCode.encode W (t, 0) = 0) : W (j, 0) = 0 := by
  obtain ⟨r, hrS, hrG⟩ := (awsBinaryCode.canDecodeFile_def S j).mp h 0
  have hextract :
      ∑ x : Fin 6 × Fin 1, awsBinaryCode.encode W x * r x = W (j, 0) := by
    calc
      ∑ x : Fin 6 × Fin 1, awsBinaryCode.encode W x * r x =
          ∑ x : Fin 6 × Fin 1,
            (∑ p : Fin 4 × Fin 1, W p * awsBinaryCode.genMatrix p x) * r x := by
        simp [LinearStorageCode.encode_apply, Matrix.vecMul, dotProduct]
      _ = ∑ p : Fin 4 × Fin 1,
            W p * ∑ x : Fin 6 × Fin 1, awsBinaryCode.genMatrix p x * r x := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ p : Fin 4 × Fin 1, W p * (if p = (j, 0) then 1 else 0) :=
        Finset.sum_congr rfl fun ⟨j', a'⟩ _ ↦ by rw [hrG j' a']
      _ = W (j, 0) := by simp
  rw [← hextract, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [Fin.sum_univ_one]
  by_cases ht : t ∈ S
  · rw [hW t ht, zero_mul]
  · rw [hrS t 0 ht, mul_zero]

private lemma awsBinaryCode_false_of_pair {S : Finset (Fin 6)} {j : Fin 4}
    (h : awsBinaryCode.CanDecodeFile S j) {u v : Fin 6} (hu : u ∉ S) (hv : v ∉ S)
    (f : Fin 4 → ZMod 2) (hfj : f j ≠ 0)
    (hvanish :
      ∀ t : Fin 6, t ≠ u → t ≠ v →
        (match t with
          | 0 => f 0 + f 1 + f 3
          | 1 => f 0
          | 2 => f 1
          | 3 => f 2
          | 4 => f 2
          | 5 => f 3) = 0) : False := by
  refine hfj (awsBinaryCode_eval_zero_of_canDecodeFile h (fun p ↦ f p.1) fun t ht ↦ ?_)
  rw [awsBinaryCode_encode_apply]
  exact hvanish t (fun htu ↦ hu (htu ▸ ht)) (fun htv ↦ hv (htv ▸ ht))

private lemma awsBinaryCode_genMatrix_apply (j : Fin 4) (t : Fin 6) :
    awsBinaryCode.genMatrix (j, 0) (t, 0) =
      match (![none, some 0, some 1, some 2, some 2, some 3] : Fin 6 → Option (Fin 4)) t with
      | some c => if j = c then 1 else 0
      | none => if j ∈ ({0, 1, 3} : Finset (Fin 4)) then 1 else 0 := by
  rw [awsBinaryCode, binaryStorageCode_genMatrix, binaryCodeGenMatrix_apply, awsColoring_apply]
  cases h : (![none, some 0, some 1, some 2, some 2, some 3] : Fin 6 → Option (Fin 4)) t with
  | some c => rfl
  | none =>
    have ht : t = 0 := by fin_cases t <;> simp at h ⊢
    subst ht
    rw [aws_codedFileIndices_zero]

private lemma awsBinaryCode_canDecode_of_set {S U : Finset (Fin 6)} {j : Fin 4} (hUS : U ⊆ S)
    (hchk :
      ∀ j' : Fin 4,
        ∑ t : Fin 6,
            (match (![none, some 0, some 1, some 2, some 2, some 3] :
                Fin 6 → Option (Fin 4)) t with
              | some c => if j' = c then (1 : ZMod 2) else 0
              | none => if j' ∈ ({0, 1, 3} : Finset (Fin 4)) then 1 else 0) *
              (if t ∈ U then 1 else 0) =
          if j' = j then 1 else 0) :
    awsBinaryCode.CanDecodeFile S j := by
  rw [awsBinaryCode.canDecodeFile_def]
  intro a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  refine ⟨fun x ↦ if x.1 ∈ U then 1 else 0,
    fun t _ htS ↦ ite_eq_right_iff.mpr fun h ↦ (htS (hUS h)).elim, ?_⟩
  intro j' a'
  obtain rfl : a' = 0 := Subsingleton.elim a' 0
  rw [Fintype.sum_prod_type]
  simpa only [Fin.sum_univ_one, awsBinaryCode_genMatrix_apply, Prod.mk.injEq, and_true] using
    hchk j'

private lemma subset_triple_of_mem {S : Finset (Fin 6)} {a b c : Fin 6}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : ({a, b, c} : Finset (Fin 6)) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- Exact characterization of file decodability from any node subset `S : Finset (Fin 6)` under
`awsBinaryCode`:
- $W_1$ (`0`): `1 ∈ S ∨ (0 ∈ S ∧ 2 ∈ S ∧ 5 ∈ S)`,
- $W_2$ (`1`): `2 ∈ S ∨ (0 ∈ S ∧ 1 ∈ S ∧ 5 ∈ S)`,
- $W_3$ (`2`): `3 ∈ S ∨ 4 ∈ S`,
- $W_4$ (`3`): `5 ∈ S ∨ (0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S)`. -/
theorem awsBinaryCode_canDecodeFile_iff (S : Finset (Fin 6)) (j : Fin 4) :
    awsBinaryCode.CanDecodeFile S j ↔
      match j with
      | 0 => 1 ∈ S ∨ (0 ∈ S ∧ 2 ∈ S ∧ 5 ∈ S)
      | 1 => 2 ∈ S ∨ (0 ∈ S ∧ 1 ∈ S ∧ 5 ∈ S)
      | 2 => 3 ∈ S ∨ 4 ∈ S
      | 3 => 5 ∈ S ∨ (0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S) := by
  fin_cases j
  · constructor
    · intro h
      by_contra hnot
      push Not at hnot
      obtain ⟨h1, h025⟩ := hnot
      by_cases h0 : (0 : Fin 6) ∈ S
      · by_cases h2 : (2 : Fin 6) ∈ S
        · exact awsBinaryCode_false_of_pair h h1 (h025 h0 h2) ![1, 0, 0, 1] (by decide) (by decide)
        · exact awsBinaryCode_false_of_pair h h1 h2 ![1, 1, 0, 0] (by decide) (by decide)
      · exact awsBinaryCode_false_of_pair h h0 h1 ![1, 0, 0, 0] (by decide) (by decide)
    · rintro (h1 | ⟨h0, h2, h5⟩)
      · exact awsBinaryCode_canDecode_of_set (U := {1}) (by simpa using h1) (by decide)
      · exact awsBinaryCode_canDecode_of_set (U := {0, 2, 5})
          (subset_triple_of_mem h0 h2 h5) (by decide)
  · constructor
    · intro h
      by_contra hnot
      push Not at hnot
      obtain ⟨h2, h015⟩ := hnot
      by_cases h0 : (0 : Fin 6) ∈ S
      · by_cases h1 : (1 : Fin 6) ∈ S
        · exact awsBinaryCode_false_of_pair h h2 (h015 h0 h1) ![0, 1, 0, 1] (by decide) (by decide)
        · exact awsBinaryCode_false_of_pair h h1 h2 ![1, 1, 0, 0] (by decide) (by decide)
      · exact awsBinaryCode_false_of_pair h h0 h2 ![0, 1, 0, 0] (by decide) (by decide)
    · rintro (h2 | ⟨h0, h1, h5⟩)
      · exact awsBinaryCode_canDecode_of_set (U := {2}) (by simpa using h2) (by decide)
      · exact awsBinaryCode_canDecode_of_set (U := {0, 1, 5})
          (subset_triple_of_mem h0 h1 h5) (by decide)
  · constructor
    · intro h
      by_contra hnot
      push Not at hnot
      exact awsBinaryCode_false_of_pair h hnot.1 hnot.2 ![0, 0, 1, 0] (by decide) (by decide)
    · rintro (h3 | h4)
      · exact awsBinaryCode_canDecode_of_set (U := {3}) (by simpa using h3) (by decide)
      · exact awsBinaryCode_canDecode_of_set (U := {4}) (by simpa using h4) (by decide)
  · constructor
    · intro h
      by_contra hnot
      push Not at hnot
      obtain ⟨h5, h012⟩ := hnot
      by_cases h0 : (0 : Fin 6) ∈ S
      · by_cases h1 : (1 : Fin 6) ∈ S
        · exact awsBinaryCode_false_of_pair h (h012 h0 h1) h5 ![0, 1, 0, 1] (by decide) (by decide)
        · exact awsBinaryCode_false_of_pair h h1 h5 ![1, 0, 0, 1] (by decide) (by decide)
      · exact awsBinaryCode_false_of_pair h h0 h5 ![0, 0, 0, 1] (by decide) (by decide)
    · rintro (h5 | ⟨h0, h1, h2⟩)
      · exact awsBinaryCode_canDecode_of_set (U := {5}) (by simpa using h5) (by decide)
      · exact awsBinaryCode_canDecode_of_set (U := {0, 1, 2})
          (subset_triple_of_mem h0 h1 h2) (by decide)

/-- The 24 file recovery latencies (in ms) for `awsBinaryCode` across the 6 AWS nodes and 4 files.
-/
def awsTableIILatency (i : Fin 6) (j : Fin 4) : ℝ :=
  (![![120, 126, 138, 126],
     ![0, 121, 113, 121],
     ![121, 0, 13, 126],
     ![113, 13, 0, 137],
     ![138, 138, 0, 22],
     ![126, 126, 22, 0]] : Fin 6 → Fin 4 → ℝ) i j

/-- Definitional expansion of `awsTableIILatency`. -/
theorem awsTableIILatency_def (i : Fin 6) (j : Fin 4) :
    awsTableIILatency i j =
      (![![120, 126, 138, 126],
         ![0, 121, 113, 121],
         ![121, 0, 13, 126],
         ![113, 13, 0, 137],
         ![138, 138, 0, 22],
         ![126, 126, 22, 0]] : Fin 6 → Fin 4 → ℝ) i j := by
  rfl

private lemma eq_of_le_iff_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ L : ℝ, 0 ≤ L → (x ≤ L ↔ y ≤ L)) : x = y :=
  le_antisymm ((h y hy).mpr le_rfl) ((h x hx).mp le_rfl)

/-- Every file recovery latency of `awsBinaryCode` on `awsNetwork` equals the corresponding entry of
`awsTableIILatency`. -/
theorem awsBinaryCode_fileLatency (i : Fin 6) (j : Fin 4) :
    awsNetwork.fileLatency awsBinaryCode i j = awsTableIILatency i j := by
  have hnonneg : 0 ≤ awsTableIILatency i j := by
    fin_cases i <;> fin_cases j <;> norm_num [awsTableIILatency]
  refine eq_of_le_iff_nonneg (awsNetwork.fileLatency_nonneg awsBinaryCode i j) hnonneg fun L hL ↦ ?_
  rw [awsNetwork.fileLatency_le_iff awsBinaryCode i j hL, awsBinaryCode_canDecodeFile_iff]
  fin_cases j
  · simp only [StorageNetwork.mem_accessibleNodes, awsNetwork_rtt_def, ← max_le_iff, ← min_le_iff]
    have hval :
        min (awsRTT 1 i) (max (awsRTT 0 i) (max (awsRTT 2 i) (awsRTT 5 i))) =
          awsTableIILatency i 0 := by
      fin_cases i <;> norm_num [awsRTT, awsTableIILatency]
    rw [hval]
    rfl
  · simp only [StorageNetwork.mem_accessibleNodes, awsNetwork_rtt_def, ← max_le_iff, ← min_le_iff]
    have hval :
        min (awsRTT 2 i) (max (awsRTT 0 i) (max (awsRTT 1 i) (awsRTT 5 i))) =
          awsTableIILatency i 1 := by
      fin_cases i <;> norm_num [awsRTT, awsTableIILatency]
    rw [hval]
    rfl
  · simp only [StorageNetwork.mem_accessibleNodes, awsNetwork_rtt_def, ← min_le_iff]
    have hval : min (awsRTT 3 i) (awsRTT 4 i) = awsTableIILatency i 2 := by
      fin_cases i <;> norm_num [awsRTT, awsTableIILatency]
    rw [hval]
    rfl
  · simp only [StorageNetwork.mem_accessibleNodes, awsNetwork_rtt_def, ← max_le_iff, ← min_le_iff]
    have hval :
        min (awsRTT 5 i) (max (awsRTT 0 i) (max (awsRTT 1 i) (awsRTT 2 i))) =
          awsTableIILatency i 3 := by
      fin_cases i <;> norm_num [awsRTT, awsTableIILatency]
    rw [hval]
    rfl

/-- Per-node worst-case recovery latencies of `awsBinaryCode` on `awsNetwork`:
`(138, 121, 126, 137, 138, 126)` ms. -/
theorem awsBinaryCode_worstCaseLatency (i : Fin 6) :
    awsNetwork.worstCaseLatency awsBinaryCode i =
      (![138, 121, 126, 137, 138, 126] : Fin 6 → ℝ) i := by
  refine le_antisymm ?_ ?_
  · rw [awsNetwork.worstCaseLatency_le_iff]
    intro j
    rw [awsBinaryCode_fileLatency]
    fin_cases i <;> fin_cases j <;> norm_num [awsTableIILatency]
  · let jmax : Fin 6 → Fin 4 := ![2, 1, 3, 3, 0, 0]
    have hle := awsNetwork.fileLatency_le_worstCaseLatency awsBinaryCode i (jmax i)
    rw [awsBinaryCode_fileLatency] at hle
    have heq :
        (![138, 121, 126, 137, 138, 126] : Fin 6 → ℝ) i = awsTableIILatency i (jmax i) := by
      fin_cases i <;> norm_num [jmax, awsTableIILatency]
    rwa [heq]

/-- The system-wide average recovery latency of `awsBinaryCode` on `awsNetwork` is $245 / 3$ ms
($1960 / 24 \approx 81.67$ ms). -/
theorem awsBinaryCode_averageLatency :
    awsNetwork.averageLatency awsBinaryCode = 245 / 3 := by
  rw [awsNetwork.averageLatency_def]
  simp_rw [awsBinaryCode_fileLatency]
  simp only [Fin.sum_univ_six, Fin.sum_univ_four]
  norm_num [awsTableIILatency]

/-- The information-theoretic average-latency lower bound for storing $k = 4$ files on `awsNetwork`
is $611 / 8$ ms ($1833 / 24 = 76.375$ ms). -/
theorem awsNetwork_averageLatencyLowerBound :
    awsNetwork.averageLatencyLowerBound 4 (by decide) = 611 / 8 := by
  rw [awsNetwork.averageLatencyLowerBound_def]
  have hrow :
      ∀ i : Fin 6,
        ∑ j : Fin 4, awsNetwork.sortedRTT i (Fin.castLE (by decide) j) =
          ∑ t ∈ closedInNeighborhood awsNearestNeighbor i, awsNetwork.rtt t i := fun i ↦
    ((awsNetwork.sum_eq_sum_sortedRTT_iff_of_card_eq i (by decide)
      (aws_isNearestNeighborGraph.card_closedInNeighborhood (by decide) i)).mpr
      fun t ht u hu ↦
        aws_isNearestNeighborGraph.rtt_le_of_mem_closedInNeighborhood i ht hu).symm
  simp_rw [hrow, closedInNeighborhood_def, awsNearestNeighbor_inNeighbors]
  rw [Fin.sum_univ_six]
  simp only [awsNetwork_rtt_def]
  norm_num [awsRTT, Finset.sum_insert, Finset.sum_singleton]

end Papers.arxiv_2405_06641
