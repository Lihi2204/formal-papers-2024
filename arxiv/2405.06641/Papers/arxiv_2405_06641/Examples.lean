module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Srivathsa Acharya, P. Vijay Kumar, and
Viveck R. Cadambe, "On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed
Data Storage Systems", arXiv:2405.06641 (v1), https://arxiv.org/abs/2405.06641v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2405_06641.GraphColoring
public import Papers.arxiv_2405_06641.Model
public import Papers.arxiv_2405_06641.OptimalStorage
public import Papers.arxiv_2405_06641.Recovery

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Concrete 4-Node Geo-Distributed Storage Network Examples

Formalization of the two concrete 4-node 3-file storage networks (Examples 1 and 2 from Sections I
and III, Table I, and Figures 1–4) of Srivathsa Acharya, P. Vijay Kumar, and Viveck R. Cadambe,
*On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed Data Storage Systems*
(`arXiv:2405.06641v1`), under standard Lean axioms.

## Main declarations

- **Example 1** (`\label{fig:eg1}`, `\label{fig:egBng}`(a),
  `\label{fig:egH}`(a)): `eg1RTT`, `eg1Network`, `eg1NearestNeighbor`,
  `eg1_isNearestNeighborGraph`, `eg1_unique_nearestNeighborGraph`, `eg1_extendedGraph_eq_top`,
  `eg1_chromaticNumber_extendedGraph`, `eg1_no_admissible_uncoded`, `eg1_no_optimal_uncoded`,
  `eg1UncodedScheme`, `eg1Uncoded_worstCaseLatency_0`, `eg1Uncoded_worstCaseLatency_1`,
  `eg1Uncoded_worstCaseLatency_2`, `eg1Uncoded_worstCaseLatency_3`, `eg1Uncoded_averageLatency`,
  `eg1CodedGenMatrix`, `eg1CodedScheme`, `eg1CodedScheme_isMDS`, `eg1CodedScheme_isAdmissible`,
  `eg1Coded_decode_A`, `eg1Coded_decode_C`, `eg1Coded_decode_D`, `eg1Coded_worstCaseLatency`,
  `eg1Coded_averageLatency`, `eg1Coded_averageLatency_lt_uncoded`, and
  `eg1Coded_averageLatency_lt_forall_uncoded`.
- **Example 2** (`\label{fig:eg2}`, `\label{fig:egBng}`(b), `\label{fig:egH}`(b)): `eg2RTT`,
  `eg2Network`, `eg2NearestNeighbor`, `eg2_isNearestNeighborGraph`, `eg2_not_adj_A_C`,
  `eg2UncodedScheme`, `eg2UncodedScheme_isAdmissible`, `eg2_chromaticNumber_extendedGraph`,
  `eg2UncodedScheme_worstCaseLatency_eq`, and `eg2UncodedScheme_averageLatency_eq_lowerBound`.

## Source correspondence

- **Section I & Section III Example 1** (`\label{fig:eg1}`,
  `\label{fig:egBng}`(a), `\label{fig:egH}`(a)): 4-cycle network, unique 2-nearest-neighbor
  digraph, `K_4` extended graph, non-existence of optimal uncoded schemes, Table I uncoded and
  binary single-parity-check MDS coded latencies, XOR decoding identities, and universal optimality
  of the binary coded scheme over all uncoded schemes.
- **Section I & Section III Example 2** (`\label{fig:eg2}`, `\label{fig:egBng}`(b),
  `\label{fig:egH}`(b)): 4-node network admitting a 3-colorable extended graph and a simultaneous
  worst-case and average latency optimal uncoded storage scheme.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_06641

open scoped Papers.arxiv_2405_06641

/-! ### Example 1: 4-Node 4-Cycle Network with 3 Files -/

/-- Inter-node round-trip times on `{A = 0, B = 1, C = 2, D = 3}`: `0` on the diagonal, `1` along
the 4-cycle `A-B-C-D-A`, and `2` on the diagonals `(A, C)` and `(B, D)`. -/
def eg1RTT (i j : Fin 4) : ℝ :=
  if i = j then 0 else if (i.val + 2) % 4 = j.val then 2 else 1

/-- Definitional expansion of `eg1RTT`. -/
theorem eg1RTT_def (i j : Fin 4) :
    eg1RTT i j = if i = j then 0 else if (i.val + 2) % 4 = j.val then 2 else 1 := by rfl

/-- The 4-node 4-cycle storage network equipped with round-trip times `eg1RTT`. -/
def eg1Network : StorageNetwork 4 where
  rtt := eg1RTT
  rtt_symm i j := by fin_cases i <;> fin_cases j <;> norm_num [eg1RTT]
  rtt_self i := by simp [eg1RTT]
  rtt_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [eg1RTT]

/-- Definitional expansion of `eg1Network.rtt`. -/
@[simp, grind =]
theorem eg1Network_rtt_def (i j : Fin 4) : eg1Network.rtt i j = eg1RTT i j := by rfl

/-- The 2-nearest-neighbor digraph on the 4-cycle network, with incoming edges from `{i + 1, i + 3}`
to each node `i : Fin 4`. -/
def eg1NearestNeighbor : Digraph (Fin 4) where
  Adj t i := t = i + 1 ∨ t = i + 3

/-- Definitional characterization of adjacency in `eg1NearestNeighbor`. -/
@[simp, grind =]
theorem eg1NearestNeighbor_adj (t i : Fin 4) :
    eg1NearestNeighbor.Adj t i ↔ t = i + 1 ∨ t = i + 3 := Iff.rfl

/-- The digraph `eg1NearestNeighbor` has no self-loops. -/
theorem eg1NearestNeighbor_isLoopless : eg1NearestNeighbor.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro i
  simp only [eg1NearestNeighbor_adj]
  fin_cases i <;> decide

/-- The incoming neighbor set of each node `i` in `eg1NearestNeighbor` is `{i + 1, i + 3}`. -/
@[simp, grind =]
theorem eg1NearestNeighbor_inNeighbors (i : Fin 4) :
    inNeighbors eg1NearestNeighbor i = {i + 1, i + 3} := by
  ext t; simp

/-- Every node in `eg1NearestNeighbor` has exactly `2` incoming neighbors. -/
@[grind =]
theorem eg1NearestNeighbor_card_inNeighbors (i : Fin 4) :
    (inNeighbors eg1NearestNeighbor i).card = 2 := by
  rw [eg1NearestNeighbor_inNeighbors]; fin_cases i <;> decide

/-- The digraph `eg1NearestNeighbor` is a 2-nearest-neighbor graph for `eg1Network` (`k = 3`). -/
theorem eg1_isNearestNeighborGraph :
    IsNearestNeighborGraph eg1Network 3 eg1NearestNeighbor := by
  rw [isNearestNeighborGraph_def]
  refine ⟨eg1NearestNeighbor_isLoopless, fun i ↦ ⟨eg1NearestNeighbor_card_inNeighbors i, ?_⟩⟩
  intro t ht u hu
  rw [eg1NearestNeighbor_inNeighbors] at ht
  rw [mem_closedInNeighborhood, eg1NearestNeighbor_adj] at hu
  have hu_eq : u = i + 2 := by fin_cases i <;> fin_cases u <;> simp_all
  subst hu_eq
  rcases Finset.mem_insert.mp ht with rfl | ht'
  · fin_cases i <;> norm_num [eg1RTT]
  · rw [Finset.mem_singleton.mp ht']; fin_cases i <;> norm_num [eg1RTT]

/-- The 4-cycle network `eg1Network` admits a unique 2-nearest-neighbor graph for `k = 3`, namely
`eg1NearestNeighbor`. -/
theorem eg1_unique_nearestNeighborGraph {D : Digraph (Fin 4)}
    (hD : IsNearestNeighborGraph eg1Network 3 D) : D = eg1NearestNeighbor := by
  have hin : ∀ i : Fin 4, inNeighbors D i = {i + 1, i + 3} := by
    intro i
    have hnot_diag : i + 2 ∉ inNeighbors D i := by
      intro hmem
      have hd : i + 2 ∈ closedInNeighborhood D i := by
        rw [closedInNeighborhood_def]; exact Finset.mem_insert_of_mem hmem
      have hex_out : i + 1 ∉ closedInNeighborhood D i ∨ i + 3 ∉ closedInNeighborhood D i := by
        by_contra hboth
        push Not at hboth
        have huniv : (Finset.univ : Finset (Fin 4)) ⊆ closedInNeighborhood D i := by
          intro x _
          have hcases : x = i ∨ x = i + 1 ∨ x = i + 2 ∨ x = i + 3 := by
            fin_cases i <;> fin_cases x <;> decide
          rcases hcases with rfl | rfl | rfl | rfl
          · exact self_mem_closedInNeighborhood D _
          · exact hboth.1
          · exact hd
          · exact hboth.2
        have hle := Finset.card_le_card huniv
        rw [Finset.card_univ, Fintype.card_fin, hD.card_closedInNeighborhood (by decide) i] at hle
        omega
      rcases hex_out with hu | hu <;>
        (have hle := hD.rtt_le_of_mem_closedInNeighborhood i hd hu
         fin_cases i <;> norm_num [eg1RTT] at hle)
    have hsub : inNeighbors D i ⊆ {i + 1, i + 3} := by
      intro t ht
      have hcases : t = i ∨ t = i + 1 ∨ t = i + 2 ∨ t = i + 3 := by
        fin_cases i <;> fin_cases t <;> decide
      rcases hcases with rfl | rfl | rfl | rfl
      · exact (notMem_inNeighbors_self hD.isLoopless _ ht).elim
      · exact Finset.mem_insert_self _ _
      · exact (hnot_diag ht).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcard_rhs : ({i + 1, i + 3} : Finset (Fin 4)).card = 2 := by fin_cases i <;> decide
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_rhs, hD.card_inNeighbors i])
  cases D with
  | mk adj =>
    congr 1; funext t i
    exact propext (by simpa using Finset.ext_iff.mp (hin i) t)

/-- The extended graph of `eg1NearestNeighbor` is the complete graph `⊤` on `Fin 4`. -/
theorem eg1_extendedGraph_eq_top : extendedGraph eg1NearestNeighbor = ⊤ := by
  ext u v
  change (extendedGraph eg1NearestNeighbor).Adj u v ↔ u ≠ v
  rw [extendedGraph_adj_def]
  simp only [eg1NearestNeighbor_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The extended graph of `eg1NearestNeighbor` has chromatic number `4`. -/
theorem eg1_chromaticNumber_extendedGraph :
    (extendedGraph eg1NearestNeighbor).chromaticNumber = 4 := by
  rw [eg1_extendedGraph_eq_top, SimpleGraph.chromaticNumber_top, Fintype.card_fin]; rfl

/-- No admissible uncoded 3-file storage scheme exists on `eg1NearestNeighbor`. -/
theorem eg1_no_admissible_uncoded :
    ¬∃ σ : Fin 4 → Fin 3, IsAdmissibleUncoded σ eg1NearestNeighbor := by
  rw [exists_isAdmissibleUncoded_iff_chromaticNumber_eq eg1NearestNeighbor_isLoopless
    eg1NearestNeighbor_card_inNeighbors (by decide) (by decide),
    eg1_chromaticNumber_extendedGraph]
  decide

/-- No surjective uncoded 3-file storage scheme on `eg1Network` achieves optimal per-node
worst-case and system average latencies. -/
theorem eg1_no_optimal_uncoded (F : Type*) [Field F] :
    ¬∃ (σ : UncodedScheme 4 3) (hσ : Function.Surjective σ),
      (∀ i : Fin 4,
        eg1Network.worstCaseLatency (σ.toLinearStorageCode F hσ) i = eg1Network.sortedRTT i 2) ∧
        eg1Network.averageLatency (σ.toLinearStorageCode F hσ) =
          eg1Network.averageLatencyLowerBound 3 (by decide) := by
  rintro ⟨σ, hσ, hwc, havg⟩
  obtain ⟨D, hD, hchrom⟩ :=
    (exists_optimal_uncoded_iff_exists_nearestNeighborGraph_chromaticNumber_eq F eg1Network 3
      (by decide) (by decide)).mp ⟨σ, hσ, hwc, havg⟩
  rw [eg1_unique_nearestNeighborGraph hD, eg1_chromaticNumber_extendedGraph] at hchrom
  exact absurd hchrom (by decide)

private lemma eg1Network_accessibleNodes_zero (i : Fin 4) :
    eg1Network.accessibleNodes i 0 = {i} := by
  ext t; rw [StorageNetwork.mem_accessibleNodes, Finset.mem_singleton]
  fin_cases i <;> fin_cases t <;> norm_num [eg1RTT]

private lemma eg1Network_accessibleNodes_one (i : Fin 4) :
    eg1Network.accessibleNodes i 1 = {i, i + 1, i + 3} := by
  ext t; rw [StorageNetwork.mem_accessibleNodes]
  fin_cases i <;> fin_cases t <;> norm_num [eg1RTT]

private lemma eg1Network_accessibleNodes_two (i : Fin 4) :
    eg1Network.accessibleNodes i 2 = Finset.univ := by
  ext t; rw [StorageNetwork.mem_accessibleNodes]
  fin_cases i <;> fin_cases t <;> norm_num [eg1RTT]

private lemma eg1Network_accessibleNodes_subset_of_lt_one (i : Fin 4) {L : ℝ} (hL : L < 1) :
    eg1Network.accessibleNodes i L ⊆ {i} := by
  intro t ht; rw [StorageNetwork.mem_accessibleNodes] at ht
  fin_cases i <;> fin_cases t <;> first | decide | (norm_num [eg1RTT] at ht; linarith)

private lemma eg1Network_accessibleNodes_subset_of_lt_two (i : Fin 4) {L : ℝ} (hL : L < 2) :
    eg1Network.accessibleNodes i L ⊆ {i, i + 1, i + 3} := by
  intro t ht; rw [StorageNetwork.mem_accessibleNodes] at ht
  fin_cases i <;> fin_cases t <;> first | decide | (norm_num [eg1RTT] at ht; linarith)

private lemma eg1Network_sortedRTT_two (i : Fin 4) : eg1Network.sortedRTT i 2 = 1 := by
  have hfilt : ∀ L : ℝ,
      (Finset.univ.filter fun t : Fin 4 ↦ eg1Network.rtt t i ≤ L) =
        eg1Network.accessibleNodes i L := fun L ↦ by ext t; simp
  refine le_antisymm ?_ ?_
  · rw [← eg1Network.lt_card_rtt_le_iff_sortedRTT_le i 2 1, hfilt,
      eg1Network_accessibleNodes_one]
    fin_cases i <;> decide
  · by_contra! hlt
    have hcard :=
      (eg1Network.lt_card_rtt_le_iff_sortedRTT_le i 2 (eg1Network.sortedRTT i 2)).mpr le_rfl
    rw [hfilt] at hcard
    have hle := Finset.card_le_card (eg1Network_accessibleNodes_subset_of_lt_one i hlt)
    rw [Finset.card_singleton] at hle
    omega

private lemma eg1Network_fileLatency_eq_zero {α : ℕ} {F : Type*} [Field F]
    (C : LinearStorageCode 4 3 α F) (i : Fin 4) (j : Fin 3) (h0 : C.CanDecodeFile {i} j) :
    eg1Network.fileLatency C i j = 0 :=
  le_antisymm
    ((eg1Network.fileLatency_le_iff C i j le_rfl).mpr (eg1Network_accessibleNodes_zero i ▸ h0))
    (eg1Network.fileLatency_nonneg C i j)

private lemma eg1Network_one_le_fileLatency {α : ℕ} {F : Type*} [Field F]
    (C : LinearStorageCode 4 3 α F) (i : Fin 4) (j : Fin 3) (h0 : ¬C.CanDecodeFile {i} j) :
    1 ≤ eg1Network.fileLatency C i j := by
  by_contra! hlt
  exact h0 ((eg1Network.canDecodeFile_accessibleNodes_fileLatency C i j).mono
    (eg1Network_accessibleNodes_subset_of_lt_one i hlt))

private lemma eg1Network_two_le_fileLatency {α : ℕ} {F : Type*} [Field F]
    (C : LinearStorageCode 4 3 α F) (i : Fin 4) (j : Fin 3)
    (h1 : ¬C.CanDecodeFile {i, i + 1, i + 3} j) :
    2 ≤ eg1Network.fileLatency C i j := by
  by_contra! hlt
  exact h1 ((eg1Network.canDecodeFile_accessibleNodes_fileLatency C i j).mono
    (eg1Network_accessibleNodes_subset_of_lt_two i hlt))

private lemma eg1Network_fileLatency_eq_one {α : ℕ} {F : Type*} [Field F]
    (C : LinearStorageCode 4 3 α F) (i : Fin 4) (j : Fin 3)
    (h0 : ¬C.CanDecodeFile {i} j) (h1 : C.CanDecodeFile {i, i + 1, i + 3} j) :
    eg1Network.fileLatency C i j = 1 :=
  le_antisymm
    ((eg1Network.fileLatency_le_iff C i j zero_le_one).mpr (eg1Network_accessibleNodes_one i ▸ h1))
    (eg1Network_one_le_fileLatency C i j h0)

private lemma eg1Network_fileLatency_eq_two {α : ℕ} {F : Type*} [Field F]
    (C : LinearStorageCode 4 3 α F) (i : Fin 4) (j : Fin 3)
    (h1 : ¬C.CanDecodeFile {i, i + 1, i + 3} j) :
    eg1Network.fileLatency C i j = 2 :=
  le_antisymm
    ((eg1Network.fileLatency_le_iff C i j (by norm_num)).mpr
      (eg1Network_accessibleNodes_two i ▸ C.canDecodeFile_univ j))
    (eg1Network_two_le_fileLatency C i j h1)

private lemma eg1Network_worstCaseLatency_eq {α : ℕ} {F : Type*} [Field F]
    (C : LinearStorageCode 4 3 α F) (i : Fin 4) (l0 l1 l2 L : ℝ)
    (h0 : eg1Network.fileLatency C i 0 = l0) (h1 : eg1Network.fileLatency C i 1 = l1)
    (h2 : eg1Network.fileLatency C i 2 = l2) (hL : max l0 (max l1 l2) = L) :
    eg1Network.worstCaseLatency C i = L := by
  refine le_antisymm ?_ ?_
  · rw [eg1Network.worstCaseLatency_le_iff]
    intro j
    fin_cases j
    · change eg1Network.fileLatency C i 0 ≤ L; rw [h0, ← hL]; exact le_max_left _ _
    · change eg1Network.fileLatency C i 1 ≤ L
      rw [h1, ← hL]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · change eg1Network.fileLatency C i 2 ≤ L
      rw [h2, ← hL]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  · rw [← hL]
    exact max_le (h0 ▸ eg1Network.fileLatency_le_worstCaseLatency C i 0)
      (max_le (h1 ▸ eg1Network.fileLatency_le_worstCaseLatency C i 1)
        (h2 ▸ eg1Network.fileLatency_le_worstCaseLatency C i 2))

/-! #### Uncoded Storage Scheme on `eg1Network` -/

/-- The uncoded storage scheme assigning files `W_1, W_2, W_3, W_2` (indices `0, 1, 2, 1`) to
nodes `A, B, C, D` (indices `0, 1, 2, 3`). -/
def eg1UncodedScheme : UncodedScheme 4 3 := ![0, 1, 2, 1]

/-- Definitional expansion of `eg1UncodedScheme`. -/
theorem eg1UncodedScheme_def : eg1UncodedScheme = ![0, 1, 2, 1] := by rfl

/-- The uncoded file assignment `eg1UncodedScheme` is surjective onto `Fin 3`. -/
theorem eg1UncodedScheme_surjective : Function.Surjective eg1UncodedScheme := by decide

private lemma eg1Uncoded_fileLatency (F : Type*) [Field F] (i : Fin 4) (j : Fin 3) :
    eg1Network.fileLatency
        (eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective) i j =
      (![![0, 1, 2], ![1, 0, 1], ![2, 1, 0], ![1, 0, 1]] : Fin 4 → Fin 3 → ℝ) i j := by
  let C := eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective
  have hdec : ∀ S j', C.CanDecodeFile S j' ↔ ∃ t ∈ S, eg1UncodedScheme t = j' :=
    UncodedScheme.canDecodeFile_iff F eg1UncodedScheme eg1UncodedScheme_surjective
  fin_cases i <;> fin_cases j <;>
    first
    | exact eg1Network_fileLatency_eq_zero C _ _ ((hdec _ _).mpr (by decide))
    | exact eg1Network_fileLatency_eq_one C _ _
        (fun h ↦ absurd ((hdec _ _).mp h) (by decide)) ((hdec _ _).mpr (by decide))
    | exact eg1Network_fileLatency_eq_two C _ _
        (fun h ↦ absurd ((hdec _ _).mp h) (by decide))

/-- At node `A` (`0`), the per-node worst-case latency of `eg1UncodedScheme` is `2`. -/
theorem eg1Uncoded_worstCaseLatency_0 (F : Type*) [Field F] :
    eg1Network.worstCaseLatency
      (eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective) 0 = 2 :=
  eg1Network_worstCaseLatency_eq _ 0 0 1 2 2 (eg1Uncoded_fileLatency F 0 0)
    (eg1Uncoded_fileLatency F 0 1) (eg1Uncoded_fileLatency F 0 2) (by norm_num)

/-- At node `B` (`1`), the per-node worst-case latency of `eg1UncodedScheme` is `1`. -/
theorem eg1Uncoded_worstCaseLatency_1 (F : Type*) [Field F] :
    eg1Network.worstCaseLatency
      (eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective) 1 = 1 :=
  eg1Network_worstCaseLatency_eq _ 1 1 0 1 1 (eg1Uncoded_fileLatency F 1 0)
    (eg1Uncoded_fileLatency F 1 1) (eg1Uncoded_fileLatency F 1 2) (by norm_num)

/-- At node `C` (`2`), the per-node worst-case latency of `eg1UncodedScheme` is `2`. -/
theorem eg1Uncoded_worstCaseLatency_2 (F : Type*) [Field F] :
    eg1Network.worstCaseLatency
      (eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective) 2 = 2 :=
  eg1Network_worstCaseLatency_eq _ 2 2 1 0 2 (eg1Uncoded_fileLatency F 2 0)
    (eg1Uncoded_fileLatency F 2 1) (eg1Uncoded_fileLatency F 2 2) (by norm_num)

/-- At node `D` (`3`), the per-node worst-case latency of `eg1UncodedScheme` is `1`. -/
theorem eg1Uncoded_worstCaseLatency_3 (F : Type*) [Field F] :
    eg1Network.worstCaseLatency
      (eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective) 3 = 1 :=
  eg1Network_worstCaseLatency_eq _ 3 1 0 1 1 (eg1Uncoded_fileLatency F 3 0)
    (eg1Uncoded_fileLatency F 3 1) (eg1Uncoded_fileLatency F 3 2) (by norm_num)

/-- The system average latency of `eg1UncodedScheme` on `eg1Network` is `10 / 12`. -/
theorem eg1Uncoded_averageLatency (F : Type*) [Field F] :
    eg1Network.averageLatency
      (eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective) = 10 / 12 := by
  rw [StorageNetwork.averageLatency_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_three, eg1Uncoded_fileLatency]
  norm_num

/-! #### Binary Coded Storage Scheme on `eg1Network` -/

/-- The `(3 × 4)` generator matrix over `ZMod 2` (with sub-packetization `α = 1`) storing
`W_1, W_2, W_3` on nodes `A, B, C` and the bitwise XOR sum `W_1 + W_2 + W_3` on node `D`. -/
def eg1CodedGenMatrix : Matrix (Fin 3 × Fin 1) (Fin 4 × Fin 1) (ZMod 2) :=
  Matrix.of fun (j, _) (t, _) ↦ if t.val = 3 ∨ t.val = j.val then 1 else 0

/-- Definitional expansion of `eg1CodedGenMatrix`. -/
theorem eg1CodedGenMatrix_def :
    eg1CodedGenMatrix =
      Matrix.of fun (j, _) (t, _) ↦ if t.val = 3 ∨ t.val = j.val then 1 else 0 := by rfl

/-- Entrywise evaluation of `eg1CodedGenMatrix`. -/
@[simp, grind =]
theorem eg1CodedGenMatrix_apply (j : Fin 3 × Fin 1) (t : Fin 4 × Fin 1) :
    eg1CodedGenMatrix j t = if t.1.val = 3 ∨ t.1.val = j.1.val then 1 else 0 := by rfl

/-- The binary linear storage code defined by `eg1CodedGenMatrix`. -/
def eg1CodedScheme : LinearStorageCode 4 3 1 (ZMod 2) where
  genMatrix := eg1CodedGenMatrix
  vecMul_injective := by decide

/-- Definitional expansion of `eg1CodedScheme.genMatrix`. -/
@[simp, grind =]
theorem eg1CodedScheme_genMatrix_def : eg1CodedScheme.genMatrix = eg1CodedGenMatrix := by rfl

private lemma eg1CodedScheme_scalarLinearCode_eq :
    eg1CodedScheme.scalarLinearCode = TauCeti.singleParityCheckCode (ZMod 2) (Fin 4) := by
  ext x
  rw [LinearStorageCode.scalarLinearCode_def, Matrix.mem_generatedBy_iff,
    TauCeti.mem_singleParityCheckCode]
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Fin.sum_univ_four, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      LinearStorageCode.scalarGenMatrix_apply, eg1CodedScheme_genMatrix_def,
      eg1CodedGenMatrix_apply]
    generalize w 0 = a; generalize w 1 = b; generalize w 2 = c
    revert a b c; decide
  · intro hx
    refine ⟨![x 0, x 1, x 2], ?_⟩
    ext i
    simp only [Fin.sum_univ_four] at hx
    fin_cases i
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · change (∑ j : Fin 3, ![x 0, x 1, x 2] j * eg1CodedScheme.scalarGenMatrix j 3) = x 3
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, LinearStorageCode.scalarGenMatrix_apply,
        eg1CodedScheme_genMatrix_def, eg1CodedGenMatrix_apply]
      generalize x 0 = a at hx ⊢; generalize x 1 = b at hx ⊢
      generalize x 2 = c at hx ⊢; generalize x 3 = d at hx ⊢
      revert a b c d hx; decide

/-- The scalar linear code generated by `eg1CodedScheme` is Maximum Distance Separable (it is the
binary `[4, 3, 2]` single-parity-check code). -/
theorem eg1CodedScheme_isMDS : TauCeti.IsMDS eg1CodedScheme.scalarLinearCode := by
  rw [eg1CodedScheme_scalarLinearCode_eq]
  exact TauCeti.isMDS_singleParityCheckCode (by decide)

/-- The binary coded storage scheme `eg1CodedScheme` is admissible on `eg1NearestNeighbor`. -/
theorem eg1CodedScheme_isAdmissible : IsAdmissible eg1CodedScheme eg1NearestNeighbor :=
  eg1CodedScheme.isAdmissible_of_isMDS eg1CodedScheme_isMDS eg1_isNearestNeighborGraph (by decide)

private lemma eg1Coded_encode_eval (W : Fin 3 × Fin 1 → ZMod 2) :
    eg1CodedScheme.encode W (0, 0) = W (0, 0) ∧
      eg1CodedScheme.encode W (1, 0) = W (1, 0) ∧
      eg1CodedScheme.encode W (2, 0) = W (2, 0) ∧
      eg1CodedScheme.encode W (3, 0) = W (0, 0) + W (1, 0) + W (2, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [LinearStorageCode.encode_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
     simp [Fin.sum_univ_three])

/-- Explicit XOR decoding identity at node `A` (`0`): `W_3 = X_D ⊕ X_A ⊕ X_B`. -/
theorem eg1Coded_decode_A (W : Fin 3 × Fin 1 → ZMod 2) :
    W (2, 0) =
      eg1CodedScheme.encode W (3, 0) + eg1CodedScheme.encode W (0, 0) +
        eg1CodedScheme.encode W (1, 0) := by
  obtain ⟨h0, h1, _, h3⟩ := eg1Coded_encode_eval W
  rw [h3, h0, h1]; generalize W (0, 0) = a; generalize W (1, 0) = b; generalize W (2, 0) = c
  revert a b c; decide

/-- Explicit XOR decoding identity at node `C` (`2`): `W_1 = X_D ⊕ X_C ⊕ X_B`. -/
theorem eg1Coded_decode_C (W : Fin 3 × Fin 1 → ZMod 2) :
    W (0, 0) =
      eg1CodedScheme.encode W (3, 0) + eg1CodedScheme.encode W (2, 0) +
        eg1CodedScheme.encode W (1, 0) := by
  obtain ⟨_, h1, h2, h3⟩ := eg1Coded_encode_eval W
  rw [h3, h2, h1]; generalize W (0, 0) = a; generalize W (1, 0) = b; generalize W (2, 0) = c
  revert a b c; decide

/-- Explicit XOR decoding identity at node `D` (`3`): `W_2 = X_D ⊕ X_A ⊕ X_C`. -/
theorem eg1Coded_decode_D (W : Fin 3 × Fin 1 → ZMod 2) :
    W (1, 0) =
      eg1CodedScheme.encode W (3, 0) + eg1CodedScheme.encode W (0, 0) +
        eg1CodedScheme.encode W (2, 0) := by
  obtain ⟨h0, _, h2, h3⟩ := eg1Coded_encode_eval W
  rw [h3, h0, h2]; generalize W (0, 0) = a; generalize W (1, 0) = b; generalize W (2, 0) = c
  revert a b c; decide

/-- Every node in `eg1Network` achieves per-node worst-case latency `1` under `eg1CodedScheme`. -/
theorem eg1Coded_worstCaseLatency (i : Fin 4) :
    eg1Network.worstCaseLatency eg1CodedScheme i = 1 := by
  rw [eg1CodedScheme_isAdmissible.worstCaseLatency_eq_sortedRTT eg1_isNearestNeighborGraph
    (by decide) (by decide) i]
  exact eg1Network_sortedRTT_two i

private lemma eg1Coded_canDecode_singleton_iff (i : Fin 4) (j : Fin 3) :
    eg1CodedScheme.CanDecodeFile {i} j ↔ i.val = j.val := by
  rw [LinearStorageCode.canDecodeFile_def]
  constructor
  · intro h
    obtain ⟨r, hrS, hrG⟩ := h 0
    have hrow : ∀ j' : Fin 3,
        eg1CodedGenMatrix (j', 0) (i, 0) * r (i, 0) = if j' = j then 1 else 0 := fun j' ↦ by
      have h1 := hrG j' 0
      rw [Fintype.sum_prod_type] at h1
      simp only [Fin.sum_univ_one, eg1CodedScheme_genMatrix_def, Prod.mk.injEq, and_true] at h1
      rwa [Finset.sum_eq_single i (fun t _ hti ↦ by rw [hrS t 0 (by simp [hti]), mul_zero])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at h1
    by_contra hne
    have hself := hrow j
    simp only [↓reduceIte, eg1CodedGenMatrix_apply] at hself
    by_cases hi3 : i.val = 3
    · have hex : ∃ j' : Fin 3, j' ≠ j := by
        fin_cases j <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
      obtain ⟨j', hj'⟩ := hex
      have hother := hrow j'
      simp only [hj', ↓reduceIte, eg1CodedGenMatrix_apply, hi3, true_or, one_mul] at hother
      simp only [hi3, true_or, ↓reduceIte, one_mul] at hself
      exact zero_ne_one (hother ▸ hself)
    · simp only [hi3, hne, or_self, ↓reduceIte, zero_mul] at hself
      exact zero_ne_one hself
  · intro hij a
    obtain rfl : a = 0 := Subsingleton.elim a 0
    refine ⟨fun x ↦ if x.1 = i then 1 else 0,
      fun t _ ht ↦ by simp [show t ≠ i from fun h ↦ ht (by simp [h])], fun j' a' ↦ ?_⟩
    obtain rfl : a' = 0 := Subsingleton.elim a' 0
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, eg1CodedScheme_genMatrix_def, eg1CodedGenMatrix_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Prod.mk.injEq, and_true, hij]
    have hj3 : j.val ≠ 3 := by omega
    by_cases h : j' = j
    · subst h; simp
    · simp [hj3, h, show j.val ≠ j'.val from fun hv ↦ h (Fin.ext hv.symm)]

/-- The system average latency of `eg1CodedScheme` on `eg1Network` is `9 / 12`. -/
theorem eg1Coded_averageLatency :
    eg1Network.averageLatency eg1CodedScheme = 9 / 12 := by
  have hclosed : ∀ i j, eg1CodedScheme.CanDecodeFile {i, i + 1, i + 3} j := fun i j ↦ by
    have h : closedInNeighborhood eg1NearestNeighbor i = {i, i + 1, i + 3} := by
      rw [closedInNeighborhood_def, eg1NearestNeighbor_inNeighbors]
    exact h ▸
      (isAdmissible_def eg1CodedScheme eg1NearestNeighbor).mp eg1CodedScheme_isAdmissible i j
  have hzero : ∀ (i : Fin 4) (j : Fin 3), i.val = j.val →
      eg1Network.fileLatency eg1CodedScheme i j = 0 := fun i j h ↦
    eg1Network_fileLatency_eq_zero eg1CodedScheme i j
      ((eg1Coded_canDecode_singleton_iff i j).mpr h)
  have hone : ∀ (i : Fin 4) (j : Fin 3), i.val ≠ j.val →
      eg1Network.fileLatency eg1CodedScheme i j = 1 := fun i j h ↦
    eg1Network_fileLatency_eq_one eg1CodedScheme i j
      (fun hd ↦ h ((eg1Coded_canDecode_singleton_iff i j).mp hd)) (hclosed i j)
  rw [StorageNetwork.averageLatency_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_three]
  rw [hzero 0 0 rfl, hone 0 1 (by decide), hone 0 2 (by decide),
    hone 1 0 (by decide), hzero 1 1 rfl, hone 1 2 (by decide),
    hone 2 0 (by decide), hone 2 1 (by decide), hzero 2 2 rfl,
    hone 3 0 (by decide), hone 3 1 (by decide), hone 3 2 (by decide)]
  norm_num

/-- On `eg1Network`, the binary coded scheme `eg1CodedScheme` achieves strictly smaller average
latency than the uncoded scheme `eg1UncodedScheme`. -/
theorem eg1Coded_averageLatency_lt_uncoded (F : Type*) [Field F] :
    eg1Network.averageLatency eg1CodedScheme <
      eg1Network.averageLatency
        (eg1UncodedScheme.toLinearStorageCode F eg1UncodedScheme_surjective) := by
  rw [eg1Coded_averageLatency, eg1Uncoded_averageLatency F]; norm_num

/-- Every surjective uncoded 3-file storage scheme on `eg1Network` has average latency at least
`10 / 12`, so `eg1CodedScheme` (average latency `9 / 12`) strictly outperforms every uncoded
scheme. -/
theorem eg1Coded_averageLatency_lt_forall_uncoded (F : Type*) [Field F] (σ : UncodedScheme 4 3)
    (hσ : Function.Surjective σ) :
    eg1Network.averageLatency eg1CodedScheme <
      eg1Network.averageLatency (σ.toLinearStorageCode F hσ) := by
  let C := σ.toLinearStorageCode F hσ
  have hterm : ∀ (i : Fin 4) (j : Fin 3),
      ((if σ i ≠ j then (1 : ℝ) else 0) +
        (if ∀ t ∈ ({i, i + 1, i + 3} : Finset (Fin 4)), σ t ≠ j then (1 : ℝ) else 0)) ≤
        eg1Network.fileLatency C i j := by
    intro i j
    split_ifs with h1 h2 h2
    · have hnd : ¬C.CanDecodeFile {i, i + 1, i + 3} j := by
        rw [UncodedScheme.canDecodeFile_iff]; rintro ⟨t, ht, hσt⟩; exact h2 t ht hσt
      linarith [eg1Network_two_le_fileLatency C i j hnd]
    · have hnd : ¬C.CanDecodeFile {i} j := by
        rw [UncodedScheme.canDecodeFile_iff]; rintro ⟨t, ht, hσt⟩
        exact h1 (Finset.mem_singleton.mp ht ▸ hσt)
      linarith [eg1Network_one_le_fileLatency C i j hnd]
    · exact (h2 i (Finset.mem_insert_self _ _) (not_not.mp h1)).elim
    · linarith [eg1Network.fileLatency_nonneg C i j]
  have hsum1 : ∑ i : Fin 4, ∑ j : Fin 3, (if σ i ≠ j then (1 : ℝ) else 0) = 8 := by
    have hinner : ∀ i : Fin 4, ∑ j : Fin 3, (if σ i ≠ j then (1 : ℝ) else 0) = 2 := fun i ↦ by
      rw [Fin.sum_univ_three]; generalize σ i = c; fin_cases c <;> norm_num
    simp_rw [hinner]; norm_num
  have hsum2 :
      (2 : ℝ) ≤
        ∑ i : Fin 4, ∑ j : Fin 3,
          (if ∀ t ∈ ({i, i + 1, i + 3} : Finset (Fin 4)), σ t ≠ j then (1 : ℝ) else 0) := by
    let fiber : Fin 3 → Finset (Fin 4) := fun j ↦ Finset.univ.filter fun t : Fin 4 ↦ σ t = j
    have hfib_pos : ∀ j : Fin 3, 1 ≤ (fiber j).card := fun j ↦ by
      obtain ⟨t, ht⟩ := hσ j
      exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    have hfib_sum : ∑ j : Fin 3, (fiber j).card = 4 := by
      simpa [fiber] using (Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 3)))
        (f := σ) (fun _ _ ↦ Finset.mem_univ _)).symm
    let singletons : Finset (Fin 3) := Finset.univ.filter fun j ↦ (fiber j).card = 1
    have hsing_card : 2 ≤ singletons.card := by
      have h0 := hfib_pos 0; have h1 := hfib_pos 1; have h2 := hfib_pos 2
      rw [Fin.sum_univ_three] at hfib_sum
      simp only [singletons, Finset.card_filter, Fin.sum_univ_three]
      split_ifs <;> omega
    rw [Finset.sum_comm]
    have hper_j : ∀ j ∈ singletons,
        (1 : ℝ) ≤
          ∑ i : Fin 4,
            (if ∀ t ∈ ({i, i + 1, i + 3} : Finset (Fin 4)), σ t ≠ j then (1 : ℝ) else 0) := by
      intro j hj
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hj).2
      have hall : ∀ t ∈ ({t₀ + 2, (t₀ + 2) + 1, (t₀ + 2) + 3} : Finset (Fin 4)), σ t ≠ j := by
        intro t ht hσt
        have ht_mem : t ∈ fiber j := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hσt⟩
        rw [ht₀, Finset.mem_singleton] at ht_mem
        rw [ht_mem] at ht; fin_cases t₀ <;> simp at ht
      simpa [hall] using Finset.single_le_sum
        (f := fun i : Fin 4 ↦
          if ∀ t ∈ ({i, i + 1, i + 3} : Finset (Fin 4)), σ t ≠ j then (1 : ℝ) else 0)
        (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (t₀ + 2))
    calc
      (2 : ℝ) ≤ (singletons.card : ℝ) := by exact_mod_cast hsing_card
      _ = ∑ _ ∈ singletons, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ singletons, ∑ i : Fin 4,
            (if ∀ t ∈ ({i, i + 1, i + 3} : Finset (Fin 4)), σ t ≠ j then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hper_j
      _ ≤ ∑ j : Fin 3, ∑ i : Fin 4,
            (if ∀ t ∈ ({i, i + 1, i + 3} : Finset (Fin 4)), σ t ≠ j then (1 : ℝ) else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦
          Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have hsum_ge : (10 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 3, eg1Network.fileLatency C i j := by
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
    simp_rw [Finset.sum_add_distrib] at hle
    linarith
  rw [eg1Coded_averageLatency, StorageNetwork.averageLatency_def]
  linarith

/-! ### Example 2: 4-Node Network Accepting an Optimal Uncoded Scheme -/

/-- Inter-node round-trip times on `{A = 0, B = 1, C = 2, D = 3}` with
`τ(A, B) = τ(A, D) = 2`, `τ(B, D) = 3`, `τ(B, C) = τ(D, C) = 5`, `τ(A, C) = 6`, and
`τ(i, i) = 0`. -/
def eg2RTT : Fin 4 → Fin 4 → ℝ :=
  ![![0, 2, 6, 2], ![2, 0, 5, 3], ![6, 5, 0, 5], ![2, 3, 5, 0]]

/-- Definitional expansion of `eg2RTT`. -/
theorem eg2RTT_def :
    eg2RTT = ![![0, 2, 6, 2], ![2, 0, 5, 3], ![6, 5, 0, 5], ![2, 3, 5, 0]] := by rfl

/-- The 4-node storage network equipped with round-trip times `eg2RTT`. -/
def eg2Network : StorageNetwork 4 where
  rtt := eg2RTT
  rtt_symm i j := by fin_cases i <;> fin_cases j <;> norm_num [eg2RTT]
  rtt_self i := by fin_cases i <;> norm_num [eg2RTT]
  rtt_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [eg2RTT]

/-- Definitional expansion of `eg2Network.rtt`. -/
@[simp, grind =]
theorem eg2Network_rtt_def (i j : Fin 4) : eg2Network.rtt i j = eg2RTT i j := by rfl

/-- The 2-nearest-neighbor directed graph for `eg2Network`, with incoming neighbor sets
`N^-(0) = {1, 3}`, `N^-(1) = {0, 3}`, `N^-(2) = {1, 3}`, and `N^-(3) = {0, 1}`. -/
def eg2NearestNeighbor : Digraph (Fin 4) where
  Adj t i := t ∈ (![{1, 3}, {0, 3}, {1, 3}, {0, 1}] : Fin 4 → Finset (Fin 4)) i

/-- Definitional characterization of adjacency in `eg2NearestNeighbor`. -/
@[simp, grind =]
theorem eg2NearestNeighbor_adj (t i : Fin 4) :
    eg2NearestNeighbor.Adj t i ↔
      t ∈ (![{1, 3}, {0, 3}, {1, 3}, {0, 1}] : Fin 4 → Finset (Fin 4)) i := Iff.rfl

/-- The digraph `eg2NearestNeighbor` has no self-loops. -/
theorem eg2NearestNeighbor_isLoopless : eg2NearestNeighbor.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro i
  simp only [eg2NearestNeighbor_adj]
  fin_cases i <;> decide

/-- Explicit incoming neighbor sets of `eg2NearestNeighbor`. -/
@[simp, grind =]
theorem eg2NearestNeighbor_inNeighbors (i : Fin 4) :
    inNeighbors eg2NearestNeighbor i =
      (![{1, 3}, {0, 3}, {1, 3}, {0, 1}] : Fin 4 → Finset (Fin 4)) i := by
  ext t; simp

/-- Every node in `eg2NearestNeighbor` has exactly `2` incoming neighbors. -/
@[grind =]
theorem eg2NearestNeighbor_card_inNeighbors (i : Fin 4) :
    (inNeighbors eg2NearestNeighbor i).card = 2 := by
  rw [eg2NearestNeighbor_inNeighbors]; fin_cases i <;> decide

/-- The digraph `eg2NearestNeighbor` is a 2-nearest-neighbor graph for `eg2Network` (`k = 3`). -/
theorem eg2_isNearestNeighborGraph :
    IsNearestNeighborGraph eg2Network 3 eg2NearestNeighbor := by
  rw [isNearestNeighborGraph_def]
  refine ⟨eg2NearestNeighbor_isLoopless, fun i ↦ ⟨eg2NearestNeighbor_card_inNeighbors i, ?_⟩⟩
  intro t ht u hu
  rw [eg2NearestNeighbor_inNeighbors] at ht
  rw [mem_closedInNeighborhood, eg2NearestNeighbor_adj] at hu
  rw [eg2Network_rtt_def, eg2Network_rtt_def]
  fin_cases i <;> fin_cases t <;> fin_cases u <;>
    first
    | (exfalso; revert ht; decide)
    | (exfalso; revert hu; decide)
    | norm_num [eg2RTT]

/-- Nodes `A` (`0`) and `C` (`2`) are not adjacent in the extended graph of `eg2NearestNeighbor`.
-/
theorem eg2_not_adj_A_C : ¬(extendedGraph eg2NearestNeighbor).Adj 0 2 := by
  rw [extendedGraph_adj_def]; simp only [eg2NearestNeighbor_adj]; decide

/-- The latency-optimal uncoded storage scheme assigning files `W_1, W_2, W_1, W_3`
(indices `0, 1, 0, 2`) to nodes `A, B, C, D` (indices `0, 1, 2, 3`). -/
def eg2UncodedScheme : UncodedScheme 4 3 := ![0, 1, 0, 2]

/-- Definitional expansion of `eg2UncodedScheme`. -/
theorem eg2UncodedScheme_def : eg2UncodedScheme = ![0, 1, 0, 2] := by rfl

/-- The uncoded file placement `eg2UncodedScheme` is surjective onto `Fin 3`. -/
theorem eg2UncodedScheme_surjective : Function.Surjective eg2UncodedScheme := by decide

/-- The uncoded file placement `eg2UncodedScheme` is admissible on `eg2NearestNeighbor`. -/
theorem eg2UncodedScheme_isAdmissible :
    IsAdmissibleUncoded eg2UncodedScheme eg2NearestNeighbor := by
  rw [isAdmissibleUncoded_def]
  intro i j
  simp only [mem_closedInNeighborhood, eg2NearestNeighbor_adj, eg2UncodedScheme_def]
  fin_cases i <;> fin_cases j <;> decide

/-- The extended graph of `eg2NearestNeighbor` has chromatic number `3`. -/
theorem eg2_chromaticNumber_extendedGraph :
    (extendedGraph eg2NearestNeighbor).chromaticNumber = 3 :=
  (exists_isAdmissibleUncoded_iff_chromaticNumber_eq eg2NearestNeighbor_isLoopless
    eg2NearestNeighbor_card_inNeighbors (by decide) (by decide)).mp
    ⟨eg2UncodedScheme, eg2UncodedScheme_isAdmissible⟩

/-- Every node in `eg2Network` achieves the per-node worst-case latency lower bound
`eg2Network.sortedRTT i 2` under `eg2UncodedScheme`. -/
theorem eg2UncodedScheme_worstCaseLatency_eq (F : Type*) [Field F] (i : Fin 4) :
    eg2Network.worstCaseLatency
        (eg2UncodedScheme.toLinearStorageCode F eg2UncodedScheme_surjective) i =
      eg2Network.sortedRTT i 2 :=
  ((UncodedScheme.isAdmissible_toLinearStorageCode_iff F eg2UncodedScheme
    eg2UncodedScheme_surjective eg2NearestNeighbor).mpr eg2UncodedScheme_isAdmissible
  ).worstCaseLatency_eq_sortedRTT eg2_isNearestNeighborGraph (by decide) (by decide) i

/-- The uncoded storage scheme `eg2UncodedScheme` achieves the information-theoretic average
latency lower bound on `eg2Network`. -/
theorem eg2UncodedScheme_averageLatency_eq_lowerBound (F : Type*) [Field F] :
    eg2Network.averageLatency
        (eg2UncodedScheme.toLinearStorageCode F eg2UncodedScheme_surjective) =
      eg2Network.averageLatencyLowerBound 3 (by decide) :=
  eg2UncodedScheme_isAdmissible.averageLatency_eq_lowerBound F eg2_isNearestNeighborGraph
    (by decide) (by decide)

end Papers.arxiv_2405_06641
